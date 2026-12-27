import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s42257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293455) (lf 8191147090228696973344) (lf 57349)) (node (lf 99517413499043) (lf 8412670146501176623132) (lf 99517413499043) (lf 99517413499043)) (node (lf 125358554284229) (lf 8486511190180933402696) (lf 125358554284229) (lf 125358554284229)) (node (lf 9076870068535266394310) (lf 140751448047696) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3288604685) (lf 3211591) (lf 8560172052492199690288) (lf 3288604685)) (node (lf 26941055082509) (lf 8412724190796216795166) (lf 26941055082509) (lf 26941055082509)) (node (lf 64327672045637) (lf 11006271524) (lf 64327672045637) (lf 64327672045637)) (node (lf 1957999) (lf 8117459182130410602508) (lf 1957999) (lf 1957999))) (node (node (lf 101715631349909) (lf 3457393) (lf 9445795942803289505896) (lf 101715631349909)) (node (lf 1532083) (lf 7379562415175108132908) (lf 1532083) (lf 1532083)) (node (lf 104576584825608357357961242) (lf 936856482619195460) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7852564533) (lf 8781532962685419290638) (lf 7852564533) (lf 7852564533))) (node (node (lf 86441664369572614550798358) (lf 7379454319987958022172) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362559517) (lf 9371954894725486215220) (lf 4362559517) (lf 4362559517)) (node (lf 141302345490593) (lf 130851816718356) (lf 141302345490593) (lf 141302345490593)) (node (lf 115457138711704186634616894) (lf 9445732846229017837588) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1335443) (lf 3162395) (lf 9445624766435030515744) (lf 1335443)) (node (lf 3154452519) (lf 9150611967044938924060) (lf 3154452519) (lf 3154452519)) (node (lf 1646665) (lf 1008923971792142422) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 7305550241306580729868) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14161240211) (lf 3375445) (lf 8560181070686570725444) (lf 14161240211)) (node (lf 1062946280693858444) (lf 9150359772062875484200) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510330671253) (lf 16577593424) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856946257) (lf 8781650055176219508748) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 102265185861787) (lf 3187075) (lf 102265185861787) (lf 102265185861787)) (node (lf 319511) (lf 8486529189186280128556) (lf 319511) (lf 319511)) (node (lf 123709890928797) (lf 1153057308252569680) (lf 123709890928797) (lf 123709890928797)) (node (lf 2089207) (lf 9445732842930482954254) (lf 2089207) (lf 2089207))) (node (node (lf 8191210140627843104910) (lf 8412490002516081475612) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11658630516849915559964) (lf 9371846811632964010042) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 15369789603) (lf 107762877497376) (lf 15369789603) (lf 15369789603)) (node (lf 70927023808609) (lf 8781388854094412939290) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1543626759) (lf 3162411) (lf 8707908125872637149216) (lf 1543626759)) (node (lf 57728185999397) (lf 7895981169550786134046) (lf 57728185999397) (lf 57728185999397)) (node (lf 745539) (lf 1117018059967430756) (lf 745539) (lf 745539)) (node (lf 136904835899593) (lf 7674539165976971395084) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117110136316053) (lf 3162463) (lf 9445777908613570691140) (lf 117110136316053)) (node (lf 1071961176731410574) (lf 8486367057400671240232) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16711868629) (lf 1112473779751305228) (lf 16711868629) (lf 16711868629)) (node (lf 62129454063665) (lf 7674539167076483022862) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 51129505521685) (lf 1135009369000796218) (lf 51129505521685) (lf 51129505521685)) (node (lf 9076653869361316282518) (lf 864786793483468846) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825364418591) (lf 114358605185036) (lf 69825364418591) (lf 69825364418591)) (node (lf 2056315) (lf 8191075026037589147668) (lf 2056315) (lf 2056315))) (node (node (lf 106113677910173) (lf 7084360458003596869660) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819325087) (lf 9372062984415078187066) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076773038304280612) (lf 129753378816036) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 116061638510494949099438144) (lf 8707755000186771390490) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 11543879812) (lf 3309885) (lf 8117504231320823922724) (lf 11543879812)) (node (lf 1342104577880981538) (lf 9371756724247253647390) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6510223433) (lf 9396215820) (lf 6510223433) (lf 6510223433)) (node (lf 1007723) (lf 8781388846397831544844) (lf 1007723) (lf 1007723))) (node (node (lf 10671546515) (lf 3228009) (lf 8781650092559614853200) (lf 10671546515)) (node (lf 91882494649641645491191848) (lf 1035920280788975656) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 16711753881) (lf 891794094777851924) (lf 16711753881) (lf 16711753881)) (node (lf 2056419) (lf 8117306060842591354894) (lf 2056419) (lf 2056419))) (node (node (lf 121506840682637) (lf 6420178592157042720796) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526425) (lf 7379562419573154644020) (lf 12953526425) (lf 12953526425)) (node (lf 53332555735073) (lf 122055320911886) (lf 53332555735073) (lf 53332555735073)) (node (lf 8389566573) (lf 7305793440084505690132) (lf 8389566573) (lf 8389566573))) (node (node (lf 319523) (lf 7379562406379015110684) (lf 319523) (lf 319523)) (node (lf 141300197695665) (lf 9298185939426093072448) (lf 141300197695665) (lf 141300197695665)) (node (lf 134705543946405) (lf 127556503011396) (lf 134705543946405) (lf 134705543946405)) (node (lf 3260675) (lf 9445777885523826507802) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 155655) (lf 3490067) (lf 7305793446681575456800) (lf 155655)) (node (lf 125906229469349) (lf 9371900838335818137628) (lf 125906229469349) (lf 125906229469349)) (node (lf 125358554259588) (lf 8486529204579442917448) (lf 125358554259588) (lf 125358554259588)) (node (lf 9076870067985174806694) (lf 130856648556636) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1225005489071439884) (lf 3162443) (lf 8560181059691454447664) (lf 1225005489071439884)) (node (lf 3020201997) (lf 9298167906335885885470) (lf 3020201997) (lf 3020201997)) (node (lf 12544308438262509879364) (lf 11811577904) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 69826572574823) (lf 9445624755439914237964) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1269787) (lf 3391859) (lf 1269787) (lf 1269787)) (node (lf 31339638464533) (lf 8265042159511796252716) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725718605909) (lf 936857586157355078) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712114357) (lf 8781541969884674048014) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606352326811) (lf 8486258964412544385052) (lf 122606352326811) (lf 122606352326811)) (node (lf 8389091381) (lf 1116991671688364084) (lf 8389091381) (lf 8389091381)) (node (lf 141302345474257) (lf 96767358402586) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358756543) (lf 7674566195271317061658) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 2483134469) (lf 3293467) (lf 8707800039481580060704) (lf 2483134469)) (node (lf 11745435815) (lf 9150620974244193681436) (lf 11745435815) (lf 11745435815)) (node (lf 57729796874309) (lf 1026943867859796064) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738601) (lf 5903624713299868942348) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 46731190542357) (lf 3408215) (lf 8560226106682844512324) (lf 46731190542357)) (node (lf 61026184060943) (lf 783718701655769128) (lf 61026184060943) (lf 61026184060943)) (node (lf 52232641372183) (lf 14899634270) (lf 52232641372183) (lf 52232641372183)) (node (lf 62129856913457) (lf 9445804899425009385484) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 18143888236565) (lf 3383707) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515687) (lf 9150620983040286703660) (lf 1515687) (lf 1515687)) (node (lf 123160135106716) (lf 1112518865902731368) (lf 123160135106716) (lf 123160135106716)) (node (lf 70926621122665) (lf 9445795893325266255886) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 18144022470681) (lf 9371720694350722990108) (lf 18144022470681) (lf 18144022470681)) (node (lf 11658900736126092673052) (lf 9150593969139103825978) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 57731139264581) (lf 122056528871456) (lf 57731139264581) (lf 57731139264581)) (node (lf 70927023611969) (lf 8191147086930162090010) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4765048839) (lf 3309867) (lf 9445804910420125663264) (lf 4765048839)) (node (lf 10920940896786848227364) (lf 7084333437505344225310) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1712327) (lf 1117019159479058534) (lf 1712327) (lf 1712327)) (node (lf 1117020816129425608) (lf 8781343810401557757964) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7822230220957885309074) (lf 3318163) (lf 8191345269503022563398) (lf 7822230220957885309074)) (node (lf 26941189365801) (lf 9371810772940340330536) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711868617) (lf 891811141905858572) (lf 16711868617) (lf 16711868617)) (node (lf 111225898279995991730552880) (lf 6051252710184853962766) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1946329101) (lf 7379400274593406222360) (lf 1946329101) (lf 1946329101)) (node (lf 3825639449) (lf 1026916380069101614) (lf 3825639449) (lf 3825639449)) (node (lf 15101321375) (lf 129751768203276) (lf 15101321375) (lf 15101321375)) (node (lf 8523833435) (lf 9445453623052120358932) (lf 8523833435) (lf 8523833435))) (node (node (lf 106113677893785) (lf 8412526031313100505116) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325151) (lf 8486403099391829803072) (lf 17114325151) (lf 17114325151)) (node (lf 130307497681093) (lf 108863462883376) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304358772929) (lf 8707800036183045177370) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 3154239495) (lf 3440961) (lf 8781587017975575740452) (lf 3154239495)) (node (lf 1417261) (lf 837756399626174494) (lf 1417261) (lf 1417261)) (node (lf 15101206729) (lf 9530433550) (lf 15101206729) (lf 15101206729)) (node (lf 68726792429613) (lf 7674638245168773726220) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14429642887) (lf 3244397) (lf 8781713142954398154832) (lf 14429642887)) (node (lf 106114751766697) (lf 8264925065921484406828) (lf 106114751766697) (lf 106114751766697)) (node (lf 1117010369560772760) (lf 936833390257528858) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 1859763) (lf 8781388847497343172622) (lf 1859763) (lf 1859763))) (node (node (lf 990879889489084564) (lf 7822131141761518780444) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1531963) (lf 9150449850652492824628) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695200) (lf 140747018862606) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067180253) (lf 7674737328758622568468) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1017911383462019235) (lf 9298023790048298139676) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1153027620231119024) (lf 1116998268758130752) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9003056068993060733092) (lf 114362497499206) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3514795) (lf 7231862355198526914592) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3277077) (lf 8560172043696106668064) (lf 548883)) (node (lf 125906229436549) (lf 9371909845535072895004) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027664485213765386246) (lf 9371972920119112007752) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 57731273498697) (lf 130856782774366) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1812111379) (lf 3293515) (lf 8707800048277673082928) (lf 1812111379)) (node (lf 97318390243469) (lf 1134993975838375966) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916741) (lf 13154803780) (lf 14295916741) (lf 14295916741)) (node (lf 13503521126143666995246) (lf 8707800028486463782924) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10404224882845128286226) (lf 3252619) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101716973625493) (lf 9150485875051465343020) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332555767837) (lf 990906273405468723) (lf 53332555767837) (lf 53332555767837)) (node (lf 16443547861) (lf 8560226076996030562318) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606352326799) (lf 9371702679952213475356) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362510381) (lf 7379562422871689527354) (lf 4362510381) (lf 4362510381)) (node (lf 15101206689) (lf 120956614574106) (lf 15101206689) (lf 15101206689)) (node (lf 9445881518900173848766) (lf 8707583863400931000346) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 4630814725) (lf 3195173) (lf 8560280130087163756576) (lf 4630814725)) (node (lf 15503515811) (lf 9298275991627431346204) (lf 15503515811) (lf 15503515811)) (node (lf 14027399367) (lf 1117015860944175200) (lf 14027399367) (lf 14027399367)) (node (lf 62129453998121) (lf 7674512144379207122956) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 83418980732527781374738436) (lf 3490139) (lf 8560280149878373056580) (lf 83418980732527781374738436)) (node (lf 7449468943) (lf 8486340035802906968104) (lf 7449468943) (lf 7449468943)) (node (lf 14967038163) (lf 16577790056) (lf 14967038163) (lf 14967038163)) (node (lf 70926084186217) (lf 7231790287708884205582) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 15944730714125) (lf 3506559) (lf 15944730714125) (lf 15944730714125)) (node (lf 1466535) (lf 9372062976718496792620) (lf 1466535) (lf 1466535)) (node (lf 1826911) (lf 78074720927756) (lf 1826911) (lf 1826911)) (node (lf 13872496543863466164280) (lf 8117261028144852451348) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4362346527) (lf 7895990175650529263644) (lf 4362346527) (lf 4362346527)) (node (lf 8523358271) (lf 9150611983537613340730) (lf 8523358271) (lf 8523358271)) (node (lf 59930430971973) (lf 140748226822176) (lf 59930430971973) (lf 59930430971973)) (node (lf 70926889525345) (lf 8117450182627737239578) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 13355901063) (lf 3473717) (lf 8781442902787499622436) (lf 13355901063)) (node (lf 128104984289445) (lf 9371729702649489375262) (lf 128104984289445) (lf 128104984289445)) (node (lf 1827015) (lf 1144050653250650224) (lf 1827015) (lf 1827015)) (node (lf 1117020816129196200) (lf 7305631306099873546252) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 2080579607) (lf 3490145) (lf 9445777909713082318918) (lf 2080579607)) (node (lf 62125695688745) (lf 8486403086197690269736) (lf 62125695688745) (lf 62125695688745)) (node (lf 16711950549) (lf 999897532962947084) (lf 16711950549) (lf 16711950549)) (node (lf 111830139851395718072385586) (lf 8117288046444081840142) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88521223397525) (lf 9297996766251510611992) (lf 88521223397525) (lf 88521223397525)) (node (lf 3825541145) (lf 1144009971320356910) (lf 3825541145) (lf 3825541145)) (node (lf 1843297) (lf 84671925010446) (lf 1843297) (lf 1843297)) (node (lf 16980598971) (lf 8191093040436098662420) (lf 16980598971) (lf 16980598971))) (node (node (lf 1008894837821505688) (lf 7379535384781250838556) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8657575985) (lf 8412724209487914467392) (lf 8657575985) (lf 8657575985)) (node (lf 130307766132933) (lf 127555160834096) (lf 130307766132933) (lf 130307766132933)) (node (lf 141303956119745) (lf 8560280126788628873242) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 10671480967) (lf 3547567) (lf 8781650068370359042084) (lf 10671480967)) (node (lf 7315267629) (lf 8265006123018195828766) (lf 7315267629) (lf 7315267629)) (node (lf 6107603027) (lf 9933086740) (lf 6107603027) (lf 6107603027)) (node (lf 13429788191944845590572) (lf 7305793435686459179020) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 31338296188949) (lf 3162479) (lf 8781695135152958406748) (lf 31338296188949)) (node (lf 105564995961000) (lf 7379508371979579588652) (lf 105564995961000) (lf 105564995961000)) (node (lf 6241869907) (lf 1071941381091909658) (lf 6241869907) (lf 6241869907)) (node (lf 8389599349) (lf 8117360104038119899150) (lf 8389599349) (lf 8389599349))) (node (node (lf 1302559) (lf 711654510547943452) (lf 1302559) (lf 1302559)) (node (lf 4228341787) (lf 8486403092794760036404) (lf 4228341787) (lf 4228341787)) (node (lf 123710025212113) (lf 96766955749396) (lf 123710025212113) (lf 123710025212113)) (node (lf 1153060609606975724) (lf 8191291198819703324692) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 55528894308389) (lf 8265042150715703230492) (lf 55528894308389) (lf 55528894308389)) (node (lf 565315) (lf 9372062987713613070400) (lf 565315) (lf 565315)) (node (lf 61029942616135) (lf 129755660517446) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195149) (lf 8191093047033168429088) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3408153) (lf 8117459193125526880288) (lf 1204357)) (node (lf 8412526037914533249156) (lf 9298167905236374257692) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503794375) (lf 1135017065582559304) (lf 15503794375) (lf 15503794375)) (node (lf 62129454243881) (lf 140753058660456) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10134659219) (lf 3244369) (lf 8707854091473201627184) (lf 10134659219)) (node (lf 96768634421388) (lf 6641602578033813061672) (lf 96768634421388) (lf 96768634421388)) (node (lf 14832803989) (lf 16577511494) (lf 14832803989) (lf 14832803989)) (node (lf 17114718383) (lf 8560280119092047478796) (lf 17114718383) (lf 17114718383))) (node (node (lf 10404369013426501148690) (lf 3449251) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1098979476296319124) (lf 9371909854331165917228) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12839492374438441861148) (lf 1062963873282097232) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1040503) (lf 8707854072781503954958) (lf 1040503) (lf 1040503))) (node (node (lf 122606218076303) (lf 7084324429206577840156) (lf 122606218076303) (lf 122606218076303)) (node (lf 8389140525) (lf 8265042167208377647162) (lf 8389140525) (lf 8389140525)) (node (lf 6913040483) (lf 130852219371546) (lf 6913040483) (lf 6913040483)) (node (lf 70927023841393) (lf 7231862351899992031258) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 11074183301) (lf 3326245) (lf 8560289137286418513952) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 7084306415907579953182) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107132035269) (lf 9372063005305799114848) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835916005) (lf 8781316788803793485836) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 99516071190675) (lf 3244381) (lf 8781650085962545086532) (lf 99516071190675)) (node (lf 131404458762415) (lf 9371783751342576058408) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430036119) (lf 16577839214) (lf 14430036119) (lf 14430036119)) (node (lf 70926084186161) (lf 8559955861018387841038) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 51129237069837) (lf 810733699330375708) (lf 51129237069837) (lf 51129237069837)) (node (lf 2023615) (lf 9371783754641110941742) (lf 2023615) (lf 2023615)) (node (lf 53332690001951) (lf 90169349013516) (lf 53332690001951) (lf 53332690001951)) (node (lf 141303956185273) (lf 7231844334202947633172) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 4362346521) (lf 9150368772665060474908) (lf 4362346521) (lf 4362346521)) (node (lf 12953575599) (lf 9150620990736868098106) (lf 12953575599) (lf 12953575599)) (node (lf 64328745918533) (lf 114360215797796) (lf 64328745918533) (lf 64328745918533)) (node (lf 70926620958785) (lf 8781532969282489057306) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 3020136461) (lf 3522871) (lf 9445615761434799013924) (lf 3020136461)) (node (lf 1044936279962468516) (lf 8486313008707584557086) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1826959) (lf 135805658841139) (lf 1826959) (lf 1826959)) (node (lf 7449960547) (lf 8560009903114404757516) (lf 7449960547) (lf 7449960547))) (node (node (lf 5838725143) (lf 3391845) (lf 8781641085360360095824) (lf 5838725143)) (node (lf 3288703017) (lf 9371954888128416448552) (lf 3288703017) (lf 3288703017)) (node (lf 16711852185) (lf 1153019920293822476) (lf 16711852185) (lf 16711852185)) (node (lf 2007251) (lf 8781370833098833657870) (lf 2007251) (lf 2007251))) (node (node (lf 121506572230805) (lf 1008889886931681304) (lf 121506572230805) (lf 121506572230805)) (node (lf 12416622761) (lf 837768494254080052) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329681) (lf 107761669537806) (lf 70925010329681) (lf 70925010329681)) (node (lf 8389615725) (lf 8117360107336654782484) (lf 8389615725) (lf 8389615725))) (node (node (lf 1008911880453062808) (lf 837755300114546716) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115691323553) (lf 9371954901322555981888) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108474179749) (lf 108864805060676) (lf 128108474179749) (lf 128108474179749)) (node (lf 1157563659344150720) (lf 8707863086577828479002) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 5435940877) (lf 3260741) (lf 7305793455477668479024) (lf 5435940877)) (node (lf 368653) (lf 9150449838557864919070) (lf 368653) (lf 368653)) (node (lf 117661972979858) (lf 10737836064) (lf 117661972979858) (lf 117661972979858)) (node (lf 15906668716) (lf 8560172032700990390284) (lf 15906668716) (lf 15906668716))) (node (node (lf 1261038684137005078) (lf 3309935) (lf 9445804943405474496604) (lf 1261038684137005078)) (node (lf 483379) (lf 9150395803058917769260) (lf 483379) (lf 483379)) (node (lf 8255168603) (lf 1071944679626792992) (lf 8255168603) (lf 8255168603)) (node (lf 8389566565) (lf 7674728318260832927758) (lf 8389566565) (lf 8389566565))) (node (node (lf 52229017165839) (lf 6346436651858344083484) (lf 52229017165839) (lf 52229017165839)) (node (lf 1126004372998078618) (lf 9150548929844295155764) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17248821471) (lf 120956211920916) (lf 17248821471) (lf 17248821471)) (node (lf 1153060609204256988) (lf 9445669795834234535956) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 88255274414894044026257412) (lf 9150485866255372320796) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 55531042054213) (lf 954873079682203720) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643271) (lf 122059750096976) (lf 128108608643271) (lf 128108608643271)) (node (lf 3326221) (lf 9445471644047699640352) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 155653) (lf 3326223) (lf 8560081971703559094304) (lf 155653)) (node (lf 125906229436579) (lf 954848890426392604) (lf 125906229436579) (lf 125906229436579)) (node (lf 116561655931012) (lf 1008916275210747976) (lf 116561655931012) (lf 116561655931012)) (node (lf 9076870068535266394278) (lf 122060555403356) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5436088333) (lf 3227975) (lf 8707746005082144538672) (lf 5436088333)) (node (lf 59926672416805) (lf 8486511167091189219358) (lf 59926672416805) (lf 59926672416805)) (node (lf 51132995510293) (lf 12013830180) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856929895) (lf 8191246158425383026700) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10805780629) (lf 3482023) (lf 9445804952201567518828) (lf 10805780629)) (node (lf 1466531) (lf 864785693971841068) (lf 1466531) (lf 1466531)) (node (lf 1810525) (lf 1112503470323793988) (lf 1810525) (lf 1810525)) (node (lf 16980582645) (lf 7674737325460087685134) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521357615255) (lf 7822176177757792567324) (lf 88521357615255) (lf 88521357615255)) (node (lf 8389140539) (lf 1026919678603984948) (lf 8389140539) (lf 8389140539)) (node (lf 15101305041) (lf 140747421515796) (lf 15101305041) (lf 15101305041)) (node (lf 141304358985967) (lf 8781695095570539806740) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 89070240841860) (lf 3195163) (lf 8117504229121800667168) (lf 89070240841860)) (node (lf 2751782919) (lf 9298185919634883772444) (lf 2751782919) (lf 2751782919)) (node (lf 44535120453701) (lf 1026938370301657174) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454227529) (lf 7674485122781442850828) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7748434236364146507923) (lf 3391829) (lf 9445624786226239815748) (lf 7748434236364146507923)) (node (lf 1433647) (lf 9297933724652820332584) (lf 1433647) (lf 1433647)) (node (lf 134705007206549) (lf 14764703795) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856946225) (lf 9445732841830971326476) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 102265051635858) (lf 3219847) (lf 102265051635858) (lf 102265051635858)) (node (lf 93696104730989123072213014) (lf 1026915280557473836) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218653) (lf 1112516666074136668) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023655) (lf 8707908115977032499214) (lf 2023655) (lf 2023655))) (node (node (lf 8191210140627843072142) (lf 774704905331245084) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11658900736126495391788) (lf 9150548933142830039098) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 15504007331) (lf 108862389141536) (lf 15504007331) (lf 15504007331)) (node (lf 70927023808577) (lf 7231916395095520575514) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 2617368583) (lf 3195179) (lf 8781695102167609573408) (lf 2617368583)) (node (lf 89464347826477860678582308) (lf 8264916051025648255006) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 876611) (lf 1135032458745348196) (lf 876611) (lf 876611)) (node (lf 136904835899561) (lf 8117261023746805940236) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117110136348821) (lf 3211615) (lf 9445795923012080205892) (lf 117110136348821)) (node (lf 8781505959783715618958) (lf 864783494948585512) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101255881) (lf 806232303625043980) (lf 15101255881) (lf 15101255881)) (node (lf 70926083956785) (lf 8117261024846317568014) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 2214830093) (lf 105560633008192) (lf 2214830093) (lf 2214830093)) (node (lf 1515577) (lf 9150449847353957941294) (lf 1515577) (lf 1515577)) (node (lf 12913288357932669026390) (lf 120955675049996) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 8523849851) (lf 8560009907512451268628) (lf 8523849851) (lf 8523849851))) (node (node (lf 123705863954589) (lf 7379508363183486566428) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114325179) (lf 9372080998813587701818) (lf 17114325179) (lf 17114325179)) (node (lf 130307766132963) (lf 130852890460196) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304359002361) (lf 8117504225823265783834) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11544002701) (lf 3326269) (lf 8191291207615796346916) (lf 11544002701)) (node (lf 1342130966160048162) (lf 7084387480700872769566) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 7583965257) (lf 16577036300) (lf 7583965257) (lf 7583965257)) (node (lf 1941613) (lf 9445471633052583362572) (lf 1941613) (lf 1941613))) (node (node (lf 14429642899) (lf 3309929) (lf 9445732879214366670928) (lf 14429642899)) (node (lf 97318524526761) (lf 9150620980841263448104) (lf 97318524526761) (lf 97318524526761)) (node (lf 1117015867253227720) (lf 936830091722645524) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2056403) (lf 8191093037137563779086) (lf 2056403) (lf 2056403))) (node (node (lf 121506572181645) (lf 6862900449926877265948) (lf 121506572181645) (lf 121506572181645)) (node (lf 16711688377) (lf 7896071253637961613364) (lf 16711688377) (lf 16711688377)) (node (lf 70925010313249) (lf 127552879132686) (lf 70925010313249) (lf 70925010313249)) (node (lf 8389501021) (lf 7674728321559367811092) (lf 8389501021) (lf 8389501021))) (node (node (lf 811043) (lf 8265006121918684200988) (lf 811043) (lf 811043)) (node (lf 141300197695649) (lf 9371972915721065496640) (lf 141300197695649) (lf 141300197695649)) (node (lf 9003074085041039229124) (lf 129755526299716) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293443) (lf 8781713113267584204826) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 286727) (lf 3178773) (lf 7674728328156437577760) (lf 286727)) (node (lf 125905424130181) (lf 8265105201110486532124) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630279) (lf 1026930673720262728) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 140752253354076) (lf 1908841) (lf 1908841))) (node (node (lf 10035389090458612383756) (lf 3195211) (lf 8117504237917893689392) (lf 10035389090458612383756)) (node (lf 7315234853) (lf 9371954882630858309662) (lf 7315234853) (lf 7315234853)) (node (lf 12544308438262509879316) (lf 12013928496) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129856897071) (lf 8117504218126684389388) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 32437673631771) (lf 3424627) (lf 32437673631771) (lf 32437673631771)) (node (lf 3557072917) (lf 8412616112101741101100) (lf 3557072917) (lf 3557072917)) (node (lf 51133398294557) (lf 1112503470458011718) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980549861) (lf 9445624756539425865742) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521357582479) (lf 756690506821730332) (lf 88521357582479) (lf 88521357582479)) (node (lf 3959791645) (lf 1135006070466281524) (lf 3959791645) (lf 3959791645)) (node (lf 123709890896033) (lf 107762474844186) (lf 123709890896033) (lf 123709890896033)) (node (lf 9445881521099734106334) (lf 8117288053041151606810) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630618117) (lf 3326235) (lf 8781587015776552484896) (lf 4630618117)) (node (lf 11342766215) (lf 1116978477548830748) (lf 11342766215) (lf 11342766215)) (node (lf 114912455614661) (lf 9298185957018279116896) (lf 114912455614661) (lf 114912455614661)) (node (lf 57731139051561) (lf 6493920523659648335884) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 46732801155093) (lf 3424599) (lf 8707800059272789360708) (lf 46732801155093)) (node (lf 7449468967) (lf 7084360464600666636328) (lf 7449468967) (lf 7449468967)) (node (lf 12618104422856248672278) (lf 16577708126) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926084202577) (lf 5903624714399380570126) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 18143888236557) (lf 3408255) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515671) (lf 1116987273641852972) (lf 1515671) (lf 1515671)) (node (lf 138553499295900) (lf 1071984262045827123) (lf 138553499295900) (lf 138553499295900)) (node (lf 13872528070710259515496) (lf 9445804900524521013262) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 2214846493) (lf 6862972507520915324956) (lf 2214846493) (lf 2214846493)) (node (lf 1564735) (lf 9298167921729048674362) (lf 1564735) (lf 1564735)) (node (lf 57731139264549) (lf 127554087092256) (lf 57731139264549) (lf 57731139264549)) (node (lf 70926889590897) (lf 8560081968405024210970) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 10134610055) (lf 3326251) (lf 7231916400593078714404) (lf 10134610055)) (node (lf 97318121824421) (lf 8486285987109820284958) (lf 97318121824421) (lf 97318121824421)) (node (lf 1827025) (lf 1135033558256975974) (lf 1827025) (lf 1827025)) (node (lf 1117020816129425576) (lf 9445426597056309575692) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7822230218758660702340) (lf 3342687) (lf 8560280150977884684358) (lf 7822230218758660702340)) (node (lf 3288719405) (lf 7822320299542938452008) (lf 3288719405) (lf 3288719405)) (node (lf 14430052505) (lf 1112497969007476748) (lf 14430052505) (lf 14430052505)) (node (lf 111225898279994892218925104) (lf 6493974567954688507918) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 51129237020685) (lf 8412426949922274918424) (lf 51129237020685) (lf 51129237020685)) (node (lf 8120639541) (lf 9298185929530488422446) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862815) (lf 130851279847436) (lf 140202833862815) (lf 140202833862815)) (node (lf 8523833403) (lf 6493992585651732906004) (lf 8523833403) (lf 8523833403))) (node (node (lf 123708011454621) (lf 810733702350274588) (lf 123708011454621) (lf 123708011454621)) (node (lf 1581121) (lf 900825486107148352) (lf 1581121) (lf 1581121)) (node (lf 130307497681061) (lf 114361021104176) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224751841) (lf 8781587012478017601562) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 3154370575) (lf 3473729) (lf 9445669804630327558180) (lf 3154370575)) (node (lf 3288703013) (lf 9150422816960100646942) (lf 3288703013) (lf 3288703013)) (node (lf 15034097864) (lf 16577052686) (lf 15034097864) (lf 15034097864)) (node (lf 13429788193594314408036) (lf 8117360102938608271372) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7895918115861830975622) (lf 3260781) (lf 8707863122861712195676) (lf 7895918115861830975622)) (node (lf 864788446912544936) (lf 9371729710346070769708) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1117015867253129368) (lf 936847139119169562) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 1728691) (lf 7231916388498450808846) (lf 1728691) (lf 1728691))) (node (node (lf 990879889489084556) (lf 7895918118056491204636) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 516155) (lf 9298023803242437673012) (lf 516155) (lf 516155)) (node (lf 12987084341976450596896) (lf 84672327663636) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141304224719069) (lf 8560181044298291658772) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1351717) (lf 9371810766343270563868) (lf 1351717) (lf 1351717)) (node (lf 1153027620231119008) (lf 1135012667536048192) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9003074083391570215076) (lf 120959567364166) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3547567) (lf 7305649331493499338784) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3326229) (lf 8707745996286051516448) (lf 548899)) (node (lf 6641602578041397330052) (lf 8412724189696705167388) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736542807803314182) (lf 1035937872975020104) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 57731273498665) (lf 140752387571806) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5570207763) (lf 3342667) (lf 8781587024572645507120) (lf 5570207763)) (node (lf 130304007577765) (lf 1144001175227334686) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510330785941) (lf 16577495108) (lf 121510330785941) (lf 121510330785941)) (node (lf 13503584177088541573166) (lf 8781587004781436207116) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 10404368998033204142098) (lf 3375481) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 134702322458773) (lf 9371846803936382615596) (lf 134702322458773) (lf 134702322458773)) (node (lf 68725987057693) (lf 1044949469739221043) (lf 68725987057693) (lf 68725987057693)) (node (lf 16443547829) (lf 8781587005880947834894) (lf 16443547829) (lf 16443547829))) (node (node (lf 122608365609119) (lf 6420241642551826022428) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362510365) (lf 864793390553235514) (lf 4362510365) (lf 4362510365)) (node (lf 17248821409) (lf 122056126218266) (lf 17248821409) (lf 17248821409)) (node (lf 9408965512754617893054) (lf 8781370839695903424538) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000375941) (lf 3227941) (lf 8707854082677108604960) (lf 10000375941)) (node (lf 11745419399) (lf 9372062967922403770396) (lf 11745419399) (lf 11745419399)) (node (lf 128107132035271) (lf 1135030259722092640) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500509225) (lf 8117234002149041668108) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 83418980840616371656237074) (lf 3539291) (lf 8707854102468317904964) (lf 83418980840616371656237074)) (node (lf 97318524477583) (lf 837761897184313384) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134471) (lf 15839158380) (lf 14430134471) (lf 14430134471)) (node (lf 62129722695761) (lf 7674512145478718750734) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1946378261) (lf 3178881) (lf 1946378261) (lf 1946378261)) (node (lf 1466519) (lf 9150395804158429397038) (lf 1466519) (lf 1466519)) (node (lf 53332690034775) (lf 81373255860236) (lf 53332690034775) (lf 53332690034775)) (node (lf 13872528070710259417144) (lf 8191048004439824875540) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6509830175) (lf 8264925057125391384604) (lf 6509830175) (lf 6509830175)) (node (lf 8523341883) (lf 9298185936127558189114) (lf 8523341883) (lf 8523341883)) (node (lf 59930430971941) (lf 96768029491236) (lf 59930430971941) (lf 59930430971941)) (node (lf 70926889525313) (lf 8191237158922709663770) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 13356032135) (lf 3359031) (lf 7674728330355460833316) (lf 13356032135)) (node (lf 128105521225897) (lf 6862999530218191224862) (lf 128105521225897) (lf 128105521225897)) (node (lf 1958087) (lf 1144052852273938544) (lf 1958087) (lf 1958087)) (node (lf 1117020815994978472) (lf 7674566187574735667212) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1677910023) (lf 3514795) (lf 8191345275000580702288) (lf 1677910023)) (node (lf 4362477615) (lf 900812291967615016) (lf 4362477615) (lf 4362477615)) (node (lf 15101239449) (lf 1112511163147206668) (lf 15101239449) (lf 15101239449)) (node (lf 2023669) (lf 8191075022739054264334) (lf 2023669) (lf 2023669))) (node (node (lf 88521223397517) (lf 864774698855563288) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120639529) (lf 7084387492795500675124) (lf 8120639529) (lf 8120639529)) (node (lf 53332690051153) (lf 87970459942926) (lf 53332690051153) (lf 53332690051153)) (node (lf 17114816699) (lf 9445471637450629873684) (lf 17114816699) (lf 17114816699))) (node (node (lf 8265006124671624773784) (lf 7822257242551085383708) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8657575969) (lf 1008911877164236864) (lf 8657575969) (lf 8657575969)) (node (lf 130307766132901) (lf 129754184122416) (lf 130307766132901) (lf 130307766132901)) (node (lf 1157564759124410592) (lf 8707854079378573721626) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 95668115988614) (lf 3178821) (lf 9445777891021384646692) (lf 95668115988614)) (node (lf 368677) (lf 8412580075608140677150) (lf 368677) (lf 368677)) (node (lf 6107619411) (lf 10335182874) (lf 6107619411) (lf 6107619411)) (node (lf 13429788193594314358828) (lf 7674728317161321299980) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1261025489527685140) (lf 3211631) (lf 9445777921807710224476) (lf 1261025489527685140)) (node (lf 105564995944616) (lf 7822230229749414133804) (lf 105564995944616) (lf 105564995944616)) (node (lf 8255152219) (lf 936836688792412192) (lf 8255152219) (lf 8255152219)) (node (lf 8121131109) (lf 8191147080333092323342) (lf 8121131109) (lf 8121131109))) (node (node (lf 18144022454287) (lf 9150296715071022415900) (lf 18144022454287) (lf 18144022454287)) (node (lf 8254873627) (lf 900818889037381684) (lf 8254873627) (lf 8254873627)) (node (lf 141302345490653) (lf 107762072190996) (lf 141302345490653) (lf 141302345490653)) (node (lf 1153060609606975708) (lf 8560226080294565445652) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 88253503491431971867082756) (lf 8412616103305648078876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 581699) (lf 9372081002112122585152) (lf 581699) (lf 581699)) (node (lf 61029808365639) (lf 130855172161606) (lf 61029808365639) (lf 61029808365639)) (node (lf 3244301) (lf 8560027928508030550048) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3473689) (lf 8560181050895361425440) (lf 1335429)) (node (lf 8412526040113556504708) (lf 9371954881531346681884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007083520135) (lf 1144024264971518024) (lf 127007083520135) (lf 127007083520135)) (node (lf 66527500755017) (lf 130857722298476) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403094675) (lf 3260753) (lf 8781641067768174051376) (lf 10403094675)) (node (lf 129754184655012) (lf 7379472340983537303592) (lf 129754184655012) (lf 129754184655012)) (node (lf 16443416773) (lf 13959299123) (lf 16443416773) (lf 16443416773)) (node (lf 139654017630382) (lf 8781641047976964751372) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 102815008776339) (lf 3473785) (lf 102815008776339) (lf 102815008776339)) (node (lf 1098977826827436180) (lf 1008900882047959084) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12839492372788973043740) (lf 1071971067906097203) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 974951) (lf 9445723835731228196878) (lf 974951) (lf 974951))) (node (node (lf 7010483411371519295630) (lf 7379472334386467536924) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 3557138461) (lf 900822187572265018) (lf 3557138461) (lf 3557138461)) (node (lf 7181475939) (lf 140747824168986) (lf 7181475939) (lf 7181475939)) (node (lf 70927023841377) (lf 7674584209669826576410) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13221666949) (lf 3375401) (lf 8707863089876363362336) (lf 13221666949)) (node (lf 1384489) (lf 9150341752166807830558) (lf 1384489) (lf 1384489)) (node (lf 15638012101) (lf 9372081019704308629600) (lf 15638012101) (lf 15638012101)) (node (lf 128108608659657) (lf 9445399575458545303564) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 99516339658901) (lf 3277149) (lf 9445732872617296904260) (lf 99516339658901)) (node (lf 131403519221903) (lf 7379562412976084877352) (lf 131403519221903) (lf 131403519221903)) (node (lf 9076798001593970114710) (lf 17181335680) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 62129722499121) (lf 8707529813608332689422) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 6241361947) (lf 1134992876326379548) (lf 6241361947) (lf 6241361947)) (node (lf 1368215) (lf 8265006131814288850990) (lf 1368215) (lf 1368215)) (node (lf 69825498701855) (lf 96766418878476) (lf 69825498701855) (lf 69825498701855)) (node (lf 17249018041) (lf 7305631310497920057364) (lf 17249018041) (lf 17249018041))) (node (node (lf 6509830169) (lf 9297942725255005323292) (lf 6509830169) (lf 6509830169)) (node (lf 12953575583) (lf 1116994970223247418) (lf 12953575583) (lf 12953575583)) (node (lf 59930162274341) (lf 120957285662756) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926084087873) (lf 7674737332057157451802) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1206988891270258692) (lf 3178813) (lf 7674737337554715590692) (lf 1206988891270258692)) (node (lf 1044936280432255142) (lf 810734801861902366) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1958031) (lf 140754065293363) (lf 1958031) (lf 1958031)) (node (lf 8255299691) (lf 8781370831999322030092) (lf 8255299691) (lf 8255299691))) (node (node (lf 84023517438318590189256710) (lf 3424613) (lf 9445723872015111913552) (lf 84023517438318590189256710)) (node (lf 4362477609) (lf 8486529186987256873000) (lf 4362477609) (lf 4362477609)) (node (lf 16711950537) (lf 1153057303689166860) (lf 16711950537) (lf 16711950537)) (node (lf 2007219) (lf 9445453619753585475598) (lf 2007219) (lf 2007219))) (node (node (lf 121506572230797) (lf 1026904285441196056) (lf 121506572230797) (lf 121506572230797)) (node (lf 12416622745) (lf 9150422829054728552500) (lf 12416622745) (lf 12416622745)) (node (lf 53332689952801) (lf 108861181181966) (lf 53332689952801) (lf 53332689952801)) (node (lf 70926889492573) (lf 8191147083631627206676) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1335331) (lf 9150422815860589019164) (lf 1335331) (lf 1335331)) (node (lf 141300197744817) (lf 8486529200181396406336) (lf 141300197744817) (lf 141300197744817)) (node (lf 134706081079493) (lf 114362363281476) (lf 134706081079493) (lf 134706081079493)) (node (lf 3162371) (lf 8781650062872800903194) (lf 3162371) (lf 3162371)))) (node (node (node (lf 3288604687) (lf 3293509) (lf 7674728336952530599984) (lf 3288604687)) (node (lf 892973) (lf 9298023791147809767454) (lf 892973) (lf 892973)) (node (lf 1744981) (lf 12013797408) (lf 1744981) (lf 1744981)) (node (lf 16913375404) (lf 8781532961585907662860) (lf 16913375404) (lf 16913375404))) (node (node (lf 1261038684137005076) (lf 3342703) (lf 8781695136252470034526) (lf 1261038684137005076)) (node (lf 417827) (lf 7084387488397454164012) (lf 417827) (lf 417827)) (node (lf 6376087579) (lf 936847139790258212) (lf 6376087579) (lf 6376087579)) (node (lf 8389566549) (lf 8117450176030667472910) (lf 8389566549) (lf 8389566549))) (node (node (lf 17044242358287) (lf 6420223628153316507676) (lf 17044242358287) (lf 17044242358287)) (node (lf 137451504287898) (lf 9371909858729212428340) (lf 137451504287898) (lf 137451504287898)) (node (lf 15101321377) (lf 122055723565076) (lf 15101321377) (lf 15101321377)) (node (lf 2089087) (lf 8191345242015231868948) (lf 2089087) (lf 2089087))) (node (node (lf 88255274414894044227608580) (lf 9298059818845317169180) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11953868501719538221060) (lf 9150539933640156676168) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407277777095) (lf 127557308317776) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162383) (lf 7231916398394055458848) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 286725) (lf 3440913) (lf 8707655924293503942688) (lf 286725)) (node (lf 99517413531813) (lf 9150539909450900865052) (lf 99517413531813) (lf 99517413531813)) (node (lf 125357748953220) (lf 9150593976835685220424) (lf 125357748953220) (lf 125357748953220)) (node (lf 9076843046387410583718) (lf 127558113624156) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5436219405) (lf 3260743) (lf 8781532981377116962864) (lf 5436219405)) (node (lf 7315267629) (lf 1008893185466564638) (lf 7315267629) (lf 7315267629)) (node (lf 64327672045589) (lf 11006828580) (lf 64327672045589) (lf 64327672045589)) (node (lf 69826572574827) (lf 8560181039900245147660) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12416458905) (lf 3539313) (lf 12416458905) (lf 12416458905)) (node (lf 1466515) (lf 9371810775139363586092) (lf 1466515) (lf 1466515)) (node (lf 53332555817045) (lf 1071964470836232243) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712114405) (lf 8191246159524894654478) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521357615247) (lf 8264898035527627112476) (lf 88521357615247) (lf 88521357615247)) (node (lf 3959857197) (lf 9298185932829023305780) (lf 3959857197) (lf 3959857197)) (node (lf 17248821469) (lf 87971265249306) (lf 17248821469) (lf 17248821469)) (node (lf 141304358887647) (lf 9445777882225291624468) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1089541) (lf 3244315) (lf 8191291205416773091360) (lf 1089541)) (node (lf 6912548903) (lf 9371972895929856196636) (lf 6912548903) (lf 6912548903)) (node (lf 57729259987013) (lf 1144031961552912470) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454227497) (lf 8559928838321111941132) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1220629) (lf 3490133) (lf 8117504248913009967172) (lf 1220629)) (node (lf 3288719375) (lf 6641611585233067819048) (lf 3288719375) (lf 3288719375)) (node (lf 9003002017000365523092) (lf 14765416540) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 70926084202601) (lf 8707908114877520871436) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 102265185853586) (lf 3416479) (lf 102265185853586) (lf 102265185853586)) (node (lf 1515699) (lf 9150611975841031946284) (lf 1515699) (lf 1515699)) (node (lf 139103053717661) (lf 1071977664975962163) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023639) (lf 8781695092272004923406) (lf 2023639) (lf 2023639))) (node (node (lf 8191210140077751713934) (lf 9150359765465805717532) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11658900736126495326236) (lf 8486511182484352008250) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 126459139874978) (lf 114359947362336) (lf 126459139874978) (lf 126459139874978)) (node (lf 70927023743073) (lf 7674638252865355120666) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 4764852231) (lf 3244331) (lf 8781713116566119088160) (lf 4764852231)) (node (lf 10920940892388331929636) (lf 9371720695450234617886) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 876635) (lf 1144039658134306916) (lf 876635) (lf 876635)) (node (lf 128108474212521) (lf 8191048000041778364428) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 6641530511650192507012) (lf 3277151) (lf 8707800060372300988486) (lf 6641530511650192507012)) (node (lf 1071961176664227982) (lf 9150449844055423057960) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711950551) (lf 806234502648332300) (lf 16711950551) (lf 16711950551)) (node (lf 111225898279995991999184944) (lf 8559982882616152113166) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 51129505521677) (lf 123152819290179) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362543157) (lf 8486511175887282241582) (lf 4362543157) (lf 4362543157)) (node (lf 12913288357932669026334) (lf 122055186694156) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 8389615723) (lf 8707583860102396117012) (lf 8389615723) (lf 8389615723))) (node (node (lf 106113677910169) (lf 7896017197248293535772) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819226783) (lf 7822320312737077985344) (lf 12819226783) (lf 12819226783)) (node (lf 128108474425541) (lf 140748495257636) (lf 128108474425541) (lf 128108474425541)) (node (lf 141304359002337) (lf 8191291202118238208026) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 94568470126724) (lf 3350935) (lf 8560226089090658467876) (lf 94568470126724)) (node (lf 1342130966965370924) (lf 8264979101420431556638) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 7584096337) (lf 9529876494) (lf 7584096337) (lf 7584096337)) (node (lf 68726792478821) (lf 7231916387398939181068) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10671546503) (lf 3178861) (lf 8707908152260916215888) (lf 10671546503)) (node (lf 106114751783085) (lf 1116985074618597416) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008923978503880856) (lf 1071938082557026324) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2056371) (lf 8560027918612425900046) (lf 2056371) (lf 2056371))) (node (node (lf 720662262378037388) (lf 7084261378811794538524) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12416524441) (lf 8486367063997741006900) (lf 12416524441) (lf 12416524441)) (node (lf 70925010214945) (lf 129751902421006) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224768237) (lf 8560172037099036901396) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 11208532131) (lf 864776897878818844) (lf 11208532131) (lf 11208532131)) (node (lf 141300197630113) (lf 1035933474928508992) (lf 141300197630113) (lf 141300197630113)) (node (lf 9003074085041039229092) (lf 130855037943876) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3318163) (lf 9445804907121590779930) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548871) (lf 3195157) (lf 8117450185926272122912) (lf 548871)) (node (lf 99517413499013) (lf 963856089681149980) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687899719) (lf 9150611991234194735176) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243941) (lf 127558247841886) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1204243) (lf 3244363) (lf 8191291214212866113584) (lf 1204243)) (node (lf 59926403915789) (lf 1026907583976079390) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308434414017740820) (lf 11812134960) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 69826572574767) (lf 8191291194421656813580) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 32437539397651) (lf 3473779) (lf 32437539397651) (lf 32437539397651)) (node (lf 64324987297813) (lf 8486403088396713525292) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725718605853) (lf 990900781685899334) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549845) (lf 8117504219226196017166) (lf 16980549845) (lf 16980549845))) (node (node (lf 122606352326807) (lf 9150341751067296202780) (lf 122606352326807) (lf 122606352326807)) (node (lf 8389091373) (lf 1144013269855240244) (lf 8389091373) (lf 8389091373)) (node (lf 141302345474209) (lf 108861986488346) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445881521099734106302) (lf 8191075029336124031002) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 9445669802431304302624) (lf 2483200005)) (node (lf 15503532199) (lf 1134992876326748188) (lf 15503532199) (lf 15503532199)) (node (lf 13490512069) (lf 1035951067114553440) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642313) (lf 7231790286609372577804) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 46732801187861) (lf 3490135) (lf 8781587035567761784900) (lf 46732801187861)) (node (lf 4228243471) (lf 7379508369780556333096) (lf 4228243471) (lf 4228243471)) (node (lf 12618104419007622332438) (lf 15570108467) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 70926084202545) (lf 6051198666989325418510) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 2214830107) (lf 3441023) (lf 2214830107) (lf 2214830107)) (node (lf 2023609) (lf 1135001672419770412) (lf 2023609) (lf 2023609)) (node (lf 138553297895580) (lf 1112519965414375528) (lf 138553297895580) (lf 138553297895580)) (node (lf 113643749955258445950943288) (lf 6493947549655459119124) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 2214846489) (lf 7379481341585722294300) (lf 2214846489) (lf 2214846489)) (node (lf 4362592303) (lf 8486529196882861523002) (lf 4362592303) (lf 4362592303)) (node (lf 59930162520133) (lf 129753110380576) (lf 59930162520133) (lf 59930162520133)) (node (lf 70926889590881) (lf 8781442897289941483546) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 11208351879) (lf 3178801) (lf 7674638258362913259556) (lf 11208351879)) (node (lf 128104984289447) (lf 783713204097630238) (lf 128104984289447) (lf 128104984289447)) (node (lf 1958097) (lf 1144040757645934694) (lf 1958097) (lf 1958097)) (node (lf 1049465172316979368) (lf 6493974566855176880140) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7822230220957683957892) (lf 3375457) (lf 8781650087062056714310) (lf 7822230220957683957892)) (node (lf 62125695688749) (lf 8265042157312772997160) (lf 62125695688749) (lf 62125695688749)) (node (lf 16711868569) (lf 936847138179645452) (lf 16711868569) (lf 16711868569)) (node (lf 1007733) (lf 7231844330904412749838) (lf 1007733) (lf 1007733))) (node (node (lf 6241361941) (lf 7084333434206809341976) (lf 6241361941) (lf 6241361941)) (node (lf 4362543145) (lf 1116988373153480750) (lf 4362543145) (lf 4362543145)) (node (lf 14967038111) (lf 140746884644876) (lf 14967038111) (lf 14967038111)) (node (lf 8255135803) (lf 7231862348601457147924) (lf 8255135803) (lf 8255135803))) (node (node (lf 123708011454617) (lf 9371756723147742019612) (lf 123708011454617) (lf 123708011454617)) (node (lf 8657575993) (lf 9298059838636526469184) (lf 8657575993) (lf 8657575993)) (node (lf 125909316706469) (lf 120958090969136) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304224751809) (lf 9445669799132769419290) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1215997190170861574) (lf 3506497) (lf 8191345250811324891172) (lf 1215997190170861574)) (node (lf 401453) (lf 9297996769550045495326) (lf 401453) (lf 401453)) (node (lf 1728595) (lf 9932529684) (lf 1728595) (lf 1728595)) (node (lf 13429734148749317144620) (lf 8707655913298387664908) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1253401) (lf 3309933) (lf 8781650099156684619868) (lf 1253401)) (node (lf 97318457409704) (lf 6862999537914772619308) (lf 97318457409704) (lf 97318457409704)) (node (lf 1117015867118911640) (lf 1112503467505221658) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 9224480056518695862450) (lf 7305703364793423233038) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 990878240020267148) (lf 8264852999531353325596) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 483355) (lf 9371810779537410097204) (lf 483355) (lf 483355)) (node (lf 12987084341976316379168) (lf 87970862596116) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 141304224653533) (lf 8781541973183208931348) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 55528088969251) (lf 7822320292945868685340) (lf 55528088969251) (lf 55528088969251)) (node (lf 1153027620231053472) (lf 1144019866925006912) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 9003074085041038983332) (lf 122059079008326) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3383707) (lf 7674584212968361459744) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 9518817198302440767492) (lf 3227927) (lf 8781532972581023940640) (lf 9518817198302440767492)) (node (lf 8412526040113757855906) (lf 1008892085954936860) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736550504384708614) (lf 9150620998433449492552) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642343) (lf 129757942218856) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812127763) (lf 3178833) (lf 8191345257408394657840) (lf 1812127763)) (node (lf 130304007577741) (lf 9372080983420424912926) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832804037) (lf 13288128563) (lf 14832804037) (lf 14832804037)) (node (lf 13503584177088541540398) (lf 9445669791436188024844) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 10404369013426501156891) (lf 3408249) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 828761849185206420) (lf 9298113870836938735660) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12839492374438441861204) (lf 1044949474772582480) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16443416757) (lf 9445669792535699652622) (lf 16443416757) (lf 16443416757))) (node (node (lf 87421577519247) (lf 6641602571436743295004) (lf 87421577519247) (lf 87421577519247)) (node (lf 8389140533) (lf 9150449853951027707962) (lf 8389140533) (lf 8389140533)) (node (lf 141302345375905) (lf 127553684439066) (lf 141302345375905) (lf 141302345375905)) (node (lf 2105473) (lf 9445453626350655242266) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074117765) (lf 3260709) (lf 8781641058972081029152) (lf 11074117765)) (node (lf 15503581351) (lf 9372080982320913285148) (lf 15503581351) (lf 15503581351)) (node (lf 15638012103) (lf 1144037459111051360) (lf 15638012103) (lf 15638012103)) (node (lf 108807751488355205487820872) (lf 8191020978444014092300) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 83418980840616371454885892) (lf 3178845) (lf 9445723865418042146884) (lf 83418980840616371454885892)) (node (lf 131403519221927) (lf 9150422822457658785832) (lf 131403519221927) (lf 131403519221927)) (node (lf 14967038151) (lf 15972810803) (lf 14967038151) (lf 14967038151)) (node (lf 62129722695729) (lf 8117234003248553295886) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 51129237069845) (lf 3277185) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564839) (lf 8264979110216524578862) (lf 1564839) (lf 1564839)) (node (lf 69825498701915) (lf 84671790792716) (lf 69825498701915) (lf 69825498701915)) (node (lf 141303956283625) (lf 6051252713483388846100) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 53330676293663) (lf 8412499009715336232988) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523341871) (lf 9371972912422530613306) (lf 8523341871) (lf 8523341871)) (node (lf 64328477483045) (lf 107763145932836) (lf 64328477483045) (lf 64328477483045)) (node (lf 70926621089889) (lf 8560172040397571784730) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 891803995751956615) (lf 3408183) (lf 8191237164420267802660) (lf 891803995751956615)) (node (lf 828759099802173604) (lf 7084360459103108497438) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1630351) (lf 9372081032898448162936) (lf 1630351) (lf 1630351)) (node (lf 7449976939) (lf 8117288045344570212364) (lf 7449976939) (lf 7449976939))) (node (node (lf 5838675991) (lf 3162467) (lf 8560280156475442823248) (lf 5838675991)) (node (lf 7583703087) (lf 9150485872852442087464) (lf 7583703087) (lf 7583703087)) (node (lf 16711852233) (lf 1112516660705427468) (lf 16711852233) (lf 16711852233)) (node (lf 2056437) (lf 8560009904213916385294) (lf 2056437) (lf 2056437))) (node (node (lf 121506840682651) (lf 9298023787849274884120) (lf 121506840682651) (lf 121506840682651)) (node (lf 8120639513) (lf 7822257255745224917044) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329693) (lf 90169483231246) (lf 70925010329693) (lf 70925010329693)) (node (lf 139654890217658) (lf 7231916391796985692180) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 1008911880453079196) (lf 8264979100320919928860) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 70922862469153) (lf 9150593972437638709312) (lf 70922862469153) (lf 70922862469153)) (node (lf 134705812644037) (lf 130853695766576) (lf 134705812644037) (lf 134705812644037)) (node (lf 1157564759124213952) (lf 8781641055673546145818) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 2214715405) (lf 3195205) (lf 8781713118765142343716) (lf 2214715405)) (node (lf 3020201997) (lf 8486367051903113101342) (lf 3020201997) (lf 3020201997)) (node (lf 14430150867) (lf 12013748250) (lf 14430150867) (lf 14430150867)) (node (lf 139104127590573) (lf 8117450174931155845132) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10330428900450345598996) (lf 3244399) (lf 8781713149551467921500) (lf 10330428900450345598996)) (node (lf 1466419) (lf 8264952087519248678956) (lf 1466419) (lf 1466419)) (node (lf 6241869851) (lf 936836691409895456) (lf 6241869851) (lf 6241869851)) (node (lf 8121131093) (lf 8560081961807954444302) (lf 8121131093) (lf 8121131093))) (node (node (lf 52229017165851) (lf 9297870667660967264284) (lf 52229017165851) (lf 52229017165851)) (node (lf 104466155454618) (lf 9150485879449511854132) (lf 104466155454618) (lf 104466155454618)) (node (lf 123710025212065) (lf 108861583835156) (lf 123710025212065) (lf 123710025212065)) (node (lf 1153060609606910172) (lf 8707800032884510294036) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 88255274414894044227608610) (lf 8486403079600620503068) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 811075) (lf 8412670170690432434248) (lf 811075) (lf 811075)) (node (lf 108203214782563847118798886) (lf 140750776959046) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260685) (lf 8707601881097975398432) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 8707755003485306273824) (lf 1204359)) (node (lf 8412526040113757855876) (lf 8486529180390187106332) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15503909063) (lf 9298185950421209350228) (lf 15503909063) (lf 15503909063)) (node (lf 66527500754985) (lf 140753327095916) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14161191059) (lf 3293521) (lf 8781650074967428808752) (lf 14161191059)) (node (lf 129754184654988) (lf 8486276985408123666472) (lf 129754184654988) (lf 129754184654988)) (node (lf 14295802005) (lf 13960110160) (lf 14295802005) (lf 14295802005)) (node (lf 62129856946281) (lf 9445723834631716569100) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 837756402579759250) (lf 3506553) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 466983) (lf 9150593961442522431532) (lf 466983) (lf 466983)) (node (lf 12839492374438441811996) (lf 1071971072536854608) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 974935) (lf 8560289127390813863950) (lf 974935) (lf 974935))) (node (node (lf 8191075032088930599054) (lf 7822194192156302082076) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8389042205) (lf 9150485882748046737466) (lf 8389042205) (lf 8389042205)) (node (lf 106993846205060452603936802) (lf 90170691190816) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 70927023841345) (lf 8117306067439661121562) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13221798021) (lf 3424553) (lf 8781650066171335786528) (lf 13221798021)) (node (lf 57727112241189) (lf 6420241643651337650206) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638077641) (lf 1035953266137808996) (lf 15638077641) (lf 15638077641)) (node (lf 128108608659625) (lf 5903651734897633214476) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 117108525703317) (lf 3293533) (lf 8707908145663846449220) (lf 117108525703317)) (node (lf 1071961176731410598) (lf 8265006128515753967656) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15101255893) (lf 806225706555179020) (lf 15101255893) (lf 15101255893)) (node (lf 70926084153425) (lf 8781316789903305113614) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 18143888187405) (lf 1134993975838007326) (lf 18143888187405) (lf 18143888187405)) (node (lf 2023591) (lf 8412580084404233699374) (lf 2023591) (lf 2023591)) (node (lf 69825364451415) (lf 107761535320076) (lf 69825364451415) (lf 69825364451415)) (node (lf 16712016057) (lf 7674566191972782178324) (lf 16712016057) (lf 16712016057))) (node (node (lf 6510092321) (lf 9371729701549977747484) (lf 6510092321) (lf 6510092321)) (node (lf 17114341567) (lf 1135009369001164858) (lf 17114341567) (lf 17114341567)) (node (lf 64328208785445) (lf 122056797306916) (lf 64328208785445) (lf 64328208785445)) (node (lf 116061638510497148659695712) (lf 8117459189826991996954) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 94568470126724) (lf 3244349) (lf 8117459195324550135844) (lf 94568470126724)) (node (lf 1044936280432255140) (lf 9150395795362336374814) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1071978771065127054) (lf 9395658764) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 909419) (lf 7674584201973245181964) (lf 909419) (lf 909419))) (node (node (lf 10671562903) (lf 3424615) (lf 8560289163674697580624) (lf 10671562903)) (node (lf 7583703081) (lf 1026913081534218280) (lf 7583703081) (lf 7583703081)) (node (lf 15101141145) (lf 1112497969141694478) (lf 15101141145) (lf 15101141145)) (node (lf 2056439) (lf 7231862345302922264590) (lf 2056439) (lf 2056439))) (node (node (lf 88521223348365) (lf 9298185917435860516888) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622837) (lf 9297996781644673400884) (lf 16711622837) (lf 16711622837)) (node (lf 70925010329633) (lf 114358739402766) (lf 70925010329633) (lf 70925010329633)) (node (lf 8658067565) (lf 8560081965106489327636) (lf 8658067565) (lf 8658067565))) (node (node (lf 303139) (lf 9297996768450533867548) (lf 303139) (lf 303139)) (node (lf 141300197744801) (lf 1026926275673751616) (lf 141300197744801) (lf 141300197744801)) (node (lf 134706081079461) (lf 120959433146436) (lf 134706081079461) (lf 134706081079461)) (node (lf 3195139) (lf 9445732849527552720922) (lf 3195139) (lf 3195139)))) (node (node (node (lf 5436088335) (lf 3342661) (lf 8117450194722365145136) (lf 5436088335)) (node (lf 7315234829) (lf 8412616104405159706654) (lf 7315234829) (lf 7315234829)) (node (lf 51132995625029) (lf 10738393120) (lf 51132995625029) (lf 51132995625029)) (node (lf 138554371768492) (lf 9445615748240659480588) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 88520954929301) (lf 3375473) (lf 8781713150650979549278) (lf 88520954929301)) (node (lf 417811) (lf 7379535393577343860780) (lf 417811) (lf 417811)) (node (lf 6107586587) (lf 1112503468176310308) (lf 6107586587) (lf 6107586587)) (node (lf 8389566517) (lf 8560172033800502018062) (lf 8389566517) (lf 8389566517))) (node (node (lf 52228882915351) (lf 6862945485923151052828) (lf 52228882915351) (lf 52228882915351)) (node (lf 4362559541) (lf 1008905280094470196) (lf 4362559541) (lf 4362559541)) (node (lf 141302345490641) (lf 127553281785876) (lf 141302345490641) (lf 141302345490641)) (node (lf 70927023726687) (lf 8707854076080038838292) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 99517145063587) (lf 9371846795140289593372) (lf 99517145063587) (lf 99517145063587)) (node (lf 11953940559313576148996) (lf 8412679177889687191624) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407277777063) (lf 129756331606096) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211535) (lf 7674638256163890004000) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 548869) (lf 3457297) (lf 8781442900588476366880) (lf 548869)) (node (lf 99517145063557) (lf 9298113862040845713436) (lf 99517145063557) (lf 99517145063557)) (node (lf 1026937276696404100) (lf 9298167929425630068808) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 9076870068535266164902) (lf 129757136912476) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5436219425) (lf 3293511) (lf 7674737344151785357360) (lf 5436219425)) (node (lf 59926672416781) (lf 9150593953745941037086) (lf 59926672416781) (lf 59926672416781)) (node (lf 64327135043605) (lf 16577232932) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856929839) (lf 8781541968785162420236) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 828750302635278484) (lf 3359091) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1482805) (lf 7822320301741961707564) (lf 1482805) (lf 1482805)) (node (lf 68725987057755) (lf 936857579513495603) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712114389) (lf 8560181040999756775438) (lf 16712114389) (lf 16712114389))) (node (node (lf 105014166282395) (lf 8412471988117571960860) (lf 105014166282395) (lf 105014166282395)) (node (lf 3959857181) (lf 1035926877858742324) (lf 3959857181) (lf 3959857181)) (node (lf 15101304993) (lf 90170288537626) (lf 15101304993) (lf 15101304993)) (node (lf 141304358887615) (lf 6493974574551758274586) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1409392645) (lf 3277083) (lf 8560226086891635212320) (lf 1409392645)) (node (lf 11342766243) (lf 1035913683719208988) (lf 11342766243) (lf 11342766243)) (node (lf 57729796874311) (lf 8486529217773582450784) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500738633) (lf 5682263784414951669772) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 29139004497941) (lf 3359063) (lf 8191291225207982391364) (lf 29139004497941)) (node (lf 7449485359) (lf 7084333443002902364200) (lf 7449485359) (lf 7449485359)) (node (lf 1761367) (lf 14764925020) (lf 1761367) (lf 1761367)) (node (lf 62129856913489) (lf 8781695091172493295628) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1286173) (lf 3359103) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 1035922479812231212) (lf 1564857) (lf 1564857)) (node (lf 138553499295956) (lf 1112516666208354398) (lf 138553499295956) (lf 138553499295956)) (node (lf 2039929) (lf 8781713106670514438158) (lf 2039929) (lf 2039929))) (node (node (lf 1318945) (lf 9297933718055750565916) (lf 1318945) (lf 1318945)) (node (lf 11658900732827557789724) (lf 1008908578629353530) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 1876069) (lf 120957017227296) (lf 1876069) (lf 1876069)) (node (lf 70927023743041) (lf 8117360110635189665818) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 4764917767) (lf 3260715) (lf 9445795903220870905888) (lf 4764917767)) (node (lf 10920940896786848227366) (lf 6862972508620426952734) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 181426532859970) (lf 9298276031209849946212) (lf 181426532859970) (lf 181426532859970)) (node (lf 136904835670185) (lf 8559982881516640485388) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7822122132367603810436) (lf 3293535) (lf 9445669823322025230406) (lf 7822122132367603810436)) (node (lf 1450033) (lf 9298023796645367906344) (lf 1450033) (lf 1450033)) (node (lf 15101255833) (lf 882803942651101196) (lf 15101255833) (lf 15101255833)) (node (lf 111225344864161882050265136) (lf 8707556835206096961550) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 6241394717) (lf 1135032458745249859) (lf 6241394717) (lf 6241394717)) (node (lf 3825639465) (lf 9371954891426951331886) (lf 3825639465) (lf 3825639465)) (node (lf 17114603743) (lf 127552744914956) (lf 17114603743) (lf 17114603743)) (node (lf 8389615707) (lf 8781370836397368541204) (lf 8389615707) (lf 8389615707))) (node (node (lf 123708011454623) (lf 8264952078723155656732) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325167) (lf 8265042170506912530496) (lf 17114325167) (lf 17114325167)) (node (lf 128108474425509) (lf 107763951239216) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304359002305) (lf 8560226083593100328986) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1171471) (lf 3375425) (lf 8707800041680603316260) (lf 1171471)) (node (lf 1342130966965354530) (lf 8412553054010376405022) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1513271053890756680) (lf 12013649934) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 68727060930661) (lf 7305703363693911605260) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14429708439) (lf 3195245) (lf 9445777915210640457808) (lf 14429708439)) (node (lf 106114751783081) (lf 1144006672785473576) (lf 106114751783081) (lf 106114751783081)) (node (lf 1117015867253227672) (lf 891811142845382682) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1859795) (lf 8707601871202370748430) (lf 1859795) (lf 1859795))) (node (node (lf 8117288054694580748428) (lf 7379409283991684235292) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16711622825) (lf 864790092018352180) (lf 16711622825) (lf 16711622825)) (node (lf 12987084341976450695248) (lf 130851414065166) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 141304224768221) (lf 8781532965983954173972) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 15235063971) (lf 9150449837458353291292) (lf 15235063971) (lf 15235063971)) (node (lf 869299194036617376) (lf 9298194946625347829824) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8707908163813707907236) (lf 140750642741316) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326211) (lf 6493992592248802672672) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 286739) (lf 3227925) (lf 8191237162221244547104) (lf 286739)) (node (lf 125906229502117) (lf 9150548916650155622428) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504451858498) (lf 9298185943824139583560) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 66527500755045) (lf 129757271130206) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1543675923) (lf 3260747) (lf 8560226095687728234544) (lf 1543675923)) (node (lf 7315234829) (lf 9298185920734395400222) (lf 7315234829) (lf 7315234829)) (node (lf 14832804051) (lf 16577331248) (lf 14832804051) (lf 14832804051)) (node (lf 13503584177088541573222) (lf 8560226075896518934540) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 50031738724379) (lf 3506547) (lf 50031738724379) (lf 50031738724379)) (node (lf 93091568007182266614972436) (lf 900814490990870572) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 68725987057749) (lf 1044943972181000243) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980549813) (lf 8191291195521168441358) (lf 16980549813) (lf 16980549813))) (node (node (lf 105014166282383) (lf 9297915703657241051164) (lf 105014166282383) (lf 105014166282383)) (node (lf 8389091357) (lf 9372080995515052818484) (lf 8389091357) (lf 8389091357)) (node (lf 17248821457) (lf 114359544709146) (lf 17248821457) (lf 17248821457)) (node (lf 9445881521099733975230) (lf 8560009910810986151962) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630683653) (lf 3178789) (lf 8191345248612301635616) (lf 4630683653)) (node (lf 11745419427) (lf 1144000075715706908) (lf 11745419427) (lf 11745419427)) (node (lf 128106595147973) (lf 9371981940512506298464) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642281) (lf 7305577262904345001996) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 83417800140907063963435012) (lf 3539287) (lf 8191345268403510935620) (lf 83417800140907063963435012)) (node (lf 7449600047) (lf 810740299420041256) (lf 7449600047) (lf 7449600047)) (node (lf 12618104422856248573974) (lf 15570722920) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 62129856716849) (lf 6493920524759159963662) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 51129505521691) (lf 3473791) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564851) (lf 1144008871808729132) (lf 1564851) (lf 1564851)) (node (lf 1135030266232471708) (lf 1153057309863182440) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 13872528070710259515448) (lf 7674539170375017906196) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 35736342749209) (lf 7822203199355556839452) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592287) (lf 1026922977138868282) (lf 4362592287) (lf 4362592287)) (node (lf 55531981545509) (lf 130852622024736) (lf 55531981545509) (lf 55531981545509)) (node (lf 70926889590849) (lf 7674728324857902694426) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13355835527) (lf 3424565) (lf 8117360116132747804708) (lf 13355835527)) (node (lf 101716705222821) (lf 9297942726354516951070) (lf 101716705222821) (lf 101716705222821)) (node (lf 1712271) (lf 1135043453861691504) (lf 1712271) (lf 1712271)) (node (lf 9150634525732254580904) (lf 7231844329804901122060) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7822230220957885309060) (lf 3440993) (lf 8707908146763358076998) (lf 7822230220957885309060)) (node (lf 3288719401) (lf 8412616109902717845544) (lf 3288719401) (lf 3288719401)) (node (lf 15101239497) (lf 1112503466565697548) (lf 15101239497) (lf 15101239497)) (node (lf 958563) (lf 7674566188674247294990) (lf 958563) (lf 958563))) (node (node (lf 6241361933) (lf 7379508360984463310872) (lf 6241361933) (lf 6241361933)) (node (lf 8120705081) (lf 1135002771931398190) (lf 8120705081) (lf 8120705081)) (node (lf 1144037465621446814) (lf 81373390077966) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 17114833147) (lf 7674584206371291693076) (lf 17114833147) (lf 17114833147))) (node (node (lf 864779649745649816) (lf 7084387479601361141788) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362477601) (lf 9298122889031309770816) (lf 4362477601) (lf 4362477601)) (node (lf 134706081112293) (lf 122057602613296) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304224555201) (lf 8191345245313766752282) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 96217938911367) (lf 3522881) (lf 8707863092075386617892) (lf 96217938911367)) (node (lf 3288702989) (lf 9371783745845017919518) (lf 3288702989) (lf 3288702989)) (node (lf 5839167571) (lf 12013699092) (lf 5839167571) (lf 5839167571)) (node (lf 13429788193594314407980) (lf 8781442889593360089100) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 18143619768341) (lf 3342701) (lf 9445732885811436437596) (lf 18143619768341)) (node (lf 105564995961004) (lf 7084360466799689891884) (lf 105564995961004) (lf 105564995961004)) (node (lf 6376104027) (lf 1112516661644951578) (lf 6376104027) (lf 6376104027)) (node (lf 2007157) (lf 7674638246268285353998) (lf 2007157) (lf 2007157))) (node (node (lf 990879889489035404) (lf 8412426952121298173980) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1007675) (lf 7822320306140008218676) (lf 1007675) (lf 1007675)) (node (lf 15101321437) (lf 90169885884436) (lf 15101321437) (lf 15101321437)) (node (lf 139104664527069) (lf 8117504222524730900500) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 55528357437477) (lf 7896107269240841109532) (lf 55528357437477) (lf 55528357437477)) (node (lf 1153027619828400288) (lf 9298276011418640646208) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1892455) (lf 127556637229126) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 8117306070738196004896) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1106053) (lf 3375385) (lf 9445615759235775758368) (lf 1106053)) (node (lf 8412490009117514285188) (lf 9150593952646429409308) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430052551) (lf 1117002666804641864) (lf 14430052551) (lf 14430052551)) (node (lf 62129454243913) (lf 130857453863016) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 82814444134824463330082835) (lf 3211601) (lf 8560280138883256778800) (lf 82814444134824463330082835)) (node (lf 130303739076749) (lf 6420241649148895789096) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443482325) (lf 13289021510) (lf 16443482325) (lf 16443482325)) (node (lf 140203773452463) (lf 8191345237617185357836) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10404369013426366930962) (lf 3424633) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1098979476296319140) (lf 8265105209906579554348) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12839366271999406669852) (lf 1112516665268830288) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 991351) (lf 8560280120191559106574) (lf 991351) (lf 991351))) (node (node (lf 105014032031887) (lf 6862963500321660567580) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362444829) (lf 9298023806540972556346) (lf 4362444829) (lf 4362444829)) (node (lf 9445746397716005126304) (lf 129752707727386) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 70927023841401) (lf 6493992588950267789338) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 13221601413) (lf 3309861) (lf 9445723845626832846880) (lf 13221601413)) (node (lf 15503515783) (lf 6862945487022662680606) (lf 15503515783) (lf 15503515783)) (node (lf 14027399365) (lf 9298276029010826690656) (lf 14027399365) (lf 14027399365)) (node (lf 108807456308923179341512744) (lf 8559955859918876213260) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 83418980840616371656237060) (lf 3195229) (lf 8560289157077627813956) (lf 83418980840616371656237060)) (node (lf 105015240155279) (lf 9297996775047603634216) (lf 105015240155279) (lf 105015240155279)) (node (lf 14967038103) (lf 15973376110) (lf 14967038103) (lf 14967038103)) (node (lf 70926084186193) (lf 8191020979543525720078) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1946378253) (lf 3309953) (lf 1946378253) (lf 1946378253)) (node (lf 1564823) (lf 9150422825756193669166) (lf 1564823) (lf 1564823)) (node (lf 69825498701911) (lf 87970325725196) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249018089) (lf 6493974571253223391252) (lf 17249018089) (lf 17249018089))) (node (node (lf 6509830173) (lf 783712104586002460) (lf 6509830173) (lf 6509830173)) (node (lf 12953575611) (lf 1035930176393625658) (lf 12953575611) (lf 12953575611)) (node (lf 57731139018789) (lf 108862657576996) (lf 57731139018789) (lf 57731139018789)) (node (lf 70926621089857) (lf 8707745992987516633114) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1155085) (lf 3424567) (lf 8781532974780047196196) (lf 1155085)) (node (lf 1044931881915957412) (lf 8412526032412612132894) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1958111) (lf 135805256138803) (lf 1958111) (lf 1958111)) (node (lf 893035) (lf 8191075021639542636556) (lf 893035) (lf 893035))) (node (node (lf 5838659603) (lf 3342691) (lf 8707854109065387671632) (lf 5838659603)) (node (lf 35737416605737) (lf 1008898683024703528) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295834777) (lf 1071955127001006092) (lf 14295834777) (lf 14295834777)) (node (lf 2007267) (lf 8707583856803861233678) (lf 2007267) (lf 2007267))) (node (node (lf 86322065875085) (lf 9371810764144247308312) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526453) (lf 8486340042399976734772) (lf 12953526453) (lf 12953526453)) (node (lf 53332690051105) (lf 96766553096206) (lf 53332690051105) (lf 53332690051105)) (node (lf 2072701) (lf 7674638249566820237332) (lf 2072701) (lf 2072701))) (node (node (lf 1008911880453079192) (lf 8412553052910864777244) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 96718788228421268019740704) (lf 9298167925027583557696) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 134705812644005) (lf 140749300564016) (lf 134705812644005) (lf 134705812644005)) (node (lf 1157564758855778496) (lf 8560289133987883630618) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 3288457229) (lf 3227973) (lf 9445795905419894161444) (lf 3288457229)) (node (lf 7315234853) (lf 864777997390446622) (lf 7315234853) (lf 7315234853)) (node (lf 14430134419) (lf 10335739930) (lf 14430134419) (lf 14430134419)) (node (lf 16913375460) (lf 8191237151226128269324) (lf 16913375460) (lf 16913375460))) (node (node (lf 1261038683667218452) (lf 3285391) (lf 9445795936206219739228) (lf 1261038683667218452)) (node (lf 434227) (lf 810742498443296812) (lf 434227) (lf 434227)) (node (lf 6376087635) (lf 990879885126164512) (lf 6376087635) (lf 6376087635)) (node (lf 8121131061) (lf 7305793436785970806798) (lf 8121131061) (lf 8121131061))) (node (node (lf 52229017165847) (lf 9371657643955939688476) (lf 52229017165847) (lf 52229017165847)) (node (lf 137451705688242) (lf 8265105214304626065460) (lf 137451705688242) (lf 137451705688242)) (node (lf 15101321425) (lf 114359142055956) (lf 15101321425) (lf 15101321425)) (node (lf 1139548161054703836) (lf 8781587009179482718228) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88255274378863047984037892) (lf 900805694897848348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 8486457146985404858440) (lf 1613893) (lf 1613893)) (node (lf 131407277777123) (lf 120960238452816) (lf 131407277777123) (lf 131407277777123)) (node (lf 3293453) (lf 8781388857392947822624) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335431) (lf 3522841) (lf 8781541979780278698016) (lf 1335431)) (node (lf 1368103) (lf 1026906484464451612) (lf 1368103) (lf 1368103)) (node (lf 127008023044231) (lf 1144030862041284692) (lf 127008023044231) (lf 127008023044231)) (node (lf 57731273269289) (lf 140753461313646) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 10403111059) (lf 3342673) (lf 8781695110963702595632) (lf 10403111059)) (node (lf 129753983254668) (lf 774711502401011752) (lf 129753983254668) (lf 129753983254668)) (node (lf 134705007206597) (lf 13959618640) (lf 134705007206597) (lf 134705007206597)) (node (lf 70926084202605) (lf 8560289126291302236172) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 86871888846994) (lf 3539321) (lf 86871888846994) (lf 86871888846994)) (node (lf 466967) (lf 9371954890327439704108) (lf 466967) (lf 466967)) (node (lf 139103322218709) (lf 1112519963803762768) (lf 139103322218709) (lf 139103322218709)) (node (lf 2040055) (lf 8707863079980758712334) (lf 2040055) (lf 2040055))) (node (node (lf 8191210140627843104918) (lf 8264916049926136627228) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8388976669) (lf 9298059835337991585850) (lf 8388976669) (lf 8388976669)) (node (lf 15504023779) (lf 96767761055776) (lf 15504023779) (lf 15504023779)) (node (lf 70927023808625) (lf 8707601877799440515098) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1105927) (lf 3457321) (lf 9445732852826087604256) (lf 1105927)) (node (lf 57727649128485) (lf 6862963501421172195358) (lf 57727649128485) (lf 57727649128485)) (node (lf 1044949476249747652) (lf 9150621013826612281444) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835915977) (lf 7231817308207136849932) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 99516071190661) (lf 3342685) (lf 8781695121958818873412) (lf 99516071190661)) (node (lf 1071953480082833550) (lf 8412580081105698816040) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430150857) (lf 806229005090111500) (lf 14430150857) (lf 14430150857)) (node (lf 70926084153393) (lf 5903651735997144842254) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 2214830101) (lf 1135006070465912884) (lf 2214830101) (lf 2214830101)) (node (lf 2023575) (lf 8486367060699206123566) (lf 2023575) (lf 2023575)) (node (lf 52232909938719) (lf 108861046964236) (lf 52232909938719) (lf 52232909938719)) (node (lf 9445854497302812360888) (lf 8117288049742616723476) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88521357631641) (lf 6862999529118679597084) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819325103) (lf 1144016568390123578) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280644) (lf 127554355527716) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 116061638510497148122693696) (lf 8560181047596826542106) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 10470137988) (lf 3277117) (lf 8707755005684329529380) (lf 10470137988)) (node (lf 3959808045) (lf 9297969747952281223198) (lf 3959808045) (lf 3959808045)) (node (lf 1712209) (lf 12013633548) (lf 1712209) (lf 1712209)) (node (lf 876643) (lf 8191093036038052151308) (lf 876643) (lf 876643))) (node (node (lf 14429659287) (lf 3457383) (lf 8707863116264642429008) (lf 14429659287)) (node (lf 7583834161) (lf 9150611973642008690728) (lf 7583834161) (lf 7583834161)) (node (lf 16711950489) (lf 806229005626982420) (lf 16711950489) (lf 16711950489)) (node (lf 2023603) (lf 7674584203072756809742) (lf 2023603) (lf 2023603))) (node (node (lf 121506840682645) (lf 1143997876692451352) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953526441) (lf 9371783757939645825076) (lf 12953526441) (lf 12953526441)) (node (lf 70925010313297) (lf 120955809267726) (lf 70925010313297) (lf 70925010313297)) (node (lf 8658067549) (lf 8781442893991406600212) (lf 8658067549) (lf 8658067549))) (node (node (lf 6644080675) (lf 9371783744745506291740) (lf 6644080675) (lf 6644080675)) (node (lf 106115288670369) (lf 9150611986836148224064) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307497435301) (lf 122058944790596) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227907) (lf 8781695098869074690074) (lf 3227907) (lf 3227907)))) (node (node (node (lf 5436219407) (lf 3162439) (lf 8191237171017337569328) (lf 5436219407)) (node (lf 3288703013) (lf 900806794409476126) (lf 3288703013) (lf 3288703013)) (node (lf 46734814781461) (lf 16577200160) (lf 46734814781461) (lf 46734814781461)) (node (lf 138554371768492) (lf 7674737324360576057356) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 10805780631) (lf 3441009) (lf 8781713156148537688168) (lf 10805780631)) (node (lf 1482931) (lf 837764096207568940) (lf 1482931) (lf 1482931)) (node (lf 8255135771) (lf 1071946878650048548) (lf 8255135771) (lf 8255135771)) (node (lf 7852564565) (lf 8707745986390446866446) (lf 7852564565) (lf 7852564565))) (node (node (lf 52228882915343) (lf 7084306414808068325404) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362559533) (lf 9150593965840568942644) (lf 4362559533) (lf 4362559533)) (node (lf 123710025113761) (lf 129752305074196) (lf 123710025113761) (lf 123710025113761)) (node (lf 115457138711704186634747966) (lf 8781650059574266019860) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 125905424130211) (lf 8265096193911231774748) (lf 125905424130211) (lf 125905424130211)) (node (lf 11953940565910645915652) (lf 8412724213885960978504) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 128108608413863) (lf 130855843250256) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260687) (lf 8117360113933724549152) (lf 3260687) (lf 3260687)))))))
set_option maxRecDepth 524288 in
private def p42257 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ee45d88f710f149fe02a8022a4fb49f474b813b1c8949f609b814f1f9d49ee0c29224a4f31d8c33752778b2a494621e846a908349444204e43a48a14aa71ece3d028604b40a38e429c7b49dc0a7813b1c7949de72a81371f1549d62b1851886f30c041bc52738eba1d8c78d52718932149a1bbc30106ed49be0ae810303a1237648c88dca4db07540e8836107d111d623a86eca4d715bc9175269837a1462927c579249d242648486d0a4cf00cc0ab809b019949961b68fcca4c7007c10b5261822e003c133482d91a620b292fc12d1c814976096813f1e5d496e28b9259916e225a473c8e71246225a92bc47b0a592036491880ca4ab24444075253922e233a410c82124a3248443948ab923222aa927c7370fa5228e90a83410e721f6240cc819114548d60b09234a49b057c2944f039cfe01dc781524b8dae1b843bb524995922bfa923c7030eed49163a88376a48701ec6ad523f924648fa920d12311c948fe473866ea47b0e9491dc8411242216a91cc5550a3148de8a788e4a46b017c0318035053548ce47583a510bf23dc42f47f990ca1fe2918c4950a5148be24c8528916f248c45b522d8e6e1f5a915d1450a3148a60a38518a44f00dc2ec8404a44b026c08f522382c2017a910c2850cdd487e19886e90c05238e47183fc904f23dc413521d8206127404d803b018d486e39b87d8a43319bc90bc8ed117948561ee83e30681484e18283030045484688e866e80cb0064032520f80761284201418b8316063c1a05105844a4412906c02700b6447433648ed919223b2905c03d080d46b639083c323591e3e390878ea4131d443b852078e861c643cc868d0efd481617f80bb06b60c621bac30106e9480e08181d8a403161c29551ff86560c9c0d251fd8aea14aa449c893088d47ee43a8896913f1fe4432889e86eb0f041ba51c788f6149a493d1c7124d47e649188e6a3ef219c494c929124d47d638f83670e7d47ce27d817f022547c60e583ec90eb248c43a51ef90fe23928f6c11323d7448c3f751e98ff2219443e484f9232213a8f3c2050531479669e91e380f23562840d08f2112108c84051e18a8206b46d451df87d60cdc08343178e160d7c17f8209062d46ae38f83672355477638f86430e7d43a636186b90d5a43a28edc71f2355476624786eca3af040c06251d584520b12453d1c7114d474e6578340a3a31c843a7878aa39f249445151cd9a8604d469a51cb8fd203da8e4c3bb07d51c363868772a38f24a448951bf86a61c5c8df483f920620fa48bc919122d47163858772a3871c3c8cf51c181f21fa63f4891c86370bfc18d51b5860246d28dfc2470e6246f641f89031235467e17f835706310686041919e833b067419b81a090df0db47c647eb8fd621ba8ddc0791aed46e62c18528a36f36546a3812b1b5546d61db837491bf240c46f51b38e3e1c148d783290e7d241e38f870906ba1cfa40cc92510311fb63f689070da146c68c38816a35f167c302440d8c3e10346f751ad8ea61e3a429c7ed10a60c8a41ec869123220f2899d133222d46ae381873ea353376c8d3cde9084a37ea480c903120146966d780831a95468e372834090370d4412380f9107e240c40d51a186da363a8cfc0791aa546760bf8d84a337363c09c8df6a333108c64b481d9b9637242118dc68fd31fa440e51979b72108c6da5195856235828c9c2ff062d464603c8d3aa31f01e46b0518d881a37628c5cd4100ee372a8c4c27d0cae19ba8c3c929114d46163a7878ca30737a48c0c0791ab50b066a08d3d084634fa15fc2bf066a0b028bfc5870206057c0ec423983ca08e28bec879102323dc408477986020ddc36e8340862b0bfc18a47758ef21b543ba437b86021d441bd4aab869e0d2c555517b8e161ddc8bcc6e10bc92b2618083748bdb1c343bb45e78e4608c42d1860287df179c36b85ec87db0fbc19383ec958b2b2455e87a1158945de006800109de053c894c44700b644a4444517597b230d43db8c38a2e70c9c19a8258989f2fa4627879d18a145c60af84a10a5145be0b0916d806e017a8b5c36504b545a60ae9166817b02f48b3c03300bd45961f083db0681238e43d86370fcb1f944715163852e00d4030516191d221de4888876a2bf0cd41f444af8e3a12ba8aec03302c6017a8adc0370809456601b8060875b0eb41da8956a2af0a44030425d845a181a12bc257065209728aac2350b3e180a8a9c3652229454635a914aa29f2484420514d87e21fbc43983fb08f6016c093852ca29716c433651498a32451e3fa914591ee22ea8a1c3f10b7600c41fe48498fca21228a0c03107e20ff40fc913f90f620de4648836a27b113422782c49087248c421511fa23e210a89dc65d054e098a89cc031047e16dc0fb51378a1219c289ac4ab22671b444549131924a242243fc92110fd44be351866ca25b195c336512b908244a649087eea24f17c45865125852619e23fdc9210ff5448e4908820a243208c88fc9230ff9447647688c90fed446e3f98833922220ca88cc5b30cd9234646988d0a22f11bc25551158e4608b41a0511383fe082c01141b5875e06d41eb5111846a1822887d10d18921894571510d8c1a184c572510b8c1a184460b5109845a180a613d109184e185461451098c42183c616510784a609341a051058b3217d2395c7170e55) (q (ReplayFast.packedGroup 6 0x4bda9c1c1592703026c091537f880610142e292faa6fb080c011537b82ea13ec08953798b0a149a9bbc65d04c5497e0cb925ea6eb048c0cb8870a6e713f427f848b114b2294368537185260852454c46f0956122c8e788a8a6df0f0c3a98376a6db00ec9b5c49d080522be42c88aea6d300e48c9490f82b2243a258c4b108f14d9e32a868b0cd9128e3b784a30a594cc699886eca6cb177c89253638aaa14529b0c5d122b50dce42487e286e30dc41b9821ca6bf17ec326535d852e4d6e01a805ca6b30a54031535790221fd247bc17f11ed203e007880ea6ab126406453538b1a14aa9a8c5f1081d4d3e33a82f2a69b47a41fe534b8e2a464a9a4c71306354d1e048813123e54d1610982170bba0c629a1c76d0cf54d063ab8514a67f09d495ac65d03ba4ad299ec65d10114cee32e8854a673169c1fe533788f64cd62c38528a66700e40635331813a11e2949c5df2501033e94983188193033c00c80c8a65f04140ec53298bba172c994532d8526094401c82170042031a995c5ef0825170e2e785c3265314ac294876923b14c9e1df8870a64b109498e53238d2223cc47a8843110644ec990c00b08254c7e3b68676a63b16dc1fe531b89060fea98cc3590e2a0c6298bc29522b14c5639b85930fb14c4e01e85df08114c4621d8404a61f164c986c7d90fae4c2e3a78792a6130f0c3a98792a60f167c3015305893a1022981c26922b14c064138446a5ff169c33c52fd89f6224c4158112a5f7124424d86eca5f313d408b52f789de145a979c5b7084a4bca97ac87f10e512e625c80eaa5e70ff42f8887310fe104a978c3d903ca0b12977c5d30cf14bb62e886789043208497152eb806a0a4402e52e98b760774338923704c54b9e216915aa5cb23b43f152858b264a12971c091026a044a970c34101cb03840728022a5bf061c09192dd90e2480296dc06d223e098a96cc16100c54b5e019805ca5ab164c0e852d38e221292332c483005e20948918877116a4a94332851a9043208495252d183ba098a967c87309ea2022966c02d03f602d42d3847b08114b2e3ad86b90cdd4b264218657054a215400982628fcf195c0ee87e711254b1e449884b0fce098c01f82a300e54b1627792c3a57a098a960c8b50a2d4afe91b866ca57b212c44952bb853e0bca490c1e712414ae62c984eaa56f054491252b58562098a959c4ef11254ac60f28022a55f13d408a52ad87ca0bc2955c14b004e016a954c03b08114a9e0a8890e8bc317342f086eca54b120c1ff527b8f0a1f52922d1f910aa1434337521f80724a928f6c8f90d21443689184f5221a044a191c3231259445e89184f5022e44360088808a21713d4882c091022d390e2f88412926f104c348888791f2221a49ac5ef0ef61a3a492c03b09421022491c4fb11ed040607e8101068124862e389198bee1692488c53f1011243e04d80c6921b19541548692921709a41794909801601b2481c3011c85238e1f888e291ef009c8f648f18e3644122fac71b0be90fee1f883fa87ff0fc41ff43fd87e20ff2255c71d0955238638e91168e5f1c5c39747338e2e1cca396c7170e591cc638b8730895b1c7425647818e321e023bfc7190efd10561f98414881f0fcc207441387e6104a46dc60f22192366307910a861f0bdc187441187e61042469c15124f521c61809244903f21c440f488f9232223a191c9190645219648c88da8fcf21943f3486390ca218a425c865109520e6432883890572194415481390ca204a401c8651005215649188548fbb248c3ee4831924620c2444c8d31111025e4698096915b234c45648a591a62292403c903100d235e492890891ab249446c48c9919224da430c8c910c1230647b893481b7244406d47df92221f7a459c91111c1220e4888882911724844454809924220223edc9210fb522c649088f09123248446046d1921e1b42447c90b0da1223648686d08b3b235c2ce488b91aa1672280c8b30a0122264588500888f223c2234857911a111a42ac88b088d2056448844690132224223432390ae0c8a3f0c8550645036e40a80da812f202404b40158fc200523eec7dd00291f9e3f380148fc71f8c00a47df8fbe00523edc7db0029481e0a9805ea3bb0ed490351858e4246128d9c36723b918e631c91b2a35f1c8c8d74aab86a62aaa8aac72322a90976391825c8f171c843c547938e421e4a3c6c7210f191cfe38f873e8f231c843c840a3860a028a18cc2ff063118163918604a2231c8c88846098e461822300c7230c01442639191088c071c8c30146078e46181a0f4c30303d112ee39284ba8dbf1b7c90f48c591ee23128f6c131012247b402d52a58682040418880c4a547161c91852a1885a483a407c911101e02c294fc587245d4a761598238a537061408f81d5003a027c1ec83df00e60acc1a048f9919223e22eac5c50baa1bb294cc49508114a5e32b827d24194a563be8692a52700e410b529187b20ae4178528f8caa1a4a946c3fd251745843365289892a00f420151318ec6146210ec3230da244c442a4215843a006c10a525f832a0d027c4d2170ce1394e729814324bd394e72981371f114a1e424882890b30c8c4388858a48f1f5492387d6a50b1cdc27648239246208a8a9c4ed0ca6454c32452838ca619442cf86088e6b1cd43ec47f192461fc2940c03d0809) (ReplayFast.packedGroup 6 0x5102a88c7670dd9543e1ad8314aa1b19740ee82750d225404131550b808a390a88bc36d0cba445a0d7c111035e0e82a84c55f0ebe50bca83d2590a315416144805aa7ef4fdc2335263802e498aa81c6912a03212c47d54ff8b3e1802a7ec75f0749110e2208011088653dc1b694fb905253e64248266a9ef0db409d8116a9eb027c0c1811ea9e70d6418a54c58cba5312a78c5dd0b961bb2a77c7630caa4842a76d31b23f650baa75c07d1ac953a62e982970cf1539e32b827b06da111c40a88271092045ca72c00f28a5538e0a3855729c313bc89854df91ce19b2a6ec02b07f5536e21d8495080153662158400a9af0adc15981050317062c0eb54d58eae19aa92bc75724ad534e1fd94d191761452a67c87b11da19aaa66c58f08d5532e2e9867ea8fb10ac201472fa8fa016a07dc0d911c103ce07d831f01e50d2e1a5872ea5731cdc95c53698192026c384835d26d2031aa64c15b0a51531e224844b097553163be868e95f70db457d4995861609fc4ca54c3806e1022a60c243297f46f439848518486214418754bd8a82036445454bb86c20faa46ac73111aa24520f7c1ef03e20ea28efc36123bd52e60b98110819700e406594b780420862a45c09123e5152e2a58ee587921e425a9cb531dba3b942d88ee696a72d4c2db85bb1e452d4e77f85b31df92bbe01e840893330e5c1cd838b16a50e4e1c98381132a0df44cc438187260e041c38aee95ab522c56a861515a12c46149867a96172c3c5858621162152d60488027022e47ae8f5805a8727265c576839315f52c26a5a8b1b08c62c22a5ac46108ca2c3a39ac76b0e6952ce0af84a100760332a58ccaf08523242a57d4931bb552b611f830b03f552ae2d894a988520ff2a53d1e900b5529641b81f2a94720cc41254a1a27e07eaa4fc7f700b552760228d3e81c7038c0115445a88a462e8c8918aa9373564a4cc07f1b8d525e09989caa92b011403654938852109c6ec549197fe2b343128c02a32301fc8c85487805e0feaa42d4872909523e48b88fea91b1874513548b8c5e186460a4ae38c2e18b43188ae2a91304cc4c340c580720312085cb9b13ee042c53f5487a90e5224318862315bd5226a438ae50c563102a43c62d0c66189c56e5485a90a521c6058629182d521e312862f181952165698ad50c422b3a075c019002e03aaa41c6551011520614386a30cdd51fe09c84f5022551f68a38516a8f721d498d547989de2152a3bc045082551d68a2851ca8e7056c02f852b28e30064a37c1232842047aa36c77d0a8951ae00c805e86cb0d9412c5211a422016aa34c155023d519e0228410a8cb16442355463a21602d41c4851aa8c31d8c28d52e389ea4b8aa2fc8bb0a35517643188bea4d320a48918861116a49a41d2545b905622faa2cc36d1126212c13254578fde016aa2ac3fb1176145a96fd2df023d514e32b8266a8930d34a24545189de5032a27c6f30e55513611a8602a897008c909822f06815126123883d907a0f5a9cdc03b2735511e1da877ea88b34c46ab80851ab9510e00b801f043551061538264a87f13bc40a543d82c214a23f4c7430efd03d637a80f50fd21cbaa1dc70f240950e639b859309cd50de3a7878ea47313bc91c54358ed2149a9f6c03d27d94fce1f993f2a867154c233543187921e4aa17c55f0d56119a9f7c58527dd50b63ab8526a857146ca14c7570cf5503e0a9940ea84f056c0315425901223943375157806a455a428c83f10a14e9e9d39224a847048c2969421878221c2a0fc15f253d4a6e0aa929aa837161ca0d541d82aa14a2a0dc3e50e6e1db43ec54198066058c02e5413806e0a542e89412a82f055c912541582c24d62a09c05d0812149433f4105820a03fc1a054118eae14aaa07c18903a1503622391450a29502e0a88189244950260c281d0a65b174c99654078e3e192aa02c5d11249500e128829305e55006277939ea7ff00f42ec8408a7fb0f940ec53fb83ba1f729fcc3e505e54fde40488948fcf024427a87e6a7eb09dc35986570b6619b40fb8839907223ba9f9ce430caa4f1a9f8c47927414fbe3b68526a6e3177c9b853ed8bbe4a620fbc1dd03ed4fae233888311314fa692c851ca5fb024497e53e79132119a283c50708cd4f9623d83faa7c7066491253c38e264f0a8f6d1ed10294f861518264a7bf4c0408b53d985064f629eec49d0876100a9edc5a722b54f6632a93cd27254f5e89f81f6a2a309c48a853d584760bb29e9d2f507f94f4632b8271279f19b49e6c8ed10294f2e01885bb07fd4f2632b8808a78f220c42b53c58066055c02f526b82c649aa9e1c20f23254f0632b8854a77f055c8b6539b893a4e6a9dec65704e2098a9ddc2a52773195c13153b781621d5c8e353b582b6017a9d9c483263622ec97b53b18eb6158c28e528d8b624a329d7c84107f94eb644888b48ea702449bd43c38ea60f0c3c653ab91a21b429d4c3cb05e14e9e1e08122a63700bc98d53a5852a01829d1c2b125b54e862e485db0dd94e7e8a28446900323e4400539d892a4e6e2168402a733056c8b653978bb2086200ac82700294e5601b9156a72716ec897514da29e45329c8c56f0a4d4e3e3fc805aa25f1954897538da2464b028a8c65722a14e2e1ad8318a69b4d3402d5389902622fa9c3c021011a086418380aea70b129c20752f78aae))) (q (ReplayFast.packedGroup 6 0x1aac6d84d1b8846368a688c5530abe40fa683c52f01921dbc8c94d0583ba4f5a67fc1dd26ed33e67018cf788a237aa678c14525ed33a6353846699cb026c9ba922499c735dc6c787531bf1338627d8808996b37e46ff8c9589de4cf262cc4f509de3f12576c4fb02ea045217ec3050602048a17dc55b0aca43ba17bc8710245012e64a8c65089e3164025826900560bec17e82f719d204dc02d87f71092116cac18d1a85fb2bb467942fb98b2012c13482fd05f20bec01583f1196a338402d87f70fde212489187db04ce0984ac1803f088a0a8c08b8073030a116c6784ce184d2049c0a4813718e60614670946902420074993807299c300ac469845b08aa339467095830846453265ac08318f1316ea91805a98b3113c62c804b04d2316c651802b029e016c3fb87ef1092448c97c845b2b2e33c262dc02b1946316c0a7805a98b7061417e82f905f600ac1f887f70fde21243ed803f00e60a8c1304c59809609a40158c59029e016c3fb884908b6560c67c4c599a22020c67b4c578ef61512025cc950096319217bc2fd05ee00ac4698ce3266e052405a935700b5012e0258c89010a113c64d404b992a012c6324b5f830e014c90f4b5782064cca576c0831935080e04d81248097341c22d804b08aa0bb4177825d089e116433c8d050cf61db418b91d104060bd61db887084072d5c65a404b96be0bd422d8d0707ee0acc15b867922aa31e467f82f307ca0f7c57685dd2b32568c62b8cb516ae080c108804b0631315e17c8c5718b2316c13c86a515fd012e1a0804b0132008aad1c4590f215666438867a95db0be417b940706ee1e3457695858e26464a67fcd0708b619e48aa82b705660fdc67f82090cf621c465a95850e9e2d5aac2ccb516ae11643c94cff85f20bdc12c940706b20ddcac24aed95da2d5c67f54078daa1b842f44d079116341a689c723280d341e5af8d0705de31e41ec95989a0f116c15b8cb51a0e56641794d0788b6094c22c86790cf655fca9c887126162d5a5afc45b005632d45af959686bf0bb4177835f04b1341633c85a70056341468d8d131a0e568c687c42507f9341633c85a700563414ad183fd0852108c68755a390f62124acb4d25aaea0ff2682c02b1a4a09e40a78d0500b556862f8949f8d4a1df46264b5f84f2050ca4f4b5785f20bdc5af8b590d122d5aa4fc849293d566617c82f70cf6222c438953b2b0b09e45764cf99a36020c67c557daab62252a8bc5a70eae19fa9ebc03127ad445e09d9116a9df0a3ca7754ad805a52b29bfc43b26fd20860178820a59309c4964499984da545a1c0c999070123de27d88f6a96b04c4a5a40f586aa03d2979c03125e519962228664921b1a8c48654f7805e55f2571c4f529ed110e009844295ab2b8c56a532580624c92445c29325dd0fd61fa888a8b3b0fd42ce409785fa025a952c02f254955061dd9540aa4f0ecca9353dd80764f72885c135221523c630988f0a5174a2c1fe51b3806e100a382c7052365560e17c82fb195b19741334c95992a01dc64440cf819e085264acc95195a5664ac14cadab0a00ac1f882fd05f601143ee88812b3a32b2acbc65d2b2d567e210846aab3b1094721559b8fee1974a7c5585ab0a3256ac184491929561601583f105fa0bec02287df108a5614149958319024cfcaccc44d1969561601583f105fa0bec02287db105e5612acbc2f905f609e4133558580560bec17b867925de169cac28c80ab2b160c235559382aa14aaac8c7570a594cde0aa9336ab1f0ee4161558d8b1611aaac5c8e50ce15626284866aab0f1554a3652f982724be2ac2c28903f1560e03c8c9aa5f30bf417c92f8ab03061c1ec81d4aaff167c31e910899ff09d467f54a98aea14a2695c5d9241534163f988770fee20dc33c85a72afe33fc97785df1a56341401594a8aaff0bec17b802903f155f617e82f7090602d2abdc03700b955e60ac9224a7270a0c9c955778d4e4c94abad1fb08cd4ece0a093b2920715c44815573854601b2ab8c5f111c555be0b4916caadb20cc422556ba7ca14a2ab4c0b90045559e2778518a847058c04d9423282d1d4e0948752929f02b44a75565852e19f2ab1c15727c555862d3912eaabf10e4aae53d585464f52aaec5d92501556e1f99548aab310dc8ad55578b4e1002982c03b260955562e894daaaa70554951555188721744202554f89de146a9ebd3d707f9553601b84950805552e25a84e4aa9313bc404528d87e24a32aa3c4271c85551632a869d0cd9550e0489120aa830714a5d54e188a2115c30053df86da19749ef538b8aa6520c45a94e0a563026c08e405380a64ac207dc53901f5030638a80c1271554fe1a9872caa7b0f1416251f7a3ee1e02a9dc3572a731c3c8c9553781760592a9ac36d1b0954ce1b68ebea5cb195c0ee92e50cd91bde7e181311edd0d2e37b834aaa630f1c3c8552f8e861e023f3c02d0fcd54b68a7912304ca0984222800f022d54ae88d81f8aa530cec16255278e961e0241ec34d107a090a1aec35d063154961ae87092325548e1d3885f0fe9548615182f0aa3f239c33752e984ee197415892e8aa3b0efc564551b84fa016a42bc87710ad54660ad819ca24305fc8f991212929545e27a836d29ee4a1ca20551587a21d7c3df551382b6017289dc1dd227517fe2ff8238a9fb0f44a7e54418cba) (q (ReplayFast.packedGroup 6 0x57d627a9425850a1d8c8da524f9bfa0ff42d88dfb228636e46d283f11242114c6f48657249e1ae470094251bf257dc6508dfd193a571cafe54259bfa0ff42d88dfb07f60fc4b0195f8a49f37f4138865707fa16c46fd845307f611ec6d283f1249e37e4a128d772bf648646c794231bed50966fc8dfd0cae37a48a18db91b4a0fc4afd95f51b1d493e6fe82710cae0fc4b018d8f0ace37dc92784f5284959aeac88d40acd30ef43c8565190c60ea2b24d45d075156468cb96492ca259a422d9590acab2224368559187e2367c6ea86a10caa59546e79601112a33846c49601112e21d48fc88b72b22538c6e65591a28636cc01a95f102b635c402e948704d211ecac8866eacab1954350966b1b9a59e4b2a8db2acf300c4b3bc5bb05164a2ab35c6a107e215842338897112a21d4b1f931b2cd5595601a9677276a4574030805f112e36246b88269024e119c048802f036606ec1b681111052209447692550cde5954058567790ea47e49358d71290e11ecb25827b0cdd315e62b869aaceb0a8cb11567383ba59c61859140acdf4c6c241814128eb51d443c566d88ae373ab35cd712ac63622b34d6511ba5599e0ba84fb0a895996096966386da2bb2b30c7370b0a139ab2ec7370c95596e0b88544a443195c91040cb88f6032a3b5c76b0a4d59460438dad2ca236748a180310b76583c43d56519b5a1aec1f896511b4e116c6d786552cb64c6c6b6965d08ce154c6d482850ec619bc472963f2cbf558c6c2565da63635b432a83f1112e2254b1f8d8502ae4f8ca3c8da8acb71aec43b88992cb3119c2a9965788b236a2b29c5531b5159466d696531b5e594432a8285006a1aec1f8805f024e056c6c282a701220db4b1a952d1b522394439866f290e595623d964aaca700d46d683f100be049c0ad8d8508ae590c6d4523387a248cab28d15d1ad9593e1b483a4ac9b1954337564b8eae4e429c0c1572701592669d80871a6d591e2a88466ac8b1fb4489564389f6539ab20c6550d4658c2b1fc4f52905577eaef8466ac7b21ecb1dc8ed0ce558e632a92fcac6f16ec9eb4ff38b7616c47f9563589f64f7ab19c5bb2c4158c601885bb05064a2ab17c561212958ae3c2962aac5b00c498e562b8af21f5a899c36d15f912a6023913281b7023c02380ef0952036a72bc4591cad58a6209840f0d1e011ca4187490a7a44cab13c87f1c8558962f88c12ab7f53fc60940e181c256fab11c65704ee4b42b10c6552515587e27a961d8276539ab08d52d11c958062ad8466abb700841095197a32e11546508c99884632628cbd5db193a5844aed919710e621ec22a8dcb1bfa58046dc80312c2b16ecb07c28311da195cb07912cac0323b4b0a84592c01586e1429278ac0337f432b83f11bf2569c67096011b1d585622b9614ac330fe428d561786da0442b0ad1a7124237f41f896139bd237e432b82712ab633846fb8d8f2b8e380435c875d0cdd44b6138912cac23576c6a0560f909220dc0fb82d125a156e6adc8daaac1b021c63d519788aa576c8cb8d40ac17195c0fb9609907219c2b03d25510b958161538692a32f37f422c9196a49f1d5c3ad924f1c01580e23d8199282e35dc2418df70ade5322afccd8f0ace37dcaf2c4f52b9d46d632a86a32849159e6c78c9f193614c430583f10a0615bc9358d77005e04a414283cf0cae573c1b684ff09fa48cc70087370ace0ffc23d85270eae0e9443186708acf16e42d6888f11ae233c48a8567289e2f548da8ba8a4670a1435c875d246619ba933c66f10c7218c47751979b960fdc1f895f924ce37a48cb8df91b1e00c42dd84fb2bca4f42933cdcb07ee0fc46f491971bf200c49e585bb050611ecb018d7724ce0c1ca118df709de195c0ee8809105e07e2b01c47b050616ec01884831bee056ca64852d0b0a1d5c70086b90ce62394474914f10660a0c0ee93bd059e07dab00c035276957fe1429218abf30fc4afc8da51bf257f66c795fb89f6573aafccde91b4a37e432b95f51aee57c4afbd5e91bed57d66fc8da5006a578c9da8df6ab8f571c2c287670ed64764a6455f3a73e538aaf8c49928455006a0094e2abdf13ec98055ed89f64f62aeac2830cae5752af2c28309f6195c0ee8ce12bc94f661f893d8abd71cdc2c280ed09d957a6aad95e7916a538aaf2c82f25860b440fb55e3aab65786277855702824b0624192c0abb7115421195daabbf520c44a524f8f0a493aaeec09f02495756aea95c0abb7346caecc0871b91575e0ad852c847317f411c55d5a46e4b42ae9c8ed0ce1574627d93010ea54e4e32a83f11b72363c9c98ce111c94866a7187632431573e09694e6ab970504ae555cd8136055c06355cb89064bdaae4c15b0241571e0ad95c58b0a14aaae1c585299157062dd82830cd956fe1e0811b033d56f68d395bb8852108c6f755b9810e3742adbc8b111c956d629684cf0a554df6108937cab6708548e182f2ab632c6c574868d163d56be88884330c0505ae0b7820302d556b601581392b5256ae8a3805aab5313d409c8518ab4f32d46fb55a5830a048279fc14f02923cfaad1c137029235aa96ec18502aa047c090801d2a464b72acdc05b23d20feaaccc02b026e0db4acd805aaa470adc0c78072a6ef13d42778d92a6eb154c2af8e12a6af0f7c12982f2a66735b46d392f9a63647a495550ef9b5e) (ReplayFast.packedGroup 6 0x169c34b92acad975b1438586528baf0f942c987370fb21f5c3a782510ca6175c3bb56c9847607da9f2c87727c95b1e2eb870f04295b1632986510b3e17aa34bc6970fad5b0e2dd8670ad830db409b952d28ad548611d9520ad7f00ac43e87f900b621cc1f8865529061434afb51d9892e476293ac75b24e91c6e01585270a5611ec093959a8e331c6438d868ead7b1cdc32956bb9b02120c70456b98f121f5a938c58324e15ade0ac852c8ae315c429356b5a3f633a2b59c6a12c41032e01583fd29ba169c06556b183b65662b57c13119c2515a0e7c3cb024e073a327c5ef0c9d5ab68959452aacf155cab356ab86d24e0ab54c36d2a595a660ac93e2a6e7195434e914a8a1313d49b941918a1206446e54d0f805616c468754618b261f5296ac7370b261f5a965c1550241480624184ef28c132262298dfe832314240c8802b07e23224143845b191a37fc32a969911ca1fbca40805b0eae049c9008d7702065a9c6fb81392596363c700818525a95a9e2c384990a5d480609392ab240237dab4cc65508b237e4aa48ce11bee363c2c3818502aa0484295962b85ea0752ad2c0970da14e4e081858702be14bc0e9953b01914e1e0aa95a4a45b040c24c922ca48b052c3ad9210a0cb13eca5a4c8d81023692644c5091bf9233609e93868e8f079c011465b8b7616c483244b78cb613e440440eb896e03aa284c50908464e4cb4c45138e6e58aa284d3931ba61424350845b1ba914462ac8c028a134e4c0c896a71ba6116c6ea828f0caa00ac1f8928b0b7216b428494dd10f621f443b88ed0ff22264337805b08ce1d5c28981270aa214ac6e645098caa323464481a708f6144402d92110fde1fc43ab9483112e11c4284874708ce37343f68551119a14bc0aa875d1b1233842b4451188f6049c922889708ce154428885291b99491609391f9248a19bc6e687570b0e14bab53d39303225a860418d9eac070d5c1a053d78b6e4f5a946c6b325194e4e04281908acf129c27141918322372c2b396032cee06449c98d8e904313d4410561189f647b29c9d6a108b6159cb018191272637fc6fb86550d4609c4153836d02765844b0d5393acee488c22c80351bfe4e4c6fc5677acee481ab52c26900b95a8e1b69440ad4306446fe560383223502af6c6a30caa4c6c8b0961a8d2f1a5c32541918ace580c0c884232bda5a6622a8dc8ad2719548f655ed88b6108cb4980352cee1164b4c84551bda37cc6c695ed1b6d5a7eb18969da8b64b8ab49c45b0846481c911969908aa5a4ab4dc6550d215a4e35d83f11bd637cc6c686552c7e5a4ab4cc4232af95a5e90b8672ad0f114c6f856338d4258cab3bc019030a054c08f563189ea120c09a85168823239c23341918ace580c208845b1ba6375435086550322009401a96771b65064635083f1240e488c6c48dcd2c7e21cc44a931b08ce50cc6b885511b9e040c0ae819103a11046208845b2afa1aecb4380350cae58c4b4ac4551b6d5a1e1f89686ad1b11546f55687a446481c22a8df31bd657d46c6557d88aa37c2208d68708b61aec2088019004a00d422c968d0cae58c4b4a8dbb2afa50cab4ac58702c251a435d83f10cae14a4b18847b1b0e0fec6708872ad1b5a341538e1088231aec1f8920724461164b4a96790d7638246c88655054e09c427d8ce1102a4b0c927889511f2002c440846708224a3ab4ac6bb07e238446c98e030caa0a9c27a963f04e24b0c4398895236a0014233850f07f55a4e472961aad231c94390854ead1f13ec9e8568dabaa36f2b45c2850ec619ca208c53708215a1e1f8968108b6386c35796871c0e5a2627794332676225ab43d22325b2006401a826928d237046cb84fb2d055a1626b8528ad070a9c32e81dd25855a0622c8e0eacff0a9c32e91ec9a0b16dc1358d04ac07580c22a83f70581580eb018d3aacfb17c431b522d82be031a3c2c785245959ee39e8340ac0735241f896031a861aec22c8d452cf313bcb35d4332782225ab09c4591a89580e2b385872c06057c91756039a921aec2b383f11a6611646a29603003a00fc0278d3f28d234d427d809108b6352c32a9483249e111c44a8881104e119c20885390266044aa34c18528d1580e2b38d491a6600bc22c8d450b0e1aec1f8845b1a961954b0182a304e2584c23d83fb10f621cc43b88f92906226434996158a6a119ab09c5290a4e05543ab8d3509f646d2b01c3f100e605c40c28d3509f60244670844710e6209ca43811308f6049c2945575aaea4c6aaffc0c106321c3c29755fd89ea539aafdc3b907d157e638f84eaab2354e4064519787720af22b3d1972b22159cb3555f787fa569e8b08670a8471954aa448f187a240b246fc8df11e144d689a8410a49f195442a5135890211f489a5151aac6363a2b3cda51bfa508c2b3887b11f223b44398dfd1b960fc48a884591bfe19546fc8ce11b1e1a8c15392212b4e4a543ab815b2b8a38028a8c56710e621ec4768dfd1b9611649278ca1193a0fc48a88dfb1242114cb09524fac2a36e22b3cdcb1bfa450c6dc80351b4a0fc4a1183fd07f6493c2d88dff1bf6195435185671bf257fc6fb915d276a57baa11d5f71bf200bc6bb83f10cae508ca008df6a8471264a1195fcabef00bc6bb926b2ac637dc6c783f12bc957be6fc8d8f2bde338a2b3cdfd07e2580c6c785671bee)))) (q (q (ReplayFast.packedGroup 6 0x16c3f98877266e0fea17bc01905ed0e9601596cd02920e946c756cdad0a3cbab64c69f0caa316ab42c1370749032e90180ca8aff15fc23556758b76450c43d883710925486b11952103ed480e21e9464819709f4065802b00ae59d476f85bb228621ec41b8849240559d607380cb1ad21adc0158d550b764ea632b928aa6bf16ecb1e9142819709f40654c5b8eba052490840cb81960944073802b18b63c5475992f902921d74786805b0b0e1fcc43b83fb08f60e94a0e8ec0874b016c3fb88612d820db415193a90749316e0158d690d6e1d7432b8697ad9a4842065c03902060944073802b0d2e3c543ae80cb10fa1fe402d8137029e3b04786809b2459032e01c802b07f6032c23d8307254e3b0409b836d18b52d7e21a935e8d2f1a5c01c86570d6e040c015875d114619bc5af8d50ac6f1a7cb2656218b164932a53c0791b714f962dd802b0cae1d74afb52039dbe5b2490153678d3e5882901cedf0cc659d414f82ec9913052402d4b5fa54e4f94474490ba9ea057c01c92b701362d7a451c75d026e484244fc89723f2582a34bc0e71ad1175e44f805a89b31c7c39087d681cf228c2eb80e707ca242c26c8421084a1e146f492031bee195c14785930b621a5c8a5869d19111a5e01588e911de21dc3fc92a500b61a5c6bb5203851e10843c28593084a37a42d883e50056114c6ff86550d3a452c47488ef10ee1fe41ff805b08f6049c8bf852f1aee1d5c33888ef23d705249c744d981ce175c451890b0b62136414787850b2a00ac1fe887d0ff20f9402d812703b25b643ab963689b3039c2eb88a31216136414785b11e3b00ac75c44d9851e242c2d8802b07fa21f43fc83e500b637dc093858d03b213643ab96d889b31364297490b84fa3c744858dfb25f235f42ca83e50056040c0ec9203024e47aa901c1d903ae049c0a881712406365278ec4210f0a37ea485c3e51bf616543c28e05089638348bf8d7d11ee5b5c6ca48a38bae228c13e936712163c746af83e5005616c41fe887d0ff2016c093858d03b2175ca5386551e265a143c254a7805616c4b6a95f69e3b00ac48585b11d73529c1fe490ba6ce175c07383e500560fc47888f250b2a1e1432a890b1e2e112c78e917f1d725abc76296d782aa5a140ec490b8caa0fc497c8eb91216552478e940b2c7e3b129b3c5d726ce228e21088a2a6cf175c073802b26ce16c41fe887d0ff2016cb6b96d98cae57dab6bc12707ca1d5c0a796d70b1a14bc0ec84d989b21f62b6bc3e51e1a16543c281d92c6f13843ec5367889a3c42901c36d255d242e01587ef00b61a5e09392028baf01e4073827d0bae21ec4768d630d66195c8a545d7805652ac6b144338caa14320eac77b0fa9039e2eb86972c6e0a3c2c980e703aa10843c28dff0caa36e42dd83e50cc600ac1fb8433279611ec39b890b09da1f6411d81030eae35dc338830b11d220cc0fd450d90f621cc43e88ed10121fe4338850d00b5075607381d50f0a5b5c6dc443390f6212499f41d581ce0f9401583f12db216ec8a1887b10e621f447687fb10fe1fe402d81272db607640ea843302e20374a3b949505464d9c1788cb71972191c88383c90fad5b6e2ca85810b1a37fc6fc94231bed10ce015914310fa1fe402d88730b760fc4b6b84331be61954afb88090eae143438d8deaadaf450c43d8849267e37fa073c28f07ca198c1fb96d708421e146508c9d0b261cdc48587d7049a1e1c883810509d6039c0eb56d780565b6c3c296d71b715b6e01596d72db310f46dc56d78b76450c43d88371092195c96881f705465afe11d92acac6f1a5c2eb802b1aba35542ca85bb051a1e1421091432c6e359c32a96bf2bee357cb6ac7570e3558de34b844d1ab91a5e03c8696ac171954350866ea4371954350866c9217164c39b96cb0fb11a5e34b84210bae0f94331802b07ee35542dd828d0b261cdc3ec87572d9608ecb05469780f21a5c11d85d71aaa0a340ee96368d2f175c1f280791aaa450c43d82f1109259d22ebc6970842175c2c6846b07ca1cd4128802b121601e46508c9d243637fc32a828f0e6e1f5c3ec86530e9e1d5c2d385c70dda19c424788ef09da1fe4081805b029235da90dc4210b1a0f9439a825112421cdc90d87d70ca21d9c3c385fd0dda041424784ecada7169c338490b9aba31ac63387350842108c6ad87370fae1f64329874f0b8e1bb424784b309c5228e3c28d5c8baf175c34b47858b2a11aa2ebc4210cc6175a34bc25107ca242c3c2858d24a2228c3c286970b1a09441f2802b05e20a8c03c96c11b1e05540ea9581031249de39b930ca25321c49b787d48d2f1134128858d07ca00ac178929105460ad403c8ca1193a195cb6086971b1d1e1612883e51216228c93b802b07e21e1403c8df71bfe4be4b6786551aee11ec01c8103254e363c09c84f522511e161f2802b07e201e46fb92f90cae35dc01c96cf08f6164c3c281031bf24a9c2778d8f112604e49c756cf8056529c1fd48a3a4ee228aa53c14f294d228e12883e512165b3c2c683e500561cdc3ec8d5d0eae228c6b386550d4248448bf96cd8292353a451c3e50e6e1f643ab825100565b3234bc15529ea0d0445187390eae1a5c2d395f6ad9f09441f2890b1aba00acb678d5f1ace5b4635094ef829e53bab67c25107ca00ac2c9873724361d5cb66c6572bee) (q (ReplayFast.packedGroup 6 0x23cc47c91f9113a582c23387570aa21f62acbc02b2d82366aa7ac58d2535210602b8663053e0a8c1478841013e043ca7a832b06660cfc6e294d787ca164ca6b54f5813e0adc1598c8719064d5c1a04841a286210467f4caf87ca0bba087c09f089e043a5afc15116bd142e9f29366821f32bc285810f013e4a4622a91a6a47f1df46ff4caf813e116c2858dff021e142c147809f0056195434f93670b62316c4518f7311a63f1a285c10f013e142c5abc423085211546f7450b84fa48fc28586b7021e027c0158e1708b252ac5ab8e108a17043c04f802b07e21954946850b195e32c470284590b0e507c706929b1afa5abc6ca523f88b6027a68fce0d1b2a33e627d813729cd2d5e8fd91e8821f480c04f810f16ae116c6ff4b57821e2d5c04f84550846326622d8df2821f2d5c210879500561a04087828f2de5043e32a809f051e043cb718c9911ca5c02087c423051e347c0878cf89933108c1f88ce108aa32646f58c972dfe363268fc69f0caa027c015845925212d5e04f8d1f051e565c91f875b25f253d42aa84ef2b5a5b4c23d963708b63f2c7bb815101362d5ab1bc4ef07e21adcb3554f5813e1164acb845b1c2148feacb828f1a3e094404f802b29ea48fc3ae86572bee169cb428d1308b6347486c96ff1f9548fe35b923ea9eb027c22c959729ea116c87054f58d6e027c147802b0cae53d2acbc02b0d3e53bc015828f26ce16b42dc869f0caa0fc4b6c875d18b658dc47288e9229e22c425b880910ee1c6427b83fb09162284acb87eca9830d4ca6057018eba58dab7fc58725355b6604f802b051e1a7c32a94f588b2380c948d41f2521347e0158d1f0eb60a3ca7a85bb2db153d604f8d1f051e53d422d8dc29a3f027c22d9701051e5bfc04f802b1b86450c43e88770ff2226402d8e111a3e1adc8f44d1fa1b2347468f8587283e4a6c7bb81311f955c0604f802b07e2195434f96ff051e4d9c2dd8dbd2e0247a46438dbb190622542c3929b19c2361ab80d06119f633f42c3941f25363d3cb578f9aadff116404f56f588aa027ab6dc8b524715b4e01594d28a171d6c01583f10caa1a7cb1b921111ca23a440488770a160feab27c5bb2bed53d63ad802b07e219549b396370b762394aa492bf88b236f291fd1e9112e1d7432b923ea523316c6bd51e98ab2119a839c5b11c31242e2dd85b120e5032e95591e92549027e04f80cb0cb71084a3242538b7619b2087c02b2db5039e3ad9636813f039c4858e011216043c065809f08a6469a04fc0cb0842094c485810f04fa00ac1f882511aba195c3ae84531bd2196c3fb87ef11da21843fd887f10125b4c0228c9d1942193432985ef0bfa1cf420a92bf292a0a8cb6b82f125220f2c1a0809f030653d409281272c9d4afe29f92bb88ae37e232dc05b0292053c6bb941f1bed094e48580e71c02242c129865b04fa00ac6fd86b10eba19cc47787f900b605240a792bf1aee37dc1ef917e84a7242c0738e0104fa242cb7f82530fee23b43ae86570ce1094e485827d0056016c95d8253257d4aee331805725760f7c95fc149029e35dcac88df6921701e40658423021e1a5e2298d5a821f043c6ff80cb021e09f421080e700565bca087d6fb0196108c087827d01ce00ac03c86a10caa356c6358c67257e484409394ef026e1a5c6af890b1aa14afe3ae8d68821f5bd46ff96f504fa039c01583f12e02043c32a8e011aba1a7c95f933e821f195476f906b0d3e0ac433688e511de1fec8a788090ff24ee4132805b00160da4087812700da3e6c0b88120ae035bd4b7fc5bb1b715bd6b7d86a10caa032c13e842101ce00ac1f896f90b76486c47288e911de520c43b87f907fe016c03c847b024e142cb7a56f38caa3804b6e869f0eba316c4518587242235dc6c7812702061264b7956fd90f2204405b56fb80f2359ab7ac02b1ad2357c3ae88a30d2e161cb7a8d50adf301e46aa56f78d3a1a7c87356f582065bce9b484ecaddb111cb74d1450a355b8e3ad865507e215542779549281a23941fc96f0adc335f497c8e04a59f01e46fd521f80f237fa8e9d2cf26353c5665891d28197032c073802b051e3c5490f85b107fa01e443e87f900b6049cb70814f2db21d5c70096ed1c155b86015921f0b625ba290fc079243e11346fd521f9c321d7470b802b00f2195434f92112dc637ec2c5921e9e2b0a3c073802b2de616c41fe887b10fa23b43fc805b024e5b840a786571e364a34afb8f150eae5bb2b79c0cb1ac55bc632a869f0cd55bbe0af96a6addb162c29556eb8caa1a7433556e987fa21ec47696e0adcf05247b956e58e421a6ab71c14f1c095b86358875d0ce55b7e2778514a7cb16ec2d88dbe819709f490180caa66f111428a43a580b6053c6dd40cb8196039c99b80cb074a4f92ac8c10302be1264ac896a6a7cb01e49f28db8874b480c1d2521f80561a7c32a866f242223a409388772ad52d7e04d921e874b032c0738b5f074a4cdc01580792dbb37dc6ff96db8d3e53bab6acdff0cae35dc34f8c5a96bf032c073933704a20e94065802b00f21d745af96cd02065b54b6bd6851b1d5b5601c802b254e502c23d83fb10e6460c6fb86572ab637e25afc25100562d7ab66cd7725f237da1d2c0cb01ce0e9499bc0791c010e96a0f83a496bf2d7c2d396d8874b094401580cb00f21d741d28d770292) (ReplayFast.packedGroup 6 0x94406d802b0286016c3fb87ef0fe62124430912310ee0ff41fd85a708f601d401c85fb27063544b31836d1ac2514c2b881db0eae086418383a68bf70da49b7945303b608641838ced07420e9c6b483cb0eae16243ea410d84fa01a412880db013e00ac6a9810d00b61fdc3f787f311da21fc43b83fd0b4e10f432696bd0bf636c4b808dae8bf717bc2fd94771b45228e21e9594821b027c0868127013e01a412880db029235b445181371b0a4e0cabc83c1120621c40d1871b065616241f582f09147027c32b82a3005604dc6c2938306d20efc438914d04c91f866d580751ac51cf605086ec80d3036c2278068821b053c6d3406980561f8432b80690b76450c0ee95f710f621f442487f928a60e3c02d40698e7a1f8404f802b07e2354c6ce914310f621cc43e88490ff2016c09381dd2c46514c03483690fb6023408681231b0910ce015887d0ff2016c09383f10caa4d9c21995f71b62369c3ab85890a551f8604f828d1b3a1cf603a8d548bff10f4a66453faaf24e0ca1096b684070664101423985fe580a06dc09f0056036c11c8da51bf60d0e2d883fd10fa1fe414794d68473036c13e809f0056065432b928c832b020c6d540db813e00ac1f88a7f1146369464f8c9b051e41cc6fc92910cae036c22a8de9032a35dc09e805b0fde1fcc43f880910ee13e427b83fd0b7216b43f6883b122608e422d96d48473169c6dc82510c160b1c700944f0e6e192c2f78413081e012429f8245147506564518a7f01b611546f4809f1b4a0a3c32b90731bf200ac1f8814300b61fbc670955b1b1e55e46fb40db919a228c04f8da5051e4a446dc865704a241cc6fc8c9b193e32746508a7f00560fc40b88d212d9a35dc09e805b0fee1fbc3f98849224621fc43b8ce307fa0fec2d385b90b5a11ec23f81950472114c92f8de906861cf406d864b101217bc27c841311ae002c02487e106d6099a0cac197032a09447e696d50652013494e85ff1c02041c2f78de9270a5982690c1711146027c6d2828f252236e48398df914fe00ac01c814300b61fdc3f787f30fea2124430912310ee451469083fb29c6363c23d8df7013605640668ce5060e14bc67685851c012336451809f1b4a0a3c9488db90cae09448398df91936327c53f802b07e20a8c15982bb056e37fc99c96cd1aee57bc09e805b0fee1fbc3f98849096e202492a887704ca4ee427b83fd06d2078c0f085a70b72235c7e681250032233407780f106d61f827e6cc9d1942065492f873d2daa3f347005339a672535e0a1805aa67337e43fb87ef109232d467082651bee4c3eb558d8ea52300ac8a1887b10fa21243fc805b0256051409e8d8f1bee35dc9c1836903ba514a839c45914fd24d626e852e9147020c53f845b013e09f40158daf0caa1a84b5985a70b76367412888a3266635b40a48c5b00b648446d887f70eae1cdc2c288f90c9624d43e948a3813e36bc53f802b04fa1a841f894ef1b4e228cabc84591b0a33e46d448a38d4253bc6d38499114636c42c284591b5233e46c2815919ca14ba451c6a10caa1d74451960b1b0a23b40cc889d23d236a27e6d1650b0a4c3211cc04d0471348609b836d28a6003c0884d1f90ea4ce2676c75d07a60ea253fcced14fd345603c8d6899db027c0d04a7f813e1ce66ae810f80ea369204fc09f08aa1ce4210810f14fe56ec8d3878519d929fe901809f14fe115439c810f0cc6015c5ab83e505e209441f2829f05dd2d5e70084231be929fe53f809f0e721084a328b5699db38642128df496af2d5c9484a7f813e0adc15d8a7f07ca164c39b8459261929fe901809f0e72043c700842308aa37d2485c6d5063521060c281248e73027c22d809f089e1ce241ec4e126191ce641e8dff00560a3c41e87390cae4a3470b4739907a043c39c884104a24ab470f4739907a043c04f82b71c3e0f9422c8739197232dc04f883d021e535c70f4841907a0a3c087802b1c3e0f94b3a8dc2907b20f4147809f08b200aca90884125ba234cb704841805654841f88d1e907b480c41e828f10820944956809f08b21954087890b030a01cc00e88d3261d242e1f88e1319f2366a420c09f107a1164147884107ca0bbc02b8663053d210632a810f013e00ac1f88dc5197616ec8a196b310e6143469090e319c2436cb7f8fcc907b027c2278841013e0acc151802b051e548408783f707e233b4b7a8607087e20f468a8d1720e61164a7a8a7e907b043c67683e5013e242c0f582a3058e1a8441e82e3161d548632a85b10d3a4a2a53fd0dd28ae435241ec655034e00ac350928d18262f2c569822520e620f40c28a7ea0e700ac83996c11b1d41ce32a802b251a5b046ca4ced8caa00ac6759073251533ae35096f692171954087802b12160f949f283fd251621ec34e8837109254846df490b8caa242cb5996f725152106901884104a2027c15b828f2b2e0f9422c96370e7233ac676859309b133b604f818519da59ae1828301024933b6a6b809e99d70a8c0158ceb2d8233b2675c02b054633aca6b563785461cdcb1b4a7f875e29faacbc09f0546043c01583f12b2e1164b3590e328ae4b7486d5457992a053ca2b566b813e043c151959700561a84a7792dd1c154c3e01583f11c26360c97c96af1c1651a46cd4cebad8233aa39cc739261d58de01586a12d66169c32585ef2d36))) (q (ReplayFast.packedGroup 6 0xf866bb83e10b7635046fb828d01950f8620585bb0caa3504146813d00d208649068421234e1fdc3f9869f11da21dc700867127961cdc2c2875708f61f6427184ed07c2037c0835711889e376a431cced10c619ca121c35304855c3e0a6970d8ec61472b85c27b2e015c2664a88b52acd5c1e387831aa643195434888f311ea210c4419321277108660138218ae0b0da49c3570387e60a342d9948311ca486ab7fc27729bd5bde2d381f6a9bf195c2d986b329be119aaf9c4ef0cae57cab7ac1372d9f00a4a82537ba24621fcb67937aade74d44b70c5370d1d5b661858b80adaf2274b234309861222bab69c5230cf5232e41588caad5719743fb87ef109221fcb5556cf8012390ab0ac7f70fde1fc447c8809112e585434755038cba540c67f56cd8c4a07cab55c2630016390ab3ec4272cf9497e2d9925ead0b00b409f9675861602bab31c1dd1959598627d813329f70db40ee865d04e653ec88256378cee169cb19c30b03f154ae0a4830b2a56016ab10c27703ed580e47988f510ea220c1fe80011c85433e04893dea18b433c87284252189433e2118429219d33060189632997f330465f8340abdf208c4618544aae316dcab853af80624ebc67f55bb90ee0ffaa50d62d0b6e52827bec1491ef956ce35e91e8ab2f1df435585592ad7161c61a554b87ca16340ec4f31826e053c79854f589324fbaa15c5af043950861bb8124a70b1a9cb1252cf8d5647a292fc28d0caa1a7490642fb8ac20bea8f5c56321a5468e36e91a2a307050c0a48d6c9f9b124c04e80c6982f2b5460b8c130c3a2b4a603c05b2d820db43fb87ef00d621248918abd8222045400788ff888a099a46fc06b255d1f563ea8279009601a40158fcd157a23fc6bf814900b611343f784491c3621fc46f48ff80d200ac47f8e07029e016c3f787f30fea21fc43b914507f611ec0818c071be2542c2268e1a980f10c4a1087851c1e51b470e4abda6ea359246fd50b1be12236127824b0681025624c91b88097025402588df2dc2223446f925f0096025413480591afa4b3c702931b0906112c43c8e0d228a240e277942a91bf22340258095230600ac967844b0b1635f4706814904f2016c47b87f31b2a21dc0aa956a911b012c6b147e1a22219422fdc2932709012e04a8abd009617ec03a87e11146480c99947e1957a012c04a85fb00ea09a49c28c068bf71f8445185fa80972af404a802b120653d4aa58d7723d6327c6bb804b0056052402d87f70fde1fcc41b884910c221fc43b83fd07f61bfc23f86770eae19e414994a7267e16bc18581dd1bfe0e9c0f9845306de37a444688df28ed552e6ae94f5805601e46a794f523d7169c1fe91eb10f953d603c85fb1a9e0684015814900b61fdc3f9858710c221dc1fd847b0cee1d5c33c82931aaa0c2c1d3836d283a3542481cabd012a09a43f0938512051f8613487e1270b09442e995b32995191e1948646a6eb01d46d64f7d829e3df2272c07900ea409a04ac4e504f202549ba8e0500560fc42258e0d089a515c70b409589ca0254a0f9182a6eb13949678094a30701d46d54eb9872a270a272c09504f2139475c920300560fc42258075089a369c6d494571b5d3ae645184e49a0f4cfc6cc4647864e0b12272c095021e341c92f809504f200ac9c28df709ca169c75c44e58cee37dcb67810308f600ac3ab93752306053c02d87ef10fe519c25394391c021d146fc940b0af6139427386472dad4dd6081843526ea4a146fc87451c0152a604d815102454dd621a9420a6634dd470185591c15341e04a8d07021f01e40874d079a0e497a251c4a30a5a1da4998538580f20252996c33d058944d60ee9598812b02546b148ff89325882447c15f2951025613c8095114610f422594cd1abe35843a28d68812b4cb404a8d5c8e8b00ac2cdc14f2b5651b204ac27924be4e14025802b07e231a46af814f00b61fbc3f9912310fe21dc1fe83fb0dfe11f444787451ab63584a058d5109ea20242cd866115c6002404a9134911f10d413c925f270a357c081802b08f611f424094211ac23ae43a2c4ef0aa631a492f804b04f201a401583f1058e053c02d87ef0fea1fc44049145112e166c28c94330e8a223c47f945729af1b14a36c75f247150862bd954aa70b341c996c1a11ab9341e24c815f0206161c8bf932d07be341a9b3d3832af20f0494e533982ea3b0294ec8710ced4a461db82f0a4bf01a455e8e149a4305d47634abd9a422af47e650738ebe14727e6c069119a1f52690c0750fa9301e9018ad984ea367255ec069240636b253fc8710cfd28ee15182ec920709d4a5348cd80f237f23f0c2751aa91f560348d648ae313ec0bf946c88672b5c56c87a715790d0e08682ed05e60ee48b294ba81b70ad406d4219827a016a109c7230e3e1942086c2ff0606084a06dc2b9068101a601580db068601a206dc02b00d216c41fe80db013e09f4219844d1b5d01a6034844f01b501a604f87e104fa043410c85710b4e01a22fdcd5f25f2353a2b8c02b07fa21f403a87f91abe051402d406980d209f4086821904a2036c03a86630056357c0a2876300b610f4b5e87f51ad21dd48a285632472301c2bb8d60843301a412880db043201d40158d4f027a016c3fb87f311f221dc1fe85a7087a1934b5e844d0bde112c6b48d671ac21a7ca62421980d2) (q (ReplayFast.packedGroup 6 0x1a848c185a707fa21dc44c944ea30700bc6308c5d04a2108c1f99333112e227444a91f910ea4f0447c83fb07fa11c424385ad230617bcb2e970b1a994cce350944ea30721fc350865507e658a233ec47f07ee0654205867d087e020c211806908161a046d68dab0be2460c6d586a70be2108c20586812b7d460e1498279161a097430386010bce0ca436b80ce8cfb11fc2118195010601a42fd8dac88ff065423f933327d234f46998d47084e19f46a484270d4e460ca27d6012c25460e32a85f107e6225c44e889511f221fc3479351249e14f4b09467d9a8e0a4c2ef931308f612546a1867d028215848c153e9a66611fc0ca8d3d007a17649f4842108094fa669e85fb1a9234cc2ec803d04a210ec44484072d7a350c23d8d4d02821584a17875b27d14cce23f8d36a37f00f420485a7285a19aa23fc08308fd141e35086a71c2911fe0ca8da11ada4d946d6847f1b56141c6d38427092a2bbc2d3828f0d421954906921b024e23b4b6b85288a0f109c350865507e60a3c0a58027255648443f787f11012225c283447f8d4219546b6827d04a2009c4448da7248a36c439b847ea30733a43ab93e891131764a6d447f8bb210ec3294195a89e06541fb8199032a460c999847f084600c46a395770ab6584a23fd33323060654211847f1a921f0613b8cc088ff09cc305842300620fcc1638d3318ba3184a6a8d4d0aca1aaca768467112e2274418884310ea232467f966307f60ff40ee933b05561d34243847f0b5e1b4418583d306da22240f9877d237e1f02a6acd3329aa4c7c2d39672a9ab34cc6a193b32c254cce69b91838106065456c842300d236b401886812666460c02d87f30fe221dc44b83fb08f611649f78da921de47a46d84195832a513e6dc8d9d010634e28a6c5a729a9239ea1788e701cd193621d864c918b12549f748a58eda19fa431c917289d1ca60ba875309f657ba2dac13f06160a2c3ae886289130c6c389914c832b23142da84892bd606546b68d371b4e052c205868102de0c2c39488a51b5557ae0ca80832bd558de674889507e63254b0955eb9a8634cc0a0840b0d0205bc18587291a8e22962f886a7144e272c303832906291ca621d85d1229a270c23189ca8b5700642584489918a16d40ca85ab1a6600b469b830b027e12545c38d47084e57ac44b889d112a203447c88c910fe390c00480b52c26109c43f935108de1a9c2f88c6118ba140c1f9855b096e4fbc6a683d30efa1f0434787290cb2229424455eb99d215949f78d4ca29b549418d831506b2192c36b83290c1116ae28188c50b6a06540418495170e36ac2138c7918fa35b48c185aa832b06548a68d490d4219546a18d3705164864b09514da29a00a4350808329de369a0cac1951a6e34cc6a4828b027e0c2c24a95eb2c6e225c8fc921b0b4e16cca6d8d46ac6f1a84b0084671a8a06f49c887572ca2582aaf5c495061604fc145802d0842109c2008d470b4e486c47488eb24aa20cc42f81f919da003c6a695eb2d0906568c1914d00520a3402d87f711da486c2d385b329b606528a6c0831b5916d64628d41229a16d46a08df71b4a35dc09e83f32b4b1a04b6787ef196b116465a4b87887622862e884008b6b37f46d28b87092a37f46bb830b2b4a10ec64f8c9b1aee04f42818dfb0b570c2c144802907e65b3c3f787f310fe4954721935100160024023952b016a16ac2da846f091222848c387ed096e12aaad2c40b0d0210042e885db29fe37ec18d85f116e12e1e6bb840b0d02108424a84010ba2176ca7f8dfb0be24fbc70086a506360c2c5c3514d9b4a35046bb813d07e656948a6925f087637eaad2cd771a82369414682190fde19546fb93e3aa925c4a8a6cd771b4a0a3410c87f711da195409e84950802169c90686710d3e1d5c9bc8e00918b376c6d08885810634f20efc885118a150a0ccc1df1bb645340cc53d581220db43ef88452cc54c3e13983e0a29b36946fe82950cba018c03080331aee5c54101c12702b6363c0f7c273035f0c2c048836d2cc621144239255104e217c0d796848333376c0f7930f040505ae0cc816b27c5080e6a08da51bee0514b6787f70fde212414483f30d0232d489a96631b1e0da41014ce5a70605641b48ce5229a598a987c1ef1bb636946a0814305125b3c3fb8849226a4c3cb3141ef9bb6077c0f740d781ae56920f7cd771a82369409e803105125b3c3fb8837109221840ee8cff2a560a8c18581f3047637f417883cb03de1d5cb1b515183ba20dc42481f327aa33fa89bc3f328525c220efc1df089e36e20efc44f03bd1d863b197088eb3077432a88ed106e2124338859d83f20e24b31450d9b220f861b6966283bf5c442dd83e11b4a077c8ae828b0caa0fcc6fb81470ec619c4b8488e51bf2445c8a841df8b7600c432a83f31a820a340ef8df7028a143402d93cb0fee1fbc47691372905077e0528c9f1936140c14685bb006219541f9814300b61fdc3f787f30ff223b4a4188770ce24f2c3ac876108e2122c45087ed0be6077c2ce56b79b1e1d5cb5b5717ae2e3772b8cd38f11dd5c5eaf28d8a87c35c441f0844f1b490f8622783e0ab871d6cb7843e19b720f846bb86552b865c566fb95e32e2711646fc55c384ee07742dd8031027e0c2c0fc882f106a20dc8a7885f10f632b467693cb06da380423d95c31b1d) (ReplayFast.packedGroup 6 0x108c28481110ae5065e8c18195032e1d6418484f9095233b66bf93171ae512a667683f3028212a48ac8de308b244dc6ef44a999da05040168269052a378c32e81dd06161164707943f2e1220dc3af81f303f2387411d85a7095133b66ee93171c0d13e66da93171b810c263ac8197032a0c246bf829500c6049c6bc913719d90c260cc8423032e460c017925709f205042b0848327aa51540a0931b10f22044a7b84f1088a21cc43f887b10924ecc24181dd282600bc155868b055e104c2078009008e1c7405a8309095513e60ca81992306065c3ac842324ae00bc703829509f215943558467112e21d497f83fca82709cc13144f984e6382c0ca829503ba19746538ca3005e0664211860b23060fcc205868109120c2c22c914122a2380c2de85af102a1cdc27b84f915f2235c48a872aa4af36ec9d992be8eb3065c8c18199032a195435085090f821d646bc8277243233b622c8d7a8eb306548c181970caa066435085090eb21f04638c421040645648ad82690b4e486c474883318db00b40ee963284071a8432a827708b2080a3acc1950332460c0cb87591af235bc13b889e8eb3142435086550f8231b48ac845904d200b43ac889f8d42158444f47598d42380cb00843b113a456c2d3875898db1a846ee856104ee227e3b1889f08cd1f066da8dbb22b209a422c92191b79142621185090ae71f046b7450988461a849ea87c11b75065e8c18199032a1424211925718da065cb14815b0ae6521c27d95eb2956108c2108de304e60a542b78b08832f108c32a941322da018c02f8c93192231c41348019027e0c2c08f8123032e0da41bb96630dc2211cae3885f19da379aa09c65502b652ac638c3f31b165744af745738ae635cca098d7e8ae757fc093815b29f6521a284c195230606642b98d6f0a1231b6a558d728a1309cc32e8c6d18e20fcc0188cc11afe0a54031815b1ad60db4b318845109221dc40a83fd07f616f42d785088ae706548c195750ae6585cb14d16d00c60a546f15617824e056ca4381ef2bff36d4a098dc0a90f362ca098d968ae755d40ca91830ae6018c02f8269052a00646e0813f290e06bc6cb54879b820c2c09f811f0246065c1bb88710daa14ac296831b099e270a2b9c02f2aea06548c18199024e056c2b98897113a21d41fe85a7290e57fcb0b8d97052a0c2c1399150ac2f049c0f755ff82b6361c6e095ff06da0a5433f856506f6148c5d3548790ea521c23d86ab2bfe07bcb144573832a056c0939575230606642b984670aca06ec0d995ff005e0c2c191847b2c520244b42880b2246585ab14cd9727de366a2b9c40b0d021aac24495ff02b658a43558127061611940f78d971b36364c14a82730ae62bd2b14c6ab0ab6592c18582732c51592e1f995d10d0a1ca2b14cd971b360a542c28af4abff37046e28295268555d60ca918303320444aba916d00c609a4aff889723f25c04b058de70eae5712affc6a12c0257be22c8ddeaaeb06540cc91830222056caf788971086495caba94ab1b1557be08886a12c021164af5d4ab1bbd495ea558db48223044403182692bd6225c8fc88752c16495ca4355eb84d2330435093b7ac024afa088c65507e6056c088889723f221d4a43914308f6361c13d95d12c16592c6de411182b6049c35084670aa206ec0d9827b005e33046c3809106da0444414882511da49549db960aaaeb0a2c1f054d588f653229f1c423084e37829f0c369229e4f829eac5612ae9080e6ee92191bbd06666bb8da50332460c0ca82031bf637dc999865d22b209a414a8dfd0d3a116490c8df8840736948c1820303291d860ee93d4840736e4999820322d906668c1819507e653549f1819922da4564093829508b237dc6fe87611bf156fe23d91b2ab7710ec8ad54d5a30606549f181992957125421d91b28333066482953e3a3060fdc999c1991b7146a620591a8a307455c0ca4323adfa0fea0cac323032a350210cc35b2bfd0656191819508161a0410c8da51bf617c48c18ddb087e469c0348dfd0526197499993e329fe4fa613c8b0ca7c70a4c45282931bf638043528279161d4cceb8a8d76a30735dc09e8dfb230637dc9f685a91bfa169c94cc69d252d460e9b291831bf94a0e94085a7252d460e013813d2a3619f632a83f327c61fba2d4c03d25310866191819508161a0412885a9194236946bb813d0cfa222c6fe91830b4e0864700869f252d0866034842100561cdc2c2928306760ca4083828f09da086423d95bb0fe5460e03484210056094434096bd1c020a3cb6a467d9aee00ac3408df70cfa10842fd8dfd2306169c14780caa3070944b5e96dd1c0119f603485fb1bf916a60ca83231bb617ec6fe88891b4a35dc09e80272a361fdc476827d0bb209446fb80e71c0212a621d96bc88ff21249dc4323881611fc1fb84230cfa460c21f8d371a6631746308d47005e17c435384a91a9219542d894ab11c621ec439887711da23e43f2887f11325bac34786910c6a5674b008797076a1d0c3c0822106a6011c19144a98846351c9998d430d4e17c46308c5d08161a042438ce92b7e4fa2243c65d0d4e17c4017842307e6225c44e889510ea4cec47c887f07f60ff4238868f2b3a4d4424385a90e9214f425453e98aca4c7c6a653338ac25ad498d51838cfa11fc21181951a6e34cc01785fb1a92))))) (q (q (q (ReplayFast.packedGroup 6 0x222c6d644a9825634dc6d2811108161a841868da1091217646ce802929de08f46d3430d9a3601a2101d187095504ae08883f30256457401993a504064e548b69159277e049c134830d09521954350849d260a46cc2d384210cda227c4728dbb229e1432186cdf71bfa57946c74203825604441868033274a45741f982031c0e19740a384a904d201740ab8d9706da0654b4044a980664e9432e915d1c0e4f146cb84f506da224c9ef884b001e32b2101d15d07e612a42119717040636d40ab92ea89531f048ae8ddd04f633046dd92eb02ae3644ae784fb07c31164701430d8256044401993a522ba0fcc9998df71bfa4bacaf281571b1d04ae08883e1025610849b6412b87c20444095830d010612a22b3c9250b4e0a3c90d44a99a8e22146a384a90ace35249f687588acf351c13d84a9924a169c35385f10952352422c8d4529ea156c6a68567113a33a22b3c8f9298912a6353921b11da2274a27430d810608f41f98d43061a35242e881470cee1d5c2b3430d847a1f046a1412b87c204446a0830d1bf604ac6fb8145095237f49b28db904ea35046fb802900b61d343f744a9851e19f40a2805b00024fcc2779712825737ec64d8c9f0a06128449285a7095236e4014812b1bfa11646fc814305124fbc70083d300b61df42ae86a50fee1fbc464937b2d6e1efa095c0290be20fcc32a828d0d3a19b447288e911de21fc458948311661fe472193510d1e1a4431a863700b601240238473076a1d2429e83530256140642c8500895324942d385df1bfa050c14786550d3a19b447288ef10fe1fe4721800100b50c366a083e102220fcc1868df7028a12a4ad28db889531764244430d861a0f8625483e127c646a21f0c4a907c215cc0418d47110b350c2b096368ae7102c254843f02221a046a093331bb637ec01c85728953102c25482c10106102c25482c107c2376c01582791bee051402d87ef1bee1d361f98681196912a61f084a9110a0f84254808307c212a43a6875907c212a43a68d430ac234e46a184a907e619744608467114e225a460c1dd0062350c32e83f31182116434592c51a89230646088811186104c00496130cba0fcc27792c3258e1a34b2d48c18cba0fcc453d4792c251d361f980831a861d346a487c184f6227a3a6c29329961d5c0a38567ae12584a254c3f31a8237dc6ed802b04f2515cb8943e1822212a41f093e30e9a22149f1840b087e020c69c8d47264a00c42f886a70b6e55dc43d88730aa21f9443f863526a2126439385668e9b04441f084a9010600e4205843f0d0234f46a385f10d4e1d3413484f918251d366a385f108161a0438c8d49052613e45864719aa424dcc000962711c90f86254840b0e9a0444254871911160f84041875984e634e21f0c4a9010604442548719111634f469c80310eb235342b286ab08ce225c421887507fa169c9b383e11a691d6608884a929ea1c6638c80831a911c6620587190e9a1d643e08069051a36d23e0c2771a711d660418d3d198234e238cc27b08161c643a6c08305811c6604182510caa0fcc38c8d35025a0db40ca96128e331a849c1969906d23514b008897112a47e4421887f24365c04a2985a71a9a002c995965c8953044420586811a824ccc6ed80390952469c21f8dfb0ae701a42f88dfd0a130a4c9f484f984ba53fc2f38216895300e412884a91bfa0a4c2e99367042e09e4b588d8e895300ac0348421093219541288143051e016c3fb88ed2e0238042c296bd0b4e50b433844898076127421d8406890f09cc96843f58bbe4c12186c111047b10ec90741ef84a21764b5e41998ebe14620cbc8c11135065627d930115d9044620581950332460c08881971b5a0a548ac8da1084636746b6802d03ba1a0418582732282169c2db8dab09122bdc8a8867f21de21ec3b6931b1b4d065e0889183033206546ce81dd04ee36746b6802d0616065c2d385b30b7636acadd8da0832f486c41c81f88223460c0cc8195032e044411e830d07ea109c0f78cec87eb378498b8e1483df0fcc0f7916d006e45640938269052a141c32e81af1b2e4ed422c8e071c1e0dc6a3c834b912e50ca0f7c3f31bc2378c32e829500c607bc6ee856119d2225ca3c95ee83df049c0ad81ef1b150c362118031061a35fc6be82950cba17c435385b7264a238c43d823b11f228ec348430d8062108c18685f10d4e4bcc2db93252aee06ec004804710f621cc43c85650ab606dc3f2887f102218d49a880af01620d2c45388e0861b0c3403183711c0a4ecc22c8e0c86e3049c0ad81ef1b290c3613482951c2a0c262db9672847b36fc6428c811ade13e43538427090e4eda088c197230606640ca8111061208f46b98d7d22da09dc21385b32dfe486c2b088e51af2453c0ad966306da35aa11ec1950332460c0cb8309022208f463881950332460c0cb8111061208f413b8459113e380c702855b2dfd08f611e8421084e55346f0423d8d42102c11e916d095108f613b81dd0a0600b4350865507e6049c0ad85090ae617c42d993f52a06486c120823d055e2394474914f10fe22c440483f5106632b4ac18e4326a21c640fc874d008e11cc42c830d06e214022b9c277035e3652284c2770ab65744a6f8d948953198c21f83ef1bc216cc605430982221a8432a83f31ade36d43e0916d02b6361cae892be8223) (q (ReplayFast.packedGroup 6 0x12649c94d118ac23442a6fc2352b5d52c61818c9ca6770fcc99d54878aea50f289dc26b22754e9e04d93a6821b458c08654818526532a68cc0151a3149a60a39268a8fb10dc9445461884a1f52a2bc2b12241513e01d8103093a4a9a997c10300664a9a1f1c3e3265d50fe1f99482a85b0f94a3054138fde1fcc43f887728ee18341fe53f5853645629f4c3fd117614629f1c737087619429eac15d25d54b5e0ae92d6a76f054c8b653978caa4f34897537b890614729b5c0372aa14d9e32a9480a6c31084a66535590e621fcace5261807649829a9c47b0a514d0601d947ca66710dcaa6514982964524955532b829e5b3a443d50b110e4c0634e85f12d354b1e45d93caa58b0ee41e281d6a57f49ec6278c55a4f631525f7cbef189e49ec95f4bef8f3e1e9c3cc8bee98ab1ecc62a527b8f6e1e8c93d52bf8f3e1e5c5f5527b8f5e314a930c43726d5495e24c8583244f056429451ef8eda4d4a8ebc76d2b8946a68bf815f16aa54ecb5351a78b4e530a8ccd4c32af619d4296518788f64d028c1c2bb25594546a038676a26f1954351961a8bdb45ec2f684089a0b160493d49cf86da54b442d83a0937f09acb414393945e28ac3d08a1487030e4c1c089cf137e0dfc4e049cf87220e144e74c399a0a271a3ddd1370f762f543d38c388f771e943dd8bf0a26f1edc3da879f17b143be03b8d509a0b0e141cd89d485ef056c2c392230a56560417b4aa79a0a0b7c16a8aa69a0b2aa41698ac299db20ac425926095db2394002914f28a521b601e825110d922be23d80b4894b01e46334015894a01e463384a5010a322c00a8c91094a0c0c6768c8304ea22bc6378d0518ea44d45764ced9966005422f8331065e0c9419982ff193652c478a845b196e1a9c6768e4388aa10fa676c45b0dbe32dc1928333065e0cc478a84552c4a325a5aac15f02064d52252c4a518bd2bce46f8872894b00546488303196a2d5403f84a519da32ca252ccb50db61bac2528cb318de458c17f8c8b19062bcc6524b558dd61b6c1818015196a32cc67684a522c62d546484af3852a09cc185848315e52d5618082ff18de319c6418ca52cee0c2c2418c7506da2d52676c30322c60c0417f869102c2320c6378c7506160db409989be996b00cc0ae8cb4802b0c0c00a8ced1c85341618083051a09390e62f916918dd33b600a830306020bfc182808500f232cc6458c6718de52cc01d8ca5029e22cc64196cf0fde33b463a8d05830a054408e4ceda22e2bb622d8cb6802b005403c8c6704f222be18188af190231d41b694b508b213ec65448af804e0c0c65292ab0fde448c4578c7515da32a422d8455196e325c672c3f30c6d22be652809115c50056659830318be238c457916f22da456401f8c8302a609a40ee802d194a31d41b6801499bf02440ee87df104a2b8a46fd12311be54b200ac091088600548854cb585fe0c148eb4aed86020c145764c9f90fe51da64dc29304a2174c10a4c85847e3412640c15505f931fe185836d19bd31c621d922695db0624092484186020c14420464d8ba2193256cc7930fa528fe2e886769477011496d4303ac1a0c0a4e4c39507062d62457c037052e22ba181c30318ce01f463d47598712514a2f1c83303e50c0e645845f18f6116c22a8758821b1ba436d830305fe0a4401a9395021a178c10d437386da00b4048837328a5238e01b9212821b0a4401a810c91c3108c3ea48c1805a58ca459c293115f0c0c17f85df0435229e185827315e122861b68a3e913f10ec9b0410d84a20432442c30b0b762722436c30305fe4e5a42cc42f114120b623d8b868fcb466464847c1888657923acccb70256325a3a6c03327491a460ad82fc8cfb00ac13c805b2b321fbc007912315c518de13c94568c6b094414985d329960854329876f06b91726000830c8ae7377c2148e0c8acf538c3b1828b1f1114360a3970c8a1355243f74501851e5c0225ec42f2ab912ae01e939c895314ac25e852c894720b44364473a1b6155c8714413822200041dac455061b020c69f424188a235120b5c4511bf1044600084551bd10126013951a808f4594986400187e60444095800122ba00cc9d28da51b4e36b413d87632c16239464a963f2cbe36a2000c30d025636940b58dab084e1a9c69b81110002367456c80471b4e053cb6787f1112e5962023cda51b56109c3538c7918f631f463f8503094224942d380471b5a172422c8da927de36c48f48897112a1fc443f96cf26a2049c25384a2808f109c35385f10caa5c0c90d88e511d223bc43f88b111661fe472193512d361a3cb3e96f50092011c239853d076a1d241208500800336946d584270d4e17c42548da700020fd46d64001851e53bc3b180012c1647bc20944a99b4a36ac21386a70be231e463e83f3124a4fb42d38dad0caa159c47288e910fe22c4a4188b31c864d44b4d868f08e614f4b3e86350092011c1da84ab06a622ba186c12b1b4a05ac69b81110816368421f830d1b5a00ac6d584270d4e17c4205868109523674abb93250b6e154443d887310fa1f9443f87f90c6a4d44b678727094e138c0a784991b4d12a601c850882d704449ee812b1a6e369408883f30816368468d84a91b3a2b642868d370056369c0a7805b0fee212489a94572cc636146d4836902d51436015913519ca3612254c12b0952) (ReplayFast.packedGroup 6 0x2e3a1d8c3ad0f4e0df45e143ad86fa2ef21a3c03300c20b8c1728346861f00cc03082e305ca0c3c1a3c43d08921134329857d0b3e1942187c44b011600cc03082e505c62b1c05282c722ae54945b5830f089e11ac22693c522d2067453d85ff2a622fcc26f84c512aa47845e7430f868e182c320863f17c22f9c3808850811700cc9e2806122ba4e948ab91690eea112c04583b1061e17fc033819d24961dd4134917b07660eb422684490c021a2c3e382e90f9a1cb48878c3e8d1729d40358b3e875b11342f78775249645ec1d98269075a1f1c17487cd08921cb446d868a8e5b019c0ce8a371b7d0eb68bd8067033a0b1c51d872d0c1a36fc1d68b4300d629e21d6c067033a1dd43ca845f0f861f2c2359247089213843a083ad10d606ec4a98a708e5b2cf40358a7287671e541bd8269058e117c17282e3089a291439683b32a4a1124403886717ba184c561480780ce06746df895710d50ece5f48bf1172a219c1d9472d80ce0674a268be515822f6c53a862512a636fc224886a861f00cc9d2915d24960ec4045806104d24f148ab91690e5a0b94171830f22f6201c523844d289a2b045ed86251471291e8bd880710ce28e6227884e87671a241d948678c32183455f4807a4961dd45f48bdd15861f2c235844d089e537c427861317c91cb61d8808b22ba00cc9d2830f00664e948ae924b0e5a11243bbc44d0c011cb6227844d22ae457401993a522f61dd4225806104d24f148b4819d109e1cb49308b528e5b1a2c3e187cd0f962f8c59e8a7317ba2f4434681b31db11a2e6208bdf187e0ba42f6c61915bd0ec6045915d00664e94225806104d24f148ab916908be0ec48bd844d100e1ddc2f686ef0dae1c3c22486010d16113c5a9884f0f020ba45ee861517b51a2e8bd87750f2a0b1c033819d0d160b941718a390f021cb4820901125d236fa345c067033a45ec523868b1b7e410482192e920211a2e52382690d16219a51cc2e505c61e046df895792a628e453981f114a91a2e3ba8269148e254c4ab87c7147629243458a74948f1e041748a3b0c2a18845ed4a3b94ee01ac5a04807889a455c8ae8033274a0ec48bd844b00c209a49e291690dc21d3c40382e505d2113c224819d0c021e046df884f146f21ac4abc953129a219e87f886721e12536158894c92a705e40b98fd6929b29445258689149921ae82090391f1e410c80d865702fe0774434c2b11475219e3e08fd71fbe523c7df484f9daa3c5c76287c11e451e063c0884f15ba183c570484f8c52187461e48078e9e457401993a50e4e29aa396caab0e5a2f745b38ac30fc318a4aba472d8e5a18bc3108abe8e5b3e5439647818c5e18543108ada875b255c4a68953075a56622bec7e105e10ece1d9874b0d91022e04583b1a2ba00cc9d2830f8bfe1dd2045c08b0e4e0f2c8ae8033274a1dd418787770e9e2972187c08b0e4e0f2c8ae8033274a1dd48ab86d5061e112c3eb844d0f2629141a2c335064e0964178430f80664e948ae858f0ee906d652d8ff50b6e404a045d15d00664e943ba8795278a0dec02f812700c209a48ab9169014a015c0da857d0eee1b843a0874f16661f2ca92844b08d6113422795bb01160c3c0d883b1068a2e042a084c916ed0ec67698f8d10de01aca96885b074d0d162648da90a7614e45bd430f80ae02948b4803300c24f141bd915d274a1dd43ca87770dc21d043a787cb089611ac226844f0892455cadd808b033a5494163845f14c2294c52b83b30e6e180452c860d2b5d022e0ce808b06fa0d141638a6714ca29bc38081bd07620f5c4348867109e24a4187877f03e21a3451b82e3148d022e1a282c708be0ebc0d883d706fa21a4433886b109e24a4403808b00d61e045da8b390e020b8c18781f115711e063bf87810d1214ec59a94df17492cce3a783cb22ba00cc9d28a6b8eea29762c787d68f8b113c0ce457d86f61dd436c86ef0daa1c2c381870f14ba2d6c5d8857d037a163c5d4457d868a0f2c3ba8795058e117c02b87c5248e2f042be83b107ae21a4435884f100e0c3c04581f100ce2ad40ce82e314d601ac59b47c58f8a112c5d4844d089e1e4c5229431066e2cdc53594c700d6579c5d14a5d8e1e1c0c36a86d90eea0df48fb87c508962dfc226844f037a1e4c5229431066e2ccc52e94c700d62de4af3c5391da547de1e5858f248d29a67c8817f2075296e2d885b31fd106d61bd81b50e061c3c5dd837d171106d63ba858f0eee1d3c3a083cb0eea0dec8ab844b0fae113ca92819d036a2d645c68b7d14b606f429d886e836b1e54163834506fa29a45df8ba7075e06d429d91f6ab771ddc370917b087217aaad7c6890d9156963a595998d1a1b263bf86c92af724044975577a28a211a7f0c36d1fc14a4656483bf2521168e11885a303d155d60f88dbe90a307c41128850a25b588441c912c917f33b445f548f89de50fcaf3530b99da224a4e1c3bb07d1253e45a92f692932524054894e9293252405589c2a4f74414a2d96309f2b523c364435986b254e258cc36d1f292c5e17f8359068129161e3930a94871e8c3d38ae49483290458b8a430a822c7a520cb19148214dc5224b198a7214ec58c4c4f97de313c93d8bec87c7164c1f14bef8ef62fba459c03d11651c6621287188257069c09554fb87e63382646c085191953de04296a0a727))) (q (ReplayFast.packedGroup 6 0x464a2f6c781221e31042f68c3e9283358c03c8d468ef308dc115440dab7a378208dc7d51bc103861db835b05fe2504a5d83e712ae254c438936f06ee2b2436e86d52346046c4468319017e014c4b58779009a08dc0708579081a1f4c39b844b25d628de6a384e589ca358a4b6c2430de225b2470d0d51d32432c47090b0881b15e43e984cd09c20bb41078625081a282c570861115a5282e309862b18251036312860b18462b74605840d187918963128a0b0c3218c46044a0b8c4a2b3c30b8ada8c4b1834312862315a11de61ad83b706ee1b5418c8779045525b68de872a92d70d6c1db837723461b5418c877912bb08cc1154957927a48124a9c35b076e0ddc56486d5244a0c624a8c28f0ec6269a4a0c1031281251e4a389511416150450d49518a7614e4508494792da25ac29b897685670134159807292830d6c1db8319127b1b541bb48db91b64214350907a91b71aec35190ac911f013403948878ec605342418a0690d70d6c08340e1876e1de40e281a301c201340118039020d1de60f2877890d34df4ac2422b817e55a2113c22b044d219ea198517084256fa42ec03500bd214627a91f30aa64e32427c75b2471201e2ac93f68f8b120ca2a47c38932223a3a0c0352445178e0ad829500ca51bc33d451387ca144a187c20506b1089e113802283f707741b689cf07420b3c2f1885c83eb195ca7c419587e2325208ac1fb000a07d207acdbb1c0a08fc6e6408ba2d200cc9d2915d00c24f1402f8269024e022c07a81150ec60c3c0ca874100c209a422585a1089243223a0d157089241720cac30f011604543b1916900664e948ae93c500c209a402f812701ea455c1f9844b0cae0db43a0819520d91d0670185a186da59940ee928728a50c3e04581150ec645a401993a522ba4f14030826900be049c07a91571f3a112c7e7830f089e3b0a187c1dd02f211342248fd5061e3ef208ac033274a45749e2805f024e022c8b4806104d203d48ab811484c3525488f826083db19749d1411584d21124227844b089a045400781dd1f3e41d4773905f28ae41ba08ac44f089607b42d0811502e63c7a2d0cfd902f23b1a0f6c449089e11340f68fc11fc63b1c187c65d10d107b6227844b089a0db408a90eb20de43f478f92af250e4ad208ac36d089a59944148849195a386a07ad15701ea3fd47c881dd089640ec226844f0892411476b901d0cba0114158817f25b503d68ab87631fde3e2c225865703ba0db4817826709f6211c413811502fe113c76840d18562221a061c32b066e0faa045c0c3011603d4068830f00664f149d2915724c2378c0f685b30acf0db47da41ed86da3e620dcc1b917ae06c454441b9837a06cc53d40c3861e4f1406141b59bc637842d98db481872b248ab91732521022e07a80d1061e00cc9d2915722d2022c93080bd836a4042045c0f50b4e0344187808b0066017c093806104d24f148ae93a522ae02f4a618bbd01862adc1748b97037206f44a88bab09ba2ef44a08b9f0c4642f485895e51f69030e3128dbf217a07b40f8945324760e9a05ec03300be02f4061895116ba06e45cb82e9177a2adc312957481eb0c3c0458033278a4e948ab80f50ace1d042d047018daa45e22d0cbb315920dd41db87008acf03d40688033278a45749d292610ace0db47d84567a2ae0db47db8f990cae159c2258fb283d316840f440f5861e00cc9d2915701ea1d0693083ee8e5b195c0ee8671246e099a07ac08b0066017c09393c5274a45a44a380f517660dd454787c50f8503d69e291692a6903468b4915700664e94187872d0f820fdc1f783f10116017c09393c500c21d0454787c30f8a2ecc0688b4b00d6113ca9940d185ca310c5f080d106fa2e12068c0a5018602eca928c1d12ba311c06887b701e91f1656483bf1696113c035844b1da6590c75f47c39f220db45d98ac9077e2d2c227806b1dad1f061fb8ff3036a41023a0d3c522d21f02396c30f00664e948ab83f707de022c9e291690e5a1d0460787c30f822a3a3e1c1b3035a30ac26e895c8f83112c3e24741861e00cc9d291570e811cb61878033274a455c1fb83ef01164f148ae91690e5a1d069f28dc10b6e3852396c42100c24e94227844b04d2067454781b1036606b45f08c2b12ba0b9417484df16965214035884e8e032f840d88a8e861f112c187468ba2860d1c43c844524550d1e018964e861f0c3c045803300be049c9e2806122ba4e948ab9169068d19061de844d0f2518fe36a86e10bd50ec65a7806b15210d1e22482690bfe4984226844f033a0d1c1d8863f0d161df4320869f1522314c0d88791077a2faa320c3d30c8205e4690468b8d161a7c78f8fd9056205cc527468ba32a2d3a320ca952cd229ea31fc2690c7e43d47f190fd06da599427792688c7f18fc87687c11fb518fe32b863f1f423ee47ea85bb0acd18fe0ba84fb127a573a1d8c3b1207a411480f8f930afb13ec1d9c3f329cd0ec60ce83b11d9a3b4c75f8ed707e2590a1d8c2b1149e2d3c34f8a68868f06741a38ff92092405c76d92e9208d0d1e1a383b11e523c84785948f1e350ec61588a4f02f205cc7ee43479fca440c3e090f8861f022c9e2803300c2455c8b482e325220c3c1a395250e6e112c226844f2a6206741d883b306fa29b40d88db087672d7452f81b116310ec61d88b8b0f4e) (q (ReplayFast.packedGroup 6 0x430c4a88e7c87270e4c2d287b10f32286a2d2ca310f6a286212ec0e1240a084ca5d835b06320ef41dc81fd14b629741c79541017202fc8c980c1099a137c4a3854f04ba0a4c176425d877a0cd419c82ff0eea100c12e81e70b8e1d1c2d285f900aa113c7018a6514c242ec52f900e94cb27b44fd850f13e129865ab8a5f1a36409252fc75f0ac6286252ec35b240a4bac8c94a5b86b648148c992eb14b5185e30b8f8f027640c252dc35b0e7e52ec1de80e106324814aa092b101b60e3c70c8a5b06da365252dc9d913b61e7c4ef49979f1e39642d1c36d132d07f6a5d83b9077a0eac070835b06324814aa092b12326036c16380c105d208241288aef23ea4bac1c78a4d03fa26b44fb89d113f2168c4fe49ad87f228144d78a031412274c231879f2b4907f60fe8a1f13ae28942d1c79f1fc1084e1ad919301b60bfc1ed821304a226b4446421387b60d6c06d85a3042626b619e8f148b470d6c18c919305fe45940f285a3009a08aa2d1c0e106b60c6405c9205083e168c8c980bf05fe459402980db01824bac52d820f05ca482cb5e94cd081a26b44b384e500d6389252dc1e505da085c119886894b30db452bc17312c5293673c8567132f09e44cb45a386b6464c18c80b9240a03842d14a479f6a04ec8584617828e04b47e845a3a5d6289a06dc0e101820d6c17f860b0b46036c38f8709120e138426f8319240a0f6c1f291650f9a14bc05c888d25d6185c513c1231c79185e30b89f7130218643bc89f48c2f185c4c587790c3e289a30bc6310c2e1de44c4499b93f627441c6899a92d7291c60b8ad50c3618cc57047558eaa25ac4c48615131525ae317948c8eab263451586191451107e1dd896a883708dc302841f09c5097623c87550dd906ae39083bd0471036e06d81ab0b460d6c1768201041e52142f6825d046e08ac526841b14ab07240834a4d838a041a20dc1ab0b46036c176820f0bda0804a42825d066a2934070812084bb1c8c30582ff047245941ec841b0456477a06dc0db035603841728a530bda1c4c902825d0c5e18745db8b270716289a12ec25d0c2a262454e838b156109764c58ab307162a7a06dc1ab04ba294c2f68713240a036a529c3b90e4608d411c40db84ba0b940d5860b01c20d6c17f80db14a62ca455086191655294e52a8a570c32294c5144a5794560e2c5dd4a55931a0e2c55a40db8e46036c8aa4a47982e2b54624861f15c909760d5862704ba0bb24b5c12303350e3e1dd83d9256238f20fecbb103fa2c9212ec1ab04ba168c3058201041e2884a4285ed071e1de44abc22b0837106c303845b00a90e3e12e80e11762470c1c78c468c4f0d6c31341ab84ba168c070835b05d208240d58bb1164a07f4313c1c90176041a0fec38b144106ae2d1824b03fa081c10482e904ba182c07080c106b60bfc4ab810715de02ec97581ab2a820eec8b29115134213745288c270892189a0d5c5a306b6255c08380bb25d60304070820905ce0ba457781fd0496081c12e82ff03561c8c88a9165077a25ac5918b4904be2eba4b5c35b020e02ec95880a50c160304316896b09ba131c4f98bf517fa29f46088e3d0dea03642a08503115125ae1ad810712d62ffc115841b14a125ae1ad810701761ed4232896b14a211ac72989f292d7112470041ab81c2168c1ad8957020e02ec95892eb018208241748aef03fa092c103825d0c160bfc4d084dd0996294461384550892189c4469165077a114c0d5861512d61ed49328bac8c4f189c30a84651642287402c8cce92af168c125820905d20974070835b05fe07341ec81c907ca445458b92eb184e189c30a87b51642287402c8cda8c4f2c8c5d7838b143d09762d1835b148e092c12e83d9162e188e369860d82060c6212eca4705d2038417385a303fa092c10385a701820d6c17f8107017202ec9758aef04ba115431184dd099610c44ab9115162e048c390819b0c4e06ac3068a291652294e1c58bb892af10c422a83bb077a0f6c95884530a9e06ac4b58e53128e255c871496b8d4e1af40d08ea88c4f18840d5c54f035625c44a38a1513b206de0d9886e8357394c0d08d37036e06ac54246238b4e188c313862116162e6c1c589f68c47169c4b5862316562eec12f8b4c92d72c2c4fc838b173909761ad81070172182c52888d904ba116c93f48d991b225ac60a8621182529461ad8107017210fc227927e948f169c2d180c115de29442d385a30c16294c10085ed148e08ac3bc841b00aa113c21f4a47948e21aa529ca470b46294c01c886a94a7168c2d3821703ca291c52994bb06720d0a529c5a705fe459439185ec94a3169ca424a4f949e4734713813b1c65293e0a48f30949b168c1ad8201041a17b43918239046e1de451d8022873f0e7c525c97d131e0e344bc439f8a9e49f4520839f07162ada523c1c9038a0f642d385a301c20d6c2f68723047208d40f2823705da08343bc8023024228ee18c86d90145255e1c986a50d7a43822d1c9570b4526864d08a39187a18b461f4a398c36185c62049a1981a302430a8c0a92d7188c3138c488b470d6c30582592a1e0d6c8c986d72a4a561430585ed0c0a521420d85a30455255e1ad950f017202fca929585044e1de42f649539452184c4c6493d93aa276c3d089de8f03288c4eb838d13411de6118877881c30d6c1db80e1127a) (ReplayFast.packedGroup 6 0x108444387390dde040c00f804d09961374115820103ca14dc0d589470a9e09e474f404d85ce0ba4104825100e64aa44cb806f1499007e3778103017202fc4738739110e106c085842101b60384060801f009a0ba4104825104964aa44cb8a4d14a2013c20f806f809607f2026c6ef020606dc39380b911ce0384037926305260134038841e809b1bbc06092a90206239c39c88870836042c21080db01c20d0c0d5804d046e192c2b3804b03fa39621a1c4cb09ba0bfc4a3854f06863834325877922ca14a43ba83931c250d0e6898d2680df1bbc081810b0996137405c80bf11ce106c070835b2786158c1198343035617d4037841e8beb5a444a38caa8ac70d6c9e182ec8a6f25e44ce8313132506de37788e7110e106c08580db01c2030426e84cb0206138450b8a0f140a276c3a181ab146614dc2b186cf0dfe2884104898d036e52ec11c87950e46549c5158a29125a1a2411288dd0be906de50b8a0f146614dc4ed83bb12e6153c0db456391ce106c08584e109ba285c2658a0f0e8606ac519853701c2276c0608a0502060294443871d077625cc2a780d901f621bc45488ad0ac624c4a93471d88360384473810b09c2276c3a181ab14661d2c26e8a170996283c29b82f901822814237871d020602e41ad94bb04721e543919527145224ac49688d71156166407d8a2112e64f0c4348209083e01bc176474388360384473810b09c2276c0608a050996283c26e8a17020602e4052833503ca52ec1158795009a107c4b980d901f614e445689312a4e28cc3e38a310df6143c45446ef91ce106c08580db058e0384060835b05fe543c18c91c30e8607ac36986ef0e121c4c26e810707b207141f28105111a087c159893512a228c44d2838d13b52546a608a4a926b07ac16382e5052624d450289af071e260a49ac935145626e451889731442285c03586670a1e3c6249ac935071e26dc4dd87ab12d924d64c58987131e261433387ab0a1e43da473c887039202ec0b288e1a2ae543a443c0e1110e02e405d8122910f0d6c08380e1038a072409047c9824e0864527474389ba0862272c05d017e543a20dc12709ca07343a1841b020608623a1d2eb0db3040ca87441b81c213940e2841b024e0482272c1270db21ce42728e3c8e734bac8b3950e89cb1394093810b018224d236cc35b020e049c07080b90245139609380e1238602e4091812706b654e497584e5018216962948e3c89cb1374085441b8206293a1c7c22129810c4e110824306a61bd4a5f41a183421ce212ec0011b45083e6988d4100fa34da0fece2514b2391a08dc1ab04721c94b488d2719aa09e4520410b818207f4387810b2a1e02ec296811a841b26744e9838d140d046e085950f0206046a08ed1070ca5046e08d810b2a1e02ec05c80bf03fa1c4c384870f01b6038406082ff023a0f6c8a9820d0246185a106c1fd0e261c2406082ff01c2036c387810b2a1e02fc05d811b023a0f6c8a9840708d6083423589f114ca27dc23290d4841b103422a84e522ce351a08ed4bb023a0ba4329916729760ef41c783931c3104761dc83bd0756101c163867f00ba047208dc1fd0e260304085950f017e101c05d87090e1e1b4c06d82c701c20bfc08d865305ce0ba4883867f00ba0eac1de83db023b0e3c2d28781135a266a08dc10b2a1e02ec8b3810b01b607f438980c12a1e02fc2038de10216036c6df81fd0e26543c384870f0dde1b4c08d83b9047208bc4ae411b839a030407080db017202ec51384c7039a046ca5d87950f92533408e89ef13fa27e44f989ed13a227ec38e846f0e861cac2d782f92c89047651b95bc82370b1c1d583bd07b638643a3811b135a288450f879f1449046e4fe879713f1042e0fe835b0626083c0fe831306b6038452a86d9020e071408581210145042e17f835b0182038406d81fd0da61c3c38487130626238412e8107038a0f6411c888d07ca2954975920b0daa0474085811b041a0b9433f841b0726221c526441b948e351c04f8f7c841b0794176820d0045046e235878d056a0bb410682930235042e17f835b01c207f4369871306261c3c3848a550182036c470825d020e071408e83d9047222341f2846b0dae005c119841b24c60a4c08d810a910f3e14880888721e523861ad8a550432083e0e6810683fb0d6c18c810303f9046e97582ff0e4206ac44680530566239c176820f2416046c4708e4702762992085c77504ba1a6c08588e7047234bc6918cef02760e4a473c24b00a60bb4206820f080d042e97582ff021609e4473888d04720bb4159820f2416046a473cd2f1a4634b468b88e71a51042e7238ea51d4e33ac08541fd86b6464c0fe895104ba137c4b3425d84a2194c328820f04b9259e06092050a512546060920503fa0d6c8dc8319241e03849c18503014a464c06d895109be131c2c2954129760ef497591b714ae27e44f7896713fa27b437a94bc94af28dc2064951818248140fe835b23720c6490780e12326036c4a8840d25d628de22a8a3692a34e0c97591b713ee27c42328dfa8acf3ed48088efd0ace295a12eca5305d9084e2e9865283fb084c0fe94bb07720d6c8c98a5b04ba194c10782ec8f3325441c689db13561e644be495192f2264c4d28799844225b22d2c7750b4a1d1c3af875d21651d1e5168a310f3e28d22d2c775216a)))) (q (q (ReplayFast.packedGroup 6 0x470c06c80db00de03ec3ca817713fe1bd450b41778d9a081437a8a33137205dc5154205935e282450181778d1a0b5418940db8f9a0e3a037c01f009e03648e1841f017e188c1c9811b07760ce40db81ab01c20bfc03780fb242a1e5406080db014a1cac48989151252473c0bb8531128e511422a84bb08da05f410289b313aa286c50a874b0d1a511a102c5570366122c4b4417d9a6e3234a7b8ffc82ef1cac48e88d10ace05dca22856b29ee395a06dc46b099617fc06d41778366258c2b1897681f7007c027838f238503660e687cf07d901be1c9841f017e188c02791c3003e285c0378795071d01be1c9811b0776107c05f8623035628cc07089db0e9606dc4dc804f075601bc3208a2a80df276c4dc806f134a0b34515406f92e628cc29d89b9061e0b22027c41f017e188c1c9811b077606ac07080c106b601bc9e180d902ee013c4eb896f144a28045108a130a761bec2b1404f82ee036420f80bf0c460e4c08d83bb03560384060820501f624f40be8617009e285a102c6f30dfe281207dc01f035603640bb80fb0fa60fb207dc0c101c2007c0d5811b07560eec1c9841f017e188c03780d9036e0d6c9e180fb07ba040c6eb950f040a0b54167898a85930b3c4c88563131905f651a871d1432158c518417781b20d6c20f80bf0c460e4c08d83bb0356007c384831905a20e3a07dc9af12c226ac4de89bb136a26cc37f853b0f3654bc2b1892d137222ac07d84cd136103661ad806f2786107c05f86230726046c1dd83ab036e06ac00f80e1018207341f687950fa20b2406c89af12c226f44dc89b50dfe479c4bd953f122624a4a978541098e26c206cc35b01820eac9e182c901b228945008a1f1442477437d862681b30d6c1d593c305921be406c8a2b13b225c4517817723ce262a0bbc2f90e2e08841a9953f122624a4429952f0fd205dc0be82a71f0d03661ad83ab27860b2406c82cb13bd036637c83ab05f20b2c51989770e2e479c4c8822106a654fc489885301b2131c50842cb8cce1a348ee892f12020b5436242c993ba28d44dd8a23145a28c43a5868d0efe218c496406f883e02fc3118393036e06ac00f80e10592169c39c82cb00de07341f6867f0f2a1d0c2d1866904f239b22d1c9a913461a348ee86672af61b12037c0c1041a1ce4297806f0e86143c73585a31f4d1d0e4ee825f134d0b2e07081b70726107c05f86230e720b2c3a145638f42158a1c6ca2d071a27623a1c0e10726107c05f8623036e1ce416a89a2871f040c1f642c9883e02fc311839301c20d6c3c087130632040c1ad958504120e4c20f80bf0c46046c1dd81ab003e0fb416487d105a31cdc26680db8a9e036a164c01f07da07ac06080e10726107c05f8623041a06dc37d8739059228c44c7838f134d0b263ca8799059225e416889a285930e34164897c8e7326ac4dd838d13251bee37a86fb1461189e493872a8c470724a9b40bf8c4e02fa1c7c2c9071d02fe05f915d0c451b26317953e817f02fc8e1943b22cd1906346831388ca1b2205fc393036e06ac00f80bf07da07240e680c1062627fc4d78a0714121e6c6eb82d514050c4e1f681c9039a0d6c081950f063207ac01a87090e2601741028313137619044d943138e721904518898f144618a4189473989ca261450b8313859e0c4a320c50f1c16185e3d6879b146502fe17f811b06724854320841f017e185c02f471d943225d429d8a3480df27540378a188ddf261c4f98631143d1b3e4b9806b137119061ad82ff02360ce490a81068c472174a874617817605a220fc627083d17d62ab85531ff9169613682a5147a2bac29d8ae88acf285c4ea8a1b0ac71cac493952689cb285c50986291309107e070811b077604821c9c11b0776038409381210725106e46c89a087270d6c060801f072607341f687cf0836107c27293c30cee16142b1441f8182007c1c981cd07da1f3c20d841f09cb049c9ad84e4883f007c1c981cd07da16142b3835b2786007c1c981cd07da1f4410284dd083d159e331829a8a6f16ec5a4441b824e14b471e4393824e046c1dd80e101820e4c20d92b10a6e16922b1c563028e04ec7c84563a06604b47e94537824e459c20d441fa90a194c30b441b90d60e4e08d83bb01c2040c09382e5aa1e21741724343829a04ec79742e5824e04843e442399b2204dc6a142019abe01fc6fb41fd9b1e01fc6a8411b86b6007c08d41b7803e0d6c1dc811b87ce188c11c410b84f25b0206dc9471c1902e61ad80b9147501be1c6899e809f1e5c50d401f86b6007c8c9804f07b61b5437780c12b0a4aa4a9d9525021613743e9806f01b61e4c2298641087d036e377835b003e01bc08580c12b0a4aa4225807188a210fa037c04f003e0d6c8c986d305fe45941ed95850dde441c3bc965c809f1bbc00f953b2a4a239c20d810b2a821374265810329760ef41c989470a9e384a026c7470f561e5c517401f8dde02e4473888701c2040c00f83bb083e11640cf401f803e1bbc081810b099613740db872703d602e44738739110e106c21080db058e038406082ff009a013c037822b0402079429b81ab128e153c13c8e4519a60db48b2893d1d4501be529937d0c95013e00f810b09ba013c1dc82e50dde02e405f88e70e72036c1ad811b07720cf4a25404f81820b1c06d841b11ce07ac0db80e10216) (q (ReplayFast.packedGroup 6 0x90c78a8c830892325c212932510e621fc227844d18ce542c65b4243821a08cc645808b0892090c226844b084211ac64b8c6f196e32a432a92030b0631ecaf18ca484870434645823322ae320c2dd81310dd21b6c3318c8b22ae17ac21e94cd089a302c65d869f196d08ce119810d18be113c16a42338466322a117c6551125079e1288214821b043464e41cd84f6079a086cc8b0606027c0e68c5f19160434641827b0262079c3f28453196d079e0ee85bb0cae450c1a3914110f60e240fa41cd8606198c0988c8b0dd21b6c18082ff0d4207340f3810d2cee32d42f58c830b762e0c63f8bae83cf322c1198302839b1a843408c8b0cc604c437486db06620cbc16281cd021a17ac6338c83056214da0b3c6db064a0b2a098c13105a204c4645844f05aa059a098c1e706620cbc19283331e2a322c64e801502ce015c4368131051a096a098cc8b02ce08bc64e886d05ca0c0c4208c7502620be4121413186060bfc182805b027204c4a598ca485f311643f783f3002a195c6708ca8845f08bc645413198ea04c4637429f88764a120f3cc8b02ce079c14f82d485cb00a464142d598ce01d463d429f85a208be0b384a51939079e22d81e68457135426787d883cf322c0f3844f06063474000822a83cf322c0f38663002a327421b822e83cf322c117845503ce10dc2108d19193a329414f8cb7192e195435983f327ee154c22c8ca8853f13d44208c74845f1154227829f1166346464e860b0dbe1acc1178c13192e17c465b429f8c160cc4192825908b2182c19286db0dbe25ac39f83e505e20a8c179844f08aa059c02b86e5065e1e4ca16829f04d2182c36f86630cea00543128d0919f63474113c5f12a05079e374860b0662079c22a86051902113c1808c97193a31d400a86b308b632dc2f8836d176d079e22794b082cf079c1138ccd086e079c1138ccd2b2a079c1138ccd06620cbc1928333089a11ac66b844b0aa233440b382fd197e16442c792611986336465e877d0e51059e0f38227199a112c227846b065e0ccc18083050b2249840d1812502cd089e4718227193a0cc4199844f00a90b462c882cf886e11aa113c4491939079e37486db060600543318227059e456401b88e322de04348b4805f04d200fc093815303ce4b9c2d385e5085e46cc23d8ca5002a1d8c32b867111d6451428d844105a1079e00a8d0d03ce339a167c227199211540e64227844e00dc62f4227859e089c62f9213007e0c0c1f980152cee488c8b482d198de31d465287e71905089e2058226859f043462f42cd97de4afc5f942cba99a1cfa164c663002a327212dc27d1989090e22a8c968467027c62f422f884e325a115c4551a11089e198833300aa238c0e6421f808a551a107c77d0aba2a2a106c5b32259081ea7d87ee840b485c28e41e7888657f20e6cc6700f2317a0dbd159035731c414d4177991632740428c5e8237373469d814b1ae103ee07d898d13f218c451540fb81f62604316898a81f718cc31789f681c340042fa8ffe81b70ef43c740d98342083a060ca03142a143c51640bf8322511205cc0851a9901be20695bd295d013ea7b8c8d1b95007e00f835b009e0cd41f3806f0206543c10388870172089a037c06f003e0d6c027833507ce040c070801f06b6013c19a83e7038a07240e682e480df0d6c00f804f066a0fa43ca83e70392073407080c100de02fc06c875701b627fc50289830de254fc48d890114060b7423286cb041a199c9e18a0081b70d6c00f804f066a0f9c0e481cd018203643ab852f017e01bc1f48795038a069c37d80fb0a1e036c08d8a2b131a0b7423290972406422a08dc50f0e562474468856d08ca11844b889f70a72132c50640fb843e285c50a89850d920b7448d883f048607ac36c40db8eae1bec3ca81a70a1e036c515898d05ba373206dc72b24a615a206cc0bf00de0d6c00f804f066a0f9c0e481c5039a0fa407080c101b228b43e38a03145627644b88a15145e1bd429d856281b302fc037835b003e013c19a83e70392036c06c821f018226ec5038a31131e08cc11786fb04560b74a8781eb2981036e1ad833507ce07240e281cd0546223c06c8975131e286403582cf08ca3bd49018eee817f0d6c00f804f066a02fc1f3406f86b6007c027833507ce01bc05fc7090c1901be037835b003e013c19a83e7039207140e680c101f6294c44780bf01b3040c8e140bf89ca14bc0db8177130e18844c5406f86b6007c027833507ce1c4c306404f803e0384060835b0356046c1dd8393083e02fc311804f0c1601bc3849525120e13343e887cd09c214bc12d80d92786266c1cf8631071a268a06cc60b04b6036c06c81e7019e19dc14e40db8dde1894505898a80df013c00f80db00dd05de3148a23136a25bc500850f00d605da0dbca05146226e4367898d0a1e05de1678ef081f703ec4a98a2081f703ec4c3860f131103ee30e8629143901be027841f017e188c1c9835b01f601bcac240fb8726107c05f8623009e52143aa860b003e0d6c07d83190dae181422a8449288903ee07d81ab003e13743e9838e81f70e4c20f80bf0c46013c1ad95392386007c03780db290a1d5430580d903ce255a06dc60b22d5036630184530c0901be30582090eaa46bc2cf84530c05013e20f80bf0c460e4c08d83ab036e06ac00f80c1009e) (ReplayFast.packedGroup 6 0x19d438583ea882f09e46a343eb8eda0d4c235862c87d342141528f0086c3160c16180350b0e036219ec1c70c590cce38f84e285870af422787690416172c2e9845b08aa53fc16482c323b21c7c4b58cb08587116c2e9845529fe177c15e844f00de11643b4876d041600d400c870b058625ac38f91db29e20ca423c84c50a5218840938333067a3a5474493851d510cf619e8e8d1d063a8435e9624867b096c2ac8e928667113c38583331bbe379c12d855921590cce01285a707fa21f43fc82eb84f2016a161c5d30bbe00942d38e1900de37841fe8877113237ec70b92cf1c190af62ef85d305fa19d42e985df00720bac3b4876d0416006415e85470666147c2c384c308f253c41968339067a0fac17982c28667174c2ef85470b960af4a2680190b4e19d401a803905d60ccc21087690eda036c105802506c253c48ec84b108f2129c25983e9086618ec7858f051e0e105c784463b9bb20ff403a88731b4637b46ba91230b4b50749a38d8c886710cc2d2888110ea0ff46ef8de72b4237922d2d35128ce359a2a6cef500963bf2219c2bf009637821f4cd4b1a8e0fa47448e83082f1a943be949f15ce187462843e98be235343528c4d0a421e84616436186724cb215ec67504160bb43b6821100320af4291858728de0fb41bd8380857b174c2ef8547057a1db433a820b05da375c01a801900720bac19980db1a7609e416b83252b623752192c7a50f6a2cc216bcb2b165e1e8458d42bd803219d42e985df006a00e417583330eda036c10582c7057a0bf4a37852302aa0fb416b42fd889e390a16bc2d71a9a01dc6b442bd858e006433a85d30bbe00d401c82eb06661da43b680db002e172c15e837b06720c9c17e94f107da57ec1dd85470b0e4764258932908f2049c19243338ed21c7c197c4d529e2132423c42bd8ed20de433a82c70ba6177c01a803905d61db406d80170032172c17e83ed07d20cb4194836129e2151c2c391d909620af499484e7024e0704192c4b300e60c9469885a51a890c9603b90ef1ab6353c6b38d6107e60c06048963485fb19d42e985df006a08443b680db004a0bf216bc7bb06020c9416b8be917a61e845f6432596562c0c3dc8b1a86031eec2198ac485fb0e04291854704da0bf470f8d4d1b360a9cb6042fd8f760f4458142eb8eda0c04192832f23b60bac09882c704da0fa465d8c7507a22bea175c3250dd60cccb3582fd19021494291810709ce153420b84ba80ab00e401a805518be31bc1758ca48c6310c4a22462780ee371a2a3c453089a10fa175c26f0195036e1758211041619d406d42eb88ae082c01a86750a8e46141de83c708b20bac22594448a8f1e243e3876d0a8e1d3c89486268c5b0bcca224627842200e401a80190cea0e040b6816f0312508206dc74f007200d400c80db23a250c4984876d0f8e049431640db806a113406d87c70c4d18b60b683808c4f1a64313462588b6511206dc74f0c4a036c1e3862788b60baca224625a86e115c3c6443387962b9c52187a909b610ca311cb750c2a2dc2310c60b292246bc2f2461f95ae18cc6184617a366456c23d85a72d2e146a306c3f11125180e79f8e29029a39522fac355239611ba246c63b29fd11be37a873081ef11bc07b8819091917ce6df829321c903f63838352803f03f400f45eb8bbe19e22f2cc03159a186460045d5979630641c18b9a8b471db4588456d8e4a57e22b4c537024e35ac2b48d8f0b4615b42c5922e8b47050c6c245698ad2020c6c245698ad215b60a78d90853f040c24e829e8ad314dca0f8d6a8acf30c461987af17a5158e47992948a6f0294ad14535847e55c2297c5d529b5068e19583270345148620585f129fe3122282c65704ee19b2272c4ef0eb64d8a18cc70f06310e4e135839289c3024427a8483263621cc43c912310224514a3144cd8cf619e43ab85a727d102ee05d950e89970eec0d144c7a8d2061400e8072895b10a494644a58906145c45c887725fe4a92245c8b728521462238c29500b911b691b921a883f11ecaab440d82b255e49d381a287cf013c69d43dd886e4a4a1d5d25b08cd0e7e2f88393854e540a1c7c5f1054e4c821c6c4230d5e00c41f882a722761974a8189bf275e211442488430be616f443b889d11e60fec233869308e2141429a87492ca90d8e32b827b24f10d76212806886b700ac09c84f528a90b7e16f82dd05b6279216fc98b05be25fa1a9c3630e7d0d1e1f591c9076e0482198c3c525c10c4e290859681d31c241ae40e381d2038a07bc0d501ed0c3e06a846f015612b48d880f68607474433d42ff8ec6582a17cc2732cc50b969ae85df26261494ab242d588f6469a165c019023d096e30586810f2a1a943be91d11836313430d861f18a247d4573413182620154648424387ca3412086c65d112501560868015065e0ccc64e80550896113c6548c67240631ec0d181790dd21b94198832f0892113489e8609196e1e4c4a64055991604346598015193a04c437486db06620cbc1998305048617a4149844f089244f402a911305d9090e1928331021a32cc6458243224a0962121c10d1966005464e83f1191608cc62f802b19160c941988333065e3c541198c5f0dd21b6c22486050bda1cfc225844d263e32a465b8637194908ce14a8678821b322c198832f064a0ccc086823322ae))) (q (ReplayFast.packedGroup 6 0x3a02108c039006a34cc0838059084200d40128757090635140b3c4ef0aaa534a083c0fb00b2108406f8039006a177c0838e7d1c763a741f8931b10e6112c75184ef101219742268ea8820f03ec22580590842037c01c80250bbe19d42d38de707fa21e48a28e0b1b06384c0a58483120503ee07d85df020e379c2ef8ddb00e2177c02c84210d7a059c44b91e91bbd059e3ab86750bbe00d401c821101be01642108167116e377c6ee8757029e48e20b3ce2d1cee39d4277855928662df444b88b7091602b428a410780e2016421080df007200d401287570b4e0ff443b8899020e059c16482c30d7a50cc6a242c99d1a3a2c71884ef0aaa120ca6942c3ab663a5a0b3cea31d2a38ec3028e9c820f016421085a7004a037c1fe8879228a01c401c8757020e4cc46fb81670296120c28d84ef1bf1059e7bc85551ee1041e02c84210b4e009406f83fd10ee226443c914500e219d42ef80390ba61d5c0b3807919d2041c15e40718bbe01642e98070857b382411ac45b1abd059e21f84211bee053c266851d09de120c2288f7081f701642ef85d301f6059c20c843e82cf174c02c80fb0b9610c43bb40fb80b211a402c80df007200d42ef85d305fa059c52781270032037c07d8597041600d433a833d023d059e02c85d30bbe0bf426d80df01f6165c1058755039619d401a820b0c5903ee02c85df0ba615dc0384059806a082c01c80df00b20b240b380fb0032177c2e9870b0ee61d4415e845108961524092806f149e05b44fa89810c3227da07dc5810f9603ea0b3c20b0592016406f8039006a059c3e5896b01f6165411a40fb82de03ec0b5c6030286051c09f8e3282cf0b2401c8167058605ac219842508f311246ba44338072177c6b942c38586059c16485cb0ba610cc21284491bda1c2c22686011bea096c6f9443385860b242e585df0ba61c2c224844d0c02379c6ef825b1bc90b0e21980df006a177c3ab85a71bf235046ed84e31bed015601a8055198d059e10582c905b2016406f8211007200d400c85cb0ba619d438582c302d61134224860112d61344262836102ce164423c94f10ea205bc1c0416b886605aa161c4330592016406f820b0bbe179411a82c31bed08d610580350b96174c33a823505da511422a845b0c010b0e4b584d10586120c6ed45e584160b2402c80df042200e401a85cb0ba6113422486010bca16440b745e592d6134426f8949058510ce16480590072082c01285cb0bbe174c33a870b0b4e10cc2f2861e846b172c2e9944d046a114c8d745e58aa21d5c0838079010a35642f28dc6820f10a41fe887910ee451444c8ce9020e35ec0a5937a820f041c03c8d8108b6353a30fc433059201642a88039006a00942ef87571a8a34cc69e84ef090610a4a6945e585da0aec179944d0f9e0d4c4b5443381be00d46a182c900b2154406f820b004a177c2d38e031bba10a41fe88771132020cad98ce91b4e382c03c80851c12357c8c18dcc859301642a880df007200d42ef85d30cea1d5c2d384330bca00d42e982c88bcb016401c80350bbe174c3ab85a70bca187c317844b1d1d18be2a8844b1ee642a40a5848328ea4a9230fc5e500b2037c2e9857721a9179602c855101be00e401a85df0ba619d43ab85a7086710cc74c8e371cf23a7c277848329a24a92219ce0d1afa3784702810789de052c25240598ba6041c02c843289c7052c24184ef07d510ce2358dfa80b3041c06f8039006a177c2e9867500b20b266a3807908b2358a02ccb091c0a351c6f08d7d1c1a016427785530949041e01c820b006a00942ef86750eae041c27182c908ae114ca498b090bca34f46ef808300f202142198da11ab2371c8c18de68bcb17946998d450c0b120c277855329a5179602c8079010a17942778553099917966e78d6105760bb216cc7230e3e25aa164c4e3020e117c10585df0ba619d438582c900de10a42288de51bbe1a9c2a98b1b0c3e2b5c1b082d905e6371a164c10708be084410580350b96174c33a870b16120b24a7f896b0bca0d842328bcb07222dca164c2c9289a1154176944489c7041c06f80350bbe174c27186050c43350c03c84551abd0b264b5836105911816a4994ff1bd64e1470444e3820e037c01a84b188b6350c20ec0791abd041e08380df08d637da083c10708d605aa192cd751a9e542c6c0416b807235da083c20b006a174c33a810708d64aecb89816b0e1653fc192896a820f177c08385a708d613bc23d8757029a376c1f5d45f25490c961b0862c820f11ac08342c985922dcc587839117950b261648619161a2dc41c88bc885932a6c556839115750b0e5fb8acb0c322fe2083c211041600d42ef85d30cea1d5c2d3832509064a9443c9145083a0b245658bf9020e18645fb83eb0c721f3416143eb8e3e082c01a85d30cea1c2c20b94f10eca0d4c1f5441d890601bc2288d411bf2052caa74417803212cc23c43eb88aa18b21b0c7cd06a50c962ef8dda85872c1c5b7839117890af62e585d329c1041e5658bf90c5e2fea06fc5d3057a0d8410583eb064a25ac20b872305861da401c80350b9619d416491d9265213b427180df083a18141948107039218b2219c5590d7a300a20bc449089a53fa192c5d307d60d843b680db006a19d470c841705af0b5c1928b1f0f3e2c721f5c36105860af410580350ba6) (q (ReplayFast.packedGroup 6 0x1d8c91448d7854e4ef246acd650002386a468c66110a922ce0a396492acd22b613f830b0ebe0ea2454c4292639223e14688408fcf01143f3488782663612437c6572c4648dc420486d9a2240da12fc4fb2c22043412f882b220921ae2af88770d7a4f9a434c4ef28a9218e22d80d890a709e497c47e78562197449b46ef84da0a9c32e932286e709cc95a425d8cfe2bdc2e7831a835706ac1b9845f04ba036230cd62d27ae21cc30c8c9e86e71bbc0d5cda303561f943f38037272a4e941b948418d66446241fd6cd18d90dce8ac8269006e01141f98d9d1b5a077441f8da722ba4ed46b683731b0920fe01b83f30ec6587c6c293bf1ada1e042d385b3080a10ec6d547e78fce1f923c0c65704e61e0240cd2b5246e582a3f4c84511fe44123f3cda108461f9c8ab8d9d0fd207346d647e9a2ae36748ae8d6d1b420a54185827303ba4bfc8a047e79b4e108c1f987e71b5a1d8c13d81cd0cae587c6ce8d8525d60a440ab8d6d090600bcafb84ad0b4e1de46d547e788460a548b193a51b3a00cc6b6931b10f620dc13992ff18d906ae0d58d528d171d8c145868a8fcb06ac3e647d189de0eaa113c2b1044d1a2e345846526bd1f3e676860c8f9b354c03f8d9e8f9707cc309c61328ed1f26aad88e48f8b57143b391d90a5113b615295d481770c6ca9280bb092e13b23dad38901691eb624185168f4f0dec57e479f89ea110c00792c2835706ac22f825d88b609720d5c45b03551e6e27785530a311e3e221961e83571e7c8ac878f1b3e36bc6d186bb0f3636ac33181aa8f3f117c3c78663032236823cdc271084e0e3a3c7c78f22b209a46cf8daf1b4636b435791631b3a0e7c44f8daa8f3300b418581fa8a6b00c429a479389de154c3e2478f9b3e31f46d78c791b4636b46d083f322c636744df826b00620e3427a8da722ba35b43c6c30b0f1304cc0fd4781ac1231b23bfd25500051de612882f303ce02dc8e18b148eef13bc2a994548ec3197427a836d0eb333b408647238e465b923aac27318d91d2e14a92ec8e93456c26794c28e8f0fd42fd4743892a530a388c4a102c6466231ec14f226110463b184110cdd13ae338875903f102ce27680b309d511d69e28d8484bb09746d7425584520b8c12a422d845a18f48d740b78e2a467a059c71108e9000e05b800301651ce61e18457235908de07b958e80d30fe40344231846208dc011473392d64554a42472ba90a46bc4b54725804e14dc02d471f9c2e08fc6e1471d80f23bb2199c72506651c5e84d813b1f591c26a758dac8e0f37e42118dec8e0737246f486ff80fe356a37dcdf1084637f237cd3cb22c2570237ac36d1f491bc61428dac8ddf117c0be46eb923e1cca374c0791a9d1b9613c82731cc11b7e0438da08db70644364467d8cfa367a36cc45f28891b3e6e484231b951b36015934c8d970edc1bb46c99bfa1b1603f8d648d33064446d90828d2301d4737468d85620a9c777467d80fa355a334c1911b8d199e1f2931481bb0374265464181d21f622bbc02d0aed138e14784e28c770534900463984da5a8a086c3f3021918463088a388c631e9c62a43e9804e0fa2317c02b07f911be1aa846e8c3f00ccae643618e060d82304c27725c918161398760835f04a40d74603804e5aba2f2c4ef271516fe2129412864700bc1914577851254aa2a3c0312941138e0138c5a8917009c9224469826e19f2209c1a70825106613c913487d30a3cb64433d8d22571a197c3f3249d0c9613f94ac863b320494d42498cae4f34910424584920c74122430591aa16fa175c3e905620a9c77540f78652457a055c349015603da16fc22d0c110b6e38a831a85a7003c0f941fb86da07740fd82db05a607cca96882e858703548e042118caa4f94945416b826605aa105d1470a3505ae01784e0820f0524b6740fb892a10b420040df8abe41ca06dc5d31a8d01c618280a129e101660c195dc80ab169c33a85df01be0164210810700aa03ec3b280db0072082c01a80190eae01c417982110aa2164c0b5816f05be39947158e6b2cde3932108c7d709b20cba038c10701f6016421080df0072082c01a80250bbe174c33a87570b4e0bf4038812702de4fe4318843f1a86112c69e83fd10f245146a284ef0a36120c69940718ba6172c02c80fb0bbe151c10887cd01be01c401c820b006a00643aa946f149d084620c860082cf30e44cf410780b2177c2e982fd020e03ec10585df0cea356403b80751b8e4fe46d041078b4e009402c842107fa21f43fc82eb029e037c01c8d7901be177c6ee85a7004a016421083fd10fa1fe40a482ea80e3037c2e98e050072174c6be81070bbe174c3ab85a700e237840a5848307d613bc706410781be00e401a85df0ba61d5c2d38e991c6e39e4241814d07d613bc0388e9e81f703ec02c842101be00e401285df0ba61d5c7028de11afa386424181671c1a01c6225807081f7016421080df007200942ef85d30eae169c07d81070422112c16183fd10e621e443f9145089a0bf42248325067a052c91c8d611bda3844219c0452b390cf67048d5f2a1637aa161c0fb020e112c06d85df0ba6113422494ff1bbe3794ad08dd8842303ec22585d30bbe041c07d80db006a084473b844d089253fc73d95a11ce1084608380fb00b2037c06d80350bbe174c2a3844929fe084474b8e9b2b42) (ReplayFast.packedGroup 6 0x6a04bc1990b9e024c205807d035601e403f84230c9a502c6a291a91a86154ca058d452352350c2778151014a34e40188c5d18c20424022860b07e6040c4cd8d4d0ebe077413994d308f6120423e80c926d20c1c8a085a70b5e032c41781f30476192c2f7947711021f7446887ed0da220ec04b8321063e091a065c04507e621fcaad87db0196519a326cd390062108c699848f1a86120c0a684570eee3512247cc63091d06660498079008a0fcc0cc8d391a6a34f428993dd1a65144e016864c8333102c2e7809300fa06ac03c807f008a182c1f986630d02108c69c8c6118ba34d4018827306da193469987e31a8613d409d88df0f9e21cc44a88b50cc2197c1fd848108fa1fb447e87eb1a8a144c0cc8d4c8fd7535ca1947e38126102c03e91a9035519360ee836d04e624d404887e28b9f024c205807d035601fc2e791690c9a054c22b8d711b66017c8b68dcf005a0064a4c92df084637340a6848312e221a2326c64d113e5262363c02d19bd193603f840b00fa06ac8b4804507e635c46d98d89005e24d427d966c8c873e9c4ae89608333157c0cc45cfa322024a06bc06701b1024e02286630d02024c06b8295274a018c33c867b0066049c2e78757063635dc6dc85a7058e182c185827318da2bdc41788350d8e1fec42f8905074e0ea43f5836b07960bbc17982a30c8601b457c81b10f6e0d3c1eb40d781ae03e66e5807b1b49035e049804507e645a407c8295274a1d2c9ac9415004a049c0a980d708ae36e402283f31aee193462c89ec8c9b3f0c32690d281f3024c07c889f1bb5205e7b19053005a035a07cc09300ce08941a88db922d235dc02280f908ae372c0a9805f00320a946fc84ef13de1ff40368171023d03e60178dcb04fe03e21a8c201211508968b492d902c2488c1348019004a35dc96f8db901f30c2c6e587891b1d024e03380d913be462c033809301f239cc9ee8ccf058e04c44ab801b1c8103e604989df01f20894a058db91bb637dc6fc85d1147e4aa40a784ef0eae11ec10596ce844b277c13c8db91bee363c4d9820386da5b3c46f87ee81f3024c4ef918b058e04c407c8ca10036376a07cc9ff13be01141f98db91bee35dc66f8d8e81af42948298f6319be3eba049c0931a81032e33080d68127277c0d3918b005637dc6dc814f0512016c3f780931aee040c065940b02a237e43a2899b1c01032e0a78d8f06da237a049c2890056053c02d87f5228a1fcc92a87ef10fe1fdc41b80670c16012c21082c7008a102c241830b019602d44c685a7001e023c04981f30476206c1a896bd044a03e45ab8415102e260c10149df80ce03648d484572316019c5018ccf091e277a501cd771b7232846fc828911ee123c6c749df92ae390248cc14d07a21d7c91c88ada8ba22b2326c4fb1269006e51f85d10876246400d8183030e441c08e89df0c99246651f85d127ba10ec0b794710809006e2e88b870876101400c801b12324bec3a881249403101420080190a4a51ba4abc3f31cba38c4711802d01220db40ee827312ad27fe01480271e9d27e609d8e4093ef0c6c38a876f0a590c9689f832493eb05e48ce473d8ede1da439e946e93e714dc09b8f2e93e30db4a5a49ef890622dc43a92a50b4e19dc3ab814d0a3527b6241867b0cf21d5c2d383ea93bf17f4b3d49dd89de515429c946693b708fc69c49d393a637ea478c33f11e23ff24ebc1ff0661274e6e5823f1b71273e241842528be4c6a4dec27f1aa926ee1368eee9373057c2509334936f13d46ca49b5829e35e20f7c43b03dd26ce2b48139047126c609c85688c9f1af458744c1894e130432744918922100a3b3c76726f126be94984cf262526b62a996de935700e491649a99a8634f40ca8d44934f0064a5b49a5a8f622024d0c65d2c09267e21d929291a313cc468499d8932489c498499b8b264ff24cbc091026602d2075c0ff031a03aa376c7b916cd170ea37851f00321022247c2c70262161c0aa941d0b8614ac24784970dd9264e093813b029a34d490e8d32932316041edc3db2d71263e1f2859324ed263618581490005262e2e8931e931351fc0b8854e930f040c24c9284930b009c9ee8d6e9307053ca36464f8c9e10524bfc5d1147e461c20046ed8ed251bc376897d804224624bdc15325d525e66e08d97012231b4a518ae292eb35942e88d6292e713bc6b048c19ba617446e84613861600b444b8895106221fc0f98613118125c62a9966c92df05846c493591b2d25b632b8277108125a609994e692cf09cc6e14963812236f46e181332c69258684c9163209d255e022895692bb02441b681dd12af24d43f1c7e3088a53e24a9c02d126925466da85b31bc525364118ae2929315840d542d3805a053413f830b05a609fc18592cc8e271c4ca614947805a4fea49ec45b1c1124d6099809103ba0db43ef8825220911c60b1803308e21c446e349318f864e4c8ff9590925f47e432b9589278124b66ab8c851aa924ae6ac81cd1aa924a622b8d60924f1d8c99b961a923f07346e1476182761d8248ec4231ab1242e485878a9237208c4218abc922b353c0008d70922700040c84903854e273a19fc3cf07a6375a0cdc33f0672066cb484605805a1812480d5012529239e32b88e384f623763b180372366101423d85a71f12143217fc28b05fd236e3b1878091b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d94149806f087e037c9a182bd00f215346b482790c9d0af60cc9163288a037c89280db05264d0c00d840b26ca10fc0378d4d0d7a115c6a285590579037e00d840b0332458ca229365087e01bc14982c701be01e42a6807904f22c3c58486bd0b2635a206fc19922c65114698819926ca458c00d840b087e01bc1498663002a34f46a38d4301be34cc1ca8d3506da13d409d81030c560c846a6462b87ca164c22b81d71a8a0dd42a98b98872b350c631815101360e546a686bd0ebe51bc60c439582a20f949fc82ef04960ae4080899a81bf0114241931b005e053443988790ff621fc8a280df1a9a0f9422b82ef072a3512309c13709d1151e2aa84ef063d13a613c8c06872b2774ab94367a3f656ca190c55f06590c7e241802f28a90c26136813b29fa5aa442d426189de05341d5425589c2362a101c203194108964ed8d468407318c0428c8e8333116c00d840b040651148b4819900de09546ae8203003651148b48199081601bc12a89d3087e095c3318db9044a35dc1398351029a26040a9830884ab526c12a892d1ac5095603f8dd11b6609546b84199840651148b483f322da054c1308199008a36e46bb851303fa0c82130c203288a45b40a99169063e0fcc022807f1b1236cc2898d70840709848b4820300360d9c205843f00de36e46ae8dfb1a82376c13a81dd0b6e123c8a08619073a2c3c605867518310d9e00d820304c245a48d4840b00de0b1c1b38d551a62153413a8d5f1ab2053c2474367881610fc03780791a72351c69e854704e607742db83e5228218645878c0b179619d41ca8c1884c3006c2058203087e098414a94150cf219eca03870b0ee617a41f293f90dce0bbc96982b504b20d94195836708ae12ec27445479a8e350c69e8d4d10d64c92130c01b0816080c03782610a8e1c8c6a042618036102c101806f058e098403c82791aaa353c2a68d590292123a15ec5871805098669c8d331a8e095469e4203857a00ec98b82612352127408192a71a8209e46c781371b7235741018df684c3006c15e93050b4e115c01d93170cc646a49b6849d02061084953826100f209e44d98d551abe25d46b08d5126ee5b3c01485530fee042c1968837054635a4b5f81f684c3040c01d849d254e46a469c840b1a8a34c46a38d431a6a4ddc2a9827303ba264c1b6817f065a4abc1308d4d10460a8c95688c3045a315a15ed31700360af43098d4104f237ec4ff83f31b7235746bb830b03ba01142898d8f2aa637dc95585770fee18aca5246139a8209e43218d5c857b4c5c00d82bd084e250215ec01b262e0af403c8d551a9e358c13c873d020e115caa987f70fe235846af8837112e1b4215ec01b262e0b1c0988d391a624c5c1f9804518c6351c699827303ba144c309802d1a6a115caa98d451a8613bc2a99433029a0af43308d4d105e20d443f87db228a519c04685190a2e129c3ab847b0cee50b43c193f08e4709e4321cd77029236e46fd81dd0c851b46a19866183ba09cc185802d107d151e7118ef91e223b7c75982790292151a32fc15513ee272a321c30b005a016c2bb87f70fde20dc43f87ca8b5f055496f42558b6e09522a3c425091f16dc36643e79eb2190c0168960864341347ab85131f490c261f9840b008a0c8403f83e7091e109c2a385af1f2e0c247d145479eaa3cb47a5836d15e64c92247cf5d210216bc7d543e79eb2190c017907c86430fcc40b8321211e3d5c7d28425091d0c861f98817064210946428f9b091e3d3a190cdbf1ee60c847e3432d8ebe541c15ec55f0d7a119a0bec23f04fe0c2c2a3401b88b6006a04bc0851a79006e04b91630036182ca2293650cbe357204bc3e7012e4e9414a86790b4e00cc3a5845b003605f448e8d551ab2353c12ac1dd04e659c204bc86307ce006c340845b012e1d2c9ac9169282a054c6ae891d057a35446ac820b82d6353a04bc01b08b635540be80970da228fc3ab845708b61a0415e8d311ac2053cb6791470f35025e10583e7058e04c436892ed0ba228fc04b832d1a260954391420b82fa0f9c22d801b0d021e2433092ed147e09a43ab85d1057a34c46a88d550e7a26cc27a80292552016c23d820a8cc3116c330478988b6006c36892ed280a09a439ecd311aa23554ad18d4f03ba00a402d912b01951b461f3817d08b6006c330c60b0cbf24742e7cd310096356204bc155012e25f4a3743e78b9e013c00d840b02fa1f94043845b1aad05f600d845b1ab9013e027817d07ce021c6a045cf8b9e45a431245cf8036173c312967702a6115c02f916d0032009496f8d5d293624746a7865f1de21934779465f84023584326c14d0f25192e6b880851a65173e00d845b063d16be289896102d6412a270c27f061600b43c4448f82d6144c830447d8f4628ba190c26b0f310c7e6ab8247937a091c6aa802d1a9d066676f8eb3137600b40cc424783fa35543c68d4e83333b7c7778ec10f1a3aca065c36d11fe52d2064c0870355025e0aa873d0ced006e00d916300ce222ca2240938216363a00dc04507e6102c049807d0356173c00d9169052a4e943a59359282a19e433d8025024e054c2d3875708ae025c6b98db50a26362a04bc42307fa025c6c98d7b09c2380a04bc879228a21cc891879b1b22522c6bc401b8332173c049840b00fa06ac03c80970cc634f46318015091e) (q (ReplayFast.packedGroup 6 0x36c69e897d08523492316c0791ac2357c6a78d5909de1c72311c4211bf2096c6ff44b38056376a1bfd4f10b9610fc2c391d9265212cc0e484e685af0e0429182d70f760dfa19cc76906f60ce4438437f8dda0dfc46f461584f23a822d0d44d0bd915b64d48d4a8a43157c2ac90ae88fb28ac23e89e489731af43558e1686730ce4038404d809a28aa23bd1630cf60a4ca2244738f221e2c19386d50e7d0ee62e986768037116c00d439f80ae26ca1c7c14913690e36305872a8693182c399433184ee206216cc27105b10af613582bc81c70064071405180a212e20e2c27710dd03760e280dc864309ac1c641fb84da07ea187c6810a41096e298825a85b31a8c1c742bd8d520e7a15dc6a12bbd06be13981ae85730fc48e942b584ee1cb2116c349061d0136393804c817b1f0405e41a584ee1682072c22d1bd5037e07281a48037006c22980df0dfe53a4118422d8e0e2d5c69f81e584f21d1206fc6ff22c6114c00d89610dfe458c37f82930cf2037c15a801b08a6255c3e383610dfe0a4c9b2876500aa08b422d81e4856b1bfc14982b505760bba15ac01b08a608c63c48de881bf1bfc8b1845b0036114c37f80df26ca0c820f2c6631392263421f895d05b21cac4b594f1065207944e1823081bf116c22b801b08a60c8437f82930cf2037c2298957077250dc15a822d845a0b9c34d42b588a6006c4ab80df0dfe26344ae843f05260d8415a872a81bf1bfc8b1801b08a6258406f91250dfd07fe36b86e10ee5037e22b86ff08a6006c06f845b0c9d037e00d845312ae1bfc4c685df087e037c15e91ab045a0cc422d81ff0a4611ca0ffc45312ae1bfc4c685df087e0af48d5867503fe0ae417741ff88b61bfc8b181fe8663165c17d8bc71802300c60286150f6e434215ed34f12ad07fe22986ff041219d400d943710e211dc49a87bb1281037e229862d045a1bfc104801b12ae46ac2ef9163131a116c4ae843f0cea177406f85870ee61d4449a89410c460e141c88b9081bf255c316867501be0af4a1b40df8dfe092c229822d03fe093c00d85df22c6116c21f86631392255c02a869b05720cc406f8104866315b419881d68c5b1bfc8b1845b12ae19d431649c9802a342215ac2b505d9193e8b1832087730cd41de83b90c9d270e04e934493770f443d84477a18e3a2403c8f0a81c711dc071498d88424a4c03749578dfe458c00d845312ae258622d832092af2c4437f44bb86a6255a071c0e309752576742804b21410bee17d895d12c247ac812498193ea4ce476747b398621ecc619497d805e00ac6994473a6ba036217dc2fb08e640b24b0c55d0aaa408a4aec5651a22156481749578e0a0bca2a3cddb1bf237dc2a38d768ab718c470040e181c2156cb1740b9817238023cecc3518661e745e9494186fe2f2a49acb0115e20df457e492d8032576a3d9c79718691ec65c98b6707122faa3d5c9eb13d21e5c4f345678ace1eac61b87b717ad1bb65c486ed16f91eae3d987b10f562f52482c9fb1d72278247fc1d11386076247ec02b2b35014e01c809b00a62d7a46fc3851725234622a944486ff0e441bf8b588da33a3c36890a8875b27241d68b8a8f4b1e946a348a7914e3a2c0a68e30914f053c0a48f6e9143466c4fc8e8a90db1eec8ba8c310f462f4a318cd151a990b365f782cd189e18c43d58bf090a322344388058907f0a4c2ee8209233e0bca17dc2fb10d91bfe37f801b08a637a23c6d1691aed0c962db83248dff114c00d8db708a61e34428801b107e372422d86fe907f115ca0a845b0bc60a5433d819d1bda36346ad817f107d21f66e3886b806e4e72434c47b085a46ca431c1ab00fa356a42dcd711b3e1d4c6c448518f1a006c229845b08ae37ac6ad8ded00fe01f427785531b9206ac14a931726b245a46ec8127094a35d241fcd8d04e60dec45048359bc236540b58d7c8f9b37340a68d708b7f37346b88d891aae16fc6e7467d8cfa021c3e64823828e05346b648179b8e10a46e847eb8066055c02e47e5829a0c7a3f1c5612ca51f763ab954e8f1b114c3c6801b1bd11f6eb7b86768f970464004806c8f4b02146e84799829a51b23c6c45308b61e323c9c0851b911e3600d8789a30234fa192c32525491d2e0d191c88e470c2c09f89c08e3b4a9445d87ac8da34354873874521b90fae24183ea81bf037c685464fa35e1a6a2dfc09110a10c861908f03210d0c861908e2100fe399a190c0850e39037e665807919b9006e22d80df0036458c06c401b81be006c06c83210b7e190e07c8d5c8b7f006c06f80d90642102c9d28295006600dc33c867b00de10fc385831b1aee229c6dc4321881606ac043807d0cfa35546b193a5052a00cc01b86791a9e35642d3932510f620dc3aa43098512123a0ccc36d0611037e22d8321283e06648b19445064244942d3801b08164d9403780df1bb616fc317887d0ff22c443b48ca11aee01c4315c2790e4916fe0cc9163288a0c8414982bd162244949a1801b08164d9421f806f01be507c74a8ccf10e21da471880711c820db40998b9b13a2115c291943717321e945d0407180e216ba190c3210332458ca22801b08164d9403780df1bb6012c21f8293005635746fb8279029e016c2df8b0e872b37dc4298d76864306648b180df1a810af615c83d905dd037e22d819922c6006c2059445058e) (ReplayFast.packedGroup 6 0x37fc00a801b042a08dc6ea801b282a352c00a81eb003609e406591a91b01032e0ee8cb9020e1fdc424858701960c746cc4237802a085411b82c98036375211bc559003650546a5801b1b8609e4149888b1c2e1af42c38b1a842b006c11b8de50716426c10a8e6f2cee45a47d6871705923d7a1c5c5590716352c704916926b20a542778d81024e12921c5c2151c110b261b6910b28b651b211bc01b1bca08dc84d905103ca458c7374237846e352c8ab8dc2846f07947044015802a37e400a82c9071611dc356877d0d1a1e5400d83d108fa54c411b8bec88fb2d44b348b4088ef00541648dca871700541c043178cba0c5c89d4015802a358403f82c91b9e00561c587950cc6005400f847d08ee01fc9119169003216bc12344778592355c16487950cc6005400f84770d56124c6d9447d88ee1aac2ac838b0f2a198c00a801f08fa01fc8b484b307e213a4100854189de26fa274c77d1dc254540ca893289673bec76e89191d6111f61648d5708ee1aac1c587950cc6005400f82c908fa124e32e82b112020dca23ec559209e412c1f891691e961d7c32e848328a111de164801b1ace006c03f8dd487b330d4b348bd2872330d48e8959287175114164c2c9282a4d648b48295024e0e2c6ed8df91bee35dc277855509490e2e164879500360a54181935902a6049c8b49415058e04c400f839107e20e2c7088d931c0635ec27a90ce87171e5400d829506064d640939169282a0b1c098801f0ab20e2c2ac8295078b38246c0839989de12921c8c5211bbe37941c5c6ab0efa30d459781cb05e62fb4a79839117190dfe2ac8dc30d561df461a8339965e072c5f682d70732314a164c339059235021acc3152a4a0d5c3dd42c986720b241ac8d4500361e541638131003e352c1ca877d0d5615643ca8d330b0e0c2c61a890b16f90d6619c8795058e04c400f8d3886730b243ca82c70262007c19c83591b7237e400d8795058e04c400f838b1e261df42c383951d660c2c0a483c51d82564c8e8837e878b006c20c8f1287171e541638131003e0e041c583958b0e26721c5cd77070b0a2408387f710924ad21bfc15506fd0e0600d8dfe86ff27dc4e643678616041c88d811486b3376c19cc2c9231e006c3ca82c70262007c2ac83390d561df41ac80790b0e267461a879126120f24965873c86b309a4181956a8673006c6e1801b1ace161c4ce82891b020c2c0a488f71b3205544fb89c686331e2c8e89150862f540434942d7965e0bcc16b8bec862310a41b388a885db00a4144859a85930b246a082c91bf237dc1648ddb0f2a0b1c098801f042a36e2164c2c91a7a350c6a284ef07e21e541638131003e34e400d8d3104b6352a16bc39106b22e32164c795058e04c400f80791aaa35646b082151abd096e0ee865d056209cc961421585121d12104c01b08e61e7426884db080504063cb8b2c803f458c00f40cf986a2a142a08c20819b2e9c1c28b7c813b02744d18af7070e2bfa04ec09d07360e2c5ac409d93b20e144e5409996561e8c58140598f7621b402c87b90f52314202cc86d0f762fb43d08be880ab293c23e401f803e5112028c15f0b0e2d54081831111fd007e00d847723a20164028805500360164149855b013219e401c876f0ed20a4c25d833929e2033c0af8fcd013a124c00f80cc819f0bcc10482d681333284049cc6300f231aa02ac29300aa19e2038c279165d015600d847700b201449f6855b0ede1da414991d100aa172c25d883f06720b5c1ef85e7013201c406d8e931d1a333c04940718ed2033c6508070819f376c2d3876f003637ec4f98623018b09e4366409980360a4c02c80550b960f7c2f385a727da12e404c80db1a7a10a44be83fd10ee22648f48d4481331dbc3b4801b00f231ac6b38d611ac6024e1bf825a80b30a4c2e9825126ae500cb6382ed25e2033a028c2930bd611dc028855b0036474404982f5295201646ed88a107e202642598d8f09d23c3c78686371e250166998805881270a4c00d91d105e60bbc12582a302060b1499392c52952154402c809301333a4c7478e8d1c820db4352877d177d016625c83951a7a016444a84670852351a02cc3950ad90146149805108ee006c08083df07b20d848e182150496156c17a809900b221448d186d30ee5026604c8ddb018a0b2474982b11c450b266c78df708d237fa080c47700360a4c02882ef05e646ac125824f0546156c16283bf078a0314092801900420c6410d40c58132350404c8ddb1bf6363c06281390ded03161f88df71bfe151c9bb86a50cba18448f64099818a34f46a18d471a6602646a540c580f2359c6af8d631a9e356404cc42929d901462ef85dd052611dc00d838105ea1dcc2ad82c9295218b402882ed0546193a028c6dd07b2092c18b888d0202026406281c100a21172316d3310c590b2623b85dd07021dcc36e801b052601541ec83df05ea172c18c869b0592179e2f3910926891a6e0938a4f0246214449643818bbe0a4c00d82f305de092cabf820905460b141df83c50ab60e0409382c92952040c0eb85510c5a193e6a080938966024a316c5df09720e5406d8d3d0852119c2b68894872b01e46b38d5f1ab211a46a842c98036177c2ad85dd0eae18b46ed897d072a036c31182c8872b376c2ad83950c4609e4368462d8bbe169c99884b90c5a))) (q (ReplayFast.packedGroup 6 0x30d2065c5590f2a0c643be80ca86330bf46d74317802a065c00d86ab062e375435585590632118c6a58e09274a4ecc0198d808633396c81a8295274a018c019812707323d1a18bc6ab1bc90bf603e8d66832f00540cb808303ef11540d54197802a068206ac79506060d6457a40cb986a0f6498491d1174e0e0c61940718106354a00ac0711bf201c400a80d52cee351400a80cb01aa234c00d938725ba01c404287950786055484e8f5b0d56052451785872b2628543b487a90d96279206ac07101aa065c6a2916922c606666c98d7b09c236f20cbc0711b9e01c406580d5282a351206ac071003602146ef8e110d56373c6c9827908320db46de829315fe0dec33d40cb80e237e400a80d52cee01c46ef80cb1d2e59dc00d8ea108aa1c1ca7688d31c69032e00a80711bbe380c06584550056053c38382790bae50ba06ac0710036035485390e121a63f1462c875f0276065c746916922c63dc48318483261e55dc28d4197a1a6006c23490e081ab01c400d80d5032e0f440fb81991d2e3f3c8b491631ef641b4099830b04d6240a0ccc0d503ee0a9c0cc8d9283ef0f4475090ed1fb645a48b1855f0ebe04ec27a8f7f20e222b428c41978036005403880d51c221aac0cb90951d2e3f3c8b18295274a41b400b836d04e6548c9244197803601c406a81971c221aac2af875f03ed0b0e14a84a483ef006c708865d1a8a45a48b18dbd04e607dc7d4813b09ea0db43e741f7a2c64d6414a8b1b165a072c1bd8b0305e62bfca79837d15ed065e85c8521215e3ecc3af84f50276146488b88b481ab015c93e8ddf01aa00ac1f882790cba016c3f7880926ee380a06ac05721da3f6c2af875f0c2a56b2065c01b1c2101c606580710d5a1df43ca801b07a2035207bd1d1064e26ec9e1867681ab0b1c153847d2a622fb407b80d481c70a9c18b40d5858e0a9c8cb8b5081131ab432e82a72676158a038c0711b96035403881f7002a01c400d80d50f2a032c3be80e325ba1154161888b05fa022206ac0710196005406a907b21160fc418c8e692cee45a40cb431980e2035483d83f12116032c0c7c02b0c6d03560c780e300e2032c3be80150f2a006c6ed80d50586222c32e83192cee39fc74588d32ab61d7c45396da86330fc418c833918b213ec7e143398cba20542238849228a51b47e1930f20c10c66093935911410b0e21f806f18364c24b3491d10ba9063e22a801481c701c40c780e31b9607dea0a8d4081c7005406580710112063c22a83f10efa1e5400d802b03ee421c32e827905860554a34818511a64e1c01080e31eae0f0c0a4805b142225dc48887ee858709e432e8fa50dea13ec16141f7802a4b7403880cb0d4a1df43ca81f711160bf617e84191b1d0bf613c865d20b63e6c27d836d058704dc3ac41f784f2006c331843f00de07dc14985f3063210647e3815511a65b9c4fe41f786062c4a0c7c08900e2032c00a80d5031d065e7d28f5706860c020c7cdf71a8259dc8b4834328da03960ca88b481ab01c404482790e8a37da044cddb00e3032c3be801b0ab21aac03880890b0e02a2044c07101961aac00a8795003602243c893092cd247441938455010a03548b49163062a26ea06ac6ab058226a444a91e881531e541e883d88113022403880cb002a1df42ac86ab186a11540d38085015245a48b180d50846306c26e84db099e130c21f895f18a2307c612860b06aa0b0c23740d59bd635d448c8db6815315641608d432a2a065ca19408980e200543ca801b05fa02243c89531031e02140398d3d002e488a044c2fd2b2e032a038c0cb0d5600543ca801b00e207dc018808901520354acb40a98112032c35585590efa1e5400d956b2cd24744a98838105e21c142c38566811301c40fb803101961aac00a87950036022405480d588aa1b3c8f488971a3e0e02054c08903ee032c00a86ab0efa37341c5875f1a76314cb3b837b1b120db45df408983ee01c40f580cb0d5600543ca801b01124c24b34878b23a254c41c082f108aa0bbca038645052a03942ea4089802a01c40fb8031062207ac06586ab0ab21df403381a7186a02a40448805122e03549ac82950671035635585590efa350c4d4875f116a24cc4d687bf0f7a12041e687308153156461a805704f2115407291e91836225c26e84db099e130c3f8895f18a2307c612805b015203542fa40e58f2a108c07241f79b8e0bf403880cb0d5615643be80150f2a006ca0a8d3d0cba09d401484551bb255ac98496692a620e049c382f10b4e362c11d81f729f620ba17ec0cb002a377417e83f306ff11546ec42fd89de197435585590efa0dc4a3c88c311e611542a1918d298901c600d807105fa36cc3ca8d3926b20a54181837e85fb01c406586ab0efa00543ca801b22c634ec8b18293111634f46a3842906060bf460d4381a3a219da038c01500360e0423b80711b660fc4643858723520c746b789631b0d0e461818b2e80e3006c06580710efa156435587950b0e30d41c893091b120db45d34477870211dc0f28dba88ef01c40658015071737344c1914511361154367942e80e3032c355877d0f2a006c03843818036032c3be86ab0f2a36d46e3807185260c0c038421588aa1b3a065c3810196005400d8215020e59dc8b482379b3213846c04215810a370c8b18d4a820f02146a540cb8036) (q (ReplayFast.packedGroup 6 0x1aac3ca81c718a20fdc00d866317da0d3c0f28c45045a3134a26910905e108b637985990c1e0c120f2c6ab0efa19d416b41c7a3560d84179867503e101363ca801b009a59a41818473052609720d4c5df2b09013662980650f2a26bc05582cd07be072c026839d171a56149a592a9062902ae1fb890709be13442628b8d12be307c61286fd0155065e3ca8c352cd247440d4409988e6241c26f84d1098a2e344af8c1f045a309202ac0650036026402a410180ca17443ca801b03fe2e1c21d84d10c92194c22a82de81ef28fc0324099aaaa4c5c44586e5032d015607b85590f2a006c04c810123a207942c3867500361e548e88065262e07fc08881f11c2e01540e382e908aa0acc30385ec80ab07c498b801b05920b8c884841b260a133c204801700e606140e180548593168417841f189a2136c20041e58cea0a4c3ca8c2903ca241c8d58b7d15ae07c46e141e598620164174953b15ae1f845be41018ab203dc032801b0202161c0f2425d8f2a006c12e41e580ca156407b8099052609a498b81e484bb0b343c895310689079600d819682031e5404e96690f660d4c2ed8676813b1e540f2409984ba161c032801b262e17ac3728679262e04043ca85db0976471404c8751039654ec04e425d80ca006c98b85eb0dca2c6a080c7950cfe177c2ed84bb0dca2cac080839083cb1e740d4c4730acd03de032931700361af470b85d101ee09a408881a9280a28fc6a581e5197205542e1831c83cb36040d8cd9909f627c20d4c01b00ca03dc98b82690526065e6a58e091b86053c4c180292b550446b7d8d4a81ef019400d86bd25da385a066c0790e7902a68e88a3e81331e5404c839080cb1e5400d801500ca033406580a921c2409484686ad07aa04441f680f702b627948ae813f1ee103de00d90e11f8a0a9c1b680f68223409417d8597071502a606580cd00ca00543ca80a902220fb419f81970d5606a40ad95f113ca04fc0438f5a835302a404381110f2a005406680a90aca065c355838b067e0fb4032801b1f5241fc096836d13ca01f45c985231de60f0c16684db08aa1b3c5e5419781520334032801b010e4272088c0a90aca033403280150f2a006c2cb8e110d560e2a07bcb932a3a2d02066c0cb019a0a54032801b0152509c14a94191c22458c6c98d7b035e36f2066c065002a1e5400d82fb0b2e032c0548df9052a1e5407b87eb1c221aac1e98bd3019a30cc3af8e02819b2c6c8e180cd076e1d448e28a7e81ef1d3414a8ddf1c0603dc09781411e6503de9bb84a51af5032e0328df900ca065c6a240a9802a36a4032c0150f2a006c05481a90196019408883ed067e06c40ad935d284e45744fb81e50efa03dc82687231ead079683487231eed06c63ca833f0aba006c0d88269052e07943be80f71f4a1bd409681752cce246c46141e5a1263f2c83484e122ba3dda0d8c55d0f2a006c18194191bfe1df45f686ad1f4a1ca47ab411180ca005402740f78f2a1ab45f68791261203da032c0cb0352157405480150f2a006c1e98111052a50646ff877d00ca0004031815b08aa3da43948fba80cb006c14a8303283206c40ad92eb00ca27dc08f81a3239227ac582839b16d906c600d925d130206740f281b0822302a400a801b1bfe04441e241f78d962efa0f2c3032da625da0d8c981033a06c4b348a70836326040ce8a8a819706a42ae80a9002a1e5400d859707a6032c1c583ed03621d7c5eb91d1247e2f620d8d0d90d5a422a065c1b1035202a400a87950b2e157400d81e5052a07dc86c877d0196455c139906083ef0a543ca801b06060fc41e9855d09de051c3af946d116a22440fb877d07b230ec2a2880903fe05e43418687185e2d1c88884551ab907de3af83d30036455c9d29069006609cc7bb830b116507960d881a9015237dc0f283f1028e1d7cb8441e5803643640f28e92836302a46ed41a9802a02a46d240cb86062c7a054c0cb010e00540d5845503621df400a81a901961b0c2ac8795003602a42cb83d1058e0fb45f693092a62152cae48b9316820aa4a9941b1802a006c6d741a98196005406ac2c7009d032e00a879500360354065804f03520b243be83ed067e2fb43c8930923a20c0c193867727860d620d4c1f70036401c1e68eca81970ce406a80cb0ab2005400d81a903620a54a0c806302b611540d5825d0efa00046ba87291b1909762ac829500c64e94012941922ae259c6c08dc316360c44185852304ba385a0d8c015032e06a40d88001062f115469f41a981aa032c00a879500360f1414a941906060c643be846f07a60c5c5f6817502f2477c4af81a9145e056c6a8446f9aa60f368b184931b390f1600a80d886b30f4c3d8433981aa032c0cb80150f2a006c6f2877d06b239947fd833907da0cfc5f693090a9629dcae481751f450d6600d8015032e032c06a83391a7a0a54b698062862f2a4c3a58bec81ab032c0cb801b0d5637543558559003606c414a941900c65b4c14a91570d5636046e18967061603520d8c01b1a95032e0cb8559002a1e5400d8597062e032c19c835903ee06c46ea438b87da0cfc5e943598ab21e540fb81b10ab2352c14a93a500c600cc09383c4867315643ca83391ff642143be833f07b10ce62ac8795067237940d8c77d186a0f643c883c903622a1219cc795202a393c3be82950606) (ReplayFast.packedGroup 6 0x1cdcb6595c4853b57c4498425d80fe07da04dc09b135508b605a9607074d07de0c881f70c85082632a86f884075324295847b0eae07feb1e93ca83ef02b40c89235288907a63e285c70bf21922056c099015a07a46f140f3834e0294081895901e60d5440f86ea83d31b6c056c09903d237740f480ad01321b7c05681e901720264a4d81f1acee0a143c78d8a83d307a40c8820083d30fc405686bb009a13bc9e488e506c502b604c8ddb03220d440c886430322357405c80ad006a01340c883f109de195c13893c1054a1ff4961800b00da05fc90381fc83cb18ec45d931a815b013427780ad1b7107060a683ea815b16ec01883f1015905de3ec83bd0fa5032632b940c817302e404c8085017e34f205cc099017e376a04cc1e50172026406481c902ed03260e081b70382079405c804d0132385436081e922d203220f4c6c5010e06acb3b8e071be238546bf8d97084e02444a6834a83cb02e404c84550d89074e217939d092a105c24a85850ece0ccc29741cb8fae4c341e481d28383026405c8177810a352205cc0b9013205dc0e081c9a2de03220e0c1770172026402680c90d7645b409381530352154c27781bf0392164c2d381c0839337d46cd81c787e6587a0e0c94527a106fe8ad94c308f610841d541a99bd615f46c841979ac616cc6aa41778132115433e80b922de02e422a820122da0a140a980fd8f1e07f206ed68b05aa249a05cc04f01720264026859301ba03f421d80851a720a0c080c2a1161103f606e86bb04ae02141128d39050603f206ec03d11a203742ec931081bb0374aa9849515de169c35d80851a7e34d41f9968e81ef50cc92c879a81bb164c35d80dd0842021469f8d4307e659e206ec6bb010a34fc3d28d43084e154c60140999bfa026407b80dd020245bc02681971bd237dc0bb86570f91065e06e8101050a01346fb878d0ec613bc0a6842d0c2d05de1b18df68203350406e8101050a01344dc8d7702920a744d181551b1e4684832410191a201346fb84ef1bd20fcca1286251bfd03f61508a9e81bb026406e80f78d6a37ea06ecda5009e01348ac826901ee1d0c24a915d0b4e4fd42e680dc81ef45641348df70cae486206ece011942161419e8ce30a4e20a43ab963a8133026463893f5013102b632b960f10290266468804f01320a7c05c40998876557421d804f009a51140bb80b90406164c04c849529b6100c94285c5002e1f1422d9379037e07240398a4525a902666bb94450132116c6a08de91bee02b46ff40cfa5f64a12056c4ef287e1fbc955409985060a1c72e404d9b9e37e403f80991c1e37e403f804d0d7601546b0916f22d259dc7018d7b1b260244571924106c502a60138d7a814742dc2d99054813b03745ee40999bbe06446b0405988f64ffa02ac0851a8901366fc80871b5100fe05a93890a35008e03287950036013402a802323a2016401f809d020e51143be8101280a1dbc291851f0c9628bc9898c1f015a0c6c5c6403f80ca016400d87950046474402a804d007d0166026802300b2028c3ca80650046016404e804d0f4a1df400d91d100aa26bc12b8ae70132314430e86290c6631346228c1b085a53fa04cc77d0f2a02640f8840b29fe5682051c065013a071a02cc01b0f2a008c8e88055009a156403280a3006e45648b686750812456c26a805907da070425f80ce8147006c2ac8055032e1df40268106813b1d2433a91588047019451f8022807f156461a877d113e041a011c055009a15640328795003602743be8197015200dc8b691f10046165c189954d273a530c24681ab067e57645f285f12b71008e3ca806522da47c48ac8269006e458c00d866322de45a40a98209059a1e44984878b066e0cd419386770dc607a418a80a3004600fc4dd83ad12862fac3af83e68153013c00d81970b0e006c0cb80650f2a26bc054825701ee59a46298ae70ebe03d207bd4450f4a1e5400d82cd0f220e0419a8455260e02ac18785f117ca1ebc62540ab8f2634fa054c4730156314a04ec055009a15640328795003602a41f6804f013a00dc2cb939d0356021c6ea40a98ab2013402a80650f2a006c0e3803722de458c8b6812701fa47c412b80a9059a1e449849531066a0c9c33b81a9260e072c22a81e5071a108407b8559213613bc19641e59376427a0e5c2cd261211744dd842d12d6427a07ec795032e02743bd81c10f66033c07e84c90805071e00d8107820e375207bc71f154d02a626884db23650156026801b0d861aac6ea404d8ab201943ca801b009a015405481cb038e30d43be80f6838f0194026801b038d072eaaa8596838f1aac07b4055809a15640328795003601540e3877d032e165c4d781cb23a21da42918a2f03ca54ec5c6838703ed079600d879523a201945f681e5072219d407d83d3035507961cb8bec839719ec14a80d908aa00041da81aa838f0134032801b01ef4c5c8d24055803612e2026c55900ca1e5400d80550efa1aac02685d1015230d407b81c7280a1dbc291851f145e170c989837b06362efc1c38b8c838f03dc00d879500ca02a42e889af170e10ec244849b09a21c3432992ed06361d441748b8d177e0df45f6404d80aa1aac3be85590036065c2c380550efa1aac00d87950ab2065c02691d100ca07fc4d781c7039654ec5178b8d070e0bd45df41c78efa)))) (q (q (ReplayFast.packedGroup 6 0xf9e1c68d8487c70f8c03e8d55032e236c6a743e39b5636746b687630b661e021efc2fd262e36bc70d83d9a76e0f461c68d98879b03a422981108793009ca278d7e878b35243598d4687570d8c6a440e981d200dc98b939522b2017c1348127078a1c2432a86a10756354c3b1856111ba108418743ab80fa0eac6ce43c5a76e45a41e186a108a206fe1de855326ee06fc2d383c5243623ac4769145113a219a1e2c9791afd0f0e6cb83a91b810ef6707878f1b250ede6bd8d6d29c635fa1a4c3731b7d0cb6014828d2e32223a12ec9f504b9090632a82b104ee0774961800d25b503a69cd80e900f2353c01396d11aca0cb435384651ac611444b98240865b01e419684511ac10cb603c8d4f08be03642a984ef085a4a4c6aa830b05da0a24318914907ca164c3ab864116f90906281838f10b209e423d872e81d34e6c69980e91a9209043b186a1029a1e6c109c8bd11da0d8a074d39b1a66053469880e90d4e11942288d471a8a10bc42c821309de11ec69c851704e60eda074c241273634cc698845f01b21a042a984ef085a4a4c69c830b077a351c1968d4d07ca164c5be80e929e60d24178432d89de154c0a6875f0f320cb43be88bd116a23e446488910f7a151430d806b0d290ef6976826912fe0edeabb92b4875b0ea469c439b9aca01e46a442ffa2e6475208eccff246e0bfa07fc65d25a2598c151836900e6007409240cf8efe2112059c59307ca136421d873725aa1e1c3c180cf0b8a02cc07f8105220e17f49f140cf87ca4b543c187870e6e10ec2c984d9023a192407f85f7019d0e463b1814d05160c3a1bec45f01b10ab61c888d884430df4110839b075a59dc6c583b72cee0ab21d6c37d04420e6c1d68d8b071a0ede6f19163075236d21d6cd5912f6054c6da93591bc60eae3b1833087370e6c22f837f80020dfa1d4c4f50cba4c3c1398849088620520b4c295274a018c01981688443117c6f2801b1bc60884156c38d1b15088622f837d071637941cd81a70036378c6ac897b1b6a1d8c1d6895108ae377c1d5876304ee0774016830b029a1e6c45e88ed106e2124430836303e6588c1d486b704420ab4a2443ad92f636d43c083aba2d235ca1cdcd59072f01f46d0439186da22fa1c6c27b0f1d0e2e22d8de486fb34f41be8db523c600a41c58de508aa376422c83f30c6e377a1c5c45b23c50e1e2bd873725720f6c08243818eae199a1becd3d08be020c03c8da11ab209e41be8d730072116c6f283811bc60a4c4458de108aa01bc21f8dd909f2449a1c0c2790f1e234c6c5437d84f24aac22a87ef1bb20fcc22d8de5192a57ba109c251042603a464d43598ec616ec9e5835910f61114ae943618f2a01321acd45f27950d569e487ef2a350d462a987d0869f1d8c124434ba2b209a430b434589f605fc3e54339854e3c9219ad12b2555038e3be80e2841b08fc1064313884a14d2188c42329d90c3e20884452a0e119a182d4cf25490bee0a5875b2556122c3fa84452dd10ba63be8a2e85c71974153879f133109862a9826085bf154c2778423063d0b561b6927a859b02444cc428180520a0402d417787e613bc1b894791102230c20786890a8504562a984ef0fc904060bb8ad881e7109498d92f52a150386777817f1f4902b64019494809b02646e98099009a02b4079811502020384164d15d006e4ed49ce94ab2a9a06ac21095b910b61acc413889b2c010386080804d022a02b4079809901c20a7622a867c81c303848b6812703563734aec84ef07e60a746e8843b236611ec97b82a1a79222d214ec3f309de1acc2139601037e0eac44b85a7125d045604c8669013203cc33e907b0322190a079c0ad013201340798115006e0b5a08acdcb022a10b48d9845508f64e6c281916d0f9a054c2df41159b96154c27781152cee45b48ac8763024e09a428c88b5228a226c0f494330d664fd463890891f56195ca7d41e98842118c30b41159b96154c2778d5722da45a409381531ae21d8c6c4851902fe5a72079c04d0132375c05680f3022a48d483e4115853a372c098811505ae00d416441158b26108464788171b9a05844c381e91ae236cc150830b051616ec11d8115106623a490d84531ba903ce02680991bae02b414e8dcb01e61154a4d40f3859a0fc42a985031bae164c21488170e6e114c6ea86a10bca30c407987cc853b0a7416a803505af488c6e642d59b962074166907907e6526cb3b961f1f450b360f291691ae10a766e5881d053a0b2483e904b02c2526c8b383e32cee3d5418a845b1f460c2c34c9496859307346d9429d853a412c145949b2cee1e3c7d1429d8aa613bc40e81e51b661d8c018868b29a604ec23d8d71265e3622101d3c910e5040604c8dca815b02646eb804d017e013c6e580ad1b8e34ecaa9828f1b12080c08080aa840704dc2be41018b1a10b4944810083ef009c64440ad809e34ec0568dcb051e371c6e684ef0ec6154c8a4829f0c9502b66e58d3b288a37343d286b3015a109c22a80aa81731a74a7740ad8ec6053c07b409983ee026405686df013207dc6ed40ad815a48d405c41f783221b240fb8191015a02fc10187410cf909766a981751aa107a639b843503d1080e12e81f7032235a433e80ad017e06440fb825d1aaa16ec2c681610d760a746a783e3137a0c2c18a8203139604cc0fe42a1886a) (q (ReplayFast.packedGroup 6 0x117c02784551b9201246e7940b0c96009cb68404988be013c32a8d3b0a06556c3f7944f0236012432540ff80121b6422c80091b8e1b6469d8dd51b9e154c27780ff1b1204e422a8dc907e6051c325865d192a180c45a82750a2e36cc23d9312828f00246ea8dc90aa6371c9ee83f51ba236cc1d38029112e1fc4a8240ff89de154c22f804f0a0611546e483f3289e046c99d8c95112e22d41d38517105a3742074c12f09ea09ec15640b7828e04ec6c2405988be1adc026400988be08840748059001202dc07f80010356116c98b8e1b08b2195caf48e1081ff116c9db9169006e017c093915904d24c5c9ca83c302da1a8422c81be816f456413493171be2195c05b81ab1292239c21084110d42326205bd3171be2456413493b70f1e3632004c05908b60022054cd35071a3522004c0ff00b2117c00480012349002607f8059015200241f980b702da11640b3416d87a2386a0b3d3770a060e7c1ef828f0bca0ef205bc00908b2140c1cf80b704f2059c6e18e111b3200a4b67855305da042c3fb87f51c3e0a8c41b914507ca56a4178875704761f6a0b3c1c7043d02de149929326260fd426b84cf02da266c0e881d926620dd405b8166838f5b3c3f781c7222e364a10fc11d1b0d071e1f980290c6d00261f98d4b1a6a04ec27a83ad071a4f7c99d8d49001222043a395471a8d02a607f83f300b2140c0e38459043e0a3c469838f0151087e02c845907e6087c70d8e0f079218da10fc05908b2061410f82932526177c98983f509ae133c0eb80b726e2510c1738072843f053c0c282610aa6087c7084261829e06141308dc31c220774b6784ef0fea451428c87570cee169c2bb92b71b01098613c814f030a0fcc10f84ef0cba023c31b933b22ee009c4409547289e26146be421f811e36f2054c763015238446c084ef0aa64522054c5e501525b420e3cd4b0cba11646a285532ab6225445a83a71a8e264c277946d0a320e046a640ff80b2116c69f80591be603fc6c6811d827213d41e640ff9be634fc22f814f01fe37c420996d10356001c01385e51aea502c6f640ff9a7e053c6f9845f010606ac0c2808f1b6e1d1c4c6931311a637bc23d8d750d4e11641308dec811f09e4b67912b01fd016622f8059023a006c0e3808f1aa20e346b2408f88be047400d8059011e0fcc9ca81c7008a01f40d59169043e1d8c1c68d6b1b0e1e042d385b322b610ec121421f9b2e37043638d7e838f4e549db93c50356252438483e30876239a047c08f1b1a117c00d838d1be1047602c81c7043e0fcc8ac8269023a359c3b08d50823b4e5498b9159078609a420d83d905620474b0f8d8684870e346ca421f80b237cc6ad9317272a45646f88db704d20ac408e41c780b2117c9db81ab1292023c17e807d262e4e548ac93c51aca24546aa82690d4219541c881c388422372047d3b710c5016622f808f003601643c483f301b2070c2af84650aa618c414f80791aa235946b084f504861d5c9e488e52311070e22f83f30036071c03c8d511aca13d40e141c79a6a117c00d81c71a910166047813100b21e2403c892908be006c03c8d6501b20fcc277827d27921fbc955944f1a9d070e150863c80b334fc02c8553053d016622f801b043e070c14f8d490ec6195c1f984ef00b250320e1cd3903860a7e22b8d448387077422f801b1a9209dc32b821f07e613bc96182a308be006c6a48d3101b2070c35b80b30c61070e22f801b1a921d8c28180b313261dd41d88a2d038630ca10fc45f00360f146a3842708ce225c8fc83aa811f117c098808f043e044415d80d9046201e41f98d511aca58fc35087ef070e15442af84610aa618c46b083a11ac60a7c0f78d4f1aaa0a3495543a187e613d432a8447104e0cbc47988810be24fcc9a8868f0012129c3bd8988870f0fccb1f88b5112a01e422f80d9074e56a46b187570eb6199c31842bb843e01e46a8936507523552126c10d04ea00a49c7421f88be352c6318d311a7e34d427a80d9074235241978881043e351c15d855f08c2154c318947728ce351439b85ef094e10ec1c3824d0ca10aee69884f5065e220410f8d4711e60fcc117884b10061954350845f01b2011415d84210562588c03686931a7205c40bf877b04a24ffc2ec8d45098215ec2a743a19a964d941d6408f88be023c06c844508be502c088823100f2353c01383a12da235921d0d40b00f2353c013814b03120e843fb87ef0fe61fc4424887f24aa225c1d784272a8e0e9ca1780090aa218c41f281d726ca03b4b3a8d54875f198ca058d4f004e06246b189750bf6355413c966306160da40928019011a22bc20443a7884e33a21d0d40b1a9e0d3613c92aa811f117c2228d4b1a6234fc06c808f1a920d342af86310ec60e840f783311a710e866a4846101a2351a1a6d40b1a66110c6a38d490d4205341d5876311d60cc48a28d3900b21472047c45f01b20fcc6988045011e06066a386a70be2109c3f3408fa81634cc0c4807d0a6204242fd8d39061600b40ee8273029a0dcc0f68845108e20cc3ef885f03e60234047812506d20e841d383af069a1d7c0c084a307ad111622f845c88871a9c10f842727d50f0e1e18e1a886b365c27a83de875b0eb469a40e98442115407443df8a0635246cb839f079b197413c836d08864c2a074c0e9079a114c1ef441b80fa) (ReplayFast.packedGroup 6 0x1e244dc83f300360e6c69883c51a8e34cc02284571a8a12542c395531a6a13ec04886572792059c47283a682cf00b42d98608811f117c00d839b0f12023c03c84571ac208f46a780b38cae09f4aa981c51aa1023e1f98d31008a08f469984571a8a125421d94db0b0e554c05984030b4e34d42318091111200943048d388047002403880bb08be0ccc01181ab0b924692011c071001202ec19981670046352c70d93ed08b2370c70889b91b02554c13a81b080470024038816701760ccc11a83af004626e404793ed08b2097caa982070cba0fcc1e184270be21a9cb0a862a878736fc6ca82750c05081e6be865d0d4e2314103425f9c1a36f42f886a72a1a0a8c26382391b25023e4dc83f308b2383c2838e151afe197421385f12c2a554c29b8d9704be1c92011c45f07864fb422c940513160f240118d831b8a052411c808f1b350f26a028dbd1af6384c11c830b02921aac32f8d928787116470789b91afe554c1f985370602365a1d7c23513720f2211acd3f1be24fb46db89b9075e35d2103c3f31ad635f46c184fb084e201a0b3c0bb066611640b38d4b1be6384432b827d2aa6081c4dc8d80840f36640e2c2070e49059e05d833308b21a8432a8167137207141e182352aa60fcc4dc86550d420f442d485a7051e568c336920d11ca35aca7d8d7a846b554c32a8234878719543508d451a8e12542c395531a6a53ec472896d074f46fc69c41c59a7e37bc13e8d75038a36dc2d485a7252e19b429b88e5270e4f8426341c5838a0cb415184c70a6d059e05d833308b20f0c1e683a72aa6059c1f9888907a3195413e8dbd1b0e180c6b741678caa1a840b343a7aaa60e9a1e6c0bb06660f0c32a86a102ce0f2669983f30792554c69a43c9812204ccb1a9612878719543508d3f02ce35d41d788891b6d0ebe11c81491b1a023e0c2808e846b0f0c1d78234878736542b4832c846b364c11a8e0c874f0a3401486550d420e9c2b4921107631d5c3ae86671b350e9e32a83a7075f53ec3f796f4874f0a3401486550d425bd409b81670fe648446bd92550eae1d74048830b1c2602d42c691c68667117c06c811106660e6c9f687892aaa060403c8d550472554c6a84181830234c2199c1110f120e9c1d7955300f2358c35083331aaa26e46a7853705fa4a5a1d7cd311a8e109c06843a78caa1a840b3955303a90e860aa857503ef0624090962b23f9075632a86a103aa01e4ad1828f1aa2353c0fb873d06da138c3f782512a5a35a415192ac83ab19543508d311a6a34cc158836d0266024413d96a9224209944728d4510865c04b05857511e635343ab869307ca07521c0c0791ac90cce03c8655065a14dc4dc8d4e85fb169c2d44235826e0cb20b3d20f0842059a05dc0bb096237ac17e8234835306a470142fda72a36ec1f9807d008a369c9db91691b22144c6bc40bb9bd6117c70480bb22da4c5c0938e0705fa357c00093b703520f8217ed3951b760fcc03e80451b4e4edc8b48d910c0a35e205dce091a8602ec7038deb00f2357c0418da705fa381435385f1084e19741f9823b04f236ec1fa8d7908b207dcb0a8e0285fb222c6dd823b847236440c288d3071e023a11cc23b2de902ee6f58d430106369c03c8d5f1c120fcc35086550472381421385f108b2380cb0a8d4304fa02ec0fb944f1af108e670486550d42350c0418da700f2357c22c8e031a8609f405d944f1af20e3c01384e324220e0470540bb847206a2038c071001221ac05d429f806e01f417e93b51aaa353c0d78d508177114c05d41d392da20e43aa40bba72a11546dd80bb01f7369c03e8d5e817738249db845522b24c5c8b48d911abe09a47038d7902660ac40e296a91c0a2394217829e80e3114c09880090c4202ec07d845500e20cca07dc0fb06664a840e9839188aa0df20e9c42d2512554cad181d308aa353c6b38d631aca497c6aa41d388aa074c6a78d671aca0fa46b44387851e07da199c4551a6102ee22f81310012188403380bb01b201e407d8d4885cf02440bf8113119615c205dc06708be002431080d900f202ecaa98d4708a235146a58655254234cc69a8091085a4a2469c828b0266210492091f2817704c42288d451a964a846998c63085e12f469c939d092a074c9518587082e149c6a680bb0a5e1d3c2ac877d2db10aee38587010ee10ab698784fb25790a8618d849f0e250a7e9ed921a84c312549bf85ab0a5d02ce059843b0c621adc288423ba2564c3a110ce351cbe1814722421fa9f623920b3c16711da2274b23917082cf057c2508925229a14b207dc495273a10b407d8587082e1254199943527410126291946e801300246e3804902ce116c8ac826908be006c6e9867d22da054c3c78d888387001402d41678012059c02441bf88aa1b620b3c45b0db101260048dc71baa01240b3915904d206fc6c484f501fe374c32a86a108aa3724a1f88e524f106fe8ac826902ce3754b3b8d9f0ac206fc6e986550d42070c20841bf82ce59dc6cf85611baa197422a8dc9037e071e22c8dce837f556c44a83a7113e37420b3cdd508be19f48ac916d04d2049c0a98d8909ea03fc6e986a10ec6582c30b88e5287e10b438140ffa2c60ea46d940498012371c36c80ff08b234ec36c8dd3009236246e78dd51ba604e422a8dc907e617920a3c77d0099012636c8d3b1baa))) (q (ReplayFast.packedGroup 6 0x214c6a7404787e2014c08d8d43008e35120c6c75f0d5603da023c45f0036352c1d6888b0cba011c6a3411b80a6117c00d839f023638247018d91030713ec0bbc36d04f219743e741398c6e358208dc05308be006c08d8d991c2209e42a98f1d2b5a169c3ab8676823700ac1f8811d0c6e364a029c45f003604e46a18d4b1a6a014c09d84f5023654246a6411b820615ec1f281d70326063408d83ac827304e422c841c8273117c00d813908b2044209cc07908b204746a8411b85260f942c093f909b2223208ac25b1a710176a8b851a80a7350c0b58d328093012c6a340158012117c08d81150236367c00a805300ba36240ad845f00364d74a138dd51b6609a48ae865d03ba35c44fb813f06164ed4a3980190cfa048c024845906d24dbc6e784a908aa099c4e689c51b92212c29e810c82370054029805d1b124ed400c85ae81ff0a2c2dd81fe80bb0174004845f01fe04560c8867c81ff01746cf8053002a45746b8845f0036458c6ea81af1b65017600a805300120fc422f816122ba21749118d711b660094099805d0322374c6ab80ff0d9e11442298dcf1baa05fcb1c40ff88be002400a805325b245746b8816110ba36cc911802500ba06446ab8dd3026602441348cc1228637544398457224647cc6e7405d861604cc0488053002a117c00d8dd52cc24c3c6e78845290e49544574053801203fc6e6805d1b9e13bc2a98dd307e21d8c0298d7100b3120c0644053822a362422f800900b21b3c02e8dcf01fe374c6e684ef0aa6064433e8015191e04c408192b70c3e060c0c3847b00a614549638db280b303fc6e9805d00b2373c0048dcd07e259e202ec45f001204e422f800901fe064433e8dcd002a04546c48153281606246b8811f2636006443d887900ba23b48a282691b9a00246b8848301fe374c3e687632c1614744b88dd4822b373427a800901fe374c1f8961c81ff373400a800907e2117c00d91631baa36cc08d8dcf09de03fc12d8d5681ff117c0048067042a03fc6b8811b1b9e002400a91631b6600c46e681152766367a07fc45f0036375400a8dcd278a03fa08dc45f0036375400a91631b66002422c867d22d21f346b8830b023604e622886ce823737340048483002a53b40b583231bae36240768581281d03fe07f8d88802b117c027800908be02fc22f944508b200241fb811b002a375a08dc45f0236511422c8dcf1a761db42c695931b125bbc32585370122117c00d8dd500120fc4b1a411b88be0024a2281d31b9e046c6eb82151b9a117c00d8dd500121aac1f896888237117ca228009042a373422f81d31b9e13bc2a994451a76002409c811b063e192a09cc5930206115409c8d8902a2502209ccdc90aa6117c00d8dd5001200ac09c835b08f605dca1980f7112e1d5c3f8887500b60ff40efc2690b4e19fa0bbc4ef0aa61a9c6e89439094e05dc341868503be103a0e9c45f039f1164a224115a2d2073cb3b8ef3022a3aba0e7c1cf1e5a19347d441cf88be006c8b1816b1ebe0ea47a541c78ebe51b40e787be838b006c44580cb28363a8c7548e630cba4b741568e4a83631adc8f4875d2a3d0286050951081d313eca2c40b38cae03a2038c46513a9011e353837080470ca419585930e76011a004c009004637346e3807122de06c48b18dd301660b24b3640b3804600246e680711b8e06c48b18dd3016645bc6cf80371baa19540e28dc907e645749da8d711b1257440e341c5804600246e6887d00e106c603880231b8e117c0d88dd500364fd20d8c0231b6600246e680711b8e45bc6cf80370362374c2388d71276a06bc6c441b1804601c46e3866327e902ce01180b31b8d02ee1ce81f880e301c422d80231b8e00246e680bb03624fb46e941b18176008c6ea845f009e01c46e380091b9a1a8432a84591b9e06c46e484952aa6161c8df821f1b1106c601180091b9a371c25580bb8046375422f804f00e2371c0048dcd1b6611646e7955323523624b30864a816701c401b802300120b5c33e408f8562427a038c6d90047002422f80231bba01c4047838b22ae36d422c8ddf22ba35ccb308d8b05ee0dfa047c0231ab201c40048ddd08be023c00d8de3072e488c8b492d922ae00946b982f704d236d46c581dd06160db4048813328a621144239255104e02d48f9847b290e377a047c0231ab200246ee80711bca0e5ca0a816122d2378c96c91571ae60bdc1348db51b1604cc04892b50662211c3ab882723fa47cc6ef40718012008c6ee8d3d011e01e46ac845b08be3764038806f1bc201e46ac80831b420fcc6498de50be21a9c32e84591bbe161c18e8d8b09f64cec9fb888111e65bca038c0791ab2020c6d083f308b63794038888b1bc6195413e84591bbe02cc6b9860325ba362a059c8d319f2362a038c0791ab2020c6d08db525ba01c2047c02308aa4792038c2391b15008e004845f00e202ec011916f0356023c00d94ab0e86169c03e915d272a116c05941678a263652059c7091ac6353c0e98d54811f45bc0d5803708be023c0339395262e4ed422c80b3000223546e18d99034a3842059cdb71be236340d28dec811f45bc0d5915d272a0a7a011c00900e202ec098802308b60df422d845f00360e6c04787891372059c03c8d4f036202cc6b041b19ac61acc1d0865704fa14dc196920d05fa35520b3c45f011e) (q (ReplayFast.packedGroup 6 0x1e9a0c0c1831c1904de066845f1b8236f46c3801b09f605dc6e140cb819a027c18480c91b2e10640c640c98036032406540cd826e15a2065ce1708323652064c01b07ee506c0658e1f0832366a03cc28b04a5016602583092df1014e00b857500a605540fb4053802e0054004805300b24b649118161290e115c8ae915704d247f4012847b0eae01e421184511b6e07946ba4079923e0fec8b0960a80b3002400a8053013e005c69a805906da09ec32b84511a7e116403c808d03aa115c6a5408d82be5bbc5aa810322fe1d5c183899b079635341d186b724cd01e632b8663078a01242568aed229501661fb845f0119014e00b801500a6505496c922302c2521c4b7915d22ae09a401291fd08f635fc6e0875702660244185836d0459014e00b80150012117c02c8d971a9200ac08584591aca1f54158805280b315d41fb845f00361f0c22c80590526114408880c900f208c42fd81808193108431a806e80f30fdc22f804b04f201e4305871b1aa210fc1bd913280b311643e180591a7209e4066405988be006c22c87c307e209cc39e8451022201643c48079008a181469a40a9ab4634d40998d3280b31ba4699404790e64a9200bc0a9002e00540048047019225ecb3b80591c0e36ec6af828b0b7607342118deb08a63824236837280b325ec0c5876322d207e42a984ef00b20a2c2dd820680b30fc402c8d6e840f1d8c1f881ff8cae4f24ac541f99af636f40f2c5bb0f01062eb3b897b07e2383c6e08d6509de096c70d91691afe053416f968681930fc40648e031b22381c27d836d04f6195ca738893024e212c975826703ba36ea064c3f126ee062c3b19169071a35ac6c984830aa603220e3c1cd1b0d062e9bb8e0f1b2e154c09d836d24f645a46bf40478152011c0c4c153031251ac08f4047802a02a400b8009008e062c2118cf68317005c00480150152011c0c584571c11062e00b8009002a02a40238e071b22329c65183f1031635e4017813304f6539c0e695212d6613f427f8dbb1c0a16e42d6829104a21fb49fc883b0eea382c122875d1545062e96b93d504d233046dd4047808e062c21181c7071a36642298d8c838f1d8c0f28139038d0796211876307e24b5c134960b08a22394b1f8d8c838f108c0e381d388a236320e3c6550d420fc427a963f11ca22d4b0c866a83171d8c1fb9169071a35ac13d81cd0cae00bc2418d87095a57dc14888350b4e1de209cc13b029a35aa038c20b1aa1011e22f80471b2e04ec0b58d7f02ba0db42bd926f06ea01c44ec40a9802e005400483f707e2117c09c80a90316071c0c98d491a8a1d8c2a984ef03a60b0423184531a961954a41945111ca0fe433541d39a920fc40f28d3302a2040c4cd8d4d0d6e59e20e3c009002a062c1fb845f08aa071c6a48d45058207944698d32838f005422d800907e200ac04f8e0f0c6e386a0c5c3f708be502c22c818b1a9234cc3b1814d09061144160931b10f621e447691450a3a11941d5418b813e011c3ea40a98012005400b8139031602a40c9c09f0701062e0048015002e04e40548009002a005c09c809f0316063622d8e1a8317002400a809f086904e66a1809f1c0d0416145935e80a7386c22986fa808f114437d4017802a0024098804700a64d640a9916322d2117c00d80171c12380c011cd911af259846dd4017a74a005c1fb935902a6458c0939169052a117c00d937700464cc40828d9905aa3602082c45f00ca04e2011c3e527f20bbc11480230c8e0b1412c83c725a9008e2c983e509b2548c08280230315014e0238015274a1164012935902a6049c8b1916908be006c0d3800907e204c40298e091b22357c6bc8dbb01220c2c158851303ba09ccb5480430082202c4178873015e07cc454881a80a74d640a9916308be006c029842308a237cc6c683a91b6d014e9d2845926b2054c8b19169052a117c00d80eb00a606346cc816b1b01063609c942f29da225488b8d6a8273366c1d48dc4822b36340b58d7480a715ec1f293f909b20bbc32382290682096439b8990808f117c00d801500120fdc1f88131008e10a402981391a86352c1608d451a8e11542778d31019635341f29403022904e622f8009002a04c4023842300a6063420e845f0012005409880470846014c0c6801b0222011c22f8423031a00ac1f8807902710636015801b07e211546f587070c6e37ca08dc0cb0c61030622a8df2811b11441604053801204c400a804708b2108c22f84510461011e22f801b008e014c04680c11a86352c6a2855309de1f94699815109de154c081899b1a9a50bc355877d112e227444a88b711922244b2d81c681831074025845f0036053c03c81111ac21a9c2a984ef031a0d4407b87e50c6211ec3ab8d4f0b260544060408d80a6011c22a88d312fa02346a18d451a6634fc0a682de811b0614159845508be006c1fb808d1c1237ac11d82791b76222c1498e05087e181c893408d91a60e3c22f801b011a024e70896bb0eed023622a83f1011a18dc6f68d7b0622384a046c18505660f942c984d903ae0414a9182b7003a0bbc178812505260d949b792d480a7011c22f801b281606244be84590222024c0298d431a664c6c0a6848329da21e46a6881107ca16040eb80ed064602c4185808d1a72049414982f305de08a41df810480a701e46af940b00f2) (ReplayFast.packedGroup 6 0x5422880591c06021c1008da722d2458cb3b802280b3114400a801707e201fc8b184551ac215046aa40419a9e0b346a8401f84da19740744017802a0b1c0df4015802a00241fb845f002e007c04981ab00fa0104041815b22ba4ed48ab806300320a5408f812328e60f041bb86d50c7e152418d80b308b6356c48e8058816702cc22e80bb01ca04fc4424041835601f41fb845f010645748ab80c90082356c6aa8d4f123a06bc02c801b0631032622d808322ae45740d5845f0176039406480d31be6259c70d842301f503966e180011b6d034e1fb8083052a117c8ae80bb035603249a1845900ca387a064c001035e3632041c1ab0106117c06c8d3f0002116c8d24093802a005c00f800901260e440ad915d276a11548ab806300320a5408f81230e120f041bb86dd0dc2114c19e831901ca1a8403e8d551a9e03246b4409388be005400b801f0722455c8ae80d300fa044400d845500821144049411180fa0e448ab811108aa3552088c07d0722457422a8041063206bc6a740fb9982247a069c00907e236146ce8d6d06da077413985130266024418580d3104a1fa2069c03124aa20cc43b80af03e622a40698223103503966d78d531b3a35b46d680cb86e655b406040c98b7616d2060c5bb0ea9026e400928e812735946b081a51aa901664958d64808736dcb308d74803f005c00a801f01f624f422f80012d19007e021801f002e0054004805901264f1422f801b0e12026c2b0807d1a9e1d8cb3780b788461a5a04dc4530355024e22d805987e201643f1809306324f14411809b0e12023403e85e51ac1026e3f18295016e01f404d8d4e816f36a41cc8d6c81271f8c04986630ec64f14411808d01821a8405b848304261432060c3f12d76384432b9450816f0edc0728d7a81271f8c22f80b7104602340498e1b1afe014c70740939046117c14a93a5004a115405d80c11be6108c04940c18fc6117c00083991bd902ee6c080011ae902366d78da9011a35b205bc067006611549d280b280b34f144118459063202dc38486a100b2158403e8d4f0ec60d8c2418204816f0fdc14a916300b2158403e8d4f1aaa09cc0ee830b08a2356c48e966f2a2e4502059c8d51be102862dd871c81370e646b0408d89de06549604053832a5782021c01700a6005c00a800908be036422d845f01b24694000831707e200ac04186372cad007e00b80150012010c00f80fb02d224f422f89132d19007e0218017003e005400483f1016e1f8c0b4808d00821c24059809a811b0fc422d808d02da02846c985e51b2d02de0218017003e005400483f102d202dc02087090136158405940b788b6117c04680a11b32244c0e940a18ac2019c22f80b311aa55f204dcd852bfa36b2046c3e71b59010e00b80150012117c06c805308b6117c8d280010085016622881aa80a7369c0418d4280870ed469b8daf08d23612020cd8500fa354200fc0b71b4e04b46c84017802a0024098801700a6007c17b83f725ba117c021804100b210a40c98d311a920b046a3827b08a6195c6a586a1056202346a697012b6e4a52046c58702aa0f9403cc737131e1f5c0c3930902410166021804125ba1f546a4827b0cae01640d88d4c80b3010c96e87d51a92073469c865704f6318c0aa83e50b1a016403c897d095a012449087350cce0284a374079a7064e9c89440598b1a0f9432b92dd02aa352c04d897d095a5acc02485a704a21cdc33381cb28de08644d34043a5ba05548f7845f07ee046a020cd45013e383a00fc017002a007c911802525b209a48ae816125d650540298009008210a4021805900f2361c6b58d950b760ec43c0407987e213ec1b694e7279204cc4178d6f0b76077405d82b480b3002400a915d02c24baca0a845f12de1bec229805880870fdc70781f90ae61d5c3ae86671c2501060048015002e014c00f80792446009496c826922ba05849759415034e023402081c71b2d010600483f109f601040e689691add010600483f11b8235fc6b2836d03ba254c0998091061644140218041228220a441285b7106e49540f9881b015d023670781cd1b7901e696c826922ba0584975941508b6023421180c9018201e422a8d8c80f3116c8ae816125d6505402c84fb02c24bac1f886a10caa520c47280792d29032622f84550e0d02360468d971b0e33046cc408d80b2247c66086551b7a35bc1b684fb02661f3a02cce0f1b8235fcb308e1a803f014c00b80150012117c098801f1a6a35141b684fb00b234c40bf808d1a96006c6a4827b0cae1834415884b29ca0462046c4fb0cba0ac4306880310560d1202cc3f708be016422a82c080b334d46a284fb06da0fc402c8d4904f6195ca73808d015101666a284fb07ee0fc422f801b038a352c6a386a70cba33849fb88730ab258b46a685a31a71007e04f805901920e0402c80c90852033404f845f0036044406594810eda007a088c0cd005609e409b805b0fee21240888d071aa1044620c8110819310a404f845f0192115437d40c9819a027c22f801b019204dc44580cb9c2e06046ca4059819a117c06587d500b20a4c13c86cd0b4e229400f40cb819a027c22f80cb026e060c6cb8e0f09f605dc0c64183819a00ac149888b0306364c6ca827900b61fc49a188972b66366a0c1c88b0526161c1fb845f06da09e422a871b087e))))) (q (q (q (ReplayFast.packedGroup 6 0x125c3b54023866e54a200bc3732ada1d5200aca851dca30d2004c0150046002404b8041002a008c00482c7002e198c91a86de8083008c00a8009058e526c01180151bba01040048097002a008c00b81f10011010601180150dbe0022011c01500120214020801500120b1c22f944508b601040218d45004634fc1f98017002a0024163866308be352c14280551a6a13ec8da875d0099015600a8009008201546a18023010e554c0d540558082010c6a280231a7e0fcc00a8009002e1aec277834e8087010400a807d0011010601180150012021c0d58017039245b40938153008206a4011801500120724020845f08b20802020c041002e005400486630046021c0d5916d02a645641348553008611641de4043a2b209a400a8009002e117c07e4041802e00540048023010e06ac8b68153024e07240208459008606a2020d16d024e45641348015001201fc00b86bb08be357c02081fc8087008c00a8009010e06ac02180170d76198c8b68153058e06dc121842708ce225c45b91f901b9010e01180150012021c0d5916d02a6049c8ac82690392005c35d8deb1b1a01063b184f503d20c3a011c01500120b1c22f845508a2511400a8009058e017c00b801500121aec22f807f040245648b68d6104d2049c277876303d203da00fd0cb071a3efa00bc0150012005c00f8de31be2021c3628085035635240e491592cee381c1348d970ec2063200fc017002a002422f801b0046021c0d5801f22c645a4021804100aa45b40a980c900e208dc6e14071a2b209a48b68153002a002403882e31b0d01c61f982bd136e26fa02ac023003e458c00a80090086010422f801b1bca36d415e8de08087005c00a8009010e06ac00f916922c60b1c0e4949b1b6a35ccb3b82548083008c00b80150012021c0d5801f113e458c22f801b002a00241638de5293637746da967704fe1d846c5401f802a00240428d3d0086007c9f68d42803f00540048023010a010c22f801b003e1abc1f9804100aa351c2f8967e80ab00540048085133e34f2021c0150012008c042845f0036007c69c8043057a351a021c0150012021402195551a79010e00a80090046021469c845f0036007c1f98d43137e010600a8009058e117ca2284ef08b20152011c02322c6005c00a8dd90046002422f801b1be61abc1638db7008237bc12b823f008637ac3888d7505420c2c5574043802a002400b80411bde08fc6ec8023006e117c00d8df3227621140439255106606ac8b482d31ae9010600b80151bb2227c011c017002a008c69f4017802a002422a86c508aa005400482c70082005c021805fa2de19f202cc26d05c5010600b845f08aa0054004805f0402117c00d80150012016400a8009058e010202fc4550085016603f8d66808319f403f916d22d2054c0204043802a0024163949a80470214004401d854a0ce200ac059003a117c00a82c7032219f400e845f002a0b1c0c880431ace02dc00e845f002a0b1c0c88d6500e2357c011816110ba35542dd86bb00be00940318269275101c600e845f002a0b1c0c880711ac213bc6b286bb07e20d846b4875b049101c600e845f002a0b1c0c8804308ae359a028c58702be45fc24c8103235200e406381d1121e00841dd80de8087007422f8015058e064433e801500fe0144021801d08be005416381910d5e008c6b0807304020584038885d1aa235542c394d5041101ce00e845f002a0b1c0c880511ac2010c27783f1284901c632a83f109f6224c425863880a3007422f8015058e064433e801500fe005402186550d5e008c028948708f61be40b0801d08be0b1c0c8885d1aa9014600a807f0086007422f8015058e06446af80511aa2502c6a784511ab6108caf64051803a117c00a82c70322357c02183f12be9010e00a801d08be0b1c0c886c48047007422f8015058e02fa00ec45f0036008c00e801f22c6370c0218e0922ba00546c0808700fe06ac6b3967709c23662021c0230156117c00d8023003a007c6f98423002a45a403f8d811ace05acb3b8d98803f041c1638014803b008c038801f003a4ed400a8019010e16bc0d5401d80e2007c011845f010600540aa82c723de51140c29469270e007403983bf0b0e49b200fc071004601448b1915d002a021c03f81ab0086024c00f8d5509c2353a00fc05122c601c400a8023010e06ac03f8043012645741f8845903320a9c00f409398ee31cc1908d86808736340218d5a80a301c40118083002a021422f82c7288a11646a28d3509f60fc40288d330152433a028d6ef23521db40284071804602ac03881090126458c01180152cee01fc6ad8c6518d20c846aa4071804601c4055c1ab010e0052038c09322c600548b4807f0156108c0698071012645a400a86af22c602ac06984590175034e8b180c99b2236ec2708d788177108c05d931b10ee2264a19816b1b2502ee8b18d6f075235aa059d33b110102ae0118deb1b1a36dc6ba8115027213d4018830b0906024423087b50f59024e22f802307ee005416386af010a511405582c11a8611646a284ef28664cec44b408388be06ac02780d902560c3203ec45f058e073a021c45922d2458c0218dec8047117c00d802308aa359c02cc07f0029008e00a82c7053a0054011801708be05849ae807f22ba488c00c85af08aa091a011c01708be) (q (ReplayFast.packedGroup 6 0x1d41664271813e1f5421094652189080e15b844d0406015c033944504060b240878202844b089469d4203889a09c41f383df012e006c033833d0406502c93583a7020d0f9e13883df012e0794101801b00ce0fe419e83f107cd0fe60ae929e87cf006c0f480f7020e13bc1d5834e87bf080c138916907bd0f8e19a810687c3041c11180d30ec6195c19c43df80360cdc13843d980ce0142138c2711b4201ec1388dc704e2080c1ec808b1a790f660f2827188ae09c2082c42502090f5e09582470cae09ec67688ef0ce10ad63b1836d05690f561c68138879b30a40dd895a86530fc4959412d80ce06741ea833f02e604b44b24271856e0fc410183cd07ae0f6404583291b5a36a46cf8da709de4f144fa82708653080c0458329040601ec04583f11b9a57cc6e743d9879a0fc46a48d451a6e57cc6a143d7879a0f5c04b42718cae09c415292c925861ff448443d787e2080c07d822303d2041c9e2812b025e13bca7343cd889a0f321eac067033a364c6c48d9b13ea15741ea8a7087a336342128d94879b080c8ae809684070adc10143cb8b7216b428e851b045a13cc27893aa8793017c06f43b7889238ba1cdc44b03c9080e101844d03c9092603d8dac8407080c22682228407080c03b8203089a0edc07b4203889a025c22b820307360924083439b840603dc1d5839b01f6058407b84ed04b10e6e101807b01ed080e0d7839b01f60ec41f881f5020e120c2778203025604d40bf92fd0cca4b8a101c3f112f6034c10193ca83eb0bdc0fa812a873706bc1cd810722ae017c069439b88ae06bc8ab80d30b76034c1be878128e61d742c280fc85a7195c13e839a8253024409494b8855b0ab416943c7827e221a1e2c07b1b410f0e03d8d6c865301ec6e9424983ca0fc411180f703d20eac277824906521d6c07e43c180f603ea105c07b04150ef603a8da0877701d46b643b78592043a1dac44b1a890ec622b81e8875f09e447e437f86fe37321d6c2c704ae0fbc6f089511b1635cc11f948887571ae402641f38eba1d8c0f941cba7ca072c2d980e487534edc1d3c38d025506061c6818083eb45a40d7836d09f609ec048813323e6539c414801303e90e8e8a3863c87430a0c0ee96212ada4eea1cfd395019216cc3b18781056a06a41b6847487371ac4245439980f61a421b2c07b06c90e5e385859f0bd10e4603d8d70871f01ec6ea438b80ea352a1c0c07b1b99028e9f280a286ff01dc6a1437d83d2069606981a502550dde32b85b1006209dc0ee861925150dd6250853e85e33cec7a18f3905e23cd21b8d0091fd6017c79d436580ea34ea1b1c03b2aa10d868ae8106855b05cc156435ba23a55121acd34906361c54a6143518bc24a021a2c50d04f611fc45e433582560e34111407f9b5a368c03f8daa81c30cd407081ce868747fc47f4341808a4d5219ec6c904150ce62dd93cb0516569a04cd0e901310cde1648096866b066498b81c68667079498b80f686635a94132432d8c16567c025432980360d82041c425010501062c2804081330b1c04c43239bd6381c0688e04864301146ba4217842e4c6410d43198caa1a741479278862f09d46b642df87e2195416f431180ee3732187cde312a21a74614430da42e570a182c7d7148a1f6217dc69f05f50bf66b78dbd1b8236dc6e2814b09de213ca1f88b485e3011497942e380ee03da16fc857279509d613a8335267d0b5e03b8dd285ab106409542d393ea07c2166c0771b3d0b26111809f03c90b1603b8dd0858301dc6b842b7889a006a159c31b0e1e1c54aeb42ad82f204da150c5b3002e06ba14fc17902e639120f6c27303d90a7634e8277044d033e09f830b019e0dca133c5a7002d097e378970084131a8c1044093852a024c031425990ba034a0f6c1dd03d9038607296610301002600480e084ab00244e940f9801203e2129c00911e109460048c58848f00248d0424580120d0a121c00919c508ee0048ca0847300247484237801240aa11ac00919e508c60048cf4845b00242b54223801237f210fc00920cd086600490de842b0024814421380123dd2105c0092121081e004907a840b002484942018012422a0fcc00921ad07de00490d483e7002486d41f1801240920f4c0091bf107960048dda83ab002468041d3801242aa0e7c009214d072e00490a88393002480541c780123d8a0e2c0091a0506fe0048f70836f00247bb41b180123dba0d7c0091aed06ae0048f788353002479e419980123d5a0c9c00921c106360048dfe8317002486c4187801242320c2c0091ff9060e0049022830300247d7417780123cba0b6c0091f9104e60048f9a826f00247e2412b8012363a08fc0091f49046e0048dfa82330024813411580123da2088c0091bd104260049086820f00246fb40fd8012380207dc0091b4903de0048dca81cb002482940df8012418a06ec00920d5034e0048db8819300247f640c78012418205fc0091e9d02ee0049068816f002467e40ab80123572054c2f305fe0bba04bc0091a81024eb69846a810f1a943f340858d3a16c48a1887b11da1412041c5b12c0501fe34e8d9d044e354a001c0030eaa03bc07885bd2855000e0a4800280fb16dc00b4073a2fa265a001c30b0056000c05783f9001e15da038c0270215017e1458483029a0d6202ac5bb0609010e0ad852a8083) (ReplayFast.packedGroup 6 0xf6418882cd02a216442ff81d11bae05c4ac342cd9b9e26c442782618bfe375a127c4ef09f60c4492b8d888167027c1744039859a093c05c80670072377c03a8da100a251949018ddd0842378427780b32a1500e603b826100ea36a401c82e3a4063832130c0b900ee011403a82e31b3e0bec6d592f32b3a10941308d9c85f701d403b8d9f087a53342358db10b06222c6d382ed1b390b8e03b805700ce00e490180499ba2196c0244039859a040c02280b900ce4bccace842511021fc443a862f0b4e0b8ca6e847b005636cc01c92a70c263622171c02b00a219e4134829307490b361278045017200846b980771ae201d46b69465240610846be92f32a1635bc130c88105260b32127c02124c2092e21b8227a8ca0eea05cc2770172052401080671c2236040c68cb7197249846f2802b00ee01d46ea8daf28ca480c081859100a2108470b8e0909de053c1848dc300720a4c33c84cd0aaa387c1f293f9195e075c125824f13ad02e613b818d004236049308de500ee01d46ea809f1b5d008605c8449004101c621b8070804301d405c802100ce368c13b8daf044e09846d682fb1b3a0a3417e82e31b410bf632a83f3089636a40f78da70a124aaa17dc075004209846d682771b5e02e417d8da1086e51f4aaf92811b4e36ac2d3814b25310bee010807504ee36bc1308dad044e02e403382e38faa09d6210846b299a112c2c18db11b525b8c6d3426180ea00846d1822704ee36bc02280b9014a09d46ce83dd052617ec1308da11b56220421282cd90ea4bfc31742758172008413b8daf008a02941668da125e636ac21e8274859b02e401082771b5e029421b827588d6160c18b8da684c30f742fd8da12b3a36aa113c021059907be2c182ce81a31a7c94a40b98042043a038c03d09220d42010c0d10042080c6f28071017209e4158865d0c4e480ca3284491bc210846ec950b2d5601142f88881255624dc4188ddd0d4a19846f385a31b69034616880b980420794038801b031a02e49499313133e1084216849502360444083950b11021fc41a640b981a601c401081e50036063405c849501a2099c20040d1aaaa046c00d818d118a03f43528289085a089c08840b981a6006c0c68275020d01c606882fd00e202e41f480fc817301c401080d105c60bf40f280b9020e554c09584950476195416381310ece0a3c1c388f70fee07a4476939104c21d5c1f1811a817301c4068842300e2008406882e305fa079405c843b1a5607bc23d80fd04fa0bea05cc071004e034417e80b902350bf6038822281a301c4062c277031901c601080c504ee01c46f240c5818a00846f18071886e01c2062c0c50042480c0388431086e37640688de080e35634038427184fa1042062c4212b1a1084038c02100e20b446ee40718f0a0314038821704e20ba69018e1484e3052c32a92031c32213c45a84492ab637ba10bc2772406385a038c78500e2052413b82d31c3d052613b8e1a80e3008403882d11bc501c62bf8785004201c4013814b06b61a74052844925060bf2062c57f0f0a383c709920305a63832038c2d31bcd00860338367013e008413882228043085c06281070b0e008423d941d00e100860108149075d03160a485910892112c10b8021004e0ba423d80c50fde21cc02d862f04d24bfa062c06706ce012c062912310fe542c6f685a51bd50ba61b384490896085c0338021009603141fb820329ba23f44398269224621fca858ded1bd64d1c9a18d8d1bea0c0c0aa86a505d1085e03383670042012c062848302964be498d826910e621e443f91452a16085c22584490cf61f746f6421780ce0d9c010804b018a4c6c439887f2a160fc4088933d09de11440f4402188425194010838507ee01bc0628027042d017643988b500ba0ffa10bc3f108a218dc0f44021870a0d9c1638131018a029411d811b020e161c03881550a5216bc00c8021042e01f4a53421785264ca410b4071818a0ac4038438588420d9c06280a52406109c0838635070a034a213c3672406031405285fb084709d40694305a406019407e859307ca1cdc18282ee86cf01dc1b380f70892480c6e484251ba10d9e03b83671b9a03dc062931b10e61124901887f1b92542c6e8441dab3a10944d2436780ee03dc2c8814906ce36240aa852908f609e4acf88fc86cf009c30943418682343a196c5b705120d9a062c07707ee080c033818d1baa16441968e17031a164404f8e1b08d610840a483091b860a4c33c85a7018909c62c8844904e1106e351869d1ba109c6196827086b70a342d9835b00b5105e0db87610229104e209818c80030634000811080e301c409543a38746546a097c141025d0a0689d912b05010f8e34e866e87bf558c0f4435588aa044213bc44d0036088c1aa83e308ae080c1ef858722e209dc1aa828f08361fbc891812b082e07a220dc7252375105e9a391ba881f1254a43427784ee0d541f1c01b07c509de1ef820322de025a0ffc27703fd0d5622b840f00362334229840f07be080caa9944f020e04440f481af09de009c0a583548823195c9e7440f84060f7c9db809686ab0fcc1aa43df88ae11341ef43f9806e100c204843b22f50f7e22983df003603ec11181e9020e0f9e08886572bd104be097817687bf080c06b93990406006c1bec0fb044603e49ca837c874f))) (q (ReplayFast.packedGroup 6 0x9140b683010431004e1f88009000a0034062821f017e033c9ac814d01be054c1808138801b001404d80b50026031432a805d001a1d8c0df80bf09de0292006c763016a004c00680c50caa002400292d702ba040c134899b019213bcaa480a511ca039c06e40c9a5d2037a05ac00522d2004c0068005018a02d49db80e50136096c277811c816b004c0068005018a0f5401fc09b04a2096a009c009000a4e544bd8181071a0014004897b27aa03140bb80f1013604da006c009000a0fc4006801312f60602009c00522d20024002800d07e203943b181c70616053400881530301004649d9707127100369db939522d209141ac83d5001a0e340bb400d8ec6110400880070cc6140c185803f127e11ec1fc40058a0600340028109002655bc0e44013818a004c08480ed0caa047c0028d85012204d427a800907e200bc241822f10120b7c4098873019202d49528291060e169c2d881e70231042608f8013000a00340628503025e042427a809102e6044c41580ed045e0fc4ab781e48213001409540b38af202ca009c00d035e03ec00282ad001a090c062865d056220a441388490ffe01b40f4800b00a6098c98181e4800b004c002811f021207940f480090aae4c5c11183e7085a239a08fc00d035d001600681af01da001408f86630a06079424183e0823f455c0044005818a047c21d8004823f046c076800d001203148ab82a101a504760e783c9037d017602f80f101bd004e00981c9001a06a400480c5262e085402e839f0231017621d8c7122b6099c0644013801a06a40a68009018a00bc241801303e213bc0788215052a065402e40f189de0fc432a80f0802700340d48235046203b43b1853109060534062827b000a004c210931a821303141f88141090607a464a894e814b0fc49e680a4801b459c0ab800d066903be2d896ea801b00cc9d28009801245a407c400981f2031403380ef067a19543b18009055244dc47288eb035e1fec45891450136053448681e909de552428c800d0a7601b2004c06701de0cf43b180c50caa066404d814d030e13bc004815322da081c1f880f1a73e18ea004c4ef023e002497e910d07e20fcc45a8207021221a428d40ef818a458c06980ef0332026c0c384ef01e2054c087d661023d03c6062916d040e0fc412d40efa2c6034c062809b03d213bc077815322da07941f889be81df026c0f4916301a606bc06280672cc207f206bc5bb254902ce39b83da815f48f41324005816602bc00287fd056203b406b811d00da06cc0d680ef11ce0792077c1410562120c017970f068a203c45c40b381ae0ac400287fd035e505c0b8811d00d902be05980fa8027195443d887911da451407383cb0ce1001615880ed0caa035c05988430026001407d401380664e040ab8369066100160d780d701da47e415888432c46043c40686550ec601ec13d867127720994ac185a7000a003c00981db03c2078c1b7836b278213c406980af060e05ea057c141016a02bc241848501de03c40ea821c82f700d410d829101ed043e32a915b0b4e09ec3b1867081db088c067c27701da063406b9163016603e49d28033035e043c07d80450cba0ac40f280d30906077413980cf035a4b6a08ec045021f114408840ed81ae4c5c05980f881af02cc06b40d98042025a059c09b0163008422580968137112c05980f70896062404d812a814b0a2cb61409ba2d2026c22581ae813713d405c809b089604d40b580a507ca114424183f116ae1d7c28d83eb116a169c404865504661bea052c09b089615ec241802f02d604d404880a509ea02e41f881a70a6203640eb80ed0162202c40892551026448c43c88b9045e442c97192a52c62146c0bd85a70eae0e0c1c4875f045a233c455810f0cee1bea087c531081612d425788e116c5036604d844b090600bc0b58135012213d405c83f707e2069c29881712d3e4b8c4108825104e448c4159255088e22d411780b50cb2146c37e830b0ebe08b446788650b82182c228806e8173112c06240b388a2112c04d8277016606bc0c683f1031204ac27a8091026a4f7a059c44b04ee15ec088818d0552502c09584f526761ff4a4a817124dd026e225839b04ee008404b818d08a2044404d8223066602b644f811b0d5217c48ac82970726034a04dc0210752025a01cc09b00d90086010844b0071008601c80ad0042041c2b78499249a043a010c021237502b601091bb016604ac08e80ac816700e402b806728160362056c039089609dc90f408f856202b4086401d80ce0074047407589de561a01cc03900ce00840d781a100a2041c05c8075023a04aa03ac10703d2513c025c1e507e2063a01cc04b007211246f6404b80ea012c01c80b28097089c025802b07e200e405c80670892014431b8dea844f00e40108d750862089a0a8c051016711246d1404b8072008423c803924c211246ec4039804200e402580b31bc649846bf40b3809602cc93083bd009602cc9308ddf0172019c0a880511bb9054693086552ab6239490183191bc102ce0258021049635ca03bc4372b19012e05c824f00ce00e40598151009601dc03a8274849f01dc01c937482a30e9c03bc0b9007201dc059c0670682518416b40778072008405982c1007202cc16b8103017200e405982c507e6195403b8dcf049e2154a1f88c3116a) (q (ReplayFast.packedGroup 6 0x17fc1f780a301121a747064089985206cc0de83cd013a2a32018c089000a00fc0188437006e10142d38017003d022602a8005007e022c0118d7f002605e42778241003d00c600981790046001401f80550116007c04484ef1afe35cc32a85bb07e200c442a8809118621cc03a83fd26c2360a044c0130aae13bc011803f000a01548ab801f028202242c794cd0bfe10841f7831f061e3782044c089002605042ab84ef004638740508de681374304861829d21450226009814102f213bc011801f00ea230c45b95cb24ea378a011c03f00aa0a5433d8089000a00fc02a82770026069c28180670045023e5428a8b0d122a0a011d3a500320a54225915701520bd40b4802306be0cec04740238896008c047c4cb02490226002803f00aa4e9400c8295089609dc00981a70a06019c21e85ff08d608cc33d85510eae022404784ef00aa00fc0029359024e4c5c045801f0026026c0678de705ce35ca067c3f12e11026e6c580531ad5023e8e28751024a068c8e482ef05e608a4a9e4089800a015401f82330b4e112c045801f002e35ea02ac01300f6001422580551b9d01fe18693b080ab004c03d806704ee0afc00981790aae007c002803f00aa371c21b915b0cba0ac403f8dd70b1e17fc2248dd129fe37242f88b4480ff1df403a80d1118e230447c86a50d25015600f803f07e201546b88033278a01841348d890cba0ac40744055803e014c009401f803e09dc6ea8005007e004c13b844b00aa00fc002808b04ee36040098141007e00148ab8277089638446e184ef0aae1c742d385bb0466052202ace111bca155c21b931711ce386a00fc07b0027004c00f803f000a11248b4859104ee140c033805509de01fc8b1804701120b3c046865d0136023c6e4409b87e219744df808f1b6d02366e38dd9057a36d2044c067057e182c12b803f1b02370c6ea823f06160c941528aa506b2379203fc05509de00fc002844922d209dc03f8d811be6386c0a68763139e0b446f2407f80aa13bc01f8005089245a403f8df11aea1a743b1814d01e2376421b834a80ff13bc01f9169008a01fc6bf865500d6023c093916d1ae501fe022803f083a05340358de3006e481c6cb809128ad01ae2f884ef0caa1a743b1943f065e22d444088f30a325b8420a4055807e00142249169013609dc6f68d7b1c22011420e82d11bbd007e01f80050026026c171803f000a11248b48277003e458c9018dbf1c2e37bc6be834907e60114425865d02ce0ca490380371bc1007e00f82e90009007e277801f000a112413b80cf1c2e37bc1f99424803f007c0678dd0803f00fc04d8277000a140c0339203008e383470a803f000a455c6df844922d209dc277801f1f0601547b5401f807e00148ab8dbf04ee1124281805f003e01ac16890be803f42849db801e80d700fc8ab8dbf09de01561f9825a808f480c8b19317052a19e433d870b280e1dcc9fc82ff195d004e0028449008e367c0098da301da0aa4035869d000a0fcc2f89693089613bc6d44013802636aa023c0ed00d6004c01f80050116455c023843708620bc46d08371008a107402f8dbe808f0014035801301da53342258449007e00148ab86630116015432a807f07e20fdc0739549008e0bc203fcda1007e455c331806722b209a403f406b80d6004c0768005007e36b46cf8dab01164c5c6b68da1089203cc6d1406b807e01ac8b18dac80d7367400982c704ae03b4154801304ee019c6d5823f0d520b1c15f8aa88027040c0468013000a10f4076803f09de01ac2d3915b0112044c7f385bb1ff5044e6d093d91b3902260448dac80d702246d680ed000a17fc6d8875b00d502360448013000a10f4076803f011611242ff844b00aa02341f883f71b5a1954073954911ca21ccae1811281cf16ec6ce408d89de001401f808b011a169c8ad9013202e3ce4804943f116a1e62046c2c7007e00140468ff5002e039a046c76309de01ac7fc902107e607fa035d6f111ca2244458806a80ab3fc481d903f1e8219543ad869f00aa403c01b84050b4e1e02044c005087a09dc01f936b0896022423585511b3e022c9ac8127011a3682044c005089603b42ff84491b5236c46d184ef0111044e80b92a51e91004e002955f01da040c2778113002636841f894251b59004e089810309de0014aaf803f22ae03b47fd900507e20ac49e088f30025044ea74803e82131df45a84103800a112c6d440ed84ee36ba073d00501163d12068c0d1112201d2006c80910aa24cc479800c81c313bc9e840138026098206ec0211a91034645a88e52b86107c272406b80ea01ac00940cfa4060012064c0211a7502d61cc8e5a807f00fc052c02104ee352a047c3f3278e10ca01fc005089600846a2803f011e05c40bf8179000a0084a4e8d3f1a6a34dc90182d11a8e34f495b841d1a65023e01f84ef0042023c69f405d8042353201fc4490009004e32a80d0801b1a3c30787bc80130f9496a400581b203140048005002601741f8800d26b2054c01f400d801a03b410c84ef00ba004c1f8825b018901760029169002607ac0048005058e031402e9359262e054c04d80e080bb004c0068005018a084c07681d304324edcb30816c80270034002800922d2004c02e939522c6074a02ec21f262e0392009c3f10012001400680c50026458c4bd821301da) (ReplayFast.packedGroup 6 0x350c00a88a30062029422494cd0026008421084371a8e34fc69e950b005e16c49e9401584ee00846a58583002a494402e877d00261a7c32a80211a8e34dc2248d3f0be21a3c04180771a7900560108d4d02f2160c298801304ee1a7c3be855d002901462ae8531041e59a48e8847314e206e43d78a868063008469980550062455c6b840319ade023c0d78031266601440464055835e023c1e181a70e8201546b7408f800a35e2018c0310b06494422483211aea4bcc6be4031802609dc2c1844924a200c47b640518b06004c13b80511ecd02369998f4c80ab09dc6c0805500264ccc2c18d6d1ae601f60b09353041101560108d3280a349442248f65053a3d82018cf83003b10941bb4013811e00c42c1809d00fa069c04780550062014400981eb00ce028c00981eb0062014402a808f013a023403e81a707da0072046d25126661db422594cd0cee4fbca0384d502010076028808f011a056c02a807d034e00c40338093067e0074225819c81271db4a66822b27dd007601892510026019c04e8051011e4ccc15f915d00fa024c00e8391002e0e3a049ca4903662cea00ec067003a16dc175408d8062014402a808f28e64d6403e81a7011a1db41f6844b02590236018808f2b6a11aa03ec08f00aa014401880670b0601f4a0a844b02c251cc8f7808d287a135c235408d8686074203ec0a1011a023c0188067002607ac04985830d020154028915d24a2028c801807d1e6d028e2c1925122ba4ccc14a9359268619ec33c80a90ede14941a991df0bd2139c37380c3298d028604680930026077404780310b0644ec1358845106644e49288daa811b014404780312666368405080930026023c01881eb00a24ccc02a941508920232050c051011e00c499980a124063782050c08f0062160c028933324a2404204ec2b700a9024e04780310b06014413b805500264574a398daf282a36646c084e11ba9023e04982770062004c0028e091b4e480c224808f1c0a0af46f54093800a00c42248deb008a112c701817904ee38240f68012811f1a0402a80510062004c00280670b2245a40238f59059e494483e807d212d01560028e0700aa1124018405580aa374c01880511be209248b4844b244605246bf8e0f00320aa404785af1b2d023e02283f3002605fc048806d128e1ff2043c163012901560028e070062014404580132666160c92881491afe378c03e8e1480a3037400280211a8609dc0108d4b0062160c92880310b060b3c018805124ae004c0108d471a6601f469e4051806211242c182770026019c225809300aa0144a7a927123a2023a02ac01300aa00c4224844b0b0600840439251012611ac210949d00ce02744ae8e7100fa0eda04ec021014202747138e4700fa38fa050c3f303d6088204ec17f03d9024e010949d04ee07ac0338e871c920e2c1f98e5b072a144c71c408f80ce06740108d371a8a353414f820e810f160c930849505a20594294407f800a0dfa02ac03100aa164492882770042352c06482a9002607ac12b8021044a019c064827704fe0afc14c8a9680ab0154018800500420d9472a8e4d0b0607bc727807f0d52494472c407f806200140108e550b06004c92884491cb20c4c7284055804209dc05a403181b2004c0028223020e00c407b805522ba161ca398075835e13840954055806203e201fc3ed138100c6a0a80fb04ee063414a9419035e0a54031815b00470dcc423812b048e209c09440138026008c0188021047200d40308023002600c401f8215004208e4148820a807f008c0098021006208e4002874103f100c68b180d88047004c01191630046455c0028e071ba61d0412440238042352400280211a86008c0108d3b07ba34f405284491a7e00fc98f80db0d5200c201fc02100ce09dc01182bf089234fc0528d3b05520f7469e8d4d0d5a00c46a3844b077235148e88108806317c421287e6804702941ee80210526112497793431a7a34fc6a38d4d0be2109404340138026112c069401381a6008469c801300464ccc0118005209e0b3c2c88030804700140118dba806301ec7f740238406370c6d98583089249446df86a91b6a36dc00fc4250be21bba009cdc104ee00140338013003e011c7f7401f800a004c00f9359052a09dc0339343282a056c33d83031ff23fdc6c2819d06f627d43be836d14dd007e7f8941520d9004e6de81a726b20a5498b8277000a019c0bc8dc31b76160c9a1809302b619ec6e28303087a067411983970aba023a002c005007e01540459157004635bc0188023007e001402a9157003e004c0a0807f086e4c5c22591b3299a41bc23d90770aae05e43af8075275a147203fc031004600fc00280550026455c2258db50282455c6de8dc109de155c1614031800a112c00f8655004600fc002805522ae022c00980311ea205e403f8f4d07e2500203fc437299a03447a94031803e195401f8005002600c42ab807f086e238a03fc023007e01548ab801f01e236d2018c023007e01548ab8dbc8047001401f80550116007c0098031013a00dc21b844b236610148b694cd08f6169c093802300fe1d8c3c08f80813b0274011c031004600142258e0e813b00c4002809d0896377c002803f00aa112c018808b003e017c7c0875b25d102760188023007e001402a9157003e004c033858f0896)))) (q (q (ReplayFast.packedGroup 6 0x38346ef8dbd1bda1a740824041801200b600a81e8804700546d440098896002200bc30b005a01cc9e5400981ee00c48ab80130012008c00b80d30b76079200bc01701a5008e018801d2956008a01cc36d015d008e00e80310026198c01b849508120aec9c840098062455c06980090046005e00e803124d6005c0d740238062007400985a70e86072a00bc0170049002600e80310ade004c012865500ce52ac0118721038a00240cd815b01064bac05b402380620074a558131007203ec8ab8031003a49ac0d781e50ade004c012865501a6020c01140398e6e02cc018801d295601042b780130cc6488c01a80eb00ee441cb62403181b2005401083b4804b029413b8dd5004a005413b844908a2064a012c01d004a228c0624025803a005400982770172064c86690fb2666455c85c9071084a073200ec015000a380c2258106802b00740028107002a4574012401d804a00548ae8025002a022c00e80051b99009600280211a86005406c9261002609dc01092570b0634f46a58d3507e2195427d88551102112469f843324a2351a00ec01500420074930809724c200141b0401d858e0054298801304ee0084033801d004a01fc92b8d3d1a9634d41f88655055205fc27d885500f61ff4a4a8150804b036400ec01d002a45a4002807b1b4d00768ae8015802a00e400e809b00a9007600a805500724ccc028801d006201e491192d90e8211242ff802504d2004c13b8d8b1b320f4420d821080f300c46c2807b006201446c44031802a015401c933300a20074018801304ee13ec04280791baa371c6cf865507e2574203cc031002a015401c801d00a213ec042817f2666004c044865500f601e46d040898062005402a8039003a014427d808504ee0e3c6d74085a666004c13b866325b21d040b084490bfe09a4042808f0112385c6e18df3084a05f2047c3ad1b69022600983f127ca4e5a042c01304ee37546e38dc90e323742028c055007200742c4801508d610848ab80310026198c999925100a201dc6c280bd1b4200bc1fe8873224604cca45407782c2552c26b943c80a3005402a80392666004c3319157003a162492883ef0a62014404281b50026019c044869d1bc1014600a805500724ccc009866322ae00742c4925107de11ac21080310a6209dc033802f27ca0ff4044887322461d4c6ca869d1b31007601c8055002a14c4009866300ce007402883f700ee455c04d819d13ea023c2c1925127ca0fbc54081bd037629cc8ef894a8137160ca39408f8026195c00e89f50062014403cc3f1011d01de03c8077003a367a03cc077002601e432a801d0cc61a8c154809b252a23cc8fc825e813701dc00e8db080f301e413b838e80f301e4028801d002609dc80390491fee1ae4276407980ee005442e80130072005400e805107e2049c0ad96431b0901de00e8039002a0fb402a80310a62019c0bc833f00f6375c2c1855d027e29c4a8c89e280a301dc03c801d0072015400a853104ee019c8ab8583266651cc92890591fd2415c0ce805080f300e402a88a300f101de01c8055002a4ccc00e807680f3007401c8055002a14c4033858326661124a39819d010a01e40288da0810b09dc6f240798026198c04d405182f209dc0284077878a005402a80392666371a022c0130b7601dc294401d8072005402a92d904d2488c012874122de004c00e80451bce01e46da40458b16567c022407788f619b48b093ca808b004ca908044803b11243a0916f002609dc6f28dc31be6007410b4045a4060112036d64d22c20fea022c01304ee386470b850b1bc100e600a805500ee11240368085002609dc0028e091c1637346f5877d0d3e0aa4022803902e205fc6c881530596481a03bc077000a369a036c05500da00142ff8e0480db0214018806d013a004c2d9802d0c1600146e680f5074101b613b80051c120154036860b0892004c3318005064501b600a803500aa163c0428031000a1124036885d240e37346f581271b220a94aa1406d800a005402a80770892182c042801304ee019c7ff9019055201142f89301084a0afc47a88fb201a220c4019559082a01b4a7f85391689024e41c8672810b015400a9157010a004c13b80051c12382c6dd80798d3e124a03bc01500aa01dc8ab8079010b17fc049809d002609dc00294cd086e382421080851bb902760028dba81270014702407980f209dc0028e0880f301540bc8013000a11246f58e0b008a1df434f82b1007101de002838080ab0014083801300ee0fc400a8055006209dc03c818d01f61954ae8812b02b64bac06580d2811f36141e392fc81075324021847b0eae0ce203cc05501f101de02a80150a620794009866327320df202ac01500aa017400981f501ed015616380130cc614c402a80c5028e0aa400986630a6209dc04c890d025623cc0bf88430072002c46b4055802a09dc0a9805500ee020c03c805d0b0e507423d818d0026023610482588107005402a807705ee25ec04182f703e6004a041c005018e004c13b92e9031501e600981530cc600141008587283a564c24b920902460064911405580aa01de02e955303c90156298801500aa054c009859300ba5324021847b0eae03fc12c405d800a041a02ac79502a6004c13b8663000a013417b83e503161a742c9807903ed005606c80050042) (q (ReplayFast.packedGroup 6 0xfe8b48084800b002401f80bd10ba4ccc04e800501c60a141f8865502b6033c022808326e61c6447280cb19c211440474045800a00fc05e8741016e45740ad80cf010a04fc32a80e30bfe01dc1b69232804b108401240418892032a01fc03f00124ccc04e403f800a002401f8583016e01f4071403f8b06112c04383f10caa038c04780850412574423d94c9019d001601e80050516002422488a301961c64041403da2ae02f2002c09d22b209a48ab808b086e4ccca66955900f2001405680dd0b4e1a7c0498754804b009416c803d0856490a01ec0bd2c820272010c02100f5009605e80832c8210e404e4021a2d202e2000c0670002034c01080f722ae0112010c067034e00840f282c703220004069916301a90086033845b0002034c033802122ae104a010c00d0002034c07b802105ca0092010c18d0002034c01e822300424ffc201811b084203dc03382d906a9008624a800c8003069c033804f0002003401f8041012e050c01482232a361fdc424883711da0a24081811b0b660082081c0292a361fdc424883711da0a2411e81e50b760082027c04f008300348ae803f801a07ac0d38103008203dc1e7803f05665c1c18a831b06ae0b6c095832b064e1b549c88379033e07a40ba824714c500fe02080f7079e09fc08181af061604fc033800d034e00fc09581050036240c0c6410580ce07ac0c881e52956095c12a829b153100fe0ad89c1007e0fb40c8858524620792020c067034e0102081c1a70205013e0d3804e8207040c027400180360002081c04500cd00fe8eb8253007d0406281800c800b001493940ff800a065a07cc0050b9d03d600289bc81e700142a640f1800a2d4a076c0051ac903ae0028d6681cf001477f40e3800a355a070c0051d7503760028eb481b7001475b40d9800a3aaa068c0051d5d033e0028d50819700146ad40c9800a357a063c00518d103160028c6a8187001476e40bd800a355205cc0051d5902de0028d52816b001476540b3800a3b32058c0051a6102be0028ec6815b001478d40ab800a3ac2054c0051d7902960028f2a81430014780409d800a356204dc0051dd502660028ed2811f00146b0408d800a3bda044c0051e4d02160028d4e810700146b1407f800a3ba203dc0051d9101e60028ee080ef00146b44073800a3b8a037c00518cd019e00280aa80bb0014632405583d627dc4ca40518d5a038a026c6b50419012e3be855d0e5100b60a196ce8043195c0ee84ea801b0014055800d03ca0084083802d035e088c22d818d08b203c40f4404588b6104a016c0050042088c32b80ab001a07940c88107005a025c19b802b04fa03ec209814508a6016c08887ef2ab60ec2016c0050042088c055800d03ca0644083802d0b76034c9ea804188b6000622a8000805b001411180ab04f61d8c32b802d0ce203ec4759145071a538c1ef812a80631154037402d800a088c05581e503220cdc9ea967701a60ad409540218042005e00b81e8804b020404b4021801a041c01081af0036063427781e507e219742238827004a025c8b480fb2cca4f1409540258036012c0c640218036063408384ef001a07941f884830042025c0a581950cba1fbc43996ed25564a943ab81de8043458c00681e5020e006c0c684ef07e2034c00e8021137e03da010c0050036063429881e501560a540009677060a1974095806f057100360108223001a06bc00b81e9020e008c04b80270046025c00d818d003a33940884023800a006c0c680ab262e115407b80ad022100860028107001a06bc00b81e90156008404b83870fde195caad8354804300148b6812703d213bc05587630042538c28d80fb08f659dca6185a707ad00860f488b50cae556c088801d800a1154055400d802e041c00281e9001a008404b801d09de02ac0118355004a088ca2783b30255009600d83f527360634069824d0221008e002800d0156008c111801b27360002011c0fb03d2195c00280ab2bd20d52010d169262e4e549df80fb034a088a006c49d03d213bc07b800d0036088c1d58021012e530c9cd85a702220fcc9e8402181ee003400d82230756127401d81e909de0084203842d02220fcc1a74021803a003400d82230b4e195c07b801b04460a1c1d581e90cda23ac8a2884f009900760a289b1289e03ea006d39b03d2063407b84ef02220fcc00e82230132195401085a70912013408d85550efa1d6c006402181c203da00ec111031a03dc24e936d07ea4f74954811b04ae095424686a90be22b8200bc00508b202aa00ac829104e21243fa81c328a5004e0028655287e20241f88ef6801300146af844f020d00160098009002a00142258e0280270174004c009002a00846a280b10013002400b801d0026103c0f24013803a0092004c0170896008c00b8009002600940b0948708f60232012c3c10011008e13b818d003b112c00bc01504ee38440169333002a377c0048013050a007400b8022803b00b42c1800900261a8c32a801502c21d040228dbc802f01ec004c017002a00246e74017801200c400e801500260094028847b0932125402091570136377c6bd8d93002e36f2012c009002a00c400e94ab1146073c012801322ba455c0df80cb01bd0146004801d002a01442c181e880a300c400e8009004a005400985270eae010499991570892) (ReplayFast.packedGroup 6 0x2499584ef0fee1fd43fc914519e2559c23d805b021a169ca6c80ca80c716243b684950a4d0186005844f0106015c14482d10b2a00fc03080090eda53d4ac995a300bf017c24740618b6e0a2478e805f884a0102005c44f0106015c1448077089a112422580eb0196023c176800900be005c168803f0b6e4bcc212800b091e15dc09380950109017e2268057089e01dc225808f05da002401281a702860f4c02f8061081a4e0c0ac832b26120d1c4f54061889e01dc22583d3089a020c0758449019617c4352802503d602141858061171a4d24b83867680c31e2cb3486d50dc20c6c3008b6480bf069c04780eb00ee01140ce825d009649c42c191d1041d016e424883703ba167202bc0050162113c04b405580aa38643548e1e80ab1ab435f8e16804700140118047889e02c2011c0232406005a011c081003301540714005808e113c00280190046088a002c04700b2015c00c8005008e015622780f6800b01548ae9157000a016c01f83f1008e06340d780d3005e195406080332cee20bc0f48ce10255016e22d8046800b113c0024059889e003200cc019008f0014033401980aa00641638047007e113c0c84047a2de011c00b4057a2de005c999800080ab0034227800d000b1134002401980ae0084227801880a71474034867080a303b404f803e809f00ac01f402580ee023c3be80ea800b0014012404b80ee03ac047804b0109009601280ec808f113c00040458002113c0674043804e0a9c085403f83ca113c04e4039850e1fc48fc805b26ce049ca0840358102005a010c0250161005e07d844f016d004e2a88101089e113422480350072004c00b846b08420b1c01280b124060b4401f80cb004a02c41f9809d005618dc01280b104f2053c78e848f0b4e449403f4017889e1124065844f089a03ac1f9844f004a02c49018017010a49840c7809c802f020c07180250162052c00b83dd013a1094241826f11f9005e071802501620a0405e40138202113c00b80770aa2005c0198101089e11342248035007200842778043016203b400980eb019650fc3f7809d01c6498414392ab0109004e080844d089e00ac022804701d616c41fb803909de0404224844f0026239443980ef0a1e0ffa023c101089e020a022c5ff0201010e226844f01da001600280ea8043008405280890f0a10dc050809f016245a48ab80a900be01fa010c0770f0a1084022802101621f5421b809c804345a401080e1015e05ac021404587ca1e1402280b102a60764ac0883c808b1e1421082c70faa480c01f803d00870b44073403f884210dc079403d8caa032c0a7828f22ee01aa01cc101089e00cc04740358202113c019808f0202113c2ab80b6802f00cc2aa8017089e023a00bc555002d00ce22c844b00cd008e0118033274a45a400081848033008c8b48019003645740008d85046e01640c14023a2c6008a017c00101f5008e00080fb005e006400d8023004a00d407280bb02720fc409980912c6a116406f4035805e006400d8025001a1164a0a8075030e043c102402f8002006400d81a9036e05dc05f8273006a04540178761036100be139801b036e00bc0cc802502c211648f781bf00a206aa01ac455004900be00c8177004a006ca0a81b108aa105a00cc00d0bc6056c017946f00324ed2017c0252cee00d48ae815b26ba27dc01181e52bae00bc021403588b20092017c4d30036475c26784d104a60fb422a802f0e723b94090402f805e00d45b08b6b16da2da43cb8b56806b0e745e68bf312aa2d5c38380a70efa06da017c9050f562d5a011c025089e008a012c2b701d6019c01282950d0200bc96c8046805f0094017806722ae1a04051402f804a019c98b802f013a032401c80b6805f019c012808b01090096012803d007e038c0128085005e00d405b916300c602f40938153061607ec0674035807e019c01a8085001200e60298036806b038c01f8067006a020c3548449003e032a01ac0e3004a0f3c042813f008a00d4a6595130eae033c32e82a704da00e2022c0e3004a0f3c042813f017a03d4185805502b6240c067403f804a456404e403d80660182012c0e300ce009414b82692406164422482cf017a077489d88451066020c15e91390119009614b80bd01c61a0415f8067004a08fc04180b7079e0a9c16e8b410bfe0fb2012c2a704d2019c05b83cf2276453c42682e10d5a1aa403b85ff010500860338005804200f40f58005004a00fc2d385bb22b6027201fc03d000a0a0c89788e5229e44ea002c0e300421954002803f013a112c8ac808f04d2155c21b88dc807f022c01e800500be021201ec03f007a038a01fc021000a19543518285243200de225808e804300fc0108037240e02da010c0b7007e00143319207031200d4010804501861d8c03d8780808b19541f8848300be01cc3b1814d09de5bb2010c03f240e00d40c49169000a008405580db0b760fc4277876303fd00fe0028655008a033c27a804f00f245a43b1813b007e034404d83f109065bb201fc005019e013c03c876309ea198c8ab803f0042030c0e0807ba40603c201fc079007e0014027805f013901e60278005008a033c32a80b50166022c8ab83f101b201ec06b887319c2112c04c404f800a011428182d1016a022cab74045819e01140488999000901160429169016d))) (q (q (ReplayFast.packedGroup 5 0x2c4019808f01d6008c05e80ff051a5514472846b10fe50fc210853326a1008ea3e80668017019c0058011010601bc0628023005203ac34e802f019600b42f880c90b1230b4a7f860118521b8403880fe805f1124033402d8066023c0088083005203ac002803d016100a62268066803f125401f400b8066023c00280b1000601dc00f80c90eb61554014803f009e014400b8145001500a603b801f0192004404180050162019c93082d30109007e00f8023019e00140588033011e019c930843728fa563404280bd04ba0a344914023804200fa00fc0770042007c01f40218022020c00280b100ce0d74020401f803e0dd4042401f80ce001405883e90037113407540118066023c00280b1003602f40148011019213bc0a780130745006e00280b10066023c03380032abe013c02880170286546c3fa914529c60324008c8a300cd002e32b827d2a361fdc3fa88ed228a014a001c00b002e000400880030892113c01080bd01964d9414992ef007e020c0a18279084a4bfc36640118022002c00b8001000a011a008c019006a002e002800b001a025c00d818d003e16343b695930256004400c80432dde06ba00fc00b01fa002c00d818d006607a43be8005012e003403382790022006435689a111e6210c31c94412e0a04aa008c00b0036063432e800d0006034c9f68005012e09e401981e9001a019c01f92dd07e204ac066824709f64c2a005c44d05a200fc2278021005600cc04783f101d6002c03b85950cba18dc13c80090eda47bcac9815f019e180c042400b889e112406580eb0066023c3be879505a200fc0108003017a001413c800b058e0a4c445804906061a94597400b81d600640118055003e020a001c0030002005c01981e9056e063400680670016004401f94050ba206bcb30812b270e131c1df929c8023000c000801700660adc0c68005012e00341fb806501fa47bc0aa82d48007113c00580030012112c04780210bfe0bb403b4003889e002c0118011007e0adc3058005004203ac07c8421089656340478017005a1fcc92a83f10fde12dc3fb8849106e031c02e865d0832121c17c8809008a0abc155836909ee000c9c180848023002c15b844f01d6008416880170ba20d8c21c8a3f0eae0044225931f1402012c0224011810a0c2c00b813d03d60014064816f00225c2401b400b83d6015c0058067001a046c017805b007e00c496e88d304aa0cb40d7403180b600fc00580670236015c14480cd0062123a02dc00b005e00cc0f4801b031a00340f591a92aa606bcb30812a80171134225844f01d6002c0418057051200a40478061002e050c02f803f00c6) (ReplayFast.packedGroup 4 0x1c940d740098026113c004801900ae00a401f847b00220a1c0128081002e162ca6e8873009e008c00f8033011e03ac32a86a300da53ec3ab8020804b015c00c8011005200fc02780090046007c0198425089e03ac04186a30b0600e447985ff004a2682008c003002100a624a80088047008c088844f0195008e22480128043564c0674007800e508a004c0050012011c0064009801200a40068021007e113c24e80228053006401a800d00060044014800d004200fc00c86550d460a1c227849d086e021490685a72502480c07f4029803e00a2010c01f004200a602c80ea8043003400180210021008e00280b102960212010c00900321a8c0028059016200aca7740198016006200fc44d0027002c0018067001a064400f4011889e03b2005c003001603b422782228017002c008800c8017002c0198003000a004404b800103d2005c16480132aa60f94095845b031a195401082a304fa001404b80030002005c16495530256115408883f301d100860008017000a025c22a82ef022209a41f9860322fe06ba009c00b08b600440058355002203f40c6803303d219540058001002e001404b823b07e6004c18e812b19c223942804013802200042c380168023113c005c00b00260324010803f0052019c020800b0aa2019c0088083000a)) (q (ReplayFast.packedGroup 3 0x44058800301da002c07182870002002421c844d0802558407540138002004400180ed000a02c400580e30cae0034042800f00ee16241c387ef0066023c00483f119c2033ca0e8034801f1ae4271400d80220014058800301da002c07182870066023c004853f019e033427d836d001a005408b804f001e5ab4a8d400d8016004407180050162000c076800100124d0400692a90196020c2d386b507e609c2008c44f0001003621c803b0805001e3b1865529de19bc00388e48003003400080170b0e000c11186570012003400580030002005ca0e812b000a025c07b8223050e00cc0f4801d022253ec29487ef02be) (ReplayFast.packedGroup 2 0x1801101da002c0718001000a1a8c00d40058006004400480c901da0014058800b01c60a1c019808f0002001c00d40098022000c0768657000a02c400580e3000200240068085004e0e1c3fb88ed001e01dc2c48013007e005404186b5009a46fc05e4015800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42257 : (runProg 6 (evenMask 217) (s42257,get4 s42257 0) p42257).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [32] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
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
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h38 h68 h85 h94 h102 h103 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s42257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3388,Z7429,(R u1 Z3 1)⟩,⟨Z914,Z5159,Z914,Z914⟩,⟨(R (R Z1759 u97 97) u102 102),Z5769,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨Z2641,(R (R Z6862 u4 4) u68 68),Z2641,Z2641⟩⟩,⟨⟨(R u8 Z367 8),Z3644,Z7648,(R u8 Z367 8)⟩,⟨Z1107,Z5292,Z1107,Z1107⟩,⟨Z2134,(R (R Z5973 u4 4) u68 68),Z2134,Z2134⟩,⟨Z2806,Z7003,Z2806,Z2806⟩⟩,⟨⟨Z603,Z3829,Z7850,Z603⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5454,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2299,Z6539,Z2299,Z2299⟩,⟨(R u57 Z2955 57),Z7135,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z747,Z5078,Z747,Z747⟩,⟨(R u30 Z1503 30),Z5637,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2471,(R (R Z6762 u4 4) u68 68),Z2471,Z2471⟩,⟨Z3234,Z7286,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3441,Z7460,(R u65 Z31 65)⟩,⟨(R u27 Z941 27),Z5180,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1818,(R Z5819 u120 120),Z1818,Z1818⟩,⟨Z2658,Z6892,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z450 65),Z3707,Z7737,(R u65 Z450 65)⟩,⟨(R Z1147 u94 94),Z5324,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2161,(R (R Z6000 u4 4) u68 68),Z2161,Z2161⟩,⟨Z2862,Z7029,Z2862,Z2862⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z3866,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u27 Z1374 27),Z5494,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2368,Z6628,Z2368,Z2368⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7166,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z774,Z5096,Z774,Z774⟩,⟨(R u30 Z1521 30),Z5671,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u121 Z2523 121),(R (R Z6783 u4 4) u68 68),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3270,Z7318,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3517,Z7483,(R u1 Z99 1)⟩,⟨Z1004,Z5214,Z1004,Z1004⟩,⟨(R u37 Z1882 37),(R Z5857 u120 120),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2687,Z6924,Z2687,Z2687⟩⟩,⟨⟨Z501,Z3750,Z7765,Z501⟩,⟨(R Z1198 u85 85),Z5368,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2252 108),Z6040,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z2878,Z7060,Z2878,Z2878⟩⟩,⟨⟨Z684,Z4507,Z684,Z684⟩,⟨(R u91 Z1393 91),(R Z5538 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2401,(R (R Z6723 u4 4) u68 68),Z2401,Z2401⟩,⟨Z3105,Z7197,Z3105,Z3105⟩⟩,⟨⟨Z806,Z5116,Z806,Z806⟩,⟨(R u91 Z1591 91),Z5706,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2563,(R (R Z6803 u4 4) u68 68),Z2563,Z2563⟩,⟨Z3289,Z7367,Z3289,Z3289⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3603,Z7540,(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5246,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u8 Z2029 8),(R (R Z5955 u4 4) u68 68),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6957,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u91 Z550 91),Z3795,Z7810,(R u91 Z550 91)⟩,⟨Z1223,(R Z5408 u120 120),Z1223,Z1223⟩,⟨(R u108 Z2269 108),Z6197,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2939 121),Z7089,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z712,Z5059,Z712,Z712⟩,⟨(R u91 Z1426 91),Z5598,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2450,(R (R Z6743 u4 4) u68 68),Z2450,Z2450⟩,⟨(R u30 Z3176 30),Z7248,(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5138,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1650,Z5741,Z1650,Z1650⟩,⟨Z2587,(R (R Z6844 u4 4) u68 68),Z2587,Z2587⟩,⟨Z3323,Z7394,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3408,Z7444,(R u1 Z9 1)⟩,⟨Z924,Z5164,Z924,Z924⟩,⟨(R (R Z1763 u97 97) u102 102),Z5774,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2646,(R (R Z6872 u4 4) u68 68),Z2646,Z2646⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3661,Z7656,(R u8 (R Z374 u4 4) 8)⟩,⟨(R u30 Z1112 30),Z5296,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R Z2138 u44 44),(R (R Z5981 u4 4) u68 68),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2811,Z7008,Z2811,Z2811⟩⟩,⟨⟨Z618,Z3835,Z618,Z618⟩,⟨Z1321,Z5466,Z1321,Z1321⟩,⟨Z2335,Z6570,Z2335,Z2335⟩,⟨(R u121 Z2976 121),Z7143,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z754,Z5083,Z754,Z754⟩,⟨(R u30 Z1507 30),(R Z5647 u120 120),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2475,(R (R Z6767 u4 4) u68 68),Z2475,Z2475⟩,⟨Z3247,Z7299,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3447,Z7465,(R u1 Z41 1)⟩,⟨(R u91 Z967 91),Z5184,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1830,(R Z5839 u120 120),Z1830,Z1830⟩,⟨Z2662,Z6902,Z2662,Z2662⟩⟩,⟨⟨Z472,Z3718,Z7744,Z472⟩,⟨Z1158,(R Z5336 u120 120),Z1158,Z1158⟩,⟨Z2188,(R (R Z6010 u4 4) u68 68),Z2188,Z2188⟩,⟨Z2866,Z7036,Z2866,Z2866⟩⟩,⟨⟨Z672,Z3881,Z672,Z672⟩,⟨(R u91 Z1380 91),Z5500,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2377 u102 102) u109 109),Z6692,(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨Z3063,Z7171,Z3063,Z3063⟩⟩,⟨⟨Z778,Z5101,Z778,Z778⟩,⟨(R u30 Z1526 30),Z5690,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2544,(R (R Z6788 u4 4) u68 68),Z2544,Z2544⟩,⟨Z3274,Z7338,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3524,Z7488,(R u1 Z104 1)⟩,⟨(R Z1015 u4 4),Z5224,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u103 (R u101 Z1985 101) 103),(R Z5863 u120 120),(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,⟨(R Z2694 u120 120),Z6930,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z508,Z3756,Z7782,Z508⟩,⟨Z1202,Z5372,Z1202,Z1202⟩,⟨(R u108 Z2257 108),Z6066,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z2884,Z7068,Z2884,Z2884⟩⟩,⟨⟨(R u30 Z688 30),Z4911,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u27 Z1397 27),(R Z5573 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u103 Z2417 103),(R (R Z6728 u4 4) u68 68),(R u103 Z2417 103),(R u103 Z2417 103)⟩,⟨(R u57 Z3117 57),Z7201,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z815,Z5121,Z815,Z815⟩,⟨(R u91 Z1598 91),Z5712,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2573,(R (R Z6820 u4 4) u68 68),Z2573,Z2573⟩,⟨Z3300,Z7374,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u8 Z306 8),Z3616,Z7544,(R u8 Z306 8)⟩,⟨Z1095,(R Z5254 u120 120),Z1095,Z1095⟩,⟨(R u103 Z2042 103),(R (R Z5959 u4 4) u68 68),(R u103 Z2042 103),(R u103 Z2042 103)⟩,⟨Z2771,Z6974,Z2771,Z2771⟩⟩,⟨⟨(R u91 Z558 91),Z3813,Z7815,(R u91 Z558 91)⟩,⟨Z1238,Z5424,Z1238,Z1238⟩,⟨(R u108 Z2273 108),Z6261,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2943 121),Z7093,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z720 u94 94),Z5064,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1447,Z5605,Z1447,Z1447⟩,⟨(R Z2458 u44 44),(R (R Z6747 u4 4) u68 68),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3192,Z7257,Z3192,Z3192⟩⟩,⟨⟨(R Z878 u85 85),Z5146,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1654 u94 94),(R Z5747 u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2591,(R (R Z6848 u4 4) u68 68),Z2591,Z2591⟩,⟨Z3337,Z7401,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3417,Z7449,(R u1 Z16 1)⟩,⟨Z929,Z5171,Z929,Z929⟩,⟨(R Z1787 u39 39),Z5778,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2650,(R (R Z6876 u4 4) u68 68),Z2650,Z2650⟩⟩,⟨⟨(R u1 Z411 1),Z3668,Z7664,(R u1 Z411 1)⟩,⟨Z1133,(R Z5308 u120 120),Z1133,Z1133⟩,⟨(R u108 Z2145 108),(R (R Z5990 u4 4) u68 68),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R Z2829 u39 39),Z7013,(R Z2829 u39 39),(R Z2829 u39 39)⟩⟩,⟨⟨(R Z639 u5 5),Z3854,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1347,Z5470,Z1347,Z1347⟩,⟨Z2342,Z6605,Z2342,Z2342⟩,⟨(R u121 Z2980 121),Z7148,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z759,Z5087,Z759,Z759⟩,⟨(R u30 Z1511 30),Z5653,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u108 Z2479 108),(R (R Z6773 u4 4) u68 68),(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨Z3262,Z7304,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3489,Z7475,(R u1 Z45 1)⟩,⟨(R u91 Z977 91),Z5190,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1849 108),(R Z5847 u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2666,Z6909,Z2666,Z2666⟩⟩,⟨⟨Z481,Z3739,Z7755,Z481⟩,⟨(R u21 Z1164 21),Z5358,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2197 108),(R (R Z6016 u4 4) u68 68),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2870,Z7043,Z2870,Z2870⟩⟩,⟨⟨Z676,Z3885,Z676,Z676⟩,⟨(R u91 Z1384 91),Z5507,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2382,(R (R Z6713 u4 4) u68 68),Z2382,Z2382⟩,⟨(R Z3076 u44 44),Z7182,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u8 Z785 8),Z5107,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u27 Z1560 27),Z5695,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2553,(R (R Z6792 u4 4) u68 68),Z2553,Z2553⟩,⟨Z3278,Z7356,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3568,Z7510,(R u65 Z129 65)⟩,⟨Z1028,Z5234,Z1028,Z1028⟩,⟨(R u103 (R u101 Z1995 101) 103),(R Z5870 u120 120),(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,⟨(R Z2698 u120 120),Z6937,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3762,Z7793,(R u27 Z518 27)⟩,⟨Z1208,Z5377,Z1208,Z1208⟩,⟨(R u108 Z2261 108),Z6082,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2929 57),Z7076,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z698,Z5000,Z698,Z698⟩,⟨(R u27 Z1402 27),(R Z5583 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2435,(R (R Z6732 u4 4) u68 68),Z2435,Z2435⟩,⟨(R u121 Z3138 121),Z7210,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z825 u72 72),Z5128,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u30 Z1621 30),Z5732,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2579,(R (R Z6825 u4 4) u68 68),Z2579,Z2579⟩,⟨Z3309,Z7384,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u103 Z344 103),Z3620,Z7559,(R u103 Z344 103)⟩,⟨(R u21 Z1099 21),Z5261,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u57 Z2070 57),(R (R Z5963 u4 4) u68 68),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2778 u38 38),Z6992,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z577,Z3818,Z7838,Z577⟩,⟨(R (R Z1252 u72 72) u120 120),Z5433,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u37 Z2281 37),Z6285,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2947 57),Z7112,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z724,(R Z5069 u120 120),Z724,Z724⟩,⟨(R u21 Z1461 21),Z5612,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2463,(R (R Z6752 u4 4) u68 68),Z2463,Z2463⟩,⟨(R Z3206 u94 94),Z7267,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z898,Z5150,Z898,Z898⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5751,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2600,(R (R Z6853 u4 4) u68 68),Z2600,Z2600⟩,⟨Z3373,Z7406,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3433,Z7455,(R u65 Z21 65)⟩,⟨Z933,Z5176,Z933,Z933⟩,⟨(R u103 Z1797 103),(R Z5784 u120 120),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2654,(R (R Z6880 u4 4) u68 68),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z434 65),Z3691,Z7675,(R u65 Z434 65)⟩,⟨(R (R Z1142 u85 85) u94 94),Z5314,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u108 Z2156 108),(R (R Z5996 u4 4) u68 68),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u103 Z2852 103),Z7023,(R u103 Z2852 103),(R u103 Z2852 103)⟩⟩,⟨⟨(R Z644 u5 5),Z3861,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1356 u94 94),Z5487,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R Z2353 u38 38),Z6618,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7160,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z765,Z5091,Z765,Z765⟩,⟨(R u30 Z1515 30),Z5665,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u57 Z2490 57),(R (R Z6777 u4 4) u68 68),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3266,Z7310,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3496,Z7479,(R u65 Z69 65)⟩,⟨Z985,Z5197,Z985,Z985⟩,⟨Z1856,Z5851,Z1856,Z1856⟩,⟨Z2675,Z6915,Z2675,Z2675⟩⟩,⟨⟨Z488,Z3745,Z7761,Z488⟩,⟨Z1183,Z5362,Z1183,Z1183⟩,⟨(R u108 Z2205 108),(R (R Z6024 u4 4) u68 68),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z2874,Z7049,Z2874,Z2874⟩⟩,⟨⟨Z680,Z4139,Z680,Z680⟩,⟨(R u91 Z1389 91),Z5531,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2389,(R (R Z6717 u4 4) u68 68),Z2389,Z2389⟩,⟨Z3096,Z7192,Z3096,Z3096⟩⟩,⟨⟨(R u8 Z794 8),Z5112,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u91 Z1584 91),Z5699,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2558,(R (R Z6798 u4 4) u68 68),Z2558,Z2558⟩,⟨Z3283,Z7360,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3579,Z7530,(R u8 Z261 8)⟩,⟨(R Z1039 u68 68),Z5242,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u103 (R u101 Z1999 101) 103),Z5946,(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨(R u37 Z2712 37),Z6942,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u27 Z531 27),Z3776,Z7806,(R u27 Z531 27)⟩,⟨(R u8 Z1213 8),Z5402,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u108 Z2265 108),Z6098,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2933 121),Z7080,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z704,(R Z5038 u120 120),Z704,Z704⟩,⟨(R u91 Z1422 91),(R Z5594 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2443,(R (R Z6738 u4 4) u68 68),Z2443,Z2443⟩,⟨(R u30 Z3167 30),Z7232,(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩,⟨⟨(R Z829 u72 72),(R Z5134 u120 120),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1640,Z5737,Z1640,Z1640⟩,⟨Z2583,(R (R Z6839 u4 4) u68 68),Z2583,Z2583⟩,⟨(R Z3316 u120 120),Z7389,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u8 Z357 8),Z3637,Z7643,(R u8 Z357 8)⟩,⟨(R u30 (R u21 Z1103 21) 30),Z5265,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z5969 u4 4) u68 68),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R (R (R Z2802 u102 102) u117 117) u120 120),Z6997,(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R (R Z2802 u102 102) u117 117) u120 120)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3824,Z7842,(R (R Z590 u4 4) u44 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5440,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2290 37),Z6341,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2951 57),Z7129,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z733,Z5073,Z733,Z733⟩,⟨(R Z1496 u94 94),Z5629,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u108 Z2467 108),(R (R Z6758 u4 4) u68 68),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨(R Z3210 u94 94),Z7271,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z908,Z5154,Z908,Z908⟩,⟨Z1726,(R Z5757 u120 120),Z1726,Z1726⟩,⟨Z2623,(R (R Z6858 u4 4) u68 68),Z2623,Z2623⟩,⟨Z3380,Z7410,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3390,Z7430,(R u1 Z5 1)⟩,⟨Z918,(R Z5161 u120 120),Z918,Z918⟩,⟨(R (R Z1760 u97 97) u102 102),(R Z5770 u120 120),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨Z2642,(R (R Z6869 u4 4) u68 68),Z2642,Z2642⟩⟩,⟨⟨(R u8 Z368 8),Z3645,Z7649,(R u8 Z368 8)⟩,⟨Z1108,Z5293,Z1108,Z1108⟩,⟨Z2135,(R (R Z5974 u4 4) u68 68),Z2135,Z2135⟩,⟨Z2807,Z7004,Z2807,Z2807⟩⟩,⟨⟨(R u108 Z604 108),Z3830,Z7852,(R u108 Z604 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5460 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2329,Z6540,Z2329,Z2329⟩,⟨(R u121 Z2973 121),Z7137,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z751,Z5079,Z751,Z751⟩,⟨(R u30 Z1504 30),(R Z5639 u120 120),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u108 Z2472 108),(R (R Z6763 u4 4) u68 68),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3239,Z7288,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3443,Z7462,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u27 Z944 27),Z5181,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1819,(R Z5824 u120 120),Z1819,Z1819⟩,⟨Z2659,Z6893,Z2659,Z2659⟩⟩,⟨⟨Z455,Z3708,Z7740,Z455⟩,⟨Z1148,Z5325,Z1148,Z1148⟩,⟨Z2162,(R (R Z6005 u4 4) u68 68),Z2162,Z2162⟩,⟨Z2863,Z7030,Z2863,Z2863⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z3868,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u27 Z1377 27),(R Z5495 u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2371,Z6660,Z2371,Z2371⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7167,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z775,(R Z5098 u120 120),Z775,Z775⟩,⟨(R u30 Z1522 30),Z5684,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u121 Z2529 121),(R (R Z6784 u4 4) u68 68),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3271,Z7333,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3519,Z7484,(R u1 Z100 1)⟩,⟨Z1011,Z5215,Z1011,Z1011⟩,⟨(R u37 Z1883 37),(R Z5858 u120 120),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2688,Z6926,Z2688,Z2688⟩⟩,⟨⟨Z504,Z3752,Z7767,Z504⟩,⟨Z1199,(R Z5369 u120 120),Z1199,Z1199⟩,⟨(R u108 Z2254 108),Z6042,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z2879,Z7062,Z2879,Z2879⟩⟩,⟨⟨(R u30 Z685 30),(R Z4539 u120 120),(R u30 Z685 30),(R u30 Z685 30)⟩,⟨Z1394,Z5539,Z1394,Z1394⟩,⟨(R Z2403 u39 39),(R (R Z6725 u4 4) u68 68),(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨(R u57 Z3106 57),Z7198,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z807,Z5117,Z807,Z807⟩,⟨(R u91 Z1592 91),Z5707,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2568,(R (R Z6804 u4 4) u68 68),Z2568,Z2568⟩,⟨Z3291,Z7371,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3604,Z7541,(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5247,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u8 Z2030 8),(R (R Z5956 u4 4) u68 68),(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2753,Z6958,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z554 91),Z3799,Z7811,(R u91 Z554 91)⟩,⟨Z1228,Z5409,Z1228,Z1228⟩,⟨(R u108 Z2270 108),Z6201,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2940 121),Z7090,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z715,Z5061,Z715,Z715⟩,⟨(R u91 Z1427 91),Z5600,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2451,(R (R Z6744 u4 4) u68 68),Z2451,Z2451⟩,⟨(R u30 Z3178 30),Z7249,(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5141,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1651,Z5742,Z1651,Z1651⟩,⟨Z2588,(R (R Z6845 u4 4) u68 68),Z2588,Z2588⟩,⟨Z3325,Z7395,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3412,Z7445,(R u1 Z10 1)⟩,⟨Z925,Z5165,Z925,Z925⟩,⟨Z1765,(R Z5775 u120 120),Z1765,Z1765⟩,⟨Z2647,(R (R Z6873 u4 4) u68 68),Z2647,Z2647⟩⟩,⟨⟨(R u8 Z377 8),Z3663,Z7661,(R u8 Z377 8)⟩,⟨(R u30 Z1113 30),Z5297,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R Z2140 u44 44),(R (R Z5982 u4 4) u68 68),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2813,Z7010,Z2813,Z2813⟩⟩,⟨⟨Z621,Z3837,Z621,Z621⟩,⟨(R u30 Z1324 30),Z5467,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2336,Z6572,Z2336,Z2336⟩,⟨(R u121 Z2977 121),Z7144,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z755,(R Z5084 u120 120),Z755,Z755⟩,⟨(R u30 Z1508 30),(R Z5648 u120 120),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2476,(R (R Z6769 u4 4) u68 68),Z2476,Z2476⟩,⟨Z3258,Z7301,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3449,Z7466,(R u1 Z42 1)⟩,⟨(R u91 Z970 91),(R Z5187 u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1845,Z5841,Z1845,Z1845⟩,⟨Z2663,Z6905,Z2663,Z2663⟩⟩,⟨⟨Z475,Z3719,Z7745,Z475⟩,⟨(R u21 Z1161 21),Z5341,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z2193 u44 44),(R (R Z6012 u4 4) u68 68),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2867,Z7038,Z2867,Z2867⟩⟩,⟨⟨Z673,Z3882,Z673,Z673⟩,⟨(R u91 Z1381 91),(R Z5503 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2379 u102 102) u109 109),Z6693,(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨(R Z3073 u44 44),Z7172,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R u8 Z779 8),Z5103,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1553,Z5691,Z1553,Z1553⟩,⟨Z2545,(R (R Z6789 u4 4) u68 68),Z2545,Z2545⟩,⟨Z3275,Z7339,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3525,Z7502,(R u65 Z125 65)⟩,⟨Z1016,Z5230,Z1016,Z1016⟩,⟨(R u103 (R u101 Z1986 101) 103),(R Z5864 u120 120),(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨(R Z2695 u120 120),Z6931,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z509,Z3757,Z7783,Z509⟩,⟨(R u8 Z1204 8),Z5373,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u108 Z2258 108),Z6068,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z2885,Z7070,Z2885,Z2885⟩⟩,⟨⟨Z689,Z4931,Z689,Z689⟩,⟨(R u27 Z1398 27),Z5575,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2418,(R (R Z6729 u4 4) u68 68),Z2418,Z2418⟩,⟨(R u57 Z3118 57),Z7203,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z819,(R Z5123 u120 120),Z819,Z819⟩,⟨Z1606,(R Z5713 u120 120),Z1606,Z1606⟩,⟨Z2574,(R (R Z6821 u4 4) u68 68),Z2574,Z2574⟩,⟨Z3302,Z7375,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3617,Z7545,(R u8 Z308 8)⟩,⟨(R u21 Z1096 21),Z5255,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R Z5960 u4 4) u68 68),(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨(R Z2774 u38 38),Z6976,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z560,Z3814,Z7834,Z560⟩,⟨(R Z1249 u120 120),Z5430,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2274 108),Z6262,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2944 121),Z7108,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z721 u94 94),Z5065,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u30 (R u21 Z1449 21) 30),Z5606,(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨(R Z2460 u44 44),(R (R Z6748 u4 4) u68 68),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3196,Z7261,Z3196,Z3196⟩⟩,⟨⟨Z883,Z5147,Z883,Z883⟩,⟨(R Z1655 u94 94),(R Z5748 u120 120),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2592,(R (R Z6850 u4 4) u68 68),Z2592,Z2592⟩,⟨Z3339,Z7402,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3420,Z7450,(R u1 Z17 1)⟩,⟨Z930,Z5172,Z930,Z930⟩,⟨(R Z1788 u39 39),(R Z5779 u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2651,(R (R Z6877 u4 4) u68 68),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z415 1),Z3670,Z7665,(R u1 Z415 1)⟩,⟨Z1134,(R Z5309 u120 120),Z1134,Z1134⟩,⟨Z2150,(R (R Z5992 u4 4) u68 68),Z2150,Z2150⟩,⟨(R Z2830 u39 39),Z7014,(R Z2830 u39 39),(R Z2830 u39 39)⟩⟩,⟨⟨(R Z640 u5 5),Z3858,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1353,Z5472,Z1353,Z1353⟩,⟨Z2345,Z6613,Z2345,Z2345⟩,⟨(R u121 Z2981 121),Z7150,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z760,Z5088,Z760,Z760⟩,⟨(R u30 Z1512 30),(R Z5659 u120 120),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u108 Z2480 108),(R (R Z6774 u4 4) u68 68),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3263,Z7305,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3491,Z7476,(R u65 Z66 65)⟩,⟨(R u91 Z979 91),Z5191,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1850,(R Z5848 u120 120),Z1850,Z1850⟩,⟨Z2667,Z6911,Z2667,Z2667⟩⟩,⟨⟨Z482,Z3741,Z7756,Z482⟩,⟨Z1180,(R Z5359 u120 120),Z1180,Z1180⟩,⟨(R u108 Z2198 108),(R (R Z6018 u4 4) u68 68),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z2871,Z7045,Z2871,Z2871⟩⟩,⟨⟨(R u30 Z677 30),Z3887,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1385 91),Z5518,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2383,(R (R Z6714 u4 4) u68 68),Z2383,Z2383⟩,⟨(R Z3077 u44 44),Z7183,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R u8 Z786 8),Z5108,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u27 Z1566 27),Z5696,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2554,(R (R Z6794 u4 4) u68 68),Z2554,Z2554⟩,⟨Z3279,Z7357,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,Z7523,(R u65 Z130 65)⟩,⟨Z1033,Z5235,Z1033,Z1033⟩,⟨(R u103 (R u101 Z1996 101) 103),(R Z5871 u120 120),(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,⟨(R Z2699 u120 120),Z6938,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u27 Z520 27),Z3763,Z7803,(R u27 Z520 27)⟩,⟨(R u8 Z1209 8),(R Z5378 u120 120),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2262 108),Z6084,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2930 121),Z7077,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z699,(R Z5008 u120 120),Z699,Z699⟩,⟨(R u27 Z1403 27),Z5587,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2437,(R (R Z6733 u4 4) u68 68),Z2437,Z2437⟩,⟨(R u121 Z3144 121),Z7214,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z826,Z5129,Z826,Z826⟩,⟨(R u30 Z1622 30),(R Z5734 u120 120),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2580,(R (R Z6826 u4 4) u68 68),Z2580,Z2580⟩,⟨(R Z3311 u120 120),Z7385,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3632,Z7563,(R (R Z347 u69 69) u72 72)⟩,⟨(R u30 (R u21 Z1100 21) 30),Z5262,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u57 Z2076 57),(R (R Z5965 u4 4) u68 68),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z2779 u38 38),Z6993,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3820,Z7839,(R (R Z587 u4 4) u44 44)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5434,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u37 Z2284 37),Z6317,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2948 57),Z7113,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z726,Z5070,Z726,Z726⟩,⟨(R u21 Z1467 21),(R Z5613 u120 120),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2464,(R (R Z6754 u4 4) u68 68),Z2464,Z2464⟩,⟨(R Z3207 u94 94),Z7268,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z904,Z5151,Z904,Z904⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5752,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2606,(R (R Z6854 u4 4) u68 68),Z2606,Z2606⟩,⟨Z3375,Z7407,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3436,Z7457,(R u65 Z22 65)⟩,⟨Z934,Z5177,Z934,Z934⟩,⟨Z1801,(R Z5785 u120 120),Z1801,Z1801⟩,⟨Z2655,(R (R Z6881 u4 4) u68 68),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z437 65),Z3692,Z7676,(R u65 Z437 65)⟩,⟨(R (R Z1143 u85 85) u94 94),Z5317,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u108 Z2157 108),(R (R Z5997 u4 4) u68 68),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R (R Z2854 u117 117) u120 120),Z7025,(R (R Z2854 u117 117) u120 120),(R (R Z2854 u117 117) u120 120)⟩⟩,⟨⟨Z656,Z3862,Z656,Z656⟩,⟨(R Z1358 u94 94),(R Z5490 u120 120),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2354 u38 38),Z6621,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7162,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z771,Z5092,Z771,Z771⟩,⟨(R u30 Z1517 30),(R Z5668 u120 120),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u57 Z2493 57),(R (R Z6778 u4 4) u68 68),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3267,Z7312,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3508,Z7480,(R u65 Z70 65)⟩,⟨Z989,Z5205,Z989,Z989⟩,⟨(R u108 Z1858 108),Z5852,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2676,Z6916,Z2676,Z2676⟩⟩,⟨⟨Z497,Z3746,Z7762,Z497⟩,⟨Z1184,Z5363,Z1184,Z1184⟩,⟨Z2222,(R (R Z6026 u4 4) u68 68),Z2222,Z2222⟩,⟨Z2875,Z7050,Z2875,Z2875⟩⟩,⟨⟨(R u30 Z681 30),Z4183,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1390 91),Z5535,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2392,(R (R Z6719 u4 4) u68 68),Z2392,Z2392⟩,⟨(R u108 Z3097 108),Z7193,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u8 Z795 8),Z5113,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u91 Z1585 91),(R Z5702 u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2560,(R (R Z6800 u4 4) u68 68),Z2560,Z2560⟩,⟨Z3284,Z7362,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3598,Z7531,(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1040 u68 68),(R Z5243 u120 120),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u103 (R u101 Z2000 101) 103),Z5950,(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,⟨(R u37 Z2714 37),Z6944,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z534,Z3778,Z7807,Z534⟩,⟨(R u8 Z1218 8),Z5403,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2266 108),Z6100,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2934 121),Z7081,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z706,(R Z5043 u120 120),Z706,Z706⟩,⟨(R u91 Z1423 91),Z5595,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2444,(R (R Z6739 u4 4) u68 68),Z2444,Z2444⟩,⟨Z3172,Z7233,Z3172,Z3172⟩⟩,⟨⟨Z830,Z5135,Z830,Z830⟩,⟨Z1641,Z5738,Z1641,Z1641⟩,⟨Z2584,(R (R Z6840 u4 4) u68 68),Z2584,Z2584⟩,⟨Z3317,Z7390,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3639,Z7644,(R u8 Z361 8)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z5266,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨Z2117,(R (R Z5970 u4 4) u68 68),Z2117,Z2117⟩,⟨(R (R (R Z2803 u102 102) u117 117) u120 120),Z6999,(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R (R Z2803 u102 102) u117 117) u120 120)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3825,Z7844,(R (R Z591 u4 4) u44 44)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5443,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2291 37),Z6370,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2952 57),Z7131,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z735,Z5074,Z735,Z735⟩,⟨(R (R Z1498 u85 85) u94 94),Z5631,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u108 Z2468 108),(R (R Z6759 u4 4) u68 68),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3211,Z7278,Z3211,Z3211⟩⟩,⟨⟨Z909,Z5155,Z909,Z909⟩,⟨(R Z1734 u38 38),Z5758,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2626,(R (R Z6859 u4 4) u68 68),Z2626,Z2626⟩,⟨Z3382,Z7424,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3394,Z7431,(R u1 Z6 1)⟩,⟨Z920,Z5162,Z920,Z920⟩,⟨(R (R Z1761 u97 97) u102 102),Z5771,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨Z2644,(R (R Z6870 u4 4) u68 68),Z2644,Z2644⟩⟩,⟨⟨(R u8 Z369 8),Z3647,Z7650,(R u8 Z369 8)⟩,⟨(R u30 Z1110 30),(R Z5294 u120 120),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2136,(R (R Z5975 u4 4) u68 68),Z2136,Z2136⟩,⟨Z2808,Z7005,Z2808,Z2808⟩⟩,⟨⟨(R u108 Z610 108),Z3832,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5463,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2330,Z6561,Z2330,Z2330⟩,⟨(R u121 Z2974 121),Z7140,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z752,Z5081,Z752,Z752⟩,⟨(R u30 Z1505 30),Z5641,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u108 Z2473 108),(R (R Z6764 u4 4) u68 68),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3245,Z7289,Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z35,Z3445,Z7463,Z35⟩,⟨(R u27 Z945 27),Z5182,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1821,(R Z5834 u120 120),Z1821,Z1821⟩,⟨Z2660,Z6897,Z2660,Z2660⟩⟩,⟨⟨Z459,Z3713,Z7742,Z459⟩,⟨(R u21 Z1151 21),Z5327,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2168,(R (R Z6006 u4 4) u68 68),Z2168,Z2168⟩,⟨Z2864,Z7031,Z2864,Z2864⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z3875,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1378 91),Z5496,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2374,Z6665,Z2374,Z2374⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7168,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z776,Z5099,Z776,Z776⟩,⟨(R u30 Z1524 30),Z5688,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z6785 u4 4) u68 68),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3272,Z7335,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3521,Z7486,(R u1 Z101 1)⟩,⟨(R Z1012 u4 4),Z5221,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u37 Z1885 37),(R Z5859 u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2689,Z6927,Z2689,Z2689⟩⟩,⟨⟨Z506,Z3754,Z7773,Z506⟩,⟨(R Z1200 u85 85),Z5370,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2255 108),Z6046,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z2881,Z7064,Z2881,Z2881⟩⟩,⟨⟨Z686,(R Z4659 u120 120),Z686,Z686⟩,⟨(R u27 Z1395 27),Z5567,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2406 u39 39),(R (R Z6726 u4 4) u68 68),(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨(R u57 Z3110 57),Z7199,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z809,Z5119,Z809,Z809⟩,⟨(R u91 Z1596 91),Z5708,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2570,(R (R Z6805 u4 4) u68 68),Z2570,Z2570⟩,⟨Z3293,Z7372,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z3613,Z7542,(R (R Z298 u69 69) u102 102)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5251,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u8 Z2031 8),(R (R Z5957 u4 4) u68 68),(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2758,Z6972,Z2758,Z2758⟩⟩,⟨⟨(R u91 Z555 91),Z3810,Z7812,(R u91 Z555 91)⟩,⟨Z1229,(R Z5412 u120 120),Z1229,Z1229⟩,⟨(R u108 Z2271 108),Z6225,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2941 121),Z7091,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z718 u94 94),Z5062,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u91 Z1428 91),Z5603,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2455,(R (R Z6745 u4 4) u68 68),Z2455,Z2455⟩,⟨Z3186,Z7253,Z3186,Z3186⟩⟩,⟨⟨(R u65 Z859 65),(R Z5144 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1652,(R Z5743 u120 120),Z1652,Z1652⟩,⟨Z2589,(R (R Z6846 u4 4) u68 68),Z2589,Z2589⟩,⟨Z3326,Z7397,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3413,Z7447,(R u1 Z11 1)⟩,⟨Z926,(R Z5168 u120 120),Z926,Z926⟩,⟨Z1773,Z5776,Z1773,Z1773⟩,⟨Z2648,(R (R Z6874 u4 4) u68 68),Z2648,Z2648⟩⟩,⟨⟨Z406,Z3665,Z7662,Z406⟩,⟨Z1114,(R Z5299 u120 120),Z1114,Z1114⟩,⟨(R Z2141 u44 44),(R (R Z5983 u4 4) u68 68),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2815,Z7011,Z2815,Z2815⟩⟩,⟨⟨Z624,Z3839,Z624,Z624⟩,⟨Z1327,Z5468,Z1327,Z1327⟩,⟨Z2339,Z6578,Z2339,Z2339⟩,⟨(R u121 Z2978 121),Z7146,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z757,Z5085,Z757,Z757⟩,⟨(R u30 Z1509 30),(R Z5649 u120 120),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2477,(R (R Z6770 u4 4) u68 68),Z2477,Z2477⟩,⟨Z3259,Z7302,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,Z7467,(R u1 Z43 1)⟩,⟨(R u91 Z971 91),(R Z5188 u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z1846 108),(R Z5843 u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2664,Z6907,Z2664,Z2664⟩⟩,⟨⟨Z478,Z3722,Z7746,Z478⟩,⟨(R u21 Z1162 21),Z5342,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2194 u44 44),(R (R Z6013 u4 4) u68 68),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2868,Z7039,Z2868,Z2868⟩⟩,⟨⟨(R u30 Z674 30),Z3883,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1382 91),(R Z5504 u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2380 u102 102) u109 109),Z6696,(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨Z3074,Z7176,Z3074,Z3074⟩⟩,⟨⟨(R u8 Z782 8),Z5105,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u27 Z1558 27),Z5693,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2547,(R (R Z6790 u4 4) u68 68),Z2547,Z2547⟩,⟨Z3276,Z7341,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3545,Z7504,(R u65 Z126 65)⟩,⟨Z1022,(R Z5231 u120 120),Z1022,Z1022⟩,⟨(R u103 (R u101 Z1987 101) 103),(R Z5865 u120 120),(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,⟨(R Z2696 u120 120),Z6934,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z510,Z3758,Z7789,Z510⟩,⟨Z1205,Z5375,Z1205,Z1205⟩,⟨(R u108 Z2259 108),Z6070,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2915 57),Z7072,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u30 Z690 30),Z4968,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u27 Z1399 27),(R Z5581 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u103 Z2426 103),(R (R Z6730 u4 4) u68 68),(R u103 Z2426 103),(R u103 Z2426 103)⟩,⟨(R u57 Z3124 57),Z7205,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z822,Z5126,Z822,Z822⟩,⟨(R u30 Z1619 30),Z5715,(R u30 Z1619 30),(R u30 Z1619 30)⟩,⟨Z2577,(R (R Z6823 u4 4) u68 68),Z2577,Z2577⟩,⟨Z3303,Z7376,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z3618,Z7552,(R (R Z326 u5 5) u39 39)⟩,⟨(R u30 (R u21 Z1097 21) 30),Z5256,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨Z2064,(R (R Z5961 u4 4) u68 68),Z2064,Z2064⟩,⟨(R Z2776 u38 38),Z6979,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z565,Z3816,Z7835,Z565⟩,⟨(R (R Z1250 u72 72) u120 120),Z5431,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u108 Z2275 108),Z6264,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2945 121),Z7109,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z722 u94 94),Z5066,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u30 (R u21 Z1455 21) 30),Z5607,(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨(R Z2461 u44 44),(R (R Z6749 u4 4) u68 68),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3198,Z7263,Z3198,Z3198⟩⟩,⟨⟨Z887,Z5148,Z887,Z887⟩,⟨(R Z1656 u94 94),(R Z5749 u120 120),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2593,(R (R Z6851 u4 4) u68 68),Z2593,Z2593⟩,⟨Z3341,Z7403,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3425,Z7451,(R (R u1 Z18 1) u5 5)⟩,⟨Z931,(R Z5174 u120 120),Z931,Z931⟩,⟨(R Z1791 u39 39),Z5780,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2652,(R (R Z6878 u4 4) u68 68),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z417 1),Z3689,Z7673,(R u1 Z417 1)⟩,⟨Z1137,Z5312,Z1137,Z1137⟩,⟨(R u108 Z2154 108),(R (R Z5993 u4 4) u68 68),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R Z2831 u39 39),Z7015,(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨(R Z642 u5 5),Z3859,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1354 u94 94),Z5479,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R Z2350 u38 38),Z6614,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2982 121),Z7151,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z761,Z5089,Z761,Z761⟩,⟨(R u30 Z1513 30),Z5660,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2481,(R (R Z6775 u4 4) u68 68),Z2481,Z2481⟩,⟨Z3264,Z7306,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3493,Z7477,(R u65 Z67 65)⟩,⟨(R u91 Z980 91),Z5192,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 Z1852 108),(R Z5849 u120 120),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2668,Z6912,Z2668,Z2668⟩⟩,⟨⟨Z484,Z3742,Z7758,Z484⟩,⟨Z1181,Z5360,Z1181,Z1181⟩,⟨(R u108 Z2201 108),(R (R Z6021 u4 4) u68 68),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z2872,Z7047,Z2872,Z2872⟩⟩,⟨⟨Z678,Z3890,Z678,Z678⟩,⟨(R u91 Z1387 91),Z5525,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2385,(R (R Z6715 u4 4) u68 68),Z2385,Z2385⟩,⟨Z3089,Z7188,Z3089,Z3089⟩⟩,⟨⟨Z787,Z5109,Z787,Z787⟩,⟨(R u27 Z1571 27),Z5697,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2556,(R (R Z6796 u4 4) u68 68),Z2556,Z2556⟩,⟨Z3281,Z7358,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3574,Z7526,(R Z139 u68 68)⟩,⟨(R Z1036 u68 68),Z5236,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u103 (R u101 Z1997 101) 103),Z5872,(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,⟨(R u37 Z2703 37),Z6940,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u27 Z522 27),Z3765,Z7804,(R u27 Z522 27)⟩,⟨(R u8 Z1211 8),Z5379,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u108 Z2263 108),Z6088,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2931 121),Z7078,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z701,Z5010,Z701,Z701⟩,⟨(R u27 Z1404 27),Z5589,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2438,(R (R Z6734 u4 4) u68 68),Z2438,Z2438⟩,⟨(R (R Z3155 u109 109) u117 117),Z7228,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨(R Z827 u72 72),Z5131,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1626,Z5735,Z1626,Z1626⟩,⟨Z2581,(R (R Z6827 u4 4) u68 68),Z2581,Z2581⟩,⟨(R Z3314 u120 120),Z7386,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3633,Z7564,(R u8 Z355 8)⟩,⟨(R u21 Z1101 21),Z5263,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u121 Z2093 121),(R (R Z5966 u4 4) u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2797,Z6995,Z2797,Z2797⟩⟩,⟨⟨(R Z588 u44 44),Z3821,Z7840,(R Z588 u44 44)⟩,⟨Z1254,Z5436,Z1254,Z1254⟩,⟨(R u37 Z2285 37),Z6319,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2949 57),Z7114,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z728,Z5071,Z728,Z728⟩,⟨(R (R Z1494 u85 85) u94 94),Z5614,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2465,(R (R Z6755 u4 4) u68 68),Z2465,Z2465⟩,⟨(R Z3208 u94 94),Z7269,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z905,Z5152,Z905,Z905⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5755,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2616,(R (R Z6855 u4 4) u68 68),Z2616,Z2616⟩,⟨Z3376,Z7408,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,Z7458,(R u65 Z25 65)⟩,⟨Z935,Z5178,Z935,Z935⟩,⟨(R u103 Z1808 103),Z5805,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2656,(R (R Z6882 u4 4) u68 68),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z441 65),Z3694,Z7680,(R u65 Z441 65)⟩,⟨(R (R Z1145 u85 85) u94 94),Z5322,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u108 Z2158 108),(R (R Z5998 u4 4) u68 68),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2860,Z7026,Z2860,Z2860⟩⟩,⟨⟨(R Z665 u69 69),Z3863,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1364 27),Z5491,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2355 u38 38),Z6622,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7163,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z772,Z5093,Z772,Z772⟩,⟨(R u30 Z1519 30),Z5669,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2511,(R (R Z6779 u4 4) u68 68),Z2511,Z2511⟩,⟨Z3268,Z7314,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3510,Z7481,(R u65 Z71 65)⟩,⟨Z993,Z5208,Z993,Z993⟩,⟨(R u108 Z1861 108),(R Z5853 u120 120),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2677,Z6917,Z2677,Z2677⟩⟩,⟨⟨Z498,Z3747,Z7763,Z498⟩,⟨(R Z1196 u85 85),Z5366,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2250 108),Z6034,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z2876,Z7051,Z2876,Z2876⟩⟩,⟨⟨Z682,Z4247,Z682,Z682⟩,⟨(R u91 Z1391 91),Z5536,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2394,(R (R Z6721 u4 4) u68 68),Z2394,Z2394⟩,⟨(R u108 Z3098 108),Z7194,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨(R u8 Z797 8),Z5114,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u91 Z1586 91),(R Z5703 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2561,(R (R Z6801 u4 4) u68 68),Z2561,Z2561⟩,⟨Z3285,Z7364,Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3601,Z7533,(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1041 u68 68),Z5244,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u103 Z2009 103),(R (R Z5953 u4 4) u68 68),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6951,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u91 Z544 91),Z3787,Z7808,(R u91 Z544 91)⟩,⟨(R u8 Z1220 8),(R Z5404 u120 120),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u108 Z2267 108),Z6136,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2935 121),Z7085,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z708,Z5045,Z708,Z708⟩,⟨(R u91 Z1424 91),Z5596,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2445,(R (R Z6740 u4 4) u68 68),Z2445,Z2445⟩,⟨(R u30 Z3173 30),Z7234,(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5136,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1642,(R Z5739 u120 120),Z1642,Z1642⟩,⟨Z2585,(R (R Z6842 u4 4) u68 68),Z2585,Z2585⟩,⟨Z3319,Z7391,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3641,Z7646,(R u8 Z362 8)⟩,⟨(R u21 Z1105 21),Z5271,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2122,(R (R Z5971 u4 4) u68 68),Z2122,Z2122⟩,⟨(R (R Z2804 u102 102) u117 117),Z7000,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩⟩,⟨⟨Z592,Z3826,Z7846,Z592⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5444,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2294 37),Z6372,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2953 57),Z7133,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z737,Z5076,Z737,Z737⟩,⟨(R u30 Z1501 30),(R Z5634 u120 120),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2469,(R (R Z6760 u4 4) u68 68),Z2469,Z2469⟩,⟨Z3219,Z7280,Z3219,Z3219⟩⟩,⟨⟨Z911,Z5156,Z911,Z911⟩,⟨(R Z1735 u38 38),Z5762,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2627,(R (R Z6860 u4 4) u68 68),Z2627,Z2627⟩,⟨Z3384,Z7426,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3395,Z7432,(R u1 Z7 1)⟩,⟨Z923,Z5163,Z923,Z923⟩,⟨(R Z1762 u97 97),Z5772,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2645,(R (R Z6871 u4 4) u68 68),Z2645,Z2645⟩⟩,⟨⟨(R u8 Z373 8),Z3649,Z7652,(R u8 Z373 8)⟩,⟨Z1111,Z5295,Z1111,Z1111⟩,⟨Z2137,(R (R Z5976 u4 4) u68 68),Z2137,Z2137⟩,⟨Z2810,Z7007,Z2810,Z2810⟩⟩,⟨⟨(R Z612 u68 68),Z3833,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1307,Z5464,Z1307,Z1307⟩,⟨Z2332,Z6569,Z2332,Z2332⟩,⟨(R u121 Z2975 121),Z7141,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z753,Z5082,Z753,Z753⟩,⟨(R u30 Z1506 30),(R Z5643 u120 120),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u108 Z2474 108),(R (R Z6765 u4 4) u68 68),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3246,Z7295,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3446,Z7464,(R u1 Z40 1)⟩,⟨(R u91 Z964 91),(R Z5183 u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1824,Z5838,Z1824,Z1824⟩,⟨Z2661,Z6901,Z2661,Z2661⟩⟩,⟨⟨Z471,Z3716,Z7743,Z471⟩,⟨(R u21 Z1152 21),Z5329,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2170,(R (R Z6007 u4 4) u68 68),Z2170,Z2170⟩,⟨Z2865,Z7032,Z2865,Z2865⟩⟩,⟨⟨Z671,Z3880,Z671,Z671⟩,⟨(R u91 Z1379 91),(R Z5499 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2376 u102 102) u109 109),Z6676,(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨Z3052,Z7170,Z3052,Z3052⟩⟩,⟨⟨Z777,Z5100,Z777,Z777⟩,⟨(R u30 Z1525 30),(R Z5689 u120 120),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2541,(R (R Z6787 u4 4) u68 68),Z2541,Z2541⟩,⟨Z3273,Z7337,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3522,Z7487,(R u1 Z103 1)⟩,⟨(R Z1014 u4 4),Z5223,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z5860,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨Z2693,Z6928,Z2693,Z2693⟩⟩,⟨⟨Z507,Z3755,Z7775,Z507⟩,⟨Z1201,Z5371,Z1201,Z1201⟩,⟨(R u108 Z2256 108),Z6062,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z2882,Z7065,Z2882,Z2882⟩⟩,⟨⟨(R u30 Z687 30),Z4687,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u27 Z1396 27),Z5571,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u103 Z2416 103),(R (R Z6727 u4 4) u68 68),(R u103 Z2416 103),(R u103 Z2416 103)⟩,⟨(R u57 Z3111 57),Z7200,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z813,Z5120,Z813,Z813⟩,⟨(R u91 Z1597 91),Z5710,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2571,(R (R Z6819 u4 4) u68 68),Z2571,Z2571⟩,⟨Z3294,Z7373,Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z300,Z3614,Z7543,Z300⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5252,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R Z2032 u38 38) u39 39),(R (R Z5958 u4 4) u68 68),(R (R Z2032 u38 38) u39 39),(R (R Z2032 u38 38) u39 39)⟩,⟨Z2764,Z6973,Z2764,Z2764⟩⟩,⟨⟨(R u91 Z557 91),Z3811,Z7814,(R u91 Z557 91)⟩,⟨Z1232,(R Z5414 u120 120),Z1232,Z1232⟩,⟨(R u108 Z2272 108),Z6258,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2942 121),Z7092,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z719,Z5063,Z719,Z719⟩,⟨(R u91 Z1429 91),(R Z5604 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2456 u44 44),(R (R Z6746 u4 4) u68 68),(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3187,Z7255,Z3187,Z3187⟩⟩,⟨⟨(R u65 Z866 65),Z5145,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1653 u94 94),Z5745,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2590,(R (R Z6847 u4 4) u68 68),Z2590,Z2590⟩,⟨Z3327,Z7399,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3415,Z7448,(R u1 Z15 1)⟩,⟨Z927,Z5169,Z927,Z927⟩,⟨(R Z1786 u39 39),Z5777,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2649,(R (R Z6875 u4 4) u68 68),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z408 1),Z3666,Z7663,(R u1 Z408 1)⟩,⟨(R u30 Z1115 30),Z5301,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u108 Z2144 108),(R (R Z5984 u4 4) u68 68),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R Z2827 u39 39),Z7012,(R Z2827 u39 39),(R Z2827 u39 39)⟩⟩,⟨⟨Z628,Z3840,Z628,Z628⟩,⟨Z1331,(R Z5469 u120 120),Z1331,Z1331⟩,⟨Z2341,Z6585,Z2341,Z2341⟩,⟨(R u121 Z2979 121),Z7147,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z758,Z5086,Z758,Z758⟩,⟨(R u30 Z1510 30),Z5652,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u108 Z2478 108),(R (R Z6771 u4 4) u68 68),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3260,Z7303,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3488,Z7474,(R u1 Z44 1)⟩,⟨(R u91 Z973 91),(R Z5189 u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1847,Z5846,Z1847,Z1847⟩,⟨Z2665,Z6908,Z2665,Z2665⟩⟩,⟨⟨Z480,Z3724,Z7754,Z480⟩,⟨(R u21 Z1163 21),(R Z5348 u120 120),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z2195 u44 44),(R (R Z6014 u4 4) u68 68),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z2869,Z7041,Z2869,Z2869⟩⟩,⟨⟨Z675,Z3884,Z675,Z675⟩,⟨(R u91 Z1383 91),(R Z5505 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2381 u102 102),Z6700,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R Z3075 u44 44),Z7180,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z783,Z5106,Z783,Z783⟩,⟨(R u27 Z1559 27),(R Z5694 u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2551,(R (R Z6791 u4 4) u68 68),Z2551,Z2551⟩,⟨Z3277,Z7354,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3566,Z7506,(R u65 Z127 65)⟩,⟨Z1026,Z5233,Z1026,Z1026⟩,⟨(R u103 (R u101 Z1988 101) 103),(R Z5869 u120 120),(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨Z2697,Z6936,Z2697,Z2697⟩⟩,⟨⟨Z511,Z3760,Z7791,Z511⟩,⟨(R u8 Z1207 8),Z5376,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u108 Z2260 108),Z6072,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2916 57),Z7074,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u30 Z691 30),Z4981,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u27 Z1401 27),(R Z5582 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2431 u109 109),(R (R Z6731 u4 4) u68 68),(R Z2431 u109 109),(R Z2431 u109 109)⟩,⟨(R u121 Z3132 121),Z7207,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z824 u72 72),Z5127,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u30 Z1620 30),Z5730,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2578,(R (R Z6824 u4 4) u68 68),Z2578,Z2578⟩,⟨Z3306,Z7383,Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z343,Z3619,Z7558,Z343⟩,⟨(R u21 Z1098 21),Z5257,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u57 Z2067 57),(R (R Z5962 u4 4) u68 68),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2777 u38 38),Z6980,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z566,Z3817,Z7836,Z566⟩,⟨(R (R Z1251 u72 72) u120 120),Z5432,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u37 Z2278 37),Z6280,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2946,Z7110,Z2946,Z2946⟩⟩,⟨⟨(R Z723 u94 94),Z5067,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 (R u21 Z1456 21) 30),Z5608,(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩,⟨(R u108 Z2462 108),(R (R Z6750 u4 4) u68 68),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3201,Z7266,Z3201,Z3201⟩⟩,⟨⟨Z896,Z5149,Z896,Z896⟩,⟨(R Z1658 u94 94),Z5750,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2594,(R (R Z6852 u4 4) u68 68),Z2594,Z2594⟩,⟨Z3372,Z7405,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3432,Z7452,(R u65 Z19 65)⟩,⟨Z932,Z5175,Z932,Z932⟩,⟨(R u103 Z1796 103),(R Z5783 u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2653,(R (R Z6879 u4 4) u68 68),Z2653,Z2653⟩⟩,⟨⟨Z429,Z3690,Z7674,Z429⟩,⟨Z1140,Z5313,Z1140,Z1140⟩,⟨(R u108 Z2155 108),(R (R Z5994 u4 4) u68 68),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2850,Z7022,Z2850,Z2850⟩⟩,⟨⟨(R Z643 u5 5),Z3860,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1355 u94 94),Z5481,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R Z2351 u38 38),Z6616,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7159,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z764,Z5090,Z764,Z764⟩,⟨(R u30 Z1514 30),Z5661,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2485,(R (R Z6776 u4 4) u68 68),Z2485,Z2485⟩,⟨Z3265,Z7308,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,Z7478,(R u65 Z68 65)⟩,⟨(R u91 Z982 91),Z5196,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u108 Z1855 108),Z5850,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2670,Z6913,Z2670,Z2670⟩⟩,⟨⟨Z485,Z3743,Z7759,Z485⟩,⟨Z1182,Z5361,Z1182,Z1182⟩,⟨(R u108 Z2203 108),(R (R Z6022 u4 4) u68 68),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z2873,Z7048,Z2873,Z2873⟩⟩,⟨⟨(R u30 Z679 30),Z3891,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u91 Z1388 91),Z5529,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2388,(R (R Z6716 u4 4) u68 68),Z2388,Z2388⟩,⟨(R u108 Z3095 108),Z7190,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨(R u8 Z792 8),(R Z5111 u120 120),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u91 Z1580 91),(R Z5698 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2557,(R (R Z6797 u4 4) u68 68),Z2557,Z2557⟩,⟨Z3282,Z7359,Z3282,Z3282⟩⟩⟩,⟨⟨⟨Z247,Z3575,Z7529,Z247⟩,⟨(R Z1038 u68 68),Z5241,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u103 (R u101 Z1998 101) 103),Z5938,(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6941,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u27 Z528 27),Z3774,Z7805,(R u27 Z528 27)⟩,⟨Z1212,(R Z5399 u120 120),Z1212,Z1212⟩,⟨(R u108 Z2264 108),Z6094,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2932 121),Z7079,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z702,Z5011,Z702,Z702⟩,⟨(R u91 Z1421 91),Z5593,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2439,(R (R Z6736 u4 4) u68 68),Z2439,Z2439⟩,⟨Z3158,Z7230,Z3158,Z3158⟩⟩,⟨⟨(R Z828 u72 72),Z5132,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1631,Z5736,Z1631,Z1631⟩,⟨Z2582,(R (R Z6828 u4 4) u68 68),Z2582,Z2582⟩,⟨(R Z3315 u120 120),Z7388,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3635,Z7565,(R u8 Z356 8)⟩,⟨(R u21 Z1102 21),(R Z5264 u120 120),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u121 Z2106 121),(R (R Z5967 u4 4) u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R (R Z2800 u102 102) u117 117) u120 120),Z6996,(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R (R Z2800 u102 102) u117 117) u120 120)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3823,Z7841,(R (R Z589 u4 4) u44 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5439 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2287 37),Z6325,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2950 57),Z7128,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z731,Z5072,Z731,Z731⟩,⟨(R (R Z1495 u85 85) u94 94),Z5625,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u108 Z2466 108),(R (R Z6756 u4 4) u68 68),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨(R Z3209 u94 94),Z7270,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z906,(R Z5153 u120 120),Z906,Z906⟩,⟨Z1712,Z5756,Z1712,Z1712⟩,⟨Z2621,(R (R Z6857 u4 4) u68 68),Z2621,Z2621⟩,⟨Z3378,Z7409,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3439,Z7459,(R u65 Z26 65)⟩,⟨Z936,(R Z5179 u120 120),Z936,Z936⟩,⟨Z1811,(R Z5813 u120 120),Z1811,Z1811⟩,⟨Z2657,(R (R Z6883 u4 4) u68 68),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z443 65),Z3696,Z7683,(R u65 Z443 65)⟩,⟨(R (R Z1146 u85 85) u94 94),(R Z5323 u120 120),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨Z2160,(R (R Z5999 u4 4) u68 68),Z2160,Z2160⟩,⟨Z2861,Z7027,Z2861,Z2861⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z3864,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u27 Z1365 27),Z5493,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2367,Z6624,Z2367,Z2367⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7164,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z773,Z5095,Z773,Z773⟩,⟨(R u30 Z1520 30),Z5670,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u121 Z2516 121),(R (R Z6781 u4 4) u68 68),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3269,Z7317,Z3269,Z3269⟩⟩⟩,⟨⟨⟨Z88,Z3512,Z7482,Z88⟩,⟨Z1002,Z5210,Z1002,Z1002⟩,⟨(R Z1867 u68 68),Z5854,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2681,Z6922,Z2681,Z2681⟩⟩,⟨⟨Z499,Z3749,Z7764,Z499⟩,⟨(R Z1197 u85 85),Z5367,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2251 108),Z6038,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z2877,Z7053,Z2877,Z2877⟩⟩,⟨⟨(R u30 Z683 30),Z4463,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1392 91),Z5537,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2395,(R (R Z6722 u4 4) u68 68),Z2395,Z2395⟩,⟨Z3100,Z7196,Z3100,Z3100⟩⟩,⟨⟨Z804,Z5115,Z804,Z804⟩,⟨(R u91 Z1590 91),(R Z5704 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2562,(R (R Z6802 u4 4) u68 68),Z2562,Z2562⟩,⟨Z3288,Z7366,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3602,Z7536,(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u21 Z1044 21),Z5245,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2011,(R (R Z5954 u4 4) u68 68),Z2011,Z2011⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6954,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u91 Z548 91),Z3789,Z7809,(R u91 Z548 91)⟩,⟨(R u8 Z1221 8),Z5405,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u108 Z2268 108),Z6170,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2938 121),Z7087,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z710,(R Z5053 u120 120),Z710,Z710⟩,⟨(R u91 Z1425 91),Z5597,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2449,(R (R Z6742 u4 4) u68 68),Z2449,Z2449⟩,⟨(R u30 Z3174 30),Z7236,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨(R u1 Z840 1),Z5137,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1649,Z5740,Z1649,Z1649⟩,⟨Z2586,(R (R Z6843 u4 4) u68 68),Z2586,Z2586⟩,⟨Z3321,Z7393,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u8 Z363 8),Z3642,Z7647,(R u8 Z363 8)⟩,⟨(R u30 Z1106 30),(R Z5273 u120 120),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2126,(R (R Z5972 u4 4) u68 68),Z2126,Z2126⟩,⟨(R (R Z2805 u102 102) u120 120),Z7001,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u108 Z598 108),Z3828,Z7849,(R u108 Z598 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5450 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2296 37),Z6393,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2954 57),Z7134,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z739,Z5077,Z739,Z739⟩,⟨(R u30 Z1502 30),Z5635,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2470,(R (R Z6761 u4 4) u68 68),Z2470,Z2470⟩,⟨Z3233,Z7285,Z3233,Z3233⟩⟩,⟨⟨Z913,Z5158,Z913,Z913⟩,⟨(R Z1737 u38 38),Z5768,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2630,(R (R Z6861 u4 4) u68 68),Z2630,Z2630⟩,⟨Z3386,Z7428,Z3386,Z3386⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42257 ok42257)
