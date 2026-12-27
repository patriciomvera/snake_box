import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s17048 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140754065293406) (lf 57349) (lf 57349)) (node (lf 104465417232550) (lf 990879885260718112) (lf 104465417232550) (lf 104465417232550)) (lf 135255434215590) (lf 3424627)) (node (node (lf 11544002701) (lf 882780300064096264) (lf 11544002701) (lf 11544002701)) (node (lf 12416622745) (lf 17180917870) (lf 12416622745) (lf 12416622745)) (lf 8657969201) (lf 109964048269376)) (node (node (lf 103914654638235) (lf 846753703142064140) (lf 103914654638235) (lf 103914654638235)) (lf 141300197744801) (lf 70927023726687) (lf 9371954901322555981888)) (node (node (lf 125905692565667) (lf 120952588042254) (lf 125905692565667) (lf 125905692565667)) (lf 1117015867253227672) (lf 3178785) (lf 806234503587856410))) (node (node (node (lf 1335443) (lf 9445363544462503018504) (lf 1335443) (lf 1335443)) (node (lf 11216124835161333661736) (lf 8707655926492527198244) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 8121098281) (lf 16107044931)) (node (node (lf 954862087519273106) (lf 693631310173945868) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 35738222026797) (lf 8117450201319434911804) (lf 35738222026797) (lf 35738222026797)) (lf 9224480056518695862450) (lf 131956697071716)) (node (node (lf 121508719730829) (lf 792718200033984526) (lf 121508719730829) (lf 121508719730829)) (lf 116561655931012) (lf 70927023743041) (lf 9372026976508780085344)) (node (node (lf 11342766215) (lf 129752707727386) (lf 11342766215) (lf 11342766215)) (lf 138553297895580) (lf 3408183) (lf 792723702357032996))) (node (node (node (lf 1351813) (lf 6051252706886319079432) (lf 1351813) (lf 1351813)) (node (lf 93091568025198314593337380) (lf 9445795905419894161444) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 13429788191944845590572) (lf 138549069316126)) (node (node (lf 10805780631) (lf 693631314737446924) (lf 10805780631) (lf 10805780631)) (node (lf 7084401006900703232156) (lf 1153029265337073732) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 974951) (lf 8855473069064303984668)) (node (node (lf 104464343359642) (lf 792723697592205326) (lf 104464343359642) (lf 104464343359642)) (lf 876635) (lf 3162371) (lf 806234502379896840)) (node (node (lf 828759099802157192) (lf 84669778083866) (lf 828759099802157192) (lf 828759099802157192)) (lf 70925010329633) (lf 3342667) (lf 1466462))) (node (node (node (lf 9740205152083657170948) (lf 9127460872) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1564851) (lf 13154107460) (lf 1564851) (lf 1564851)) (lf 13503584177088541573166) (lf 131952938975276)) (node (node (lf 102265185861787) (lf 738667312084975628) (lf 102265185861787) (lf 102265185861787)) (lf 12819325087) (lf 70926889492573) (lf 8265006130714777223212)) (node (node (lf 123708011454617) (lf 17180917774) (lf 123708011454617) (lf 123708011454617)) (lf 14832804037) (lf 3293453) (lf 806241099718197260)) (node (node (lf 103915728511117) (lf 140748226822176) (lf 103915728511117) (lf 103915728511117)) (lf 7315693637) (lf 3277151) (lf 882808885621522483)))) (node (node (node (node (lf 90119) (lf 5682227753418909384712) (lf 90119) (lf 90119)) (node (lf 104465417232550) (lf 1153009474127773728) (lf 104465417232550) (lf 104465417232550)) (lf 8121098343) (lf 3539321)) (node (node (lf 1215997189164187654) (lf 1062924286098538504) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 16711622825) (lf 8117450194722365145136) (lf 16711622825) (lf 16711622825)) (lf 16175169712) (lf 138551351017536)) (node (node (lf 14832345243) (lf 882782500161093644) (lf 14832345243) (lf 14832345243)) (lf 141300197630113) (lf 1153061709118619838) (lf 9298276011418640646208)) (node (node (lf 125906229469349) (lf 1153051255569743886) (lf 125906229469349) (lf 125906229469349)) (lf 6376087579) (lf 3195173) (lf 990890334647713818))) (node (node (node (lf 2483101701) (lf 846751500762988552) (lf 2483101701) (lf 2483101701)) (node (lf 1080961229026328744) (lf 8707709969688055742500) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 7449976939) (lf 86871887822876)) (node (node (lf 2080579607) (lf 792710503452491788) (lf 2080579607) (lf 2080579607)) (node (lf 68723570860085) (lf 990895279497248828) (lf 68723570860085) (lf 68723570860085)) (lf 8389566517) (lf 136355548954736)) (node (node (lf 18144022421519) (lf 84669777526798) (lf 18144022421519) (lf 18144022421519)) (lf 1892553) (lf 70926889525345) (lf 9150666049822886068324)) (node (node (lf 2751782921) (lf 7231970438291049119770) (lf 2751782921) (lf 2751782921)) (lf 69825498701855) (lf 3350935) (lf 98417297440804))) (node (node (node (lf 1006706695) (lf 8117288043145546956808) (lf 1006706695) (lf 1006706695)) (node (lf 16443154597) (lf 11811815472) (lf 16443154597) (lf 16443154597)) (lf 139104127590573) (lf 105564391079976)) (node (node (lf 1319065) (lf 6493974566855176880140) (lf 1319065) (lf 1319065)) (node (lf 9298023808193998979228) (lf 120952588042320) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 2023655) (lf 8855301933377975222302)) (node (node (lf 18144022470681) (lf 90166262005774) (lf 18144022470681) (lf 18144022470681)) (lf 184724396580936) (lf 3318163) (lf 882803942382665736)) (node (node (lf 59926672416805) (lf 6493992592248802672672) (lf 59926672416805) (lf 59926672416805)) (lf 70925010214945) (lf 3260753) (lf 901171))) (node (node (node (lf 900812294652502150) (lf 9127706632) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1564823) (lf 14764703824) (lf 1564823) (lf 1564823)) (lf 62129856946257) (lf 131953073193006)) (node (node (lf 18143888236557) (lf 9395896332) (lf 18143888236557) (lf 18143888236557)) (lf 17114325151) (lf 139105067180253) (lf 8855337969871575646252)) (node (node (lf 1008911880453079192) (lf 1062946276330831886) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1761367) (lf 3244303) (lf 990890333708189708)) (node (node (lf 130304812884133) (lf 792721501656055840) (lf 130304812884133) (lf 130304812884133)) (lf 59930162274341) (lf 3440993) (lf 103366106398780)))) (node (node (node (node (lf 286739) (lf 6493884492663606050824) (lf 286739) (lf 286739)) (node (lf 62125695688749) (lf 120957285662756) (lf 62125695688749) (lf 62125695688749)) (lf 8121016361) (lf 3539325)) (node (node (lf 5570256915) (lf 990866692194926600) (lf 5570256915) (lf 5570256915)) (node (lf 105016045559963) (lf 96763332132912) (lf 105016045559963) (lf 105016045559963)) (lf 2007267) (lf 138551887888456)) (node (node (lf 12684894365) (lf 990868891218182156) (lf 12684894365) (lf 12684894365)) (lf 9445602264933327044768) (lf 70927023841401) (lf 8855473093253559795784)) (node (node (lf 6641602578041397330052) (lf 8707583863400931000346) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12839492374438441861204) (lf 3359023) (lf 12013797408))) (node (node (node (lf 4630814725) (lf 1062924286097997832) (lf 4630814725) (lf 4630814725)) (node (lf 434227) (lf 882795694300626980) (lf 434227) (lf 434227)) (lf 1941613) (lf 139648446742556)) (node (node (lf 10671546515) (lf 990868890009583628) (lf 10671546515) (lf 10671546515)) (node (lf 35738221912093) (lf 1062957271447371844) (lf 35738221912093) (lf 35738221912093)) (lf 16712114357) (lf 139654620758136)) (node (node (lf 52228882915343) (lf 882793492458504206) (lf 52228882915343) (lf 52228882915343)) (lf 5436416069) (lf 70926621089857) (lf 9372081028500401651824)) (node (node (lf 2751766537) (lf 8707745992987516633114) (lf 2751766537) (lf 2751766537)) (lf 12913153249393756520478) (lf 3178821) (lf 11812134960))) (node (node (node (lf 11208302727) (lf 90169080578056) (lf 11208302727) (lf 11208302727)) (node (lf 974887) (lf 140749300564016) (lf 974887) (lf 974887)) (lf 138554573168812) (lf 138549740404776)) (node (node (lf 12416458905) (lf 9445453618654073847820) (lf 12416458905) (lf 12416458905)) (node (lf 4228243487) (lf 1153042459476607068) (lf 4228243487) (lf 4228243487)) (lf 2056315) (lf 9150485872852442087464)) (node (node (lf 53328528777241) (lf 11811553294) (lf 53328528777241) (lf 53328528777241)) (lf 5839167571) (lf 3178761) (lf 98415418392584)) (node (node (lf 33538124849165) (lf 96767761055776) (lf 33538124849165) (lf 33538124849165)) (lf 15101304993) (lf 3424599) (lf 1112510066051481648))) (node (node (node (lf 221195) (lf 8707655911099364409352) (lf 221195) (lf 221195)) (node (lf 9076653869361316282518) (lf 17180917840) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 70926084202577) (lf 109963242962996)) (node (node (lf 51129237069837) (lf 140746884644876) (lf 51129237069837) (lf 51129237069837)) (lf 35738222010401) (lf 141304224522429) (lf 9298239972726016966702)) (node (node (lf 1351717) (lf 103361475477518) (lf 1351717) (lf 1351717)) (lf 16711868569) (lf 3375385) (lf 1153057303689166860)) (node (node (lf 1062946280693858444) (lf 8707709967489032486944) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 130307497435301) (lf 3195245) (lf 1112518863486812228)))) (node (node (node (node (lf 1204357) (lf 8117197971152999383048) (lf 1204357) (lf 1204357)) (node (lf 62125695672361) (lf 6936768495413189017636) (lf 62125695672361) (lf 62125695672361)) (lf 7584129065) (lf 3277185)) (node (node (lf 10403111059) (lf 1152996279988240392) (lf 10403111059) (lf 10403111059)) (node (lf 1126003273486450842) (lf 8707854091473201627184) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 2023603) (lf 139652339056726)) (node (node (lf 121508719763613) (lf 1062926485256241164) (lf 121508719763613) (lf 121508719763613)) (lf 11953940565910847266882) (lf 70927023808625) (lf 8855446079352376918102)) (node (node (lf 8412526040113556504708) (lf 96767358402586) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 138553499295956) (lf 3326257) (lf 87966299349024))) (node (node (node (lf 13221568645) (lf 693629114774667272) (lf 13221568645) (lf 13221568645)) (node (lf 1482931) (lf 8707854084876131860516) (lf 1482931) (lf 1482931)) (lf 68726792478765) (lf 109961766567966)) (node (node (lf 31338296188937) (lf 1152998479010840588) (lf 31338296188937) (lf 31338296188937)) (node (lf 139101174472891) (lf 8707854102468317904964) (lf 139101174472891) (lf 139101174472891)) (lf 16443547829) (lf 9150341751067296202780)) (node (node (lf 88521357615255) (lf 1062937480237678606) (lf 88521357615255) (lf 88521357615255)) (lf 1646789) (lf 141304224751809) (lf 806221308240166920)) (node (node (lf 828759099802173604) (lf 1062934181703188506) (lf 828759099802173604) (lf 828759099802173604)) (lf 70925010329693) (lf 3342661) (lf 655411))) (node (node (node (lf 9740061028098481635332) (lf 738665113061720072) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1564857) (lf 129754989428796) (lf 1564857) (lf 1564857)) (lf 69826572574767) (lf 102266124582956)) (node (node (lf 85232590957989897477251082) (lf 7231862344203410636812) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 12953575599) (lf 17114833147) (lf 9150611973642008690728)) (node (node (lf 10625756967207516209176) (lf 14764703758) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 51132995625029) (lf 3178765) (lf 806234502648332300)) (node (node (lf 11068532865974057410596) (lf 120957017227296) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 15504023779) (lf 3293533) (lf 1062946277069520944))) (node (node (node (lf 9887652997285959254020) (lf 8707709954294892953608) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3825541145) (lf 140752253354076) (lf 3825541145) (lf 3825541145)) (lf 7584194609) (lf 105565599039546)) (node (node (lf 51131384602653) (lf 792710506539778060) (lf 51131384602653) (lf 51131384602653)) (lf 70922862469153) (lf 9445872513900345131196) (lf 8855446063959214129210)) (node (node (lf 88255274414891845003001860) (lf 107759522054158) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 14295834777) (lf 3195163) (lf 1466382)) (node (node (lf 26941189316623) (lf 882793495277371424) (lf 26941189316623) (lf 26941189316623)) (lf 1099004218327990436) (lf 3162479) (lf 140746079264848))))) (node (node (node (node (node (lf 90117) (lf 140746079264878) (lf 90117) (lf 90117)) (node (lf 104465417232550) (lf 8707854082677108604960) (lf 104465417232550) (lf 104465417232550)) (lf 7584145509) (lf 3252619)) (node (node (lf 94568470126724) (lf 8707745983091911983112) (lf 94568470126724) (lf 94568470126724)) (node (lf 16711622837) (lf 7231970450385677025328) (lf 16711622837) (lf 16711622837)) (lf 7583965233) (lf 123158187999296)) (node (node (lf 121506840682651) (lf 882782498147827724) (lf 121506840682651) (lf 121506840682651)) (lf 106115557105825) (lf 115457138711704186634747966) (lf 9150666030031676768320)) (node (node (lf 125906229436579) (lf 1062970465587003406) (lf 125906229436579) (lf 125906229436579)) (lf 1117015867118911640) (lf 3211553) (lf 12013748250))) (node (node (node (lf 89070240841860) (lf 720650709317566472) (lf 89070240841860) (lf 89070240841860)) (node (lf 106114751783081) (lf 792723701753053220) (lf 106114751783081) (lf 106114751783081)) (lf 7583899689) (lf 1080973869248479299)) (node (node (lf 954862087250788484) (lf 720652908340822028) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 68723839311931) (lf 8707746011679214305340) (lf 68723839311931) (lf 68723839311931)) (lf 8389599349) (lf 136354743648356)) (node (node (lf 1302559) (lf 846761396367736846) (lf 1302559) (lf 1302559)) (lf 125357748953220) (lf 70926889590897) (lf 9298276029010826690656)) (node (node (lf 15503515811) (lf 7231916395095520575514) (lf 15503515811) (lf 15503515811)) (lf 53332690034719) (lf 3424567) (lf 90165322604580))) (node (node (node (lf 1613957) (lf 87970057289736) (lf 1613957) (lf 1613957)) (node (lf 11363716799950966136882) (lf 1153011673151160356) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 13429788193594314358828) (lf 139648580960286)) (node (node (lf 1253527) (lf 693631315811188748) (lf 1253527) (lf 1253527)) (node (lf 9298023808194401697964) (lf 1062957271581818948) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 974935) (lf 9150620974244193681436)) (node (node (lf 104464343359638) (lf 846766893925957646) (lf 104464343359638) (lf 104464343359638)) (lf 1486246157188874250) (lf 3195139) (lf 9127223304)) (node (node (lf 1417261) (lf 9445795899922336022554) (lf 1417261) (lf 1417261)) (lf 70925010313297) (lf 3178833) (lf 15838576691))) (node (node (node (lf 756688309476966532) (lf 120955406614536) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1466535) (lf 129755526299716) (lf 1466535) (lf 1466535)) (lf 13503584177088541540398) (lf 105564793733166)) (node (node (lf 102265051635858) (lf 96766418878476) (lf 102265051635858) (lf 102265051635858)) (lf 17114325179) (lf 70926889361469) (lf 8855301941074556616748)) (node (node (lf 864779649745649816) (lf 882802288551657486) (lf 864779649745649816) (lf 864779649745649816)) (lf 1810645) (lf 3326221) (lf 1112485874379390988)) (node (node (lf 130304812916909) (lf 7231916398394055458848) (lf 130304812916909) (lf 130304812916909)) (lf 7315693605) (lf 3318163) (lf 882808889044140092)))) (node (node (node (node (lf 155655) (lf 5903588682303826657288) (lf 155655) (lf 155655)) (node (lf 12752117926) (lf 96768029491236) (lf 12752117926) (lf 12752117926)) (lf 7584145481) (lf 3187075)) (node (node (lf 1215997190170861578) (lf 1152996279988125704) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 16711622809) (lf 8707746005082144538672) (lf 16711622809) (lf 16711622809)) (lf 17181843632) (lf 139650862661696)) (node (node (lf 121506572230797) (lf 990868890010124300) (lf 121506572230797) (lf 121506572230797)) (lf 7121298999747529801888) (lf 140754603131070) (lf 9372062987713613070400)) (node (node (lf 125906229502117) (lf 140746079191054) (lf 125906229502117) (lf 125906229502117)) (lf 1810525) (lf 3309861) (lf 1062947928685772826))) (node (node (node (lf 4630585349) (lf 74772159512584) (lf 4630585349) (lf 4630585349)) (node (lf 1080969475564880040) (lf 846766897281597476) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 7315742819) (lf 131951865233436)) (node (node (lf 5838675991) (lf 846753699786244108) (lf 5838675991) (lf 5838675991)) (node (lf 33539064438813) (lf 1062952873400975420) (lf 33539064438813) (lf 33539064438813)) (lf 16980582645) (lf 138554572243056)) (node (node (lf 52229017165839) (lf 10737680398) (lf 52229017165839) (lf 52229017165839)) (lf 14430052487) (lf 70926889525313) (lf 9150666050922397696102)) (node (node (lf 26940786647049) (lf 8707709964190497603610) (lf 26940786647049) (lf 26940786647049)) (lf 69825364451359) (lf 3375425) (lf 90167940333604))) (node (node (node (lf 1543626759) (lf 720650713478463496) (lf 1543626759) (lf 1543626759)) (node (lf 9002857885867424759972) (lf 120958090969136) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 138554573168868) (lf 125355600674856)) (node (node (lf 1253513) (lf 7231844329804901122060) (lf 1253513) (lf 1253513)) (node (lf 1564735) (lf 1062970465587003472) (lf 1564735) (lf 1564735)) (lf 2023639) (lf 8855446048566051340318)) (node (node (lf 53328528793629) (lf 1062939679260966926) (lf 53328528793629) (lf 53328528793629)) (lf 184725470322760) (lf 3326211) (lf 990890333439754248)) (node (node (lf 33538393350157) (lf 738678305187987488) (lf 33538393350157) (lf 33538393350157)) (lf 12987084341976450695200) (lf 3293521) (lf 1466478))) (node (node (node (lf 900812294652502148) (lf 140746616209416) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 2023615) (lf 770128) (lf 2023615) (lf 2023615)) (lf 62129856946225) (lf 139649654702126)) (node (node (lf 33537319477275) (lf 120955675049996) (lf 33537319477275) (lf 33537319477275)) (lf 1581121) (lf 139105067180221) (lf 8855446056262632734764)) (node (node (lf 1008911880453062808) (lf 96764405612558) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1540295949585891350) (lf 3260687) (lf 98415686696972)) (node (node (lf 130303739076749) (lf 8707655924293503942688) (lf 130303739076749) (lf 130303739076749)) (lf 130307497681061) (lf 3424615) (lf 103362079866940)))) (node (node (node (node (lf 548883) (lf 6936606350433440595976) (lf 548883) (lf 548883)) (node (lf 35737416622121) (lf 11006623780) (lf 35737416622121) (lf 35737416622121)) (lf 6912811049) (lf 3359103)) (node (node (lf 10109185075051814371347) (lf 9445723832432693313544) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 138001394393243) (lf 1062946276331094064) (lf 138001394393243) (lf 138001394393243)) (lf 2007219) (lf 139651399532616)) (node (node (lf 14832378013) (lf 9445723834631716569100) (lf 14832378013) (lf 14832378013)) (lf 9445602263833815416992) (lf 70927023841393) (lf 9150620998433449492552)) (node (node (lf 8412526040113757855906) (lf 6936714446720102334490) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 12839366271999406669852) (lf 3178801) (lf 10738393120))) (node (node (node (lf 9463472261) (lf 74774172778504) (lf 9463472261) (lf 9463472261)) (node (lf 483379) (lf 990882084149657636) (lf 483379) (lf 483379)) (lf 68727060930667) (lf 95668115193886)) (node (node (lf 10671546503) (lf 76972122292236) (lf 10671546503) (lf 10671546503)) (node (lf 68723570745373) (lf 107759522152516) (lf 68723570745373) (lf 68723570745373)) (lf 16980549861) (lf 8855446045267516456984)) (node (node (lf 52228882882575) (lf 87966299193358) (lf 52228882882575) (lf 52228882882575)) (lf 44535120437257) (lf 70926084087873) (lf 9372081032898448162936)) (node (node (lf 3288670217) (lf 882790196742488090) (lf 3288670217) (lf 3288670217)) (lf 12913288357932669026334) (lf 3195205) (lf 12616958003))) (node (node (node (lf 1122439) (lf 6936714436824497684488) (lf 1122439) (lf 1122439)) (node (lf 974871) (lf 107764756545596) (lf 974871) (lf 974871)) (lf 138554371768492) (lf 139649252048936)) (node (node (lf 1269787) (lf 90169349013516) (lf 1269787) (lf 1269787)) (node (lf 8523341871) (lf 1153042459476738140) (lf 8523341871) (lf 8523341871)) (lf 8523849851) (lf 8855446054063609479208)) (node (node (lf 10625756950164884652056) (lf 12616957966) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 5704933395) (lf 3211529) (lf 74774777544712)) (node (node (lf 59927477723173) (lf 103364830920736) (lf 59927477723173) (lf 59927477723173)) (lf 141302345474209) (lf 3178845) (lf 96763331895344))) (node (node (node (lf 1206980094170578948) (lf 792708308590264328) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4362543157) (lf 14764720220) (lf 4362543157) (lf 4362543157)) (lf 70926084202545) (lf 123157382692916)) (node (node (lf 51131384569883) (lf 7231916387398939181068) (lf 51131384569883) (lf 51131384569883)) (lf 35738221944865) (lf 139104664527069) (lf 9372026949020989390894)) (node (node (lf 55528088969251) (lf 107757508788238) (lf 55528088969251) (lf 55528088969251)) (lf 15101239497) (lf 3408153) (lf 98416625664014)) (node (node (lf 1062952877965025420) (lf 882793493264105504) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 1099008066820260036) (lf 3244397) (lf 1153057307447263300)))) (node (node (node (node (lf 1335429) (lf 630578720930889736) (lf 1335429) (lf 1335429)) (node (lf 62126769446953) (lf 7231916400593078714404) (lf 62126769446953) (lf 62126769446953)) (lf 8120999977) (lf 3309953)) (node (node (lf 14295474323) (lf 1062924286232985608) (lf 14295474323) (lf 14295474323)) (node (lf 1126004372998078618) (lf 990888682427482160) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 2056419) (lf 131956428636256)) (node (node (lf 12684861581) (lf 9445795892225754628108) (lf 12684861581) (lf 12684861581)) (lf 11953868501719538221060) (lf 70927023808609) (lf 8855464099248444571744)) (node (node (lf 8412526040113757855876) (lf 107762474844186) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 123160135106716) (lf 3391797) (lf 11006271524))) (node (node (node (lf 1155205) (lf 8117261021547782684680) (lf 1155205) (lf 1155205)) (node (lf 1532083) (lf 990882085357715492) (lf 1532083) (lf 1532083)) (lf 13429788193594314408036) (lf 117658348077086)) (node (node (lf 1261025489527685128) (lf 84671790792716) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 103916399665325) (lf 990899677543759940) (lf 103916399665325) (lf 103916399665325)) (lf 16443416757) (lf 7084324429206577840156)) (node (node (lf 105014166282395) (lf 87968312459278) (lf 105014166282395) (lf 105014166282395)) (lf 13490495625) (lf 141304224686273) (lf 1112466082901360648)) (node (node (lf 792726454291169416) (lf 84669777969178) (lf 792726454291169416) (lf 792726454291169416)) (lf 53332690051105) (lf 3162443) (lf 1466448))) (node (node (node (lf 9740205143286557491204) (lf 96766150443016) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1515687) (lf 140750105870396) (lf 1515687) (lf 1515687)) (lf 69826438324271) (lf 105564659515436)) (node (node (lf 85232590957988797898440714) (lf 8117306059743079727116) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 12953575583) (lf 16980598971) (lf 8855473075661373751336)) (node (node (lf 106113677910173) (lf 770062) (lf 106113677910173) (lf 106113677910173)) (lf 64327672045637) (lf 3195149) (lf 12013633548)) (node (node (lf 103915728511141) (lf 10738188320) (lf 103915728511141) (lf 103915728511141)) (lf 15504007331) (lf 3342685) (lf 96764405637168))) (node (node (node (lf 94568470126724) (lf 846751504118808584) (lf 94568470126724) (lf 94568470126724)) (node (lf 8120639513) (lf 15838576734) (lf 8120639513) (lf 8120639513)) (lf 70926084186193) (lf 123157785346106)) (node (node (lf 51131384569869) (lf 8707655913298387664908) (lf 51131384569869) (lf 51131384569869)) (lf 96716463925156082222497824) (lf 9445872513900345000124) (lf 8855446067257749012544)) (node (node (lf 88255274414894044026257412) (lf 1153029265336860686) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 16711852185) (lf 3277083) (lf 107764152565774)) (node (node (lf 61026184060943) (lf 990879885126402080) (lf 61026184060943) (lf 61026184060943)) (lf 1099008066820014244) (lf 3285391) (lf 140754065293392))))) (node (node (node (node (node (lf 155653) (lf 140754065293422) (lf 155653) (lf 155653)) (node (lf 11812593830) (lf 9445723845626832846880) (lf 11812593830) (lf 11812593830)) (lf 8121016421) (lf 3424633)) (node (node (lf 9961448981879698046982) (lf 9445615746041636225032) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12953526441) (lf 8707709976285125509168) (lf 12953526441) (lf 12953526441)) (lf 70926083956785) (lf 131954281152576)) (node (node (lf 10537361549) (lf 882782499087351820) (lf 10537361549) (lf 10537361549)) (lf 141300197728417) (lf 115457138711704186634616894) (lf 9298239982621621616704)) (node (node (lf 99517413531813) (lf 120953661784078) (lf 99517413531813) (lf 99517413531813)) (lf 6376104027) (lf 3277089) (lf 846761396367941658))) (node (node (node (lf 1089541) (lf 9126920200) (lf 1089541) (lf 1089541)) (node (lf 864788446912544936) (lf 7231970443788607258660) (lf 864788446912544936) (lf 864788446912544936)) (lf 8120770601) (lf 1080987063388209219)) (node (node (lf 954862087519223940) (lf 738667307118739468) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 33539064504365) (lf 882808888440160316) (lf 33539064504365) (lf 33539064504365)) (lf 8121131061) (lf 131956831289446)) (node (node (lf 18144022454287) (lf 882790193923571726) (lf 18144022454287) (lf 18144022454287)) (lf 125358554259588) (lf 70926889590881) (lf 8855473108646722584676)) (node (node (lf 1384489) (lf 8117360110635189665818) (lf 1384489) (lf 1384489)) (lf 69825498701911) (lf 3440955) (lf 990890335318802468))) (node (node (node (lf 13221798021) (lf 6493974564656153624584) (lf 13221798021) (lf 13221798021)) (node (lf 12416622757) (lf 103365904662576) (lf 12416622757) (lf 12416622757)) (lf 132507057823917) (lf 94569274638376)) (node (node (lf 10805780617) (lf 9445426597056309575692) (lf 10805780617) (lf 10805780617)) (node (lf 9298023808194401632412) (lf 9445795923012080205892) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 2040055) (lf 9150666010240467468316)) (node (node (lf 104464276209814) (lf 882795691481792526) (lf 104464276209814) (lf 104464276209814)) (lf 62128917192777) (lf 3227907) (lf 12013600776)) (node (node (lf 33538393350181) (lf 1153006175593021466) (lf 33538393350181) (lf 33538393350181)) (lf 53332555735073) (lf 3211601) (lf 15839158380))) (node (node (node (lf 900803497552822404) (lf 9127575560) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1466519) (lf 13154238532) (lf 1466519) (lf 1466519)) (lf 1974385) (lf 125356003328046)) (node (node (lf 102265185853586) (lf 103363488743436) (lf 102265185853586) (lf 102265185853586)) (lf 12819226783) (lf 68726792364093) (lf 9298023798844391161900)) (node (node (lf 1008894837821505688) (lf 990888681219162126) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1745093) (lf 3162383) (lf 846775145632071692)) (node (node (lf 130304007577741) (lf 792721500716531744) (lf 130304007577741) (lf 130304007577741)) (lf 7852564549) (lf 3342687) (lf 990895284127760444)))) (node (node (node (node (lf 286727) (lf 6051162634893771505672) (lf 286727) (lf 286727)) (node (lf 1450033) (lf 107763145932836) (lf 1450033) (lf 1450033)) (lf 7584145449) (lf 3219847)) (node (node (lf 1204243) (lf 990866691121184776) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 882802291370393648) (lf 1531963) (lf 1531963)) (lf 111830139851395718072385586) (lf 123158724870216)) (node (node (lf 121508719730843) (lf 76973196574732) (lf 121508719730843) (lf 121508719730843)) (lf 9445602264933595545776) (lf 140204511772862) (lf 9372081002112122585152)) (node (node (lf 125905692565637) (lf 87971265249306) (lf 125905692565637) (lf 125905692565637)) (lf 51133398294557) (lf 3375405) (lf 806234503990509600))) (node (node (node (lf 2483134469) (lf 990866690986328072) (lf 2483134469) (lf 2483134469)) (node (lf 1080969475564863656) (lf 8117450188125295378468) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 8255283307) (lf 136349911810076)) (node (node (lf 5838725143) (lf 882782497342078988) (lf 5838725143) (lf 5838725143)) (node (lf 35738221977645) (lf 990899676335702084) (lf 35738221977645) (lf 35738221977645)) (lf 16712114405) (lf 139654083887216)) (node (node (lf 17044242358287) (lf 792721498568917006) (lf 17044242358287) (lf 17044242358287)) (lf 126458200129670) (lf 70926889394241) (lf 9298276037806919712880)) (node (node (lf 3288670245) (lf 846761399723458586) (lf 3288670245) (lf 3288670245)) (lf 69825364418591) (lf 3522881) (lf 11811577904))) (node (node (node (lf 2617368583) (lf 8707583853505326350344) (lf 2617368583) (lf 2617368583)) (node (lf 466967) (lf 11811930160) (lf 466967) (lf 466967)) (lf 1135039063399366828) (lf 131952670539816)) (node (node (lf 1515673) (lf 720652912501719052) (lf 1515673) (lf 1515673)) (node (lf 4362592315) (lf 120953661784144) (lf 4362592315) (lf 4362592315)) (lf 13872528070710259515448) (lf 8486403086197690269736)) (node (node (lf 35736342749209) (lf 90167335747598) (lf 35736342749209) (lf 35736342749209)) (lf 184725470445649) (lf 3547567) (lf 98415418261512)) (node (node (lf 59927477755949) (lf 8707601881097975398432) (lf 59927477755949) (lf 59927477755949)) (lf 12987084341976316379168) (lf 3342673) (lf 846775148047990832))) (node (node (node (lf 106507) (lf 7231916385199915925512) (lf 106507) (lf 106507)) (node (lf 1368215) (lf 15838576720) (lf 1368215) (lf 1368215)) (lf 8657969263) (lf 102266661453876)) (node (node (lf 51129505521691) (lf 9396011020) (lf 51129505521691) (lf 51129505521691)) (lf 70922862583841) (lf 141304224653533) (lf 8855301942174068244526)) (node (node (lf 11208532131) (lf 882808885621522446) (lf 11208532131) (lf 11208532131)) (lf 16711950551) (lf 3326223) (lf 1062947927746248716)) (node (node (lf 130304812884109) (lf 792721502729797664) (lf 130304812884109) (lf 130304812884109)) (lf 134706081079493) (lf 3309929) (lf 990899682174271556)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7231754255613330292744) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 62125695688745) (lf 129753378816036) (lf 62125695688745) (lf 62125695688745)) (lf 8121098341) (lf 3383707)) (node (node (lf 1269907) (lf 1062924286098653192) (lf 1269907) (lf 1269907)) (node (lf 855787295844221082) (lf 96764405874736) (lf 855787295844221082) (lf 855787295844221082)) (lf 2056439) (lf 123159664394326)) (node (node (lf 103914654638221) (lf 76973196689420) (lf 103914654638221) (lf 103914654638221)) (lf 565315) (lf 70927023841377) (lf 9150666034429723279432)) (node (node (lf 8412490009117514285188) (lf 8117306067439661121562) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12839492374438441861148) (lf 3211569) (lf 16577200160))) (node (node (node (lf 1122437) (lf 6051225685288554807304) (lf 1122437) (lf 1122437)) (node (lf 417827) (lf 1062939679261327396) (lf 417827) (lf 417827)) (lf 68726792478821) (lf 98966650126366)) (node (node (lf 14429708439) (lf 1062926485121253388) (lf 14429708439) (lf 14429708439)) (node (lf 95509714830349899919622172) (lf 1153029265336959044) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 16980549813) (lf 8486258964412544385052)) (node (node (lf 52231030431759) (lf 990879885126008846) (lf 52231030431759) (lf 52231030431759)) (lf 4899512329) (lf 116061638510497148659695712) (lf 98417297514532)) (node (node (lf 97318121808009) (lf 9445615755937240875034) (lf 97318121808009) (lf 97318121808009)) (lf 1843297) (lf 3227973) (lf 12617932860))) (node (node (node (lf 1368199) (lf 8117306057544056471560) (lf 1368199) (lf 1368199)) (node (lf 93696104730989123072213014) (lf 12617121852) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 69826572574827) (lf 95669054717996)) (node (node (lf 32437673631771) (lf 6493992581253686394892) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341855) (lf 140746079191134) (lf 8523341855) (lf 8523341855)) (lf 8523833435) (lf 8486529186987256873000)) (node (node (lf 10625756967207516225564) (lf 13153894414) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 14295916691) (lf 3227913) (lf 98415686041612)) (node (node (lf 59926403915789) (lf 107762877497376) (lf 59926403915789) (lf 59926403915789)) (lf 17248821409) (lf 3195229) (lf 96765009969200))) (node (node (node (lf 1206988890263601156) (lf 7231970428395444469768) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3825639449) (lf 129757136912476) (lf 3825639449) (lf 3825639449)) (lf 62129856716849) (lf 131953475846196)) (node (node (lf 33537319477261) (lf 792710505600253964) (lf 33537319477261) (lf 33537319477261)) (lf 70922862567473) (lf 139104664527037) (lf 8855301945472603127860)) (node (node (lf 55528357437477) (lf 107758448312334) (lf 55528357437477) (lf 55528357437477)) (lf 16711950549) (lf 3522841) (lf 98417296834574)) (node (node (lf 8707709976289488437388) (lf 882793494203629600) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1099008066820260004) (lf 3309933) (lf 129754385449040)))) (node (node (node (node (lf 1204359) (lf 8707493781512778776584) (lf 1204359) (lf 1204359)) (node (lf 11216124826914795126824) (lf 8117360116132747804708) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 6778593321) (lf 10603749406)) (node (node (lf 810733705035399300) (lf 9445795890026731372552) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1548349) (lf 1062946276331208752) (lf 1548349) (lf 1548349)) (lf 2056371) (lf 136354475212896)) (node (node (lf 14832345229) (lf 1152998479011627020) (lf 14832345229) (lf 14832345229)) (lf 11953940559313576148996) (lf 70927023808577) (lf 9150666047623862812768)) (node (node (lf 3154452519) (lf 10335420442) (lf 3154452519) (lf 3154452519)) (lf 1135030266232471708) (lf 3522869) (lf 12013830180))) (node (node (node (lf 11074117765) (lf 8707556831907562078216) (lf 11074117765) (lf 11074117765)) (node (lf 1466531) (lf 1062939679261442084) (lf 1466531) (lf 1466531)) (lf 13429734148749317144620) (lf 123155906297886)) (node (node (lf 1261038684137005078) (lf 6493947545257412608012) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 139100906021045) (lf 9445723865418042146884) (lf 139100906021045) (lf 139100906021045)) (lf 991351) (lf 9371810766343270563868)) (node (node (lf 855771900802187414) (lf 1153009474127265806) (lf 855771900802187414) (lf 855771900802187414)) (lf 1646729) (lf 9482770506746634698944) (lf 98415417606152)) (node (node (lf 828755251310133384) (lf 990876586725834778) (lf 828755251310133384) (lf 828755251310133384)) (lf 70925010329681) (lf 3195211) (lf 14764703795))) (node (node (node (lf 9740205152082650513412) (lf 103363220307976) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1515671) (lf 13153992772) (lf 1515671) (lf 1515671)) (lf 13503584177088541573222) (lf 109962706092076)) (node (node (lf 837756402579759250) (lf 738667311011233804) (lf 837756402579759250) (lf 837756402579759250)) (lf 17114341567) (lf 17114816699) (lf 9150620980841263448104)) (node (node (lf 123708011454623) (lf 15838576654) (lf 123708011454623) (lf 123708011454623)) (lf 14832804051) (lf 3244301) (lf 9396215820)) (node (node (lf 97318390243469) (lf 129753110380576) (lf 97318390243469) (lf 97318390243469)) (lf 1876069) (lf 3162463) (lf 96765010100272))) (node (node (node (lf 10470137988) (lf 882780299124572168) (lf 10470137988) (lf 10470137988)) (node (lf 12953526453) (lf 901214) (lf 12953526453) (lf 12953526453)) (lf 62129722499121) (lf 131953878499386)) (node (node (lf 10805813403) (lf 792710507613519884) (lf 10805813403) (lf 10805813403)) (lf 96718788228421268288241712) (lf 9335178535360133824700) (lf 9150593972437638709312)) (node (node (lf 99517145063587) (lf 120952453726222) (lf 99517145063587) (lf 99517145063587)) (lf 16711950537) (lf 3326235) (lf 120958292295694)) (node (node (lf 61026049777679) (lf 87967239110688) (lf 61026049777679) (lf 61026049777679)) (lf 1892455) (lf 3309935) (lf 120958292312156))))) (node (node (node (node (node (lf 548869) (lf 630578715562180616) (lf 548869) (lf 548869)) (node (lf 12752126127) (lf 87968312967200) (lf 12752126127) (lf 12752126127)) (lf 6913040425) (lf 3449251)) (node (node (lf 1215988393071165446) (lf 990866690986868744) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 16711688377) (lf 882802289357127728) (lf 16711688377) (lf 16711688377)) (lf 141303419347121) (lf 136352327729216)) (node (node (lf 12684861595) (lf 8707745985290935238668) (lf 12684861595) (lf 12684861595)) (lf 106115288670369) (lf 140754603163894) (lf 9372026958916594040896)) (node (node (lf 125905692598437) (lf 7382745102) (lf 125905692598437) (lf 125905692598437)) (lf 6241869851) (lf 3326241) (lf 882803943590625306))) (node (node (node (lf 872488965) (lf 792708304429236232) (lf 872488965) (lf 872488965)) (node (lf 8855301943827497320616) (lf 8117414159328276348964) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 13282196226605658701864) (lf 131951596797976)) (node (node (lf 954862087519273092) (lf 9395355660) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 33539064504349) (lf 8707854098070271393852) (lf 33539064504349) (lf 33539064504349)) (lf 8389566549) (lf 136354877866086)) (node (node (lf 52229017165851) (lf 1062934181702746126) (lf 52229017165851) (lf 52229017165851)) (lf 1761481) (lf 70926889590849) (lf 9150621013826612281444)) (node (node (lf 22542605918217) (lf 8707655920994969059354) (lf 22542605918217) (lf 22542605918217)) (lf 53332690001951) (lf 3309885) (lf 98417297309732))) (node (node (node (lf 1105927) (lf 6936696422425988169736) (lf 1105927) (lf 1105927)) (node (lf 12685058213) (lf 107763951239216) (lf 12685058213) (lf 12685058213)) (lf 139104396091565) (lf 95668786282536)) (node (node (lf 12416458905) (lf 87970325725196) (lf 12416458905) (lf 12416458905)) (node (lf 9298010295745849426076) (lf 1153029265337204804) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 2089207) (lf 8855211861385427648542)) (node (node (lf 1318945) (lf 990882084149297166) (lf 1318945) (lf 1318945)) (lf 1513271053890756680) (lf 3252619) (lf 806241099449761800)) (node (node (lf 26941055082509) (lf 90170691190816) (lf 26941055082509) (lf 26941055082509)) (lf 70925010313249) (lf 3244369) (lf 15838666860))) (node (node (node (lf 7379454317793297612932) (lf 129751499767816) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1564839) (lf 140750642741316) (lf 1564839) (lf 1564839)) (lf 7584211053) (lf 126455514972206)) (node (node (lf 1286173) (lf 107761535320076) (lf 1286173) (lf 1286173)) (lf 17114325167) (lf 114852675792889672658419772) (lf 9371810775139363586092)) (node (node (lf 8265006124671624773784) (lf 96763331870734) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 14832804037) (lf 3211535) (lf 882803942651101196)) (node (node (lf 103915460010125) (lf 8117360113933724549152) (lf 103915460010125) (lf 103915460010125)) (lf 6778560549) (lf 3375457) (lf 1062952878165819452)))) (node (node (node (node (lf 548871) (lf 76974940848136) (lf 548871) (lf 548871)) (node (lf 26941189365801) (lf 11006509092) (lf 26941189365801) (lf 26941189365801)) (lf 8121016393) (lf 3416479)) (node (node (lf 1812127763) (lf 8707854069482969071624) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124558541550665754) (lf 990888681219424304) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 2056437) (lf 131954818023496)) (node (node (lf 10805813389) (lf 990868890144440332) (lf 10805813389) (lf 10805813389)) (lf 9445602264933595480224) (lf 2105473) (lf 8855446071655795523656)) (node (node (lf 125906229436549) (lf 7231844337501482516506) (lf 125906229436549) (lf 125906229436549)) (lf 53332555767837) (lf 3440941) (lf 10737836064))) (node (node (node (lf 4630618117) (lf 74773099036680) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 882795693226885156) (lf 1466419) (lf 1466419)) (lf 8255299691) (lf 138548935098396)) (node (node (lf 10671562903) (lf 76971182768140) (lf 10671562903) (lf 10671562903)) (node (lf 68723839311925) (lf 107758448410692) (lf 68723839311925) (lf 68723839311925)) (lf 16712114389) (lf 138555109113976)) (node (node (lf 34636696870927) (lf 846764694902669326) (lf 34636696870927) (lf 34636696870927)) (lf 1646665) (lf 70926621089889) (lf 9372063014101892137072)) (node (node (lf 31338833158153) (lf 882790195668746266) (lf 31338833158153) (lf 31338833158153)) (lf 12913288357932669026390) (lf 3547567) (lf 12013928496))) (node (node (node (lf 10134560903) (lf 720650714552205320) (lf 10134560903) (lf 10134560903)) (node (lf 974911) (lf 11812061232) (lf 974911) (lf 974911)) (lf 131957302001836) (lf 136350717116456)) (node (node (lf 10805780617) (lf 720652913575460876) (lf 10805780617) (lf 10805780617)) (node (lf 8523358271) (lf 120953661800540) (lf 8523358271) (lf 8523358271)) (lf 1153058410315284664) (lf 8855337967672552390696)) (node (node (lf 53328528793625) (lf 1153011673150554126) (lf 53328528793625) (lf 53328528793625)) (lf 1513271053890756680) (lf 3383707) (lf 74774173081608)) (node (node (lf 59926672416781) (lf 738678307201253408) (lf 59926672416781) (lf 59926672416781)) (lf 17248821469) (lf 3359063) (lf 990888683031461936))) (node (node (node (lf 122891) (lf 8117360100739585015816) (lf 122891) (lf 122891)) (node (lf 2023591) (lf 901200) (lf 2023591) (lf 2023591)) (lf 7584211025) (lf 105565196386356)) (node (node (lf 33537051025421) (lf 129751768203276) (lf 33537051025421) (lf 33537051025421)) (lf 35738222010417) (lf 141304224653501) (lf 8855446057362144362542)) (node (node (lf 15235063971) (lf 990895278289027086) (lf 15235063971) (lf 15235063971)) (lf 16711868617) (lf 3391763) (lf 76973800800268)) (node (node (lf 1062952877965025444) (lf 7231970441589584003104) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 134706081079461) (lf 3178861) (lf 107764152778820)))) (node (node (node (node (lf 1106053) (lf 630578719991365640) (lf 1106053) (lf 1106053)) (node (lf 62126769446959) (lf 11006754852) (lf 62126769446959) (lf 62126769446959)) (lf 7584129097) (lf 3441023)) (node (node (lf 1728659) (lf 74774173433864) (lf 1728659) (lf 1728659)) (node (lf 1126004373065261234) (lf 990888681353740336) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 2023651) (lf 131955757547606)) (node (node (lf 121506840682637) (lf 1152998479011495948) (lf 121506840682637) (lf 121506840682637)) (lf 1613893) (lf 70927023841345) (lf 8855446078252865290324)) (node (node (lf 8412526037914533249156) (lf 738675008666370074) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139103322218653) (lf 3309873) (lf 882793492458659872))) (node (node (node (lf 11074084997) (lf 84671522357256) (lf 11074084997) (lf 11074084997)) (node (lf 417811) (lf 990882084283973668) (lf 417811) (lf 417811)) (lf 59930565189677) (lf 102265185058846)) (node (node (lf 1253401) (lf 76973196034060) (lf 1253401) (lf 1253401)) (node (lf 106115557187757) (lf 990899676470018116) (lf 106115557187757) (lf 106115557187757)) (lf 16443547861) (lf 8855193845887406506012)) (node (node (lf 86441664369572614550798358) (lf 87967238717454) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 5436416009) (lf 116061638510497148122693696) (lf 2023475)) (node (node (lf 6789194545579406164104) (lf 990876586591518746) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 53332690051153) (lf 3293509) (lf 13154803780))) (node (node (node (lf 1122313) (lf 8707601867903835865096) (lf 1122313) (lf 1122313)) (node (lf 1515699) (lf 12617236540) (lf 1515699) (lf 1515699)) (lf 62129856929839) (lf 98967589650476)) (node (node (lf 85232590831888008332066826) (lf 6936714439023520940044) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 12953575611) (lf 8255266875) (lf 8855464068462118993960)) (node (node (lf 10625756967207516225560) (lf 655374) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 1744981) (lf 3326217) (lf 806229005090111500)) (node (node (lf 59927477723149) (lf 10738073632) (lf 59927477723149) (lf 59927477723149)) (lf 140752589652128) (lf 3277149) (lf 1062946276330856496))) (node (node (node (lf 1206988891270258698) (lf 8117414143935113560072) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 4362543145) (lf 14764851292) (lf 4362543145) (lf 4362543145)) (lf 7584194641) (lf 138550545711156)) (node (node (lf 51129505521677) (lf 8117360102938608271372) (lf 51129505521677) (lf 51129505521677)) (lf 70922862567457) (lf 139104127525053) (lf 8855301948771138011194)) (node (node (lf 88255274378863047984037892) (lf 1062957271447273486) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 16711852233) (lf 3162395) (lf 417806)) (node (node (lf 1433647) (lf 8707745996286051516448) (lf 1433647) (lf 1433647)) (lf 1062975421309026468) (lf 3342701) (lf 140746078945331)))) (node (node (node (node (lf 1335431) (lf 630578722004631560) (lf 1335431) (lf 1335431)) (node (lf 11216124835161333678124) (lf 792723700679311396) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 8121098313) (lf 16107044875)) (node (node (lf 954848893111255172) (lf 1152996279988371464) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 35738222026805) (lf 96764405989424) (lf 35738222026805) (lf 35738222026805)) (lf 1859763) (lf 139653010145376)) (node (node (lf 14832607389) (lf 10334978062) (lf 14832607389) (lf 14832607389)) (lf 11953940565910645915652) (lf 70927023743073) (lf 9298240000213807661152)) (node (node (lf 11342766243) (lf 10335535130) (lf 11342766243) (lf 11342766243)) (lf 138553499295900) (lf 3359031) (lf 806241101328810020))) (node (node (node (lf 13221601413) (lf 693629116787933192) (lf 13221601413) (lf 13221601413)) (node (lf 1466515) (lf 90167336222756) (lf 1466515) (lf 1466515)) (lf 13429788193594314407980) (lf 131951999451166)) (node (node (lf 1261038684137005064) (lf 693631313797922828) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 139101174472885) (lf 107759522267204) (lf 139101174472885) (lf 139101174472885)) (lf 1040503) (lf 8855446047466539712540)) (node (node (lf 87971601793174) (lf 11006148622) (lf 87971601793174) (lf 87971601793174)) (lf 13490495625) (lf 9482761497348356702400) (lf 806229004821676040)) (node (node (lf 828759099802173576) (lf 9445723842328297963546) (lf 828759099802173576) (lf 828759099802173576)) (lf 53332689952801) (lf 3293515) (lf 14765416540))) (node (node (node (lf 9740205152083657170950) (lf 107761266884616) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 2023609) (lf 120959433146436) (lf 2023609) (lf 2023609)) (lf 13503521126143666995246) (lf 123156845821996)) (node (node (lf 86871888846994) (lf 8707601870102859120652) (lf 86871888846994) (lf 86871888846994)) (lf 12819325103) (lf 2072701) (lf 9150666016837537234984)) (node (node (lf 123708011454621) (lf 901134) (lf 123708011454621) (lf 123708011454621)) (lf 14295916741) (lf 3260685) (lf 16577036300)) (node (node (lf 130304007577765) (lf 10738319392) (lf 130304007577765) (lf 130304007577765)) (lf 6778806341) (lf 3211615) (lf 1153019922709741616))) (node (node (node (lf 11543879812) (lf 8117450172732132589576) (lf 11543879812) (lf 11543879812)) (node (lf 12416622761) (lf 17180917854) (lf 12416622761) (lf 12416622761)) (lf 8657969233) (lf 138550948364346)) (node (node (lf 88521223397517) (lf 7231970430594467725324) (lf 88521223397517) (lf 88521223397517)) (lf 106115691323553) (lf 2089087) (lf 9298167925027583557696)) (node (node (lf 99517413499043) (lf 7382630414) (lf 99517413499043) (lf 99517413499043)) (lf 15101141145) (lf 3359007) (lf 738675004706947098)) (node (node (lf 11142112670088899641358) (lf 1062937480238071840) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 13208400242012121219110) (lf 3391859) (lf 1153057309057876060))))))
set_option maxRecDepth 524288 in
private def p17048 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf9c03a8b9196120c725c7c09d013e12ec2e74b8d87ba0c725c5c35707a20e6a5c4c335170906561bd816a814f00840ca40a1814e00640504b87965a2d245934b85804e06c45ba8b5f164d13a627484a0970701040ca8021013d2e06039855d0aaa016a5bfc131010d2bd61f3831c867700e4067833a89bb079457a4401808a0fc419242e385c6137428543d987b210025bec36506492dee067806281b70e1c06d4b798b722dde2b1807296eb0f9c19a831c82eb05d418e4b7382da082a190c03906ca0c825b8c03b01492dbe01e81dd00f50cee19d805300c90c8e19c832296db2b64043457b8af615ac0434b6b80a6008a140c09f0972062c14085ce809f013c0314b69807e01f25b3c04915c92d961848162882f105c20c805c96b303f45974b4d870a170259cc16d00452ca61c380d89623010c1924b0b86ae027a578c0fd0c0d031e02080c68c37095430b4619806e06d4031461585fe2d62307c02700e5183602480868c1701240444607812a027a301c07500020222300c131099a17fe00580868bf7008404e4461885207ec23045f98092156456c80888bc701b458545af839a2d322a3c3150a8d02b626180ac899b01c458843ff89820ffa18dc31506350c7e18a831e86330c5418c431d862a0c7225ec4bd09990dae261836a8a0b12fc2824503897e140a06dc07101b5036603880d881af01c406b408b80de022a120c231048102160378084810f01bc043407380da01ca03bc06d00ed01e603680788b5308ec59c45758b5e15d2246c6070919095630382548a9716a42a5457d8b5215f22b6c5a90ad90d0e3068342802b183400a45898c1a16222eec60f0bfd024e30780928b2318542c8457f8c2a15fa2dfc5e30c35169e2f185a68b7b17ec30c45458c0615122b7c60b0add150630585408b77182c2fc45a38c161772246c60109190d0e2de83428b4316fc1a1456f8b760d0a12ac5a304a9150e2d08254812715bc04940158a8600522a5c54b002915162a280148a83150400a450d866a2bc2283c4c70a0d0a6e11d829a8a17131c28644c9898e142a200c4c90801126624c8b288bc317ec2f04b6380a6031401a8b61867a0192063c271018e091404e4b5f8b66154a5aec3390a1117f62f185fc96b71404230433f80720d84190c33f06412d4e0628b5296b30c1c0274b57808206525aac06f0aa6159c02d8087016e01460918164809f013c028827096a7027c00e806296a3045c2abc03300f901ae2d4855680d301a400b806a969f0d840228320833713941ca41938336006c0c945798c1a15e22eac0210145167e2cf85d4969b073c4724b4b8366017a5a4c5530ab718342ad49bd839e2962487c9bd121e03cc46049bd81de03ec4de4b4789ca10fa2f5c6070bd516662d485988bff17fc2464b458076041404a80a4803f007c0ca4b43803e06422a3c02f07c2151a5a0c3930be32cc42e240618be218342e2405f80c2000402f45d18c0e174214bc23b052d161e2d48586967f0bcc0aa4b3d82260e6a59dc0b7013d1246248849b09f92ce626d8296966f0ee41ca4b3585d6087a599c1f30cc1158e2d485628b0b17ec2c24b318c1a1752597c09501bd2cb601380749657165c2e54b2984c6127c2004b27804e01722bdc5fb0af52bce0d68af296472c8c03a4ad789ca075c07d843f15ae01da592c23f047a008a591cad7087d165e2f18596961700bc58545f58032020a284c04306ce0c8215dc3c5069d0a562f185f48497131c171850882ff08ec15d824b052a01040bf8095004515962b2860b0aa12c86064816a963f097412c81448b8317041a14b1d8b66171258dc02f163301d41a48b178ac616a42e64b1587a20e7a2aac6030aa92c4e30685f0851f08cc14746138c2a184a588c3890262035a134c26906212c3e58480748b6718342d94b0d8aee1562585c07306362c262b185a90b7116b62ee860b0b8515ce2d685af0c210d460658064815b02b41a842438ae6090a396c4c50e592c1e1b2832085131314144872c960b099c12c81be899f131414484ce96071314267459d86720c822a6c54d0b39090e118824289b3131c26c850686a30d441b546058c0e1812580c4b309f505061b180a4827f04fc134814095bf156c2cfc60d0b05166e26284b10506133a2b9c0bd0ae6183c2cd450989ba14222a7c54f0b3e0952397c0bd04aa2b7c2b8472d8956133a2e7c2390495019e06580668b57075c52242078c2a173a102c20504ce081a1fdc3d10192044c0b542998476136c14c43f784760a521edc25515be16aa0d1c4c903460f6c200431387ee12441fd430f8626096418747038e061cb428b872e896f12dc1f94aff821e17b601d807c8a9315242f64afd83d600f403f45f38be616d630185b495f70a140df8af984ce0c3257bc03b023a01f2191c03f06452bd601f807e8383077403f41bb8376096c0e04af3805a071c03a8595843a156c306859495df11e45774af1862a0f84015831c8a8f01d42ae85470b6a0c72577c3e108792bb62af85d78bf6175a575c31507d200c418e4ae9805206c402e4ae78b6e162e2f1858a95cb07ec044407580da01d2044c06f01112b8e01881ad07ce05da570c46b08792b7e30a859e95bb07dc232822895b7156456cc60b0ac915de305857695af17d42f185608807100c39584190db9100e20184070dbd) (ReplayFast.packedGroup 6 0x5e63a181790f711e161dc8c0c8eff03f409d8b3905ae059a118c785048e1dfa0bcc02f062a01bc11b8235009215045f385b10b86314c1c78c3a80cf08d411883e702f2069403340db81e2301c58680da996300d40628af081b708dc11980da97cf08dc11a802f17ce3012657c33d00cd319e0208c6698b311dc62c4cad87860d32655c235046200b40bd454b862a01bc11b823500920ccc015834b0a961732654c109165d329e08683a0868f2c741a34ca582020a4409d80dc994707b403f4c7998e62c5c63c4ca188ee0d2a5aac04916a9105e20b834a993f0edc1a44c9d88322ee264dc049175d2fce0e7854697a30cd40d98bd10a192ea608e809517522fca64ccae70729325e19b868e992b11a41a5422983ee08a25bec04316f9324e0d88337005231ba5efcbdf17b532462d885b90b6a2b6403585c70112017410a834a82ef05dc18e4c8f835631ba646c3bf06912f465e885b89673025406e405580aa2ce20a2c4c904960b7416240b5816a0512645c2df040115ce2b984e684fb09f4644c4b50b9d321e0ea8a0e85cf0b9c2644c8596da183a641cbe1173132061d083dd06ae0c7a63fc4f1073d2ee601380491772017212ac3dd0e25012e025804d04a912c6241834a85070a0c25885ce98fb13dc2284351806a0d42267c4ad099d17962b685e498f70bd4271853698f303dc03b4aa3843a09dc10f49079546072c4834c458242311263bc10b01052e6e0168b9a98db01240d98c6c8bdb04142f64c7596ce07ec2c9c5930439311601e8c4498e70f141a64c4583ce020a2f8c5f10729016e305819d0092021c013805b01520b446224be9806a031403180470112021c0fb81230c2a08940b181c301ce01da094c04b0252021a00fcbe900b5005e00b801e98e30cdc637c04906962f6402e4c6d866e31ae1a58bd9164d01a61b980688133026409c80de98d3045403d4c67848e0642576caed00ed31960da822c98c70fbc1f584a098c30edc1a64c5f88d20d3262ec483069d316e30b850498b30cc45ff88de98af07b404040d7870e03b406b4c5581f20eec1c2819a887b018421e4c5380560ccc18d4b85866a01245c24c51839e01d2627c0f716ef0e545bb85da849b2c3403940bf89de113205dc0bf049a02ea626c02717d5312e085839a989309b40df4c478c02156250cc465143130a619980490ab2157456c85550112021c02e8c2901520b440ce8c4584f21cba621c0ef0c010c9601f832497d701245f5805a98832f841a645d5808217540cc4c3f81d2301261ec47f069d30ee1998348987311d41a54b7580622dd261bc041014600840cb4c35854219ba619c1310c1930ae0e880789297045c0404945823e028232fc2e909910f8e1f1894507c2252a1f1c3e707c625da32ec12101050d1632f83450cb91b4633a8685053e19f2366c1d71855107e20f86d108121b32618c04917d201720a0c239047e0502617c6c111f530b643c80ef107930ae0e88a1498530ccc015805a984f00bc03a4c2586620cdc3a44b71847208fc5b84ba182322a16278839c8c0315dc56c86009433156c2e2834a91bf0f84198831c8e2700bc5d046dd83ae075450c46c18d822a140e88a208d83072c0e38a288c27071446f4085809202122f3c6130bcd18460d981ad10ad15362a6861088471044360441f88421034389440b8816107c21186dc984700bc587831a984300a460fc04900b9307607780769837010404e4c19885215ba60bc47d06992db60248b6d0ab130562ff80d698270e141a144358ab62b6421a8072982300bc5f64c0f80662f0a606c5010765302e08180de8bbb0f54182816a8a872c5c1a644358002021a097c435072904b60158315070e01c42e285c30b8e16cc1a18ad90aaa0c6c215842d010e016c02e835b06b21774096812f04f206742a14c09963a0c6a603c0f1180b00bc039459d80861672601c2d30a0530061a385ad075d2ffe2da85c706952ff61a58be101112cde1c28b3697f711bc1a54bf9876e0d1a0e0c03d03812cee2aa8b3a978b2f145974bf782060e6a5fac03b023a020a5f9c105165d2fc65f78b1717b52fbe0138bed81ee01ca5f5cbd906912fa65b6855097cf15142ae4be596da170a5f1c3c5024a2f7c1a44be18ada17325efc5c315b218325eec125010d2f6e1e2834897b301ac2e64015802a024e049854297af2c5c0394bd5962e01d25e9c3870685164e56c8592850300fc1404bcd89722f32006c00d00b92b9e26f845282ef2b9c0bb4229834a08a25e8c06b00b9168614a85a0979f00c41f4831e968b16cc2864b3b80560c6c02d835716750a0604a8b450502020a5e6c18b0b9d16761b2859c979707ec0454bc981c62e9c06f4bc7821601f25e2c2e101c52f0e0f2807e978304943064bbf86c21672570c42915c12ef60848bbb812a038a5dcc5530ab6183a0c1c183004505b60d8805e819b03340b68270976f049c1c480d6960f010c5834bb5870e04942bd80d697670d5c2f14bb18b0a15aa033c03500cd181e084860680cb00dc0324baf8256021a5d6c095175700d41b180cb013d2b6e0438adb00e52ea61d080e3174f0b842d44ba58092016a5d1c02f07c22e865c88072973f07ac01e8082973b07940404b9b838e01d25ccc131011505f604a809d02fa008a25dc09d0976027a5cbc3d3073d2e5606786189727)) (q (ReplayFast.packedGroup 6 0x151c2db81d711162952674c31d06360f741ab8b828bcf08fc2f340dd824603725d3c107165d16de2db8546968708e411e81908b6f16dc5d381b516852e9e01783e1063a16d42e38ca1190d2e8e5ed8b1718212e5618e831b07ba0d5c02081db048e047c6774b4981ea03dc43b4b4383862e8c0738431062e12da593cca9177a2e9c67d49b7805e34441238c6707ba008418e8c1b0b7202dc0358ba48b6f222c430850d0b7201ac4458431062e2e8c2a380e70386075c52a85b701d2321c25b81a500be02dc663899c8327076c0c9488b805e237c2da85c71941053e03a855b0b8a156456c8b490c1a053c1a444b78082091c6888c67004205bc25b80a48c330d2c0a4c5c50b86171c2ad8ad90aaa183c3068149174916de04289d688cf03ec07789b6818f03f4063432d83aa285a164c335111502165b182c919aa0212164c33101090896674856082c7014c1964085810a151a00bc1b5002e2e52042c02f03ae02141f0831d0b6a171c6508a54809f03140da804e810b089468a83e10386091c08882c909be00bc18e85b7052a058c2dc806b0b622b64181808510d210ee02080c5036a2d0c30c422583ae254c0178d1507c20c742db82950386044412382c909be257c0b1c42908ce10ea042c049174a2c9c05b81a502c60214112401f8092007a68acd150a8d345e1c283909a2b340c643401b8042006c0524d1382262e0a644c0c902260d8c6448b14818f02540634505812a14125a4cb2d16922e92687c0991a1d34460ed86dc9a1f044c3d9c04116b202543d94d0d86ae2bc2685c11102d5017602e81a5044e07dc044443f885211a421f4d0986ae3346604834a810b048c0fb808482cf048c0b3444187d211021ccc0e9024e334203cc02f07320e7c1ab80e700f1117625f84c108b9331e1238cc699f704241d04bff88d22ffa660c4f119812a1607780e913e114f608f8a8485af0f5429e42b985ae0ae42d44bb782260e7211ac0c907a2044c1ce8167046a0282282c0c906c633ea126c0e9049a14122f3c239014514160748bb6879714142f383ca8b2b16546284d07819625121c1c0cb06c60e0a682c3631639340e0178c5883cf00f40f34d01819233fe087809c98d30d5c629431386261a820f3c1e718d133f62e28c9e99f7044c04f44438192044412380a080c3018422142d985b20c32644cc89014117ce2f9844082ef048c654400d80562bac1f481c9035616e40bb806b0019333e123811b007a028405280b70042017c0d28cce85bb0b74264494586c6251267cccf710b50aee2e282ba99ef00ac62c4cf5824e0e241d94b758aa616cc5ba4ce5807a3392675c07119d533ce1db884a99e317142d98cdc99df02940108198977704145dd4b45968a1712676c5b318a533ae1c38c1899d30a542214ce787c21a82672c1e700f5338e2148a4e99c30f1454b4cdf879e1a6a03fc0330aae01fc09081ee99bb00c457a407b823601ea66dc41b0d511a9635484110d49336608380e299af049c66b4945848e251266bc0eb167d2d1e0e68b4699ab0cd44304cd3870e03b41c94ba986c62ea2668c2f907820552667c1e718cd333608583a09997049c1c483b099930254082809e998f02540838c1a998b042c0704cc380e21752660c10d073932fe0828b38887b10f4571459f81f20eec62a859f167d32f607a815499770f1c0c7c2f702a9060e0c78182814f00640534cb9870e03c41ca42c986060b2203cc07916120c6a65bc3b70786226265ac1e309ee1132659c02f17ab2f541a54a09876e0f0c5044c6d83c631f260eccab191917561c4856e8327091c2ea819317d302dc0d2805e81b30e2409380d8976b08fc11d80e2816302c40578c1a96bf0ccc0208193033206940108c1b014a02dc1ab805f16be314a568c3bf07922b42258c33109612e861de8348963b02540838041048e0292571c3bf06992b5e1a3831a8f73171463047b38276015406345cf8a8601ca25cc4b90b9d1eb6247849b07f11e6e1f387988f1f14043564777863a1d0e58e8c9e80cb01943bb46dd848e064a0bbc03102ed0c960768bb482fb01040be414589b20512140c2810649118623584608b5701b456b458b890631b22a0c1d71839107e0e786dc8817073c2d542bf8816107a13ec3d3174108d615f827c80cb1504017878f00ca070c0f480750ac2162c11a87ad15c61e6a032c54100ca13dc22887b307ba119401787430f711ece2a080650f4713dc229478f80ca150427b81e3005e114c1ee87c90f321ee23a1c3310e6f32ac1a545418a821ecc01781cb00ea1f242ad85c50f1d15063d68737005e0c540378237046a1d0c02483350a82170c3e48bfb0f71185630a816a8e6f1ecc3d181b50f921cdc3c7c5ad0f711cde39b822f0b8a170c2ad8ad9180a03d45f4878e99572c7418e47a38f661e6c1f3802f03a21e8c03a4ca782122eb23dec0af0285019603287bc97cf040c1cf420985b20822586c4f7194d1e8e2b0858b19551e661988179863a2c745fd406582f201942dc856318222d8c3c745ad86622fea22cc5590463168c1d940db88b20eca033c385076e115c22d8c610b5a0eca032c0db02f2032c0178053067a2d8c03287990f4630442b0858b00cd036e0bc80cb01b605e401a87c9005e11bc198831b063a0d2c1ab83e70b8a156c60280e701f6027c05080950461) (ReplayFast.packedGroup 6 0x1d9e07487670ef6070c3b580768ef703a40da879d005a01cc3b5c5590c021f023b3c0e9024a32143a2457795b215dc03145d5937217543c8473d824608ec11f80e50ead1b360ef81b48bab08ec2ea8bbd0f0517562ea873d0662268443c87490ece1fb436680f719091cf643c877b06661cf22eac5d513e21de43b587a70e960c843f647a797b603dc2e285c30ab62b6403980770002009401681c3175e021c36687a70efb08f411c83f103311dae39c87690ece2f6c01c85c3008e2b645d7876a8e7b268439e45d593e21df40248a030ed217543f64a0397be2fc4501477d8efa2fc43aa4a0382561daa4f8c26304c2095c132827117461efa4dcc7af0f2208ec11f81e5181e26e43a2877913e21e0c4d587bf17be041406e49f197c62fd43df47fd975e1ff23b9c3c500561dcc5ed8beb0076171405b85b318d2179a4dcc9b9062e303c61249b9981e26e42ce874893730cdc60781e50b3a1dec3a486cd17be2fd43f646cd82561fba30bc03f177d050608e8140836b06d436645d5808608e411f802706ca028c05280b701ce2e02281c79d09af07443da424d84c6098406cc25704ca09c2048c3c91879023e1c48127077e009c2ea824d01d2004c048808f0c1e15642af855b0aee168c66185850b8a036466583b309ae055457182cd0a42140c30b85d106d526de11e823f16d526ae0858bb4934308f411f803516d5264608e8b708d0704345da467b806a032c2f346738cf619cc14f8682801300240078c18852702541498cd8926b0cc42a3488b99d6170a444c10516dd21e61978b068bf70fc45be45c98bf6319a2dec5bd0b911f1e01d807a8f87304c2e28bf88f37121c3cd47a589da112a3cdc4ed08991e361e48471069d1d7e1e484710699186e356865f0c7d0bc6178861a807300e4592471581de1c522eac389024e03a4036824d00e6004c2ac855b0b4617542e283b308aa2b8a38ac02d18551c462e28bfa80f7078403d46cf97fe2baa138c75f0eb609c2366c03716851866018879a8bff11fc48e44cb89960e0227cc3d10e4112de280869e896b00bc2d98d22868b0d143304497878a2b4221dc3c71591105e2a1807486bb044412382c08493346c49a80f512dd025e1ae8097013d052e123814a83471e3407b87a483270afc38a871108221b3a0b3c5670ad22b642d985550b86105c18e414b808210ea06bc1a316ad014608884f71629007e06b801f0a8e2d8c445805081af345400f854710ce29b43e187c7029d01a60898d0e80a300bc5c9802f146a273403a855b0b8a186200fc05100d2151c017801f01ae01cc2ad85c514da151c4ee8c8d14f5035e0c983170386039c6928249150a2eb44d5401f9a2a007c0b384b480c704942ff80d6803f070c68a806900a2018c2a3814b003e092612480f501f6280a124c9f101ee2a9a0a5c84d01ea21e200fc54700a22a1407380691a2a070c00f814a832703d44ee414b94aa03d44ff401f809200bc0a589911952048c618801f010e069405b89a10acd018e2a3802f062a018c124871300e6178c1ee85590aba0d5c2aa8b1d032620f430088948493091c0208547005e039c12489b70aa616cc21dc31d06360f741ab8cee8493213407b888e80c7151c0178317023e2e5425b85b9034a158c0358c1f00e621340748d0510790146034804103860c5c02881b5002e10ec5a183dd04921c4c1f980e7092e018a028cd1500d2014425ac54714d901460e186cd0082151c017816701ce014425a80f101f626ac0648095013e2aac1ab8c09193d12d62a38a7482cf151c017871300e615742ad85550b8a0d2c20c8c1f10cd01460e186cd0082151c01780c906c6181c6168363022603240508b15096a0f4418b80511a2633a41f9816709360c2427c4051834a014461846cd8a8e0c5c0888d25096e06943668a1511122b2c5dc80f10192331c4dc4a158222151c0178b950b7201ac4db88888d9b0c5c0888d25048e0c0c2a3802f062a1b3450a888f0192331c0508bb3107928560b38b8d16bd1b36064894480d301a42a38a290d9918666468a3c80d3345450a8a3919ba16e42b183e70e26151c30c806914ea30444ee406981ce277407480688a7b0d8c29e4a398a8e28540178315139a327403985e30ab60d5c2e28a3517460d2451c83b5079214f45204c9d8a8e28544e68d150c32039c07b80e900d228e230cc619170a219a30cc857139a29b40a5c02f0c32052c64e87129453074452c46cd8a8e1b345144a1596c634542a388670a8e2e1450a4d25836a12da691c31d07ba114a68fc22704b6347a12ac44d04aa0e7a0b3c0490b6216e42da8ad900d6171c0b34d2181e2180268fc25904151cbe13c8049033b182c043819d0e5d347604a80fd01c532de65b888d077a224a68dc0f701f624ba59bc4e3166d32d65de8ca905c232d42d4844a817f078c05f414f965a00bc0a78c288e5f02a4168872e84ab039c12a4b53812a03f404e49a18b6633a230ac12501ad01a65d689a080c7031401a80630c2a031401a806916a505461a3831c829700bc0a48c3b0296054400f4bb381e22eca4dbc02f136e069460f4167974a0d2404380b7076a059a56ec049183e0d2c04481a515b934661ca828d09be0b1268ac54712b934460fb81a5044d33ee56c860a995f03c44934c0d871204c4606488b836a16de0298cae8a8f))) (q (q (ReplayFast.packedGroup 6 0x9c6295873284c714c428e826284cb1464288870484c7149c398422384460a1416c4257805e2de418f424d8b26022211fc3c10a0218f432f869e847b04241cd423b89da2e5a031c57915b2018a11cc42908d62d1a117c0f10c1d085e23a834c8407080c0e581c71449080e54181d1143507560e88a44833301041238198837b043c2ab41b581e201ca0cbc64d0c92085c323414f866e1d1206ec1970ef206d42e285c315b2003403d8085047608fc0a787830f6e1e740228b25008e03f406e8086829f156c03d800d0a821e743da8111029d06d6650807a832f01ec23b802d03aa2f520a0c1130192031203dc07b02821eda062c363014101ee3e2822f00f6031401781bd032e0cc40da8075184615741ab85b519ba080c3ba873501ca19ec3a04203847a08e410141b5847a08e40e181b50a05080e0ef81b4832f00340888196837b05043e2807b018a0f740de80e70e26127c24983f90d9a30920dec00d0f8a01ec0cb814107ba0314017800d093e124c1fc86cd184a0c7438985b50b8e06f407780fb0f06068c3df41bd97f61fa20cbc23b04720c0c0f182c0818b1d6c006810f173901ee126848304761f14062824d00f6003411c8747066600ac12b82030ec211fc3ef81bd032d095e1318257037d06f61ee831d0b72158c03a81c3037a1f342778305058501ee138802b06660034064826509061e7c3b0807b19b909c6241874684cb08e411f803b19fd093606287c50282093203dc5b90ac601ec03a4261847208fc01d8d00849b00341318257037e09340cb826115fe1ce43ac8c930ea90986198802f00f62f520cbc23d047201040cb424d84c6095c0df8331093e124c11e823b04720fe402082030322070c0f48445089219d433e86ab055232cc3b24203847a08e401e81eb0321045608a8c5684030ccc61c8be116cd06f60e587ae818b00d406241a382062ed2062c76b001a08e411f80c5013a179c0738357049a0c5419885e2829f08ec11c830303b60b0207fc0ff0aad05063e280430ef206f410081a302e21d140248337028206c42a8855515b2171c04481f704062e1c5fd814f09ad080e10084dd049908060d187450f5e120c64941a38f3a098c12b877d0346077c0df41bd867600320d1c23d04720fc40cb414f84c6095c0de800d03c60c0c11384650ea2324c3d44141866e2ba209ec41d08322f5203dc7af038e1e72006c07b0282003206cc5c50b86156c56c8602801b01ec241807b041a0034131826104021224334400d80f604f406c8265001a15842cb8141043a19a432a844509321994203866682831f2c0fd8778801b00340a7813d0f2201ec10680771736068c07380e90d0605040f48780834700340a7813d00f6083403b8b9b01ce068c0f4814081b3098c03d820d04c2080a006c26304c2003406c414f80f61e443da82f3041a053c130825706160d9c223868504cb120c03d414f80f61e4409e820d04c2095c18587b505e6196a09ec00d00f604f412681cb0f6904f6006826304c2095c132827100f608340e1814101ce08f411c81c70f3a04f43db802f180a15742da814f063a0f740dac0410331053e09e83310f6d04f602281e90ef90396199814e801b1dac0da813d01ca01ec3a287b70f3a0ccc00687c5058f00ec65141b580f604f4106826104ae0c2c3c887b505e606d20a0c26104ae08ec11c82c1058e13bc188413d81ca1edc57e874519ee1f12072c0e5023604f2072c7b5028201ec3c8820d04c2095c185849d09260bcc1b380e509f90d9e11d8239035b19bc33c82a90d1105060a0807b0f22083413082570616098c3ce87b505e606e40d641b58f3a08341318257036e1d140d58648835b06b43244141807e07ac3be413d86ca2dc2072c367132101ee3d787910baa01ec3bc40d3804e0cdc23b8bd480f701ec072812501d232141c980d3065e04f40a08c0500e61d2400080050a120c943a5413d838606d43ce81d50f89034e03d80e5024a03a421a8c8504c20994069813d003e10cc3a483390c7110d62e284350b8510ce64680390fdd0e4e03d80e501d201dc0a081250ab22b640438047006a2c920a0c0e5024a01ec07485590c0232143a640e58f06268403d8bb501ce1d1411d823f01ca321203dc1410ed610cc56c839300f61d2c02487fc80f701ec0a083930c3a04142bb40e5824603922bbc07b02821cfc2bb859d0f0d18765da87890e7e2da43c3857786661dca219c393028201ec2e184330aee2ed43c4873f066e2f6a2bbc577020a1e222bbcc73020a11dc3c544338ed605021c9c14100f626ac3c1414180f608ec3ab873d177a1db43b4814115b20e4a0a0c60d13421ce203dc14100f61db43b485770727170c23b8c7280f7098413280d3027a1dec092849d092608f411d8239047e0e4c019861d0c6e18d40118047010e159c56c85c3086601ec27e86410fc910ce598806f078a03b41c38c73068610cc1ca4393824a00ec3f3874b078a03b41c385770b02174c0a98393016e0d5c2f347e7824a183456c85c30f830cdc65047a7824a183456c85c30ace2cc4024806f078a03b41c3832518e60e54009843306851dee092803b093a124c11d82390c6e18d403d87e709fa190615486408ed700cc4db4141849a00ec0a047678b86317a2eac7910f5e098c130825704ca26e42ea82710ece1de201cc0530071) (ReplayFast.packedGroup 6 0x12c22bdc57b1651194e49b83bd1279164e01485928c8b0ed403c4643871e0c6a0cdc0fb03350d962378c9285030d9414044bb8ab609562e282ce80f313b412a81c300f105fe0588c26815f04740578bf481670cc422e40af812a00ec5dd80df0aa2050c1d780af016612ec0bf809c847f04ac11f45ef97c219922a6cbd70ebd0a9e33e862b054e19d2104c273041114fe19b8c5c86f3336c3504241855e09020ebc3050a7d02960528379013901de07a81d700ed139e07b85ee88af04ac22b442580561092254c83d111e213431c8830848312a4120854d09cd132e26284ca8c2711a447e42c194b20b043098c2e897b29240fd895685fb0974624427b84f612f2166c2cd05460bf22b1c1190ac5068e29081a28c7b00bc18e463780763322257c4ab095d059e19b816684e300ac61441a388ca09c2034c1a300d118a607c8cba8bf304c44c6445388a625522fbc5f715060be44f745f785ea0bdc4f1427384b62be2120c2730481080e10188ff11e6071446c45ef82562b6a259c47517a9018e1e2806287e712cc1f9459383620cd42c9426984ba09a22f3cbb1167d1726020824703d204442e4409781920d8c08980968bcb00ac19987768b2b11fc52845258cc2191410a8654849b11ac0e7824d03f600042ca443f901a151c42b421b85d6119410d8196801311ac004843e8947128c29284bc895f14e414344a5899e113213ac4af050d090e13a84a50485074601681d100e9115e1c2806f078a036c609845708aa022c2e0c5e50765018e031834c8acb159460f45bb89da121c0ef845088a7291c0fd8a6487f30fe422940cf806e033a2dccc8318c116c61ab83a3848e006c1d140bf87ba02fa2ccc71d0e3e149c37d456387a631fa2a1c543173514566288b17182d09861ab826089d32b64214856f001e2b921fec5c5038612d21d7c25d04b2050a04bc5e7012e13a41d043a383d206620b6c33702d90da62e285c306862b641d1808685b70b6c0a1434185ea071410f41638a022d6c231834107fa0ebc1b4816280d716d42e385b900d616c456c8adc89eb079404144d5839e2b842f785f715b2158c572800118a10aee2ad82ba893f0424654855102850d7e0538c0a82df012401583331921048604a8105007618da066c1b318e102c60e789dd01620f740e389c707e227544eb802f0f32277a058c1cb038e070c24f89d9138e274c22984df09d613d427789e113ae12144ef83c30f2a1e4409085c51662066465c816f131a128458e835f13aa02c42ad85c518c2276a058c02f0f2a1e440398c0701ce26345978cc70aa2091c0cc80b10199127e3d189d289270cc45f9445d878630f21a3c477068e143216ac51505a90a1e1438b02848312a4157824087eb136422843ab89ca10fa167c33717f504862388cac8073048462b400d801a00e2130c3dd063d0036006864281bb10a42e0403980721eda006c00d0f5e0214130875a807300e406e87ae838303a4092862881bb03743dd849f092601ec218875b03820b3a142c265050a1c32191c5f916590b3e1fa8322849b07ec126404b866631ba004c4290bde16ec22e85f70b322b640fd846115ca022c10f8aa3059e00241d5804b09aa316a006c00d0f75053e19b863c81bb1eec0a780dc8c8701ec3dd463d804e2f5231dc677053e19fa212c3330735104e4f4841313cd0c7e0178b0f063d108e28886528797073c52543a9866632ca16ac4d307520b541e5407d807a01f2209c3bb076e2792207ca5314be03e4079898e874f20ec40c80ef10ed0e9652280fb01e622f215fc2bf074e190c1d2863a881b243c52b440594b6295c1de8a54874f0e9c1d48698857f1a7c34a83ad0c79064e2028193057e103c21286da8813103420986b508121ada209c4210845103635c86c5081a1b0a208c40d0d4d10160c982bf0e56104c36f4403880a100c39484110e4d177e2ef8a8d08d22a1a2efc47d08d62aca2d5c4290b55068648381cd039e23fa0c1c1830971067e0d0819e80b700ac5dc80730aba15542ac8ad900b5033e02980cf16c10526013814881b704ac1c283c50ace17142ef808b01b631ca33dc0010aed18d631a84fe8cdf13b4284466780562e44596466582562f2a0cfc19f004519260958127123d104620686d8880b192420886d7080a1b6a208c41b08221c92324c4210812105436a426784ce09640db4641809200ac5e8463980c62f6a096c34b025a2ff231bc5b31675178e07485e28c6b000462c461d98321d9a2f1c6010ab230fa186c2db061917560da80f1188d164e5ba8c1e85070b6c0ae8142830b0614141426384ca1c0c13187068aef32345f08bae89ff2ebc5f08ae284cb13fc13241d5838e075211ac3630469155e1e28a08850304141404551812a2f1205fc487017d14260898b148a0701ec3fa44fd8dde0b9c39044dd95be301226bc33717e1127602180c906ca2bc224cc0c900762bc21a8c33d06a1111e0248be5187511160378ad90ade003c5d742d786120b5a031c5c500c6170a219c33119e212c220fc0310662120c1f38150883b06ac610439b86962f645d24393821e2dba0bac02b0aaa16d40ba8c1e86cf0be452d4311866a2d2a185cc5900022ff216cc4e109ca296a161c12301ce0592160c41f0d810a16131870304e3098c1384265850a1c0c1318264850b146429085130e11)) (q (ReplayFast.packedGroup 6 0x62c01780290832196c4e2416989d601041ee81df060631940c5846f0696171c2aa886b0222091c1ae816917d2089c0c882df16e5062e48e8ad515a614ac5634181803a060425783030572077c26c818b031b0dd40af815d01c2119c316862b0a3218c20c5c303095e0ae426c837502be0574070847f0cc21ab4315863f0cfa0aac20680d50a0226b20c0c1df003a1364063837882d3091c1ae8c1b01422d4c14d835504d6318a0adc0c90b91031e1448d1f0e5902961e183bd156d028e05180a50cd207ec4b040a588ea028e3e4891d15aa262c5698ac71006139c44f409b832e026c10d821481371a141098668803b142400e402388da120454a401d95fa033c2748169035a11440ef8afb055e11440ef816909d22bec13981ad03160f640c980c9003a0dcc0af80a0803b13a40b482dd035a11440ef8afb0316063413983d9018e0fc40c983dd01922d4c32581810046007419580a3014a0d5c0ad82bf04ad008e13983d915f60c9c011838101361022063c411018d06b614383ef089505a62748169098a131c0d187710ffe1fec4008a5b100a03ec1db846f0b9e1cfc017835708021fca0b4c0cf08a205a40c3844a82d305a422541718992141c12c848f160505a622881df040a13a40b8843107e2062c0b48421082a06b452882630496065c1208329082105a6228818b07de0fc4274817108622c0c12e82590992015412c828b163e0fdc0b481ad06fa0b24120451b996e145c01587130f32247228bc97b15822af432a89b484af2b0412b891689d307a4228437586ea14a4354851b0d590dd634f869d0a321a6a1a3c3330d810c2e23b830a846f01bc2744093846e024a19ac335068d0c2e198830a81bb01bc06e4215842a198a137c6d1186e0dd433985330a3e1a2a12fc0fb16ed06fe12f826f037d134e17a82a884831a4433886930d02134c28b8240845b0a1c116452b805e1dda267c3310d19125e0298b7a8877125c2678557087627f2291c52312ea27d409289ae8a47098449881271249105620a85230a5614c435745238d0e148c344455787820ee44fd44cf8792155c1de8a00845b133c1164599955a0ee455745278b320ee41e18a908a4b149c2924599952e0ef4547452f832e149410782190cd1149e293864d041e19a2209c413077e3382288c6a90d5a144435545298a5e147c3584497892e29c2293c2190422191a290c04902ce30ca28ec6850cfa0a8c35544238d0a1adc355437986f2108c29885210d61108e354851d0d59108652a8a4514b6121420ac6ab0d52149c34242a5854a195a154c6f70dea0aa4382430d805e2dda164c28514a90ab62cc82ad0e4614c437f42ad8a5614a429186fc84c7098c1648ab482d70594186816a818f1944211864e80ab010404a8055018d0a9615682a518690ab633682ad0cf10de634286870a321a2a157c41506f2108420c86a2835b06b431d82a3055e19b2233c46714a9192e52d82658c960994489464b81f603bc4df446788ce192c4854285866e0cc443a426581e62312131c337066222120d1c265050a098c0d185230e15125e24b86948ec309844ab475d8b26255a3adc1e50e991d662fa8c0a8eaf00ac0664755809215da00ac02900291d4601883e7066205423a6c03b020a020a3a5c3c519e5196e618865982462d6232bc6570cb20a7c32d41678056059a36dc12b01ea063a066c4830199139e024802709ce0edc1998c3b0db6199e62685c30e1a31ba114c60b0452307a09ec0490666009c333813d170d1806079860084ff0124273402982620edc223401586660c54014804900de0edc64f84470b8a171c09981350b661554629831d183e0d640d781a702e600520dcc27f03710aee15d8c108b07160c2c0857915b230521d8c12b077e0ec21a8c05306a11d0e01886a68dbf1b7c60246a786621d0c3534749914a22b445988b90e8f00c41f3833119562e820eac1d51286072c4a0474583aa28740e58a268b2b120c2ca47418aba16d4353473f876e0e145a08c608e7b03ec0788922899b03cc266418f8782063a352c0c90041192e07988be8bf307b463e4261825617e20ccc4f7161a0984225402183d21cbc0108198878f0be41e3815488231a942108410882b193432584150c9d1ce664688948e671ccc42d47358d32219a282c0410a091cce0e5885c8e630324663472f848e044460d41db994e26a200dc1db00351cae1b3830f0d09006e633811f048e006a394c4bf098630021adc3e506b60c62393c3b71a2d08f65f08c60846b0d8c11e82348e4b268c4368ca715111c7e5cd8a468a9f15c43ae854e8e1b2b64397470998261ee2381c45301111b7e58b8c9e8dbb03ec59b4345838e00b424283c3082d07d60fa83448db7327c1db85c316322b6410880888d33073c34c45f1870a0edc2f88c608db3250430c896a8cab195464f46d7842a307a36ac4e5039a018211ac235163e3222366c03b17851b1667b88628d8707a436e46c18056307235ccca911850d9e1b38a5105ee291235bc5170d59184e23e86128c5f041404a8bc90c5d0eae0e983aa86cf0bcc1b3407180e22f4a35ac0b70c6d1a9e1988af4813f039c04f46a1890600bc1988bd48d3311f45ea46958aae2812341c88b1929018623e80608cff0ef41a08b2b0699002600489f88cef2f8464f46558c02170a030c3e100c2) (ReplayFast.packedGroup 6 0xb4287843100f6005c1de805f01462d4408a8093014a254c17a8471069a172c2cb893f038a08840d58824814b04545a8811708e20ef40fd80a5069a172c2e1859715b22f2c5cc8123018e0bd433f821f106a070c3ac40c796a22172052cc4116cd024e01189510046143c218807b002e00b4051805f014a2d4423883bd069a170c2d18c0d1416024c42d40a58046291a051c05f005a143c218807b002e028c05281150a0211c41de834d0b9616fc4a98c7b12b102962808471077a07ec08a80a5069a172c2e185bf15b22d9c5cc8433018e31ec4ca80ff10a9031e42980ff132502960fd850108e2029433f81fb154216e463089a90b8603fc56c8b6710e902961de8a2d144a31842de8c7a8147008c4a880230a1e10c403d8017005a017c5058471077a028c1a685c30b463034049885b01fe2662049c34d0b8a16cc2e38031062a01bc1998049088e314c39b8c6f026a04cc0d781a702e615143d883530125028e23883bd151231842e18ad90b4630344d180ff10da0124381405f805a143c218807b002e017c163809680bf00b4287843100f6005c011805f12f21d1c4a6405f877a017c24287c9014629941a685cb0b2e045405282f5038a08840d581bd10d1029655487eb002a06f443d40a3947631842e285c316620b1c51584e30c021c9c4cb83570931017e3e48a8d12d6288c0de80c6805b143c218807b002e008c0168a4d00be241421988dc80bf008c287843100f6005c051802d00be29344ad84710a1e07ec50981c71736150c2b085970682087c202852d09ee0814378405f957e2a7c2198a3e805b143c218807b002e008c05280d100be00b206ac72105ba1bea02fc433077a11c42a188e6805b008c287843100f6005c05180a5005a22a42808471077a143c1a685c30b46303445e83d10e4213645f3402d81a2008c287843100f6005c05180a50a020ef401684710a1e017a068c0230a1e10c403d8017014602942808471077a051c06b80e1114a03440fd834d0b96170c2fe85a301a9038649f8471077a0d342e185a315b2172c2fe85c50ab6140428780d103f62b943018001038631f4227820307ba058c197873681af02942808471077a143c50d88d5005e017e02f8416814b285c1de80a5090a150c2198908814b1d1c54640a38a1e10c403d80170046028c5098a4d11da0d1453940a3814a1d1c05140a58a1e10c403d8017127e008c287843100f6005c05180a50a0211c40a38b6301a1035619e816281a31ab426482e305ba1364173865f0596099c33e86850a3a19a431f864d013608cc13b82fb03fa04cc3d083da814b1d1c05240c78fba2a6c00a8872814b1f2451188e1147625343d584e716c62162051c0a50046143c218807b002e028c238834d0b8a156c50680230e3e239a051ca8d12122aec1a28a3080472bfc287820d001a005c0118051012d02865b68b2c812f0f4411a405f83860fd427c402386a2143c106800d002e017c01182eb0142143c23f8097018e1d442878331069e17142e585c70ab616cc2df855501461d2446b880d11c2237446d802b183e1e6428084e3083614d2051cc27180a18f40e183dd089a137c29b80a301f628dc2808a3a8147295c2808a2a80470834006850f00be005c01180a194aa028c55689030b322abc27183850042097a011c50f0142008c20a40c78a1e025c1a685c50b8e156c5988555018e035401681d101a20b2443a8c1f12d903563a48c93102903460e881b110e9031e5128a2f145a1b7446c40a188fe143c0b884230e5a0a2412d8259041608aa02fc05f09b20c0c0508378814721843ae8a0e81430c0c0f180c700bd025e65b80a5077a0f0c4c08593146d017e050805f012e0b7400e8511050e09d41f68b108143025c20a801d02e2108a04bc1e308a1017e00b805f012e105416e801d0a21025e00b805f02e200742118287095a112a02fc1e3060611343d68507034612b4116401795fa033c00b402389b20de200ec5950045005e00b801d00be13dc08983d102820324122816a80bf005c00e805f03d211242fd820509b2025c06b837909560a24396859b09f6026c06884db04de291202fc05f07e2113a02fc017040a007426c809701c212bc02f86a50145017e26c80e1057212bc1ba815f02ba2ce40b0805f031a0fbc1f584eb048e172439780a1037e0d54250405f86ea05740af859500be19f4315863f03120354292899881c30de4144872d0b3614bc12c815b148a16a415240d7895e028e57d82ae812f081452880a314e1017e0a383750b2a057c0ae8161054e1aa433a863f0c4e02a4121404f82020382010c027005e21f200bc01d002e077c22783eb008213cc1e880c906c6132c04b40178bf600840c081df003a0544027801714e2054425781df09b2098c0c8805f034a088c0c986690c3e1884356834b08b6170c2b78a79070a29fa02fc0d70805013e0208b01092a013c02f8a70809f0bfc183804e80bf0f74131805f08de062a0a8ca5b03be31941318a71032205a41a585c50ab621ac68e826502a105a614c85a905c22d620a8c60f11e1017e538826314b60f7458084db1a3a099428d851702a200ac43540218302077c1818c6504c60074538816903221b0c0d2834b0b8e21ac2aa805f016e00820c9c91d13162b1c44f802f18dd0646237891d15aa262c5698ac7113e)))) (q (q (q (ReplayFast.packedGroup 6 0xf742388a5705ee0f243af85cd0b0e055c05b80af103600d402983af026902be01580ae81ab007405980a3015a31b452b80d707920bdc06a80c794ae245401780f500e6157c2c280c681af0bdc1e48905157e1d7c2e68587018f05dc65e40b3815a028c00e8023119a281c4fa802f08e202940738095196a0f7439b83331756212a056c0a3003a008c05680b314ae031c53e80d501ea03ac46040d591da0346017854c818f0bdc1e48905157e1d7c2e685870a4632f2059cc6d014502be1998736815b233450389f5131a31b452b80ef014b30142ad85c50b59028e366801d14d600e602f80230a1e0f5c21d801d007211c434d405f804600744ed404786621c3a01ccabf122a2b3c0178bed0ab61714059401d8046143c01c8047015a02bc00e85f9061e143c1b38a5517ea29bc28080a31491007605280af015a011c01c80230a1e017c28080c701a22954187836701aa028c00e88f48147143c239870709920b8c051401d94aa03d42878367061e035c26482e309b209642258bcd003a053206bc50f061e042435e40d58a1e0fd406b870681a331f40e1819911d1031e01c8023008e02b405780a500be23a42808a49018e267202fc50f152a243417c80d11376017c06a81c303322954187868b09920b8c26c825908962f3400e84d281ab0fd463e8a55061e072c373405f952a03444dd82f90782143c06a81c303320c3c02f868481ab0be42878c7d14aa0c3c07a81cb0dc21aec37183970a261b92068c39915be30fa063c3c107320e2409382310b0102be05681330072011c05680a518da295447480c712ad02b602383c10072008c28783d7015a295417b80af01fe0c3c06884e30dfe1364380850114dd03465668473151d02be02380390046143c1eb80af03ca143c1fa83c1096e29ba057c0a5008e00e40568a5505ee008c28783d7078202bc280846d01a902be1e08acd121a0e1407c84e3061902b601c80470046143c1eb80ad015e034428083c101c2035417c8a4881c3034406bc473149103465668a95058e243407b8c110abe16141cc83c71376048c5d340af8782143c5438ab308e60be428080d4815b008c28783d7008e0f0401c81e3015a02bc2808acd15660344163890c81a314041e080f70d7e25fc2f18107137502be28780d50e420bac26c82e7055a129411340ad858e0294023803908da02b41e08acd121a0e1407b897f0256116460240ad878214042898acd121a0e140178c4e814b00e452e40478046275c01cc0230a1e011c24280a501a20be40578501015a0f5c1068039061e1c1c171865f0d92331432440af808e034417c80a5090a08341de80230a1e1a6c1eb8039061e035c36480af027d035e093812b015e24a2068c0d10a02008c0528047090a0ef428780d701c20f5c01c811505ea24bc0fd8201108e0cf410b85cb0b8617f42d18162822b0834187870705ce1bb40fd892a81c3143c06a872109fa0bd41fa81fb03da24ba06bc20d0046143c49881fb09fa0f5c2fc830f0bee1c1c17386ec81a3008c4ef40a5808e12141068023014a034417c80d681b300bc6138c050386039c640844c81af0ef4287869b0d0a09a418782dd050613dc28886ad0c7e0db41d6869681a312141de850f01a20d342e2855b02fe233c451850103f61ab4173866881a3232c49889f9016207ec06c8216808f008c06880a508fe011c06b89d10a1e293c01c8501148a0c3c1b3870709920b8c26c83f504b2112c5e6814c81af143c47e8501119204544544047814a04cc23f80a501a2008c28780470a02038446380d703be1e3c26482e305ba136412c844b097223940a6c2f7055102b61de850f0159035e287850101ad011e1de88cf116e0d3427f812b0b9a011c0248587103e31b448082f7031e055c07380eb016e1ae44618035075e32d404a81358306306c5c7413383ca2fd207fc30f06ce1bea056c72101aa132417182dd0a0e136417b82ed05d21be426882ad0d96049c0a6828f0d6616941b8837b0ba21c64056871681a30294011847f01a203fc28083bd0a1e0d342e2855b184e070c06b40ff8046029423f80d10a02143c07f896313c60456095861a81ff0ef401180ff13aa0d342e185cd15b2168c2c3811512da03d40c781231952148a08acc9b181a1b6c0ed887481ff140428780e183c6035e1fa86ac81a30ef406b802f077a277c1a685cf0b8a170c07a80e90ab62b6461381c318fa25c44d68c9b194e034206bc9f912f20d3427f812b086a000407a8417154a070c63e40d1906621ec063c6db01ea1372052c0230a1e0f5c1de847f0d35028e26c825909a62f34225409385660ac429b405f8a1e0072016c3331635008e0168a6b005a008c051805f012611cc28084bd0a1e045452a82f5014a0b9c1048706814b1bcc16e86ec814700b44ab802d00be024c05188e903f611cc57940a38a1e283c3dd80168127008c0168a4880bf29bc016c0230a1e10c403d8017005a017c0498b51022a295c0518471149a0bd40528975129220bc0e28333035608845958c38814b11c4052820110c902965178881038a06ac63a40a3957e2a7c51f8987112e12140188333191d024e02f895b0146008c287843100f6005c016805f012611c40fd82050cd1028e011805f1499024e55f8a9f147e2b3c4c3848507860d342e381bd0aaa225c199841c80bf) (ReplayFast.packedGroup 6 0x2ec45640618c4a1872025c001000e167403a80d714cd00de2fe80a28013012c003807f188a2d44023847d018e00042ce800913aa0efc57185cd0b0e294c66b899a8013011c003807f16a2012c01b847d018e00042ce810b18ee070c0048a67079e081422986ee80130ed41df839f0f2e24c426f8008806b11f4030810d006901fe03a804b1a0e001a03ac59d0002011c02fc1a108fa2cca025c00700fe011c23e80010b3a012c02f4061827e148c31f404b8392073c46c40478b3a000452e4021988615642a040018002257401080010142120c43381b3003300ac02540018042000400c8cf7104900660638007004211f403a8001003204ec08b803d0106070c030401980320382000c075004211f400380c716a20004023893d077e107c4a78c450e55011e000802100ea001c06380ab077e0f3c19e804681572d4449540018002031c003802100ea2d4423e863513c100060638007004201d45a883cf07c20cc42588c590b8a170c00085b315b20c6404383571896098203ac02108fa031c0038075014202cc05a80ab117102d6063802100ea0284059847d000e02d441088d10177012427f40b588fa0f3c34d83bf0c82202a059c47d039e00bc28a83a9077e210a055c8a3077e337a050c0bb004101d60108075014223c423e81cf075221aa050c13b000e141404dc3d3022614241b180c907f614e41c08165060202d203ac13b000e341c03a8020810300045bf40758b5e11f419e81f306621ba2030c50909be018201ac09b19510086536800706a2008457b803480332f1c01e8018806b20ac01588af039e01d42ae85b5006900860038af701a2031c010835113ae04ac040409b8aa21ef46634081815602844304019978e042c00c808101c6037c1d780b304da06dc0f782b71916026a059c14305b6099c172809a804300840a889568157190440b40358a1a20aa010ca7112ae001c2ce812708f22d444748037092e0f4c0e7803500421bac0c383e10e3500860a3838b079a17a42f58605004100d613e835707c20c7a010c1cf034a00bc62885610b2e08740fc82210a920a541268a5505de0f8457780350856128c1ff8426800f16740638021000e2b144bb8ab10156220c02480b313ee0cdc2bb40b395622ae41db80ab0a060f5444187f1090606cc29f81090da6170c17e8b0515b2015461989b081572ac44bb8ab9076e2d8c4fb80cf1585001e0108a750042167406380b3076e001c06a80ab106224e42f2833318762fc42e285cd116a16cc2c38c5306ae0f8c6728a5901f20bcc66b81590d6a249a055c3b701fe04ac2238483066202ac34d82bb09520dfc1b98637103903fe3ab884c81ab02ec05940cf8bde085a05dc33d0157120c09a4007818e02cc1db8021019e001c06a80ab106226241998c3b0b8a171c2d9855507aa314c1ab810f019218dc667892714b2120c07986be815702ac1db889d00560ccc014816f17d60c6c4e180b706ae18da055c3d5076e1d5c0a38483066212c402385c50b660d6c06486b3017615c42ba82070c1209ec38e837706de1c5c38c835901560daa06ac3b7090610cc07f8108800f031c1db8006819f033c01080c701660cf41db874314820f54023c483008d02ce53680218b3a008452f802101aa1674063895508fa31842e18385046e2992010c0d5018e02cc010895908fa18d44ec40218166035401081bd0d8902ce06a80c7004202cc2ce814d19ca1b544e9895308fa18d20a6c47d076e1a6c0f383d505b20532059c0d508fa167405940d58b3a29744ab80d502a3190443040d58b3a297453480210b3a031c0de812701aa339452a40d5839a139406a893318aa03e4179859f0bb2048c3b085a7056a0a3465f414d88f2053206ac0d513ad0536355849107e6339a09dc59d024d04d6198868e80430d44010847d018e04d424988eb076e31842e285b302760cd419888df100e19ec405413b876e1a6c1ea8335104104d62ce88e7018e00842ce81cf08fa04d40a7887e826b0edc28a802710bd049e23c80b280430d44010411587aa049a010c59d018e008408a81350276205c32088ae827704d466a8bf2826b240c43e8973020e27ca010c59d0041049e07e81648043049c23c81cf00423144330855d0b6a07cc0648861022214342ee8ab4824f205c45786411205045655688870c8225f2084c1bb0c221b4a083c02704fd03fe1ea8a4081d70ce41ea870e800f120c00383d50d35001e48d889d0b162622001c003000e1c22070c261027e18fa06bc3d302320c1406b819504f9036607d8aed0335035e1e984f103ad013e09d8291009d0356095859e81a3073c47440c7949a29ec535859d018e298467b8864818f1674535847d14c20cc419e868e81670f8418940ad879e14f2051c46b085207ec26a824d080e117a02fc1f10cc100d601781cf044a314200ec01d14d6143c0118039006a028c02f80ad08e217e439540ad803a29f2051c05f007200d400e80230a1e0f5c051847107921a6a051c3c90a1e2a7c24282c701fd00e600e8a6b003a028c53e803914ae298447680f501a100e600e80a314fa00e427b80ad0ebe17142ad85b301b223b2056c01d14c1028e0118035003a23344f489f501621a8201ac0a30266007453580a3003a008c05680b3079231b452b82f701ae031c06a80e701ea025465a8ca90246)) (q (ReplayFast.packedGroup 6 0x275427f8a60813700ec08e84f514c5021e2ce804311ce026c4aa808713aa020e23783370105021e55d897913f2012404e8087190a159c07a80e90ab62a944d98b2d06c62c3458e832d158502760958abe8137010c2ce8a5f01170f441b18b3c810705241a5407f8692171c2aa85c315b2009c114407d88de22da03ac46f0bfd019e171814509de0b12026c4ef0099018e130860c808716740218a4680c303e4079898c80bf19dc619405788ca11ec0004009915222f447d8c33047a119423d8008809b121c16b402181f20134010404795b204ac02380670115014e1b288d2809b138423d85f0808b0cdc01383c308fe199c22e40438b3a217c5328043008a25541c98365141901164ea804314ca0134029838b081e01141e289550092266c5e08387024a018c19285670b0605542bd815308e2004c59880b900e2334c1ca82cd085e129c151857280a7013402283c503c20b1c08d8977136201245e08387024a03b42b3858302aa15ec59882eb1a3101160228954809b01343ad8a62809b1f1c026825516260eac529404d91122832023c385088901163d3899a8087217c0218a65141a0d944aa4043808a239c42f84d7008e013407d8042809b009c3f1896d0fc20b24024846f059e31ac1cd870d0b85011e55280fb0c1e156c2e2855915b20cdc22e804703be25e44fc8ac70c162ee418484871a21011e3e08a62808b239c02284d710bd011647389d50e62217c53282cf0b8a156c117899a808712ec307403f81f20eec09585e70cc900de0e589bc806731841c282370b85005623b85aa800700dc2b04001800600040638a51001200cc30b80c7000229440018009006600544f5804b008621c2019c01513d62a642ce8a9312d22a2c02588710066269c01ec3310c7100ce02980330b6e032c0828095033e02740be81b8802b005430b8015152625a4545856316a221c45d48521134d005654c81bd0b3a21c454983b70fae1f644b48a8b002a00a41998c3b005628844d385c517d600f42d980b71a1a314a004c0c70002000c5498a5111f600244f5803f008a21c404789a700960f3c1b08339169e3304160804680972a4c1df896900be2a2a022ca9313d60efc19f8a8b079e0cf4267403f8002000c47d800913d6031c54c835110e2041c4b44009800600045288009152600fc5df804501ae0b0402b403f95260f4c4b48a8b16c621c406b809b11f600bc08180750ab62cb428282c08013031c0008a51000600245498a99076e0cec4388a9306720f5419b868c80132a4c54c83b7028e23ec3eb87d912d22a2c06483d516c621c419984470586016a001c59d0002000c01f800915ee2a22004c0c7000229440018009007e29240268061009501de1df896500be21ba030c0c7000229440018009007e2924026804300fa2592026c9e713c6010c67b884480870cf41e7811d015a032c2db8bf507060614062403f818e00040018009149200fc522804300c2258c2ef84ff001e0132030c07d12a101360378ce30e11012e03e8cf7104d010e4f1874319ca272201fc4e5007e24b407c804a807f0edc1c2803f18aa174c59885a301b60ec426187db004100fe03789e3062a18744f6402187760e1462a80210ba610a4222402182560e1462a80f90ba6176c56c85a3088a161c5d7812901160ecc2168155009a300c16982f08013000c0008a51018e002401f8a49064200845df833910de2594037804908ee0cdc021834b0c46338c1b4402194920edc010804388ee0cdc07540218642209c03783b7070a0f540308872801300840008a510006010c03b8a89022e158c004407799f22922021c0c7000200845238a49076e0cd442d4021837a000e000800311c5001e3aa88a88007010c0638021000e000452883510005017e0958446800702b402f807f0672000c03b886e80ff0ce4422807788ee325a02fc05f0106000e23b800280bf278c4f38845005e0ccc02f406188d20182001c0f7077e31e42e785f10872000a021c0c70042001c0008a5101ae010c06b80768087000402180c7004201fc43783cb01a501fe52883d500fd020e6818a8880ff0edc23b869a80bf0f843bb4043818e0084003800114a2010c02f833f00ef23dc4548385076e01bc23b83d50c4a187447e405f808622a4037861311fa10a42b188f3062a23dc19887c28087158c19d806d07aa11dc6818a8d15120e141db8060806b0324685402180022922003c00114a2031c00380351492008402f804311c6102c023c3cf008d017e522833f11e601dc4f14021804200d4524804311c6102c02bc3d3008f0ce45a781f4808723cc436840b01a5008601a833f11e600d452289630042015c1c58724806b010c02380351192291447b80f900be291201aca45006a279c03bc0770ab6171423b8ae2808729240068a4500fe1d8c47b88f3070a13941db8477069a17c42e285c701ce0e9459885550722010c1ab8cb115e2204405b80c102da1ecc46a407f948a102c01a8477029e2d8c437407d88ee18d203ac33316a9017e272804b88ee17c2023ca45151e23d44f2838508160eec06c40078002001c524403588160e141db80d8800f340c47140018b3a00040038a62801300d44a54007800e2bdc004403580fa07ba004c0c70b3a001c0008009008e012c23e807508fa017c0e78661006a07c203ac8cb102a) (ReplayFast.packedGroup 6 0xac0168c59022e00ac1998a9d077a0d242e285b317160c6a016c04300a6001c00e80090056316452888fb153a0ef4016859506660d2c2e18ad90386171c05783dd12d22a74619860d003205d44d38123034a0d7c510401d80a6010c003802b062e007401acc5913d6012c54e401d80120f4c28780530086001c0158333000211946688357176e14ec1fd8008800f014c021801d000e014c004804315fa00e401a84ed00560ccc232834b19a2170c1ab8ad9199a1b642c98063143d00e600380530086002457e802b06661e941ee86d90b2605e4511403589da00ac199811707a62e7c1ce835719a211bc01a86d8803b0c5c528848b0039001e029800900860ccc18b8057000e011401c400791f2001c464404589da00ac199805d08ca0d2c1fe8bd480530114073802880af0c5c3378038808b00ac19983d309da01741ce84651a1100e601c8a5080530ccc02e8a1918090026022800900a6010c02b802919ee2a62014c413187617142f68333005616cc18e8315005224b44908b31078a0e1c31c80ed00e204bc4b4405780a6292c022800900a6010c20982c7148a17b4199802b187617142d9831d07ba01844cc809d03d629343538a0a805300a40158c59134d00a6024833300521f4c3ea8a9d00ae04b2022caff001100d62c98a228013014c47180530012010c01a89e700ee2a5a01ac33317e22742004c053008600d45288527008a23dc47c805f001222a432c844680bf014c528806500850116029803514a2149c021802b0666011461d85c50b660c74035805e808b014c01a8a510a4e051c021807518760224036802b06660c540168c3b0b8a156c2d98c05063a0e341a1843712d21f643eb804480eb010c029803500d72944032c3170073122c01c405f87c22a6201ac06b00a6010c01a8333148a017c4b288a912ce03ec36f405f948a051c199805f00ca01d407d8c050ab609c42e28c9f0fa901d6032804907aa2914015800d0fa21f3c54b8075134a03245ac80e50efe04e402a874480eb04c40778ada80bf0ccc47b88f9076e017c2238659117901ae0298043028e01ac01ac30507aa00d2035c333148a33dc54c88fb12d21f643eb80fb00b50176276833300f20ed461d83fd0059014e02e8053026601ac050804280d7014c02e81330092014c02e8043066601ac2bb8bf503ba33dc2c98a3c80d7014c021807503ba2bfc035407580ba2fd4029406b99ee164c4e6405380ba010c1998053003e022c035807500fa24ec64683bf0b8a2c6c2ad81c3180a12d407a84f712e101f6199801f00ea00ac3cc85ad08de0f742e285cb075233442ad85bf03860d5c602879b096a13dc03e8083011e03d45938922810724f44978501012501f61df865280eb0ccc49b89870b5a11bc2e283a90ab6070c60284b501ea13dc52b406b80560ccc024813d02ce070c306806b02460c741ee879b00ea32a4031407580ea281c56a8149012101d604189da80a70174021802b0666014c459808b11460d1c64683bf07ba17142e585c30b6616fc2d1831b06ae33dc45a88b700fa0f9c45281df0f3622e42808cf511422c3445582f715ce14da029c04300a6012419988ed0aee231a029c05d008600ac199808700a6026c48a85210b760f4446180751a122fda029c04900560ccc1e8805300ea0d2c66885c306ae2b645fb88ed16fe22ea029c5bb00a5021e04388ee8137164c470408999da171202ec08900ba010c04d80a103ca00ac199803b15fe17b427a80e70152171405385b3090e0c7421d83dd013e247a054cc9f17b624da053c5c50b660c74051c3dd089d02860158c5912b9027e61d85c5013b2cc41c38c988137022402e80430666012457f809b013e281c02f8c9f013a263204fc049066618e45ed8577138202762e281210b8d026e02480430666026c2bb86390bda267a04dc04908de059c00c84250a961e4c04e40898086017467b8a7515fa02244c28619128d02262c98a1080bb010c04d808914ee01744af407f81920104015833306961cdc66885c507ba0d5c2ad86a515e21cf4602405d86662e8c4ef87c9027a070c050809f08fe119454083330092059c30581f7027a070c015830900fe089c02e81a50b66190c5dc409f80560ccc1a5873719a2006421285c507ba0d5c0d280b70ab6029c6028041013d028602481670c1a048c2c983331746273c3d5804504e203245218c0501ce2d92044c09b010e010c1998911116e2464024859311c202244678577122902260ef802b116e01243e48333028e0284232816708fe022448e81f70612089c0d28c1f0aaa171c64f8914814301243b78019084a059c04ec2790339026e043804300560ccc18a809b00da007c03285ad0c3211bc3cc83df07ca17142e583a919a2156c2fe8c05013a2fc460380fb06b20e3c1c68343085e07642c7858d091a15fc2c884bf0982093c12882530e5204dc231844703fd027619985ad0b8a156c602802b08de33443cc83dd0c322564073835708de0ea40e18019084a069405b8b831421026e45380430666012404d857711d9026e024846f003210942a582790352059c306808905a202a42a780bc80bb01242a9856700b9021e67b80438086021c523404396ba010c5258087810e217c043804316ba218a043c0870086167404e809b0b3a297a04ec59d12aa299457f804908d2))) (q (q (ReplayFast.packedGroup 6 0x2140144007800e12f2029c007190d013e0038a548097001c3fb4047800e1fe2022c00714d9010e00389fe807b001c5564039800e2ad201bc00713e500d600389e48067001c4ce4031800e20e2017c00710c100b60038a488057001c5344029800e2972012c00714d5008e0038a70803f001c4eb401d800e255a00cc00714dd005e00389ca802b001c507400d800e28ca004c8e9000f0d442ce80070012217a000c489000100262ce8009000e2992004c00700860b3c2e18ad916ce2552003c007001221a2003c02b000e03340158c59002e2572004c01f001200c400c4009803a003400481e10032005432e802518b1005600a8863003e01bc00c84690852005418a870910c9007e00a8824803300b400ac007002e08044ae8333168a30e2006c015101e007c00a800d005e006462885150006208c1df882e8033005c4338015802e0ccc00c8006801b005c0068015004600a440e8807006307ec1854029871611d40a3802f005200b40e7842918a2145459185610ab217f456c846105aa2f2a016c01710cd00a600b804680470ccc00ccc390b8a16cc10080190a1a22d200cc20100560ccc34c895c802b005c00684750032005440e8819100e00cc40d4015805e008c00b800d003211d407e80150e6203242ee8cb70a86145442b4015804600bc00b800d003211d400a803703f6309c20b8561076a00b42cb8b348047003400b8019062a008c40e881910120cc43414023866200bc00b8734802b201c418882d002a20a200cc333187217145898019062a00ac100855b004611d46688357015e0c5c58e83e28033080423a8019116222d411c88aa8047008c628860f195e260a011c8b1116a1a0c4504019806e0ea200bc01710d2006400b8afd0c32214200cc017003221a2010c5010cd5006600c8017101d0066198802f0032007c23a8017187212cc39b8cd10b8a071c1ee83570ab6301407383a310a10066198801f002e203c106802f0e6612ca00bc021002e0ccc00c834b0b8e15540038afd12be107450b4017802e001c01580cd116d00860038201002e008430c8afd127d008610088a68033120c0034017800e005c0108019004200ac1998b2d0ab215742ad8ad90aaa17140118029127632344c34029866600ac596855915b215742aa802300420ea401484851315008601583331872080425985c50386072c25a84f712a5005e0038017004200664af802b066600c41a580190b86083c67d4031842208642b2860a804300ac1998b2d0ab2157456c8555004626141998b2d0056156456c855d0aaa0084011cbd50dae182a010c333165a156c2e28c9f130d005e106802b066611d461c8201096617140e5855b0c1e00844ac8bef02fe0ccc61c85c50ab6183c07385c70aaa00ac25981c704020834218807b062e0c4405b85dd0916008c00b894e804325bc0ea807f0491007e006801d0012001c021801f101e00f440784f703c6008419884b50b8a323444b878d06960d2444c84650c89008627b81e30662213c25a8710803f001c4078043000e002400e800d004200c401a8331003d00d60218009000e01746084031926a2132010c80f066200bc02580e7006a00c44468891004220b428783d7047d00d6427846f0f32186466883dd0b622102018cc11162e014a010c88d112602fc60e401f9032151c447400d803a00243e3801d0012001c021800d00420cc40188101003e011439d843f0132013c02a40318662203c0f181010606019c02680310b8a16cc31e8cdd07ba1a9442840218086001c004801d00420cc401a811909ee078c11d8331106e00c42e285c30b6612d456c8d23100e020440d40318b5a0d2444b83bd113d008600480070086008401c880e8043007400480070086008419888370222203c0f1802f0062224442c81b51612052a010c007008618640104045803e207c00f86cf103900c601780a508de1e640788cd107ba16c442a40218062207c448883f0e8206d200ec02100ae0024022801d000e010c42e810b16de0c5c02f884310ce21440e983e910d211a4214843d10c9017e0858b6f03ca17d406f8bc901c60b8414b848f09360fe202ec55b0b8a0cc42a3873880af001c42e8043000e0074421880f10d203d405240479a0620c2022c045004100f6198805c8043001c431801d000e010c421803d008e226c43d87530e9e225c0108832808f0c5402b8c730b862094023886480af11a402b403d807a017c3ad800880bf0074003804300be206442488911692029202fc01d000e010c18b805f108e204c5a482850095017e021800700c6203c07c800700be010a02bc0571061018e40580fb00bf0cc4025403d800e218c00388370086001c00e8843007a209202ec54710cd015e23484571129014e3a58348809702944488ba3109d007600e804b012e040c5de8551052e1254034404b803a011657b800710ba001c021880f008a03bc41b4045814a21a201cc08510cd00d600f880e803b2bfc003804306620072016c0fd1641007600e880f10c600bc01a887b14ae11bc1db8743005a2b5c42980e7012a03240208b0a806b03ec016cc05014a156c4488cfd112d007641b801d005a20644038655103500b660280a50ab222444198d21112d00761d380f101e6204a004c85b000f014c021802b062e001c01a804300a6001c00e8a510012) (ReplayFast.packedGroup 4 0x3600380330b3a009401780270baa000c0068049171200f2001c025000e00bc0018027006617540154003800e00cc1b18025000e00bc0138049003230cc2b385690ab6155401c8041009e2514221811f016e04fc02c81c1034a2d7400d800280831504022403986c617ec01c804f01de30140144039823e008627b83a0800f0094017800700420d8c02b80690c1a01042b3855b00722c3401a4039809e32140e880f5002d00d602980448043040c5de81410a12154415e85a8800f00ac0178107000e013c00f802f020e03ec01380730abe175c36e80210096011c24e803904c6016a010c02f020e006407d8c850246009c039855915b22d9c2af85d70dba008407e8c8502460152010c03514a2032408a4007805e041c00c804d00c6006404a8101019232942ee84c9040a008c0038020809b00640178107009a048c03680230a020ee40388731093a00545c2802880e30f5c14985070d3d01b600f810100ab03245b2404d805e0134083801e809b0064017860d0ad617840358023012a0a4c24e8ca50a16013402a406b870a1e12032c12b00ca326a034c6070186127a033c315169901961dd85c080a7014c5964003806a010c01b800302fd018e01a81fb01620c8a02fc0710ace2f7202ec3e9179e074c2f94057824632a41304055808a)) (q (ReplayFast.packedGroup 3 0x8c2c48155090e0a8414f8013014605ea009c033003e0e1c00c806f024a2f042c1856d0c52008c00a84870bf604fc01280290d8e019422a8066800317b4012803300260064016801b0ad61784098806b0001004e00c802d0026006e0fd8b6717962e640188b6304c1004e0168019058e013c01f81fb0ace15e40198131099a023400f82c70076043c0648afd171e081458f863280170e1c214805f01ba002c2be8614801b004c19240098f8e013a003c1d30881000e004835100060054012802f000e30cc2b3855b026200340018c850e2a039c074804f00360d8401080348037012401a8b8900a200da003c0070065) (q (ReplayFast.packedGroup 2 0x3400b8007050200da003c4e500ba0e34003400d8016039c5b780008017002c00f4007862a1684003400b801a139414e862f0032002c019400d800a0112005c00b001e003400540058076000416381e5181e13d4027874d01ce00bc024801f00660e1c0928bc1064a00942c1857b0c52159c00880050776) (ReplayFast.packedGroup 1 0xe800300022bdc015400180062bfc0008009000a0064037829d001603e403080430852))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17048 : (runProg 6 (evenMask 217) (s17048,get4 s17048 0) p17048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1373 := (m.upC 26 0 [30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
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
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h52 h72 h74 h85 h99 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u104 := (R u103 (R u101 (R u99 Z1985 99) 101) 103)
  have u111 := (R u103 (R u101 (R u99 Z1995 99) 101) 103)
  have u119 := (R u103 (R u101 (R u99 Z1996 99) 101) 103)
  have u71 := (R u103 (R u101 (R u99 Z1997 99) 101) 103)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s17048 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6688 u111 111),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1195 u71 71) u85 85),(R Z7474 u111 111),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,(R (R Z2642 u116 116) u119 119),Z3837⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z6843 u111 111),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1423 91),(R (R (R Z7632 u21 21) u85 85) u119 119),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u52 Z2877 52),(R (R Z4849 u8 8) u72 72)⟩,⟨⟨Z700,(R Z6990 u119 119),Z700,Z700⟩,Z1642,Z3219,Z5737⟩,⟨⟨Z916,(R (R Z7158 u71 71) u111 111),Z916,Z916⟩,(R u108 Z2272 108),Z3469,Z6238⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6730,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1227 u8 8),Z7509,(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u52 Z2665 52),(R (R Z4035 u8 8) u72 72)⟩,⟨⟨(R u74 Z508 74),(R Z6885 u71 71),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1502,Z7691,Z1502,Z1502⟩,(R u121 Z2945 121),(R (R Z4890 u8 8) u72 72)⟩,⟨⟨Z717,(R Z7056 u71 71),Z717,Z717⟩,(R (R Z1760 u97 97) u102 102),Z3273,Z5849⟩,⟨⟨(R u91 Z970 91),(R (R Z7329 u21 21) u85 85),(R u91 Z970 91),(R u91 Z970 91)⟩,(R (R Z2380 u102 102) u109 109),Z3574,Z6355⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z6779,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1329,Z7565,Z1329,Z1329⟩,(R Z2778 u38 38),(R (R Z4782 u8 8) u72 72)⟩,⟨⟨(R u74 Z592 74),(R Z6927 u111 111),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1547,(R Z7762 u111 111),Z1547,Z1547⟩,(R u57 (R u27 Z3014 27) 57),Z5183⟩,⟨⟨(R (R Z774 u71 71) u111 111),(R Z7083 u71 71),(R (R Z774 u71 71) u111 111),(R (R Z774 u71 71) u111 111)⟩,(R u37 Z1885 37),Z3317,Z5974⟩,⟨⟨(R Z1041 u116 116),(R (R Z7390 u111 111) u119 119),(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z2445,Z3670,(R (R (R Z6430 u21 21) u85 85) u111 111)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R (R Z6810 u21 21) u85 85) u104 104),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z1383 91),(R (R (R Z7592 u21 21) u85 85) u111 111),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2830 u39 39),(R (R Z4809 u8 8) u72 72)⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z6957 u119 119),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,(R u91 Z1591 91),Z3172,Z5457⟩,⟨⟨Z822,(R (R (R Z7106 u21 21) u71 71) u85 85),Z822,Z822⟩,(R u108 Z2154 108),Z3378,Z6054⟩,⟨⟨Z1135,(R (R Z7422 u21 21) u85 85),Z1135,Z1135⟩,(R u52 Z2553 52),Z3754,Z6493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z6715,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1199 u71 71) u119 119),(R Z7482 u111 111),(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,(R u52 Z2652 52),Z3864⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z6860 u104 104),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u91 Z1429 91),Z7646,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R (R (R Z2908 u104 104) u116 116) u119 119),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨(R u74 Z704 74),(R Z6999 u119 119),(R u74 Z704 74),(R u74 Z704 74)⟩,Z1652,(R Z3260 u111 111),Z5750⟩,⟨⟨Z924,(R Z7171 u71 71),Z924,Z924⟩,(R u37 Z2291 37),Z3489,Z6270⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6737 u71 71),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1250 u72 72),Z7519,(R Z1250 u72 72),(R Z1250 u72 72)⟩,(R u37 Z2703 37),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨(R u27 Z518 27),(R Z6889 u71 71),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1507,(R Z7721 u119 119),Z1507,Z1507⟩,(R u57 Z2953 57),(R (R Z4898 u8 8) u72 72)⟩,⟨⟨Z729,(R (R Z7066 u71 71) u119 119),Z729,Z729⟩,(R u103 (R u99 Z1797 99) 103),Z3278,Z5857⟩,⟨⟨(R u52 Z999 52),Z7343,(R u52 Z999 52),(R u52 Z999 52)⟩,Z2392,Z3613,(R Z6394 u119 119)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6787,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u74 Z1353 74),(R (R (R Z7570 u21 21) u85 85) u104 104),(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2797,(R (R Z4788 u8 8) u72 72)⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z6934,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨Z1552,(R (R Z7803 u104 104) u111 111),Z1552,Z1552⟩,(R u121 (R u91 Z3040 91) 121),Z5264⟩,⟨⟨Z778,(R (R Z7090 u71 71) u111 111),Z778,Z778⟩,(R (R (R Z2033 u8 8) u38 38) u39 39),Z3326,Z5990⟩,⟨⟨Z1108,Z7399,Z1108,Z1108⟩,Z2455,Z3692,(R (R (R Z6441 u21 21) u85 85) u119 119)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R (R Z6816 u21 21) u85 85) u119 119),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u91 Z1388 91),(R (R (R Z7606 u21 21) u85 85) u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2862,(R (R Z4822 u8 8) u72 72)⟩,⟨⟨Z673,(R (R (R Z6963 u21 21) u85 85) u104 104),Z673,Z673⟩,(R u91 Z1598 91),Z3192,Z5469⟩,⟨⟨(R Z828 u72 72),(R Z7115 u71 71),(R Z828 u72 72),(R Z828 u72 72)⟩,Z2170,Z3385,Z6078⟩,⟨⟨Z1139,(R Z7429 u111 111),Z1139,Z1139⟩,Z2560,Z3760,(R Z6526 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6719,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1205,(R (R Z7495 u21 21) u85 85),Z1205,Z1205⟩,(R u52 Z2656 52),Z3879⟩,⟨⟨(R u1 Z424 1),(R Z6872 u119 119),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1476,(R (R Z7662 u104 104) u111 111),Z1476,Z1476⟩,(R u121 Z2932 121),(R (R Z4866 u8 8) u72 72)⟩,⟨⟨(R u74 Z709 74),(R Z7025 u119 119),(R u74 Z709 74),(R u74 Z709 74)⟩,Z1657,Z3265,Z5779⟩,⟨⟨Z930,Z7304,Z930,Z930⟩,(R Z2350 u38 38),Z3536,(R (R Z6298 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6745 u71 71),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7529 u119 119),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2753,(R (R Z4767 u8 8) u72 72)⟩,⟨⟨(R u91 Z550 91),(R Z6895 u71 71),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1514,(R Z7745 u104 104),Z1514,Z1514⟩,(R u121 Z2976 121),(R (R Z4902 u8 8) u72 72)⟩,⟨⟨Z739,(R Z7072 u71 71),Z739,Z739⟩,(R u52 Z1830 52),Z3282,Z5871⟩,⟨⟨(R u52 Z1005 52),Z7359,(R u52 Z1005 52),(R u52 Z1005 52)⟩,(R Z2404 u39 39),Z3632,(R (R Z6403 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6793 u21 21) u85 85),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z1375 27),(R (R Z7577 u21 21) u85 85),(R u27 Z1375 27),(R u27 Z1375 27)⟩,(R (R Z2803 u102 102) u117 117),(R (R Z4797 u8 8) u72 72)⟩,⟨⟨(R u108 Z610 108),Z6945,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1570 27),(R Z7836 u111 111),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z3105,Z5379⟩,⟨⟨Z790,(R (R (R Z7095 u21 21) u71 71) u85 85),Z790,Z790⟩,(R u57 Z2067 57),Z3351,(R Z6022 u119 119)⟩,⟨⟨Z1112,(R (R Z7411 u21 21) u85 85),Z1112,Z1112⟩,(R u108 Z2474 108),Z3719,Z6472⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z6826,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1393 91),(R (R (R Z7611 u21 21) u85 85) u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2867,(R (R Z4828 u8 8) u72 72)⟩,⟨⟨Z680,(R (R Z6970 u21 21) u85 85),Z680,Z680⟩,Z1618,Z3200,Z5582⟩,⟨⟨Z883,(R (R Z7126 u71 71) u119 119),Z883,Z883⟩,(R u108 Z2259 108),Z3432,Z6100⟩,⟨⟨(R Z1144 u85 85),Z7441,(R Z1144 u85 85),(R Z1144 u85 85)⟩,Z2586,Z3811,Z6560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6725,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1214,Z7501,Z1214,Z1214⟩,(R u52 Z2660 52),Z3890⟩,⟨⟨(R u65 Z443 65),(R Z6877 u111 111),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1498 u85 85),Z7675,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u121 Z2938 121),(R (R Z4882 u8 8) u72 72)⟩,⟨⟨Z713,(R Z7034 u119 119),Z713,Z713⟩,(R Z1733 u38 38),Z3269,Z5819⟩,⟨⟨Z934,(R (R Z7320 u21 21) u85 85),Z934,Z934⟩,(R (R Z2376 u102 102) u109 109),Z3551,(R Z6317 u104 104)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6771 u104 104),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7554,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2762,(R (R Z4774 u8 8) u72 72)⟩,⟨⟨Z582,(R Z6900 u71 71),Z582,Z582⟩,⟨Z1530,Z7756,Z1530,Z1530⟩,(R u121 Z2981 121),Z5085⟩,⟨⟨Z751,(R Z7079 u71 71),Z751,Z751⟩,(R u108 (R u99 Z1846 99) 108),Z3303,Z5954⟩,⟨⟨(R Z1037 u116 116),(R Z7374 u104 104),(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z2438,Z3641,(R (R (R Z6417 u21 21) u85 85) u104 104)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z6804 u119 119),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1379 91),(R (R Z7585 u21 21) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2815,(R (R Z4801 u8 8) u72 72)⟩,⟨⟨Z642,Z6949,Z642,Z642⟩,(R u91 Z1584 91),(R u121 Z3132 121),Z5405⟩,⟨⟨(R Z803 u8 8),(R (R (R Z7101 u21 21) u71 71) u85 85),(R Z803 u8 8),(R Z803 u8 8)⟩,Z2122,Z3372,Z6046⟩,⟨⟨(R Z1117 u21 21),(R (R Z7417 u21 21) u85 85),(R Z1117 u21 21),(R Z1117 u21 21)⟩,(R u121 Z2516 121),Z3747,Z6483⟩⟩,⟨⟨⟨(R Z272 u38 38),Z6836,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u27 Z1402 27),(R (R Z7622 u21 21) u85 85),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u52 Z2872 52),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨Z687,(R Z6977 u111 111),Z687,Z687⟩,Z1626,Z3206,Z5689⟩,⟨⟨Z907,(R (R Z7135 u71 71) u119 119),Z907,Z907⟩,(R u108 Z2264 108),Z3443,(R (R (R Z6118 u21 21) u71 71) u85 85)⟩,⟨⟨Z1154,(R Z7451 u119 119),Z1154,Z1154⟩,(R Z2591 u116 116),Z3818,(R Z6627 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6711 u119 119),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1196 u85 85) u119 119),Z7476,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,(R u52 Z2648 52),Z3854⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z6845,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u91 Z1424 91),Z7633,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u52 Z2878 52),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨Z701,(R Z6993 u104 104),Z701,Z701⟩,Z1646,Z3233,Z5747⟩,⟨⟨Z918,(R Z7160 u71 71),Z918,Z918⟩,(R u108 Z2275 108),Z3470,(R (R Z6242 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z6733 u71 71),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1232,(R Z7510 u119 119),Z1232,Z1232⟩,(R u52 Z2666 52),Z4575⟩,⟨⟨(R u74 Z509 74),(R Z6886 u71 71),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1504,Z7694,Z1504,Z1504⟩,(R u57 Z2947 57),(R (R Z4891 u8 8) u72 72)⟩,⟨⟨Z724,(R Z7057 u71 71),Z724,Z724⟩,(R (R Z1761 u97 97) u102 102),Z3275,Z5850⟩,⟨⟨(R u91 Z977 91),Z7333,(R u91 Z977 91),(R u91 Z977 91)⟩,Z2386,Z3575,(R Z6369 u104 104)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z6780 u21 21) u85 85),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1330 u10 10),(R Z7566 u119 119),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R Z2779 u38 38),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z6930 u119 119),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨Z1548,(R Z7766 u119 119),Z1548,Z1548⟩,(R u57 (R u27 Z3015 27) 57),Z5184⟩,⟨⟨(R (R Z775 u71 71) u111 111),(R Z7084 u71 71),(R (R Z775 u71 71) u111 111),(R (R Z775 u71 71) u111 111)⟩,(R (R (R u37 Z1888 37) u38 38) u39 39),Z3319,(R (R Z5977 u21 21) u85 85)⟩,⟨⟨Z1095,Z7396,Z1095,Z1095⟩,Z2449,Z3689,(R (R Z6437 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z6812 u21 21) u85 85),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u91 Z1384 91),(R (R Z7594 u21 21) u85 85),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2831 u39 39),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z6959 u21 21) u85 85),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,(R u91 Z1592 91),Z3174,Z5460⟩,⟨⟨(R Z824 u72 72),(R Z7108 u71 71),(R Z824 u72 72),(R Z824 u72 72)⟩,(R u108 (R u74 Z2156 74) 108),Z3380,Z6056⟩,⟨⟨Z1136,Z7424,Z1136,Z1136⟩,(R u52 Z2554 52),Z3756,Z6495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6716,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z1200 u71 71) u85 85) u119 119),(R (R Z7489 u21 21) u85 85),(R (R (R Z1200 u71 71) u85 85) u119 119),(R (R (R Z1200 u71 71) u85 85) u119 119)⟩,(R u52 Z2653 52),Z3866⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z6862 u104 104),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u91 Z1430 91),Z7649,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R (R (R Z2910 u104 104) u116 116) u119 119),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨Z706,(R Z7010 u104 104),Z706,Z706⟩,Z1653,(R (R Z3262 u111 111) u119 119),Z5751⟩,⟨⟨Z927,(R (R Z7172 u71 71) u119 119),Z927,Z927⟩,Z2329,Z3495,Z6282⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6740 u71 71) u104 104),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1252 u72 72),(R Z7520 u119 119),(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R u37 Z2706 37),(R (R Z4764 u8 8) u72 72)⟩,⟨⟨(R u27 Z522 27),(R Z6890 u71 71),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1508,(R Z7724 u111 111),Z1508,Z1508⟩,(R u121 Z2973 121),(R (R Z4899 u8 8) u72 72)⟩,⟨⟨Z733,(R (R (R Z7069 u21 21) u71 71) u85 85),Z733,Z733⟩,(R u99 Z1800 99),Z3279,Z5863⟩,⟨⟨Z1001,Z7350,Z1001,Z1001⟩,Z2398,Z3614,(R Z6395 u119 119)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6788 u111 111),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1355,(R (R Z7572 u21 21) u85 85),Z1355,Z1355⟩,(R (R Z2800 u102 102) u117 117),(R (R Z4793 u8 8) u72 72)⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z6936,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1553,(R Z7805 u104 104),Z1553,Z1553⟩,(R u121 (R u91 Z3041 91) 121),Z5294⟩,⟨⟨Z781,(R Z7092 u71 71),Z781,Z781⟩,(R (R (R Z2034 u8 8) u38 38) u39 39),Z3327,Z6006⟩,⟨⟨Z1109,(R Z7403 u104 104),Z1109,Z1109⟩,(R Z2458 u44 44),Z3694,(R (R (R Z6442 u21 21) u85 85) u119 119)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z6817 u21 21) u85 85),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 Z1389 91),(R (R (R (R Z7607 u21 21) u85 85) u104 104) u111 111),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2863,(R (R Z4825 u8 8) u72 72)⟩,⟨⟨Z674,(R (R Z6965 u21 21) u85 85),Z674,Z674⟩,Z1606,Z3193,Z5490⟩,⟨⟨(R Z829 u72 72),(R (R Z7116 u71 71) u119 119),(R Z829 u72 72),(R Z829 u72 72)⟩,(R (R Z2194 u35 35) u44 44),Z3386,(R Z6082 u111 111)⟩,⟨⟨Z1140,Z7431,Z1140,Z1140⟩,Z2574,Z3787,(R Z6527 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6720,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1206,(R (R (R Z7496 u21 21) u85 85) u111 111),Z1206,Z1206⟩,(R u52 Z2657 52),Z3880⟩,⟨⟨(R Z429 u10 10),Z6873,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1483,(R Z7664 u104 104),Z1483,Z1483⟩,(R u121 Z2934 121),(R (R Z4867 u8 8) u72 72)⟩,⟨⟨(R u74 Z710 74),Z7026,(R u74 Z710 74),(R u74 Z710 74)⟩,Z1658,Z3266,Z5780⟩,⟨⟨Z931,Z7309,Z931,Z931⟩,(R Z2351 u38 38),Z3545,(R (R Z6299 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6746 u71 71) u119 119),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7540 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2755,(R (R Z4770 u8 8) u72 72)⟩,⟨⟨(R u91 Z555 91),(R (R Z6896 u71 71) u111 111),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1520,(R (R Z7746 u104 104) u119 119),Z1520,Z1520⟩,(R u121 Z2977 121),Z5038⟩,⟨⟨Z742,(R (R Z7074 u71 71) u104 104),Z742,Z742⟩,Z1831,Z3284,Z5872⟩,⟨⟨(R u52 Z1008 52),(R Z7360 u119 119),(R u52 Z1008 52),(R u52 Z1008 52)⟩,(R Z2406 u39 39),Z3633,(R (R Z6405 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z6795,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u27 Z1376 27),(R (R Z7578 u21 21) u85 85),(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R (R Z2804 u102 102) u117 117),(R (R Z4798 u8 8) u72 72)⟩,⟨⟨Z618,(R (R Z6946 u21 21) u85 85),Z618,Z618⟩,⟨(R u27 Z1571 27),(R Z7842 u119 119),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u57 Z3106 57),Z5399⟩,⟨⟨(R Z799 u8 8),(R (R (R Z7096 u21 21) u71 71) u85 85),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u57 Z2074 57),Z3352,(R Z6023 u119 119)⟩,⟨⟨Z1113,(R (R Z7412 u21 21) u85 85),Z1113,Z1113⟩,Z2477,Z3742,(R Z6473 u111 111)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z6827 u119 119),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u27 Z1395 27),(R (R (R Z7618 u21 21) u85 85) u111 111),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2868,(R (R Z4831 u8 8) u72 72)⟩,⟨⟨Z681,Z6972,Z681,Z681⟩,Z1620,Z3201,Z5583⟩,⟨⟨Z887,(R (R Z7129 u71 71) u104 104),Z887,Z887⟩,(R u108 Z2260 108),Z3433,(R Z6106 u71 71)⟩,⟨⟨(R Z1145 u85 85),(R Z7445 u104 104),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R Z2588 u116 116),Z3813,Z6568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6726 u111 111),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1219,Z7502,Z1219,Z1219⟩,(R u52 Z2662 52),Z3891⟩,⟨⟨(R u74 Z492 74),(R Z6881 u119 119),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R Z1499 u85 85),(R Z7676 u119 119),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u121 Z2939 121),(R (R Z4885 u8 8) u72 72)⟩,⟨⟨(R u74 Z714 74),Z7035,(R u74 Z714 74),(R u74 Z714 74)⟩,(R Z1734 u38 38),Z3270,Z5839⟩,⟨⟨Z935,(R (R Z7322 u21 21) u85 85),Z935,Z935⟩,(R (R Z2377 u102 102) u109 109),Z3564,(R (R Z6349 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z6773,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7555 u119 119),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R Z2774 u38 38),(R (R Z4776 u8 8) u72 72)⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R (R Z6919 u21 21) u85 85),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨Z1531,(R Z7757 u119 119),Z1531,Z1531⟩,(R u121 Z2982 121),Z5091⟩,⟨⟨Z753,(R (R Z7080 u71 71) u119 119),Z753,Z753⟩,(R u99 Z1848 99),Z3305,Z5956⟩,⟨⟨(R Z1038 u116 116),(R (R Z7375 u104 104) u119 119),(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z2439,Z3661,(R (R (R Z6418 u21 21) u85 85) u104 104)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z6806 u21 21) u85 85),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z1380 91),(R (R Z7587 u21 21) u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2821,(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z643,Z6953,Z643,Z643⟩,(R u91 Z1585 91),(R u121 Z3138 121),Z5408⟩,⟨⟨Z806,(R (R (R (R Z7102 u21 21) u71 71) u85 85) u111 111),Z806,Z806⟩,Z2134,Z3373,(R (R Z6050 u21 21) u85 85)⟩,⟨⟨Z1132,(R (R (R Z7418 u21 21) u85 85) u111 111),Z1132,Z1132⟩,(R u121 Z2529 121),Z3749,(R Z6485 u119 119)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z6837 u119 119),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u27 Z1404 27),(R (R (R Z7624 u21 21) u85 85) u111 111),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2873,(R (R Z4842 u8 8) u72 72)⟩,⟨⟨Z691,Z6979,Z691,Z691⟩,Z1627,Z3207,Z5734⟩,⟨⟨Z908,(R Z7136 u71 71),Z908,Z908⟩,(R u108 Z2265 108),Z3446,(R Z6130 u71 71)⟩,⟨⟨Z1158,(R Z7462 u104 104),Z1158,Z1158⟩,(R Z2593 u116 116),Z3823,(R Z6628 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6712 u119 119),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u119 119),Z7478,(R (R (R Z1197 u71 71) u85 85) u119 119),(R (R (R Z1197 u71 71) u85 85) u119 119)⟩,(R u52 Z2649 52),Z3860⟩,⟨⟨(R Z321 u8 8),Z6847,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z1425 91),Z7640,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2879,(R (R Z4855 u8 8) u72 72)⟩,⟨⟨(R u74 Z702 74),(R Z6996 u111 111),(R u74 Z702 74),(R u74 Z702 74)⟩,Z1648,Z3234,Z5748⟩,⟨⟨Z920,(R (R Z7161 u71 71) u119 119),Z920,Z920⟩,(R u37 Z2278 37),Z3472,Z6249⟩⟩,⟨⟨⟨Z35,(R (R (R Z6735 u21 21) u71 71) u85 85),Z35,Z35⟩,⟨(R Z1248 u72 72),Z7512,(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R u52 Z2667 52),Z4659⟩,⟨⟨(R u74 Z510 74),(R Z6887 u71 71),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1505,(R Z7695 u119 119),Z1505,Z1505⟩,(R u57 Z2950 57),(R (R Z4894 u8 8) u72 72)⟩,⟨⟨Z726,(R Z7058 u71 71),Z726,Z726⟩,(R (R Z1763 u97 97) u102 102),Z3276,Z5853⟩,⟨⟨Z989,Z7337,Z989,Z989⟩,Z2388,Z3593,Z6378⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6781,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u74 Z1347 74),(R (R Z7567 u21 21) u85 85),(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2792,(R (R Z4784 u8 8) u72 72)⟩,⟨⟨(R u74 Z602 74),Z6931,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1550,Z7767,Z1550,Z1550⟩,(R u121 (R u91 Z3029 91) 121),Z5187⟩,⟨⟨(R (R Z776 u71 71) u111 111),(R Z7085 u71 71),(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,Z2028,Z3321,(R (R Z5978 u21 21) u85 85)⟩,⟨⟨Z1106,(R Z7397 u119 119),Z1106,Z1106⟩,Z2450,Z3690,(R (R Z6438 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R Z6813 u21 21) u85 85) u111 111),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u91 Z1385 91),(R (R (R Z7595 u21 21) u85 85) u119 119),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2859,(R (R Z4820 u8 8) u72 72)⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z6960 u21 21) u85 85),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,(R u91 Z1596 91),Z3178,Z5462⟩,⟨⟨(R Z825 u72 72),(R Z7112 u71 71),(R Z825 u72 72),(R Z825 u72 72)⟩,(R u108 (R u74 Z2158 74) 108),Z3382,Z6058⟩,⟨⟨Z1137,(R Z7426 u104 104),Z1137,Z1137⟩,(R u52 Z2555 52),Z3757,Z6510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z6717,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1201,(R (R Z7491 u21 21) u85 85),Z1201,Z1201⟩,(R u52 Z2654 52),Z3868⟩,⟨⟨Z406,(R Z6869 u111 111),Z406,Z406⟩,⟨Z1447,(R Z7650 u119 119),Z1447,Z1447⟩,(R u57 Z2929 57),(R (R Z4861 u8 8) u72 72)⟩,⟨⟨Z707,(R (R Z7014 u104 104) u119 119),Z707,Z707⟩,Z1654,(R (R Z3263 u111 111) u119 119),Z5752⟩,⟨⟨Z928,(R (R Z7294 u21 21) u85 85),Z928,Z928⟩,Z2336,Z3527,Z6294⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6742 u71 71),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1253 u72 72),Z7525,(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u37 Z2708 37),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R u27 Z531 27),(R Z6891 u71 71),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1511,(R Z7742 u104 104),Z1511,Z1511⟩,(R u121 Z2974 121),(R (R Z4900 u8 8) u72 72)⟩,⟨⟨Z735,(R Z7070 u71 71),Z735,Z735⟩,(R u99 (R Z1815 u97 97) 99),Z3280,Z5869⟩,⟨⟨(R u52 Z1002 52),(R Z7351 u119 119),(R u52 Z1002 52),(R u52 Z1002 52)⟩,Z2401,Z3619,(R (R Z6401 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6790,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z1365 27),(R (R (R Z7573 u21 21) u85 85) u111 111),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R Z2801 u117 117),(R (R Z4795 u8 8) u72 72)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z6941 u111 111),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u27 Z1554 27),(R (R Z7806 u104 104) u119 119),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z3075 u44 44),Z5377⟩,⟨⟨Z783,(R (R Z7093 u71 71) u119 119),Z783,Z783⟩,(R (R (R Z2035 u8 8) u38 38) u39 39),Z3339,(R Z6010 u111 111)⟩,⟨⟨Z1110,Z7408,Z1110,Z1110⟩,(R Z2461 u44 44),Z3696,Z6450⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z6819,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1390 91),(R (R (R Z7609 u21 21) u85 85) u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u52 Z2864 52),(R (R Z4826 u8 8) u72 72)⟩,⟨⟨Z675,(R (R (R Z6966 u21 21) u85 85) u111 111),Z675,Z675⟩,Z1616,Z3198,Z5538⟩,⟨⟨(R u65 Z859 65),(R Z7118 u71 71),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u108 Z2255 108),Z3390,Z6090⟩,⟨⟨Z1141,(R Z7432 u119 119),Z1141,Z1141⟩,Z2584,Z3799,Z6546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6721,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1208,(R (R Z7498 u21 21) u85 85),Z1208,Z1208⟩,(R u52 Z2658 52),Z3881⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z6875 u111 111),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1494 u85 85),(R (R Z7665 u104 104) u119 119),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u121 Z2935 121),(R (R Z4876 u8 8) u72 72)⟩,⟨⟨Z711,(R (R Z7029 u111 111) u119 119),Z711,Z711⟩,(R u37 (R u1 Z1666 1) 37),Z3267,Z5783⟩,⟨⟨Z932,Z7314,Z932,Z932⟩,(R Z2353 u38 38),Z3546,(R (R Z6300 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z6765,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z7543 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2758,(R (R Z4771 u8 8) u72 72)⟩,⟨⟨(R u91 Z557 91),(R Z6898 u71 71),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1524,(R Z7747 u104 104),Z1524,Z1524⟩,(R u121 Z2979 121),Z5083⟩,⟨⟨Z744,(R Z7076 u71 71),Z744,Z744⟩,(R u52 Z1834 52),Z3285,Z5899⟩,⟨⟨Z1027,Z7361,Z1027,Z1027⟩,Z2435,Z3635,(R (R Z6406 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z6800,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u27 Z1377 27),(R (R (R Z7580 u21 21) u85 85) u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2808,(R (R Z4799 u8 8) u72 72)⟩,⟨⟨Z621,Z6947,Z621,Z621⟩,⟨(R u27 Z1572 27),(R (R Z7848 u111 111) u119 119),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u57 Z3117 57),Z5403⟩,⟨⟨(R Z801 u8 8),(R (R (R Z7097 u21 21) u71 71) u85 85),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u121 Z2100 121),Z3353,(R Z6030 u71 71)⟩,⟨⟨Z1114,(R (R Z7413 u21 21) u85 85),Z1114,Z1114⟩,(R u108 Z2480 108),Z3743,(R Z6475 u111 111)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z6829,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u27 Z1397 27),(R (R Z7620 u21 21) u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2869,(R (R Z4834 u8 8) u72 72)⟩,⟨⟨Z685,(R Z6974 u104 104),Z685,Z685⟩,Z1621,Z3202,Z5604⟩,⟨⟨Z896,(R (R Z7132 u71 71) u111 111),Z896,Z896⟩,(R u108 Z2261 108),Z3439,(R Z6114 u71 71)⟩,⟨⟨Z1147,(R Z7448 u111 111),Z1147,Z1147⟩,(R Z2589 u116 116),Z3816,(R Z6618 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6728,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1224 u8 8),Z7506,(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u52 Z2663 52),(R (R Z3983 u8 8) u72 72)⟩,⟨⟨(R u74 Z506 74),Z6882,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1500,(R Z7679 u111 111),Z1500,Z1500⟩,(R u121 Z2941 121),(R (R Z4886 u8 8) u72 72)⟩,⟨⟨(R u74 Z715 74),(R Z7036 u119 119),(R u74 Z715 74),(R u74 Z715 74)⟩,(R Z1735 u38 38),Z3271,Z5847⟩,⟨⟨(R u27 Z941 27),(R (R (R Z7324 u21 21) u85 85) u104 104),(R u27 Z941 27),(R u27 Z941 27)⟩,(R Z2378 u109 109),Z3570,(R (R Z6350 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6776,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z7558 u111 111),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R Z2776 u38 38),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z6920,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1533,Z7758,Z1533,Z1533⟩,(R u57 (R u27 Z3003 27) 57),Z5147⟩,⟨⟨(R Z771 u71 71),(R Z7081 u71 71),(R Z771 u71 71),(R Z771 u71 71)⟩,(R u108 (R u99 Z1853 99) 108),Z3314,(R Z5958 u71 71)⟩,⟨⟨(R Z1039 u116 116),(R Z7383 u111 111),(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z2443,Z3663,(R (R Z6425 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z6807 u21 21) u85 85),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z1381 91),(R (R (R Z7589 u21 21) u85 85) u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2827 u39 39),(R (R Z4803 u8 8) u72 72)⟩,⟨⟨(R Z665 u69 69),(R Z6954 u111 111),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u91 Z1586 91),(R u121 Z3144 121),Z5409⟩,⟨⟨Z813,(R (R (R Z7104 u21 21) u71 71) u85 85),Z813,Z813⟩,(R u74 Z2150 74),Z3375,(R (R Z6051 u21 21) u85 85)⟩,⟨⟨Z1133,(R (R Z7420 u21 21) u85 85),Z1133,Z1133⟩,Z2541,Z3750,(R Z6487 u119 119)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z6840 u104 104),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1421 91),(R (R (R (R Z7625 u21 21) u85 85) u111 111) u119 119),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2875,(R (R Z4845 u8 8) u72 72)⟩,⟨⟨(R u74 Z698 74),(R Z6980 u119 119),(R u74 Z698 74),(R u74 Z698 74)⟩,Z1628,Z3209,Z5735⟩,⟨⟨Z911,(R (R Z7146 u71 71) u104 104),Z911,Z911⟩,(R u108 Z2266 108),Z3449,(R Z6146 u71 71)⟩,⟨⟨Z1167,(R (R Z7463 u104 104) u111 111),Z1167,Z1167⟩,Z2594,Z3824,(R Z6654 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6713 u71 71),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u119 119),(R (R Z7481 u111 111) u119 119),(R (R (R Z1198 u71 71) u85 85) u119 119),(R (R (R Z1198 u71 71) u85 85) u119 119)⟩,(R u52 Z2651 52),Z3861⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z6857 u104 104),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u91 Z1427 91),(R Z7644 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2900,(R (R Z4856 u8 8) u72 72)⟩,⟨⟨(R u74 Z703 74),Z6998,(R u74 Z703 74),(R u74 Z703 74)⟩,Z1649,(R (R Z3258 u111 111) u119 119),Z5749⟩,⟨⟨Z922,(R (R (R Z7165 u71 71) u111 111) u119 119),Z922,Z922⟩,(R u37 Z2285 37),Z3475,Z6254⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6736 u71 71),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1249,Z7516,Z1249,Z1249⟩,(R u52 Z2669 52),(R (R Z4747 u8 8) u72 72)⟩,⟨⟨(R u74 Z511 74),(R (R (R Z6888 u21 21) u71 71) u85 85),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1506,Z7720,Z1506,Z1506⟩,(R u57 Z2952 57),(R (R Z4895 u8 8) u72 72)⟩,⟨⟨Z728,(R Z7065 u71 71),Z728,Z728⟩,(R u103 (R u99 Z1796 99) 103),Z3277,Z5854⟩,⟨⟨Z992,Z7340,Z992,Z992⟩,Z2389,Z3603,(R Z6382 u111 111)⟩⟩,⟨⟨⟨Z88,Z6782,Z88,Z88⟩,⟨(R u74 Z1350 74),(R (R Z7568 u21 21) u85 85),(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2794,(R (R Z4785 u8 8) u72 72)⟩,⟨⟨(R u74 Z603 74),(R (R Z6933 u21 21) u85 85),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1551,(R Z7768 u119 119),Z1551,Z1551⟩,(R u121 (R u91 Z3038 91) 121),Z5218⟩,⟨⟨Z777,(R Z7089 u71 71),Z777,Z777⟩,(R (R Z2032 u38 38) u39 39),Z3322,Z5982⟩,⟨⟨Z1107,(R (R Z7398 u21 21) u85 85),Z1107,Z1107⟩,Z2451,Z3691,(R (R Z6439 u21 21) u85 85)⟩⟩,⟨⟨⟨Z191,(R (R Z6815 u21 21) u85 85),Z191,Z191⟩,⟨(R u91 Z1387 91),(R (R Z7596 u21 21) u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u52 Z2860 52),(R (R Z4821 u8 8) u72 72)⟩,⟨⟨Z671,(R (R Z6961 u21 21) u85 85),Z671,Z671⟩,(R u91 Z1597 91),Z3180,Z5463⟩,⟨⟨Z826,(R (R Z7113 u71 71) u111 111),Z826,Z826⟩,(R u74 Z2161 74),Z3384,Z6062⟩,⟨⟨Z1138,Z7428,Z1138,Z1138⟩,(R u52 Z2557 52),Z3758,Z6522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z6718 u21 21) u85 85),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1202,(R (R (R Z7493 u21 21) u85 85) u104 104),Z1202,Z1202⟩,(R u52 Z2655 52),Z3875⟩,⟨⟨(R u1 Z417 1),Z6871,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1470,(R Z7661 u104 104),Z1470,Z1470⟩,(R u121 Z2931 121),(R (R Z4864 u8 8) u72 72)⟩,⟨⟨(R u74 Z708 74),(R Z7022 u111 111),(R u74 Z708 74),(R u74 Z708 74)⟩,Z1656,Z3264,Z5770⟩,⟨⟨Z929,Z7297,Z929,Z929⟩,Z2342,Z3530,(R (R Z6297 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6743 u71 71) u111 111),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1254,(R Z7526 u111 111),Z1254,Z1254⟩,(R u37 Z2714 37),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R u91 Z544 91),(R (R Z6893 u71 71) u104 104),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1513,(R (R Z7743 u104 104) u111 111),Z1513,Z1513⟩,(R u121 Z2975 121),(R (R Z4901 u8 8) u72 72)⟩,⟨⟨Z738,(R Z7071 u71 71),Z738,Z738⟩,Z1818,Z3281,Z5870⟩,⟨⟨Z1003,(R Z7357 u111 111),Z1003,Z1003⟩,(R Z2403 u39 39),Z3620,(R (R Z6402 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6791 u119 119),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z1373 27),(R (R (R Z7576 u21 21) u85 85) u119 119),(R u27 Z1373 27),(R u27 Z1373 27)⟩,(R (R Z2802 u102 102) u117 117),(R (R Z4796 u8 8) u72 72)⟩,⟨⟨(R u108 Z609 108),(R Z6944 u119 119),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1560 27),(R (R Z7835 u111 111) u119 119),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z3100 u116 116),Z5378⟩,⟨⟨Z784,(R Z7094 u71 71),Z784,Z784⟩,(R (R Z2037 u8 8) u38 38),Z3341,(R Z6021 u119 119)⟩,⟨⟨Z1111,(R Z7409 u119 119),Z1111,Z1111⟩,(R u108 Z2473 108),Z3716,Z6471⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z6823,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1391 91),(R (R (R (R Z7610 u21 21) u85 85) u104 104) u119 119),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u52 Z2865 52),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨Z679,(R (R Z6968 u21 21) u85 85),Z679,Z679⟩,Z1617,Z3199,Z5568⟩,⟨⟨(R u65 Z866 65),(R Z7122 u71 71),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u108 Z2257 108),Z3403,(R Z6095 u119 119)⟩,⟨⟨(R Z1143 u85 85),Z7434,(R Z1143 u85 85),(R Z1143 u85 85)⟩,Z2585,Z3810,(R Z6550 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6723 u104 104),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1210,(R (R (R Z7499 u21 21) u85 85) u119 119),Z1210,Z1210⟩,(R u52 Z2659 52),Z3883⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z6876 u111 111) u119 119),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1495 u85 85),(R Z7673 u111 111),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u121 Z2936 121),(R (R Z4879 u8 8) u72 72)⟩,⟨⟨Z712,(R Z7030 u111 111),Z712,Z712⟩,Z1712,Z3268,Z5798⟩,⟨⟨Z933,(R Z7318 u119 119),Z933,Z933⟩,Z2371,Z3550,Z6309⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6766 u21 21) u85 85),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7552 u111 111),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2760,(R (R Z4772 u8 8) u72 72)⟩,⟨⟨Z565,(R (R Z6899 u71 71) u119 119),Z565,Z565⟩,⟨Z1528,(R Z7754 u111 111),Z1528,Z1528⟩,(R u121 Z2980 121),Z5084⟩,⟨⟨Z747,(R (R Z7077 u71 71) u111 111),Z747,Z747⟩,(R u52 Z1837 52),Z3288,(R (R Z5902 u21 21) u85 85)⟩,⟨⟨Z1036,(R Z7371 u104 104),Z1036,Z1036⟩,Z2437,Z3639,(R (R Z6410 u21 21) u85 85)⟩⟩,⟨⟨⟨Z141,Z6803,Z141,Z141⟩,⟨(R u91 Z1378 91),(R (R (R Z7583 u21 21) u85 85) u111 111),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2810,(R (R Z4800 u8 8) u72 72)⟩,⟨⟨Z640,Z6948,Z640,Z640⟩,(R u91 Z1580 91),(R u57 Z3123 57),Z5404⟩,⟨⟨(R Z802 u8 8),(R (R (R (R Z7099 u21 21) u71 71) u85 85) u104 104),(R Z802 u8 8),(R Z802 u8 8)⟩,Z2117,Z3359,Z6038⟩,⟨⟨Z1115,(R (R (R Z7415 u21 21) u85 85) u104 104),Z1115,Z1115⟩,(R (R Z2485 u104 104) u111 111),Z3746,Z6481⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z6833,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u27 Z1399 27),(R (R (R Z7621 u21 21) u85 85) u119 119),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u52 Z2871 52),(R (R Z4836 u8 8) u72 72)⟩,⟨⟨Z686,Z6976,Z686,Z686⟩,Z1622,Z3204,Z5659⟩,⟨⟨Z906,(R Z7134 u71 71),Z906,Z906⟩,(R u108 Z2263 108),Z3441,(R (R (R Z6117 u21 21) u71 71) u85 85)⟩,⟨⟨Z1148,Z7450,Z1148,Z1148⟩,(R Z2590 u116 116),Z3817,(R Z6625 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6729 u119 119),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1225 u8 8),(R Z7507 u111 111),(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u52 Z2664 52),(R (R Z4033 u8 8) u72 72)⟩,⟨⟨(R u74 Z507 74),(R Z6883 u119 119),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1501,(R (R Z7680 u111 111) u119 119),Z1501,Z1501⟩,(R u121 Z2943 121),(R (R Z4888 u8 8) u72 72)⟩,⟨⟨(R u74 Z716 74),(R (R (R Z7055 u21 21) u71 71) u85 85),(R u74 Z716 74),(R u74 Z716 74)⟩,(R Z1737 u38 38),Z3272,Z5848⟩,⟨⟨(R u91 Z964 91),(R (R (R Z7327 u21 21) u85 85) u111 111),(R u91 Z964 91),(R u91 Z964 91)⟩,(R (R Z2379 u102 102) u109 109),Z3572,Z6354⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6777 u119 119),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7559 u111 111) u119 119),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R Z2777 u38 38),(R (R Z4780 u8 8) u72 72)⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z6924 u104 104),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨Z1539,(R (R Z7761 u111 111) u119 119),Z1539,Z1539⟩,(R u57 (R u27 Z3012 27) 57),Z5174⟩,⟨⟨(R (R Z772 u71 71) u111 111),(R (R (R Z7082 u21 21) u71 71) u85 85),(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,(R u108 Z1859 108),Z3316,Z5966⟩,⟨⟨(R Z1040 u116 116),Z7387,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z2444,Z3668,(R (R Z6426 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z6808 u21 21) u85 85),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z1382 91),(R (R Z7591 u21 21) u85 85),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R Z2829 u39 39),(R (R Z4806 u8 8) u72 72)⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z6956,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,(R u91 Z1590 91),Z3158,Z5412⟩,⟨⟨Z819,(R (R (R (R Z7105 u21 21) u71 71) u85 85) u119 119),Z819,Z819⟩,(R u74 Z2152 74),Z3376,(R (R Z6052 u21 21) u85 85)⟩,⟨⟨Z1134,(R (R (R Z7421 u21 21) u85 85) u119 119),Z1134,Z1134⟩,(R u52 Z2544 52),Z3752,Z6490⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z6842,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1422 91),(R (R (R Z7626 u21 21) u85 85) u111 111),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u52 Z2876 52),(R (R Z4847 u8 8) u72 72)⟩,⟨⟨Z699,Z6982,Z699,Z699⟩,Z1640,Z3211,Z5736⟩,⟨⟨Z914,(R (R (R Z7150 u71 71) u104 104) u119 119),Z914,Z914⟩,(R u108 Z2267 108),Z3460,Z6237⟩,⟨⟨(R Z1169 u21 21),(R Z7465 u104 104),(R Z1169 u21 21),(R Z1169 u21 21)⟩,(R Z2620 u35 35),Z3835,Z6672⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17048 ok17048)
