import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s40415 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16846250171) (lf 8781541988576371720240) (lf 57349)) (node (lf 88255274414894044026257412) (lf 8855139800492854706200) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523358271) (lf 8486403088396713525292) (lf 8523358271) (lf 8523358271)) (node (lf 8265145767599913156766) (lf 1112497970618089508) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1812111379) (lf 70927023743073) (lf 1812111379) (lf 1812111379)) (node (lf 7315365933) (lf 8486258964412544385052) (lf 7315365933) (lf 7315365933)) (node (lf 98531217785703672605851654) (lf 9150620987438333214772) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913040457) (lf 5903624714399380570126) (lf 6913040457) (lf 6913040457))) (node (node (lf 10404369013426501156891) (lf 3326229) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 417827) (lf 9371909845535072895004) (lf 417827) (lf 417827)) (node (lf 6107619411) (lf 8486529204579442917448) (lf 6107619411) (lf 6107619411)) (node (lf 8855504637150434525356) (lf 1062927584633421838) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 88521357582479) (lf 3490139) (lf 88521357582479) (lf 88521357582479)) (node (lf 1531963) (lf 9150422822457658785832) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 9150666049822886068324) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056437) (lf 6936714450018637217824) (lf 2056437) (lf 2056437)))) (node (node (node (lf 2483200005) (lf 141304224768237) (lf 891816085681651772) (lf 2483200005)) (node (lf 1368103) (lf 7822284261949826400280) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 8855446056262632734764) (lf 17114325151) (lf 17114325151)) (node (lf 6510321745) (lf 96765009854512) (lf 6510321745) (lf 6510321745))) (node (node (lf 83418980732527781374738436) (lf 141304358969569) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11142112670088899641358) (lf 9297933718055750565916) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 663625) (lf 9150548933142830039098) (lf 663625) (lf 663625)) (node (lf 7583899689) (lf 693632413309550606) (lf 7583899689) (lf 7583899689))) (node (node (lf 2214830107) (lf 3309861) (lf 2214830107) (lf 2214830107)) (node (lf 103915996881045) (lf 9298275991627431346204) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443482325) (lf 9150548947436481200212) (lf 16443482325) (lf 16443482325)) (node (lf 110621361574202983892762670) (lf 693635711844433940) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 35736342749213) (lf 3178857) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738222026781) (lf 9371900844932887904296) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718556701) (lf 738668407637180430) (lf 68725718556701) (lf 68725718556701)) (node (lf 8121131093) (lf 8117414157129253093408) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 13490266247) (lf 9445872513900345131228) (lf 1062970465587003472) (lf 13490266247)) (node (lf 2751782949) (lf 8265105198911463276568) (lf 2751782949) (lf 2751782949)) (node (lf 141300197744829) (lf 9371846805035894243374) (lf 141300197744829) (lf 141300197744829)) (node (lf 106993846205060452603936802) (lf 1112519962461585468) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 954862087250813074) (lf 9482770506747171700928) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 131403384938639) (lf 7084387479601361141788) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 9150539929242110165056) (lf 1679437) (lf 1679437)) (node (lf 16040943843) (lf 6493992582353198022670) (lf 16040943843) (lf 16040943843))) (node (node (lf 6241361941) (lf 3178813) (lf 6241361941) (lf 6241361941)) (node (lf 1515671) (lf 8486457123895660675102) (lf 1515671) (lf 1515671)) (node (lf 9076798001593970114710) (lf 9372081013107238862932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372022478413690945710) (lf 8117459186528457113620) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 123708011454623) (lf 3391859) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570745373) (lf 9371981909726180720680) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103322218653) (lf 1112510063769780238) (lf 139103322218653) (lf 139103322218653)) (node (lf 16443547829) (lf 8707863089876363362336) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 113260302033030) (lf 141304358887615) (lf 113260302033030) (lf 113260302033030)) (node (lf 15772016803) (lf 6198817663272125448220) (lf 15772016803) (lf 15772016803)) (node (lf 9445602264933595480224) (lf 8265042163909842763828) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15906676901) (lf 122053777408080) (lf 15906676901) (lf 15906676901))) (node (node (lf 1677910037) (lf 3260685) (lf 1677910037) (lf 1677910037)) (node (lf 106114751783085) (lf 8855337961075482624028) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731143) (lf 9298276011418640646208) (lf 7449731143) (lf 7449731143)) (node (lf 110016824881924623630434348) (lf 9445525677347623534606) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 990895282853224596) (lf 3162443) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 4362543145) (lf 8855211866882985787432) (lf 4362543145) (lf 4362543145)) (node (lf 6510157849) (lf 8855464099248444571744) (lf 6510157849) (lf 6510157849)) (node (lf 8657969233) (lf 738675006653104154) (lf 8657969233) (lf 8657969233))) (node (node (lf 15235063971) (lf 3506559) (lf 15235063971) (lf 15235063971)) (node (lf 139101174472885) (lf 9297969755648862617644) (lf 139101174472885) (lf 139101174472885)) (node (lf 105785658228184424664121374) (lf 806241101060374560) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 140754200477940) (lf 990882084149657636) (lf 140754200477940) (lf 140754200477940))))) (node (node (node (node (lf 155655) (lf 68727732019293) (lf 1062946276331094064) (lf 155655)) (node (lf 125905424130211) (lf 9297870665461944008728) (lf 125905424130211) (lf 125905424130211)) (node (lf 4228243487) (lf 9371846803936382615596) (lf 4228243487) (lf 4228243487)) (node (lf 9371950412022486253726) (lf 135800692539428) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 10403094675) (lf 70926889590881) (lf 10403094675) (lf 10403094675)) (node (lf 12684992677) (lf 9371702679952213475356) (lf 12684992677) (lf 12684992677)) (node (lf 127007083520135) (lf 7896071256936496496698) (lf 127007083520135) (lf 127007083520135)) (node (lf 7584145449) (lf 7305577264003856629774) (lf 7584145449) (lf 7584145449))) (node (node (lf 102814874558611) (lf 3195163) (lf 102814874558611) (lf 102814874558611)) (node (lf 1466531) (lf 9150593952646429409308) (lf 1466531) (lf 1466531)) (node (lf 14698602707) (lf 8855473093253559795784) (lf 14698602707) (lf 14698602707)) (node (lf 1957999) (lf 8707854072781503954958) (lf 1957999) (lf 1957999))) (node (node (lf 122608365609119) (lf 3277149) (lf 122608365609119) (lf 122608365609119)) (node (lf 94905178124558541550665754) (lf 8855301938875533361192) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853147) (lf 9298240003512342544486) (lf 14832853147) (lf 14832853147)) (node (lf 2056439) (lf 8191093047033168429088) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4765048839) (lf 139105067180221) (lf 1062952873400860732) (lf 4765048839)) (node (lf 6912598055) (lf 9298023787849274884120) (lf 6912598055) (lf 6912598055)) (node (lf 35738221944865) (lf 8486529189186280128556) (lf 35738221944865) (lf 35738221944865)) (node (lf 70925010313249) (lf 1112511165563125808) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 86321931657363) (lf 141304358772929) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702671) (lf 9150368772665060474908) (lf 11879702671) (lf 11879702671)) (node (lf 876621) (lf 8486529196882861523002) (lf 876621) (lf 876621)) (node (lf 13282196226605658472488) (lf 8781343811501069385742) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 33537051025429) (lf 3211569) (lf 33537051025429) (lf 33537051025429)) (node (lf 6936804533563976614036) (lf 7822176178857304195102) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364884) (lf 9150593983432754987092) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507192058031) (lf 720657309608706068) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6509830175) (lf 3342697) (lf 6509830175) (lf 6509830175)) (node (lf 68723570860085) (lf 9150548923247225389096) (lf 68723570860085) (lf 68723570860085)) (node (lf 105181121531399715726917660) (lf 806241099852414990) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8389566517) (lf 891800692518862880) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 13423149190) (lf 9335178535360133824700) (lf 1071978764487606352) (lf 13423149190)) (node (lf 97318121824421) (lf 9298122867041077215256) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115557171377) (lf 8855401021365870575662) (lf 106115557171377) (lf 106115557171377)) (node (lf 15772475619) (lf 108863664291910) (lf 15772475619) (lf 15772475619))) (node (node (lf 5838725143) (lf 9482761497348356702400) (lf 5838725143) (lf 5838725143)) (node (lf 26941189365801) (lf 9150422815860589019164) (lf 26941189365801) (lf 26941189365801)) (node (lf 7315628109) (lf 9150548936441364922432) (lf 7315628109) (lf 7315628109)) (node (lf 2056427) (lf 8117306060842591354894) (lf 2056427) (lf 2056427))) (node (node (lf 103914654638235) (lf 3375425) (lf 103914654638235) (lf 103914654638235)) (node (lf 1466519) (lf 8486466131094915432478) (lf 1466519) (lf 1466519)) (node (lf 6510272585) (lf 9150593984532266614870) (lf 6510272585) (lf 6510272585)) (node (lf 62129856946257) (lf 1071938082557263892) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 123708011454617) (lf 3252619) (lf 123708011454617) (lf 123708011454617)) (node (lf 95509714830349899516968988) (lf 8264925065921484406828) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9298167940976811344028) (lf 1071955127135223822) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 991351) (lf 9445804910420125663264) (lf 991351) (lf 991351)))) (node (node (node (lf 270351) (lf 9445881521099734106302) (lf 270351) (lf 270351)) (node (lf 128655344107682) (lf 8855148809891132719132) (lf 128655344107682) (lf 128655344107682)) (node (lf 680003) (lf 8855392017465150701620) (lf 680003) (lf 680003)) (node (lf 6913024071) (lf 130849266335795) (lf 6913024071) (lf 6913024071))) (node (node (lf 88520954929301) (lf 3211535) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751766697) (lf 8265096193911231774748) (lf 106114751766697) (lf 106114751766697)) (node (lf 7449731087) (lf 9371900862525073948744) (lf 7449731087) (lf 7449731087)) (node (lf 139104396091627) (lf 8191201123528620867598) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 17044242358287) (lf 3293515) (lf 17044242358287) (lf 17044242358287)) (node (lf 8120639513) (lf 8264925063722461151272) (lf 8120639513) (lf 8120639513)) (node (lf 12691792315561036808216) (lf 9150621011627589025888) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 132507192107185) (lf 8117360110635189665818) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1351717) (lf 711654507528044572) (lf 1351717) (lf 1351717)) (node (lf 139100905971885) (lf 9150422824656682041388) (lf 139100905971885) (lf 139100905971885)) (node (lf 140202833862875) (lf 87966299349024) (lf 140202833862875) (lf 140202833862875)) (node (lf 140754200477880) (lf 1153011673150914596) (lf 140754200477880) (lf 140754200477880))))) (node (node (node (node (lf 548899) (lf 70926889361469) (lf 8707854091473201627184) (lf 548899)) (node (lf 125905692598437) (lf 7822194189957278826520) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575599) (lf 8855392013067104190508) (lf 12953575599) (lf 12953575599)) (node (lf 70925010329693) (lf 1112519960850972708) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 14161240211) (lf 70926889394241) (lf 14161240211) (lf 14161240211)) (node (lf 130304007577765) (lf 7379472334386467536924) (lf 130304007577765) (lf 130304007577765)) (node (lf 963883583378350214) (lf 8855337977568157040698) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 8121098341) (lf 8707529813608332689422) (lf 8121098341) (lf 8121098341))) (node (node (lf 120409073901723) (lf 3326235) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538661720085) (lf 9150611967044938924060) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241820755) (lf 9298239987019668127816) (lf 6241820755) (lf 6241820755)) (node (lf 69826572574767) (lf 8781650056275731136526) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 122606218043535) (lf 3211615) (lf 122606218043535) (lf 122606218043535)) (node (lf 16845873339) (lf 8855337967672552390696) (lf 16845873339) (lf 16845873339)) (node (lf 14698569883) (lf 9372081028500401651824) (lf 14698569883) (lf 14698569883)) (node (lf 2056419) (lf 792721500716531744) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1630343) (lf 141304224719037) (lf 9445804925813288452156) (lf 1630343)) (node (lf 15503532199) (lf 9150485864056349065240) (lf 15503532199) (lf 15503532199)) (node (lf 96716463925156082222497824) (lf 9298194935630231552044) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 141302345490653) (lf 1112497972228702268) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 117108525670547) (lf 141304224686305) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015240155279) (lf 7379508363183486566428) (lf 105015240155279) (lf 105015240155279)) (node (lf 12175328519692063703106) (lf 9298239979323086733370) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 7315742819) (lf 6936696425724523053070) (lf 7315742819) (lf 7315742819))) (node (node (lf 51131384569883) (lf 3506485) (lf 51131384569883) (lf 51131384569883)) (node (lf 9002857884217955877012) (lf 7895981169550786134046) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839052823) (lf 8855473099850629562452) (lf 5839052823) (lf 5839052823)) (node (lf 131407411994799) (lf 7305703368091958116372) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 4362346521) (lf 3260781) (lf 4362346521) (lf 4362346521)) (node (lf 35738221977645) (lf 8486529186987256873000) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103322218715) (lf 1112492471583473678) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980582645) (lf 8781541979780278698016) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 368669) (lf 69827243663455) (lf 1153052355081388112) (lf 368669)) (node (lf 11879653541) (lf 9150593950447406153752) (lf 11879653541) (lf 11879653541)) (node (lf 141300197728417) (lf 9298276001523035996206) (lf 141300197728417) (lf 141300197728417)) (node (lf 7315693667) (lf 1112518863621029958) (lf 7315693667) (lf 7315693667))) (node (node (lf 14429659287) (lf 3318163) (lf 14429659287) (lf 14429659287)) (node (lf 4362477615) (lf 8265006121918684200988) (lf 4362477615) (lf 4362477615)) (node (lf 1941709) (lf 9150593972437638709312) (lf 1941709) (lf 1941709)) (node (lf 62129722712109) (lf 9445471634152094990350) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 121508719730843) (lf 3522881) (lf 121508719730843) (lf 121508719730843)) (node (lf 1368215) (lf 8855473070163815612446) (lf 1368215) (lf 1368215)) (node (lf 5839069209) (lf 9150621006130030886998) (lf 5839069209) (lf 5839069209)) (node (lf 7584210993) (lf 6936696432321592819738) (lf 7584210993) (lf 7584210993))) (node (node (lf 1008911880453079196) (lf 3375485) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 139101174472891) (lf 7084360466799689891884) (lf 139101174472891) (lf 139101174472891)) (node (lf 1826911) (lf 135799618797588) (lf 1826911) (lf 1826911)) (node (lf 2040055) (lf 8117360116132747804708) (lf 2040055) (lf 2040055)))) (node (node (node (lf 5436219407) (lf 2105473) (lf 5436219407) (lf 5436219407)) (node (lf 3288703013) (lf 6420223628153316507676) (lf 3288703013) (lf 3288703013)) (node (lf 15369674953) (lf 8855401024664405458996) (lf 15369674953) (lf 15369674953)) (node (lf 131407143526599) (lf 140754065293392) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 101715631349909) (lf 3375377) (lf 101715631349909) (lf 101715631349909)) (node (lf 864788446912544936) (lf 9150539909450900865052) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16040845519) (lf 9150548940839411433544) (lf 16040845519) (lf 16040845519)) (node (lf 139104396091621) (lf 891790796914212878) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 52228882882575) (lf 3244369) (lf 52228882882575) (lf 52228882882575)) (node (lf 16711622837) (lf 9371729708147047514152) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 9372026976508780085344) (lf 1794139) (lf 1794139)) (node (lf 1153054011731837104) (lf 8117414153830718210074) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 55528357404707) (lf 1008892084880957468) (lf 55528357404707) (lf 55528357404707)) (node (lf 9298023808194401697964) (lf 8265006130714777223212) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 123710025162911) (lf 1112510064977739808) (lf 123710025162911) (lf 123710025162911)) (node (lf 8523833403) (lf 8191201142220318539824) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1335443) (lf 114852675792889672658419772) (lf 8781650074967428808752) (lf 1335443)) (node (lf 1026915284316102818) (lf 8855211858086892765208) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12819325087) (lf 8486466138791496826924) (lf 12819325087) (lf 12819325087)) (node (lf 6510338081) (lf 891809491229130800) (lf 6510338081) (lf 6510338081))) (node (node (lf 46731190542357) (lf 70926084087873) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 8412490002516081475612) (lf 1433647) (lf 1433647)) (node (lf 1646665) (lf 8265096210403906191418) (lf 1646665) (lf 1646665)) (node (lf 8120999977) (lf 6051225688587089690638) (lf 8120999977) (lf 8120999977))) (node (node (lf 981886983818403986) (lf 3178789) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 93091568007182266614972436) (lf 9298194926834138529820) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 7852433429) (lf 8265105231896812109908) (lf 7852433429) (lf 7852433429)) (node (lf 110621361578709332567834702) (lf 9445804900524521013262) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 8191210140627843104910) (lf 3342687) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9224227824150620029082) (lf 8265096200508301541416) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057755) (lf 806229005224329230) (lf 68725987057755) (lf 68725987057755)) (node (lf 1859763) (lf 8781442900588476366880) (lf 1859763) (lf 1859763)))) (node (node (node (lf 13355901063) (lf 139104664527069) (lf 1071965570347958342) (lf 13355901063)) (node (lf 15503581351) (lf 8412670144302153367576) (lf 15503581351) (lf 15503581351)) (node (lf 96718788228421268019740704) (lf 9298276000423524368428) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 140752589668572) (lf 135802303152188) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 117110136316053) (lf 141303956250817) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 8486313007608072929308) (lf 16040452263) (lf 16040452263)) (node (lf 1794255) (lf 9371846814931498893376) (lf 1794255) (lf 1794255)) (node (lf 16040960235) (lf 8191075022739054264334) (lf 16040960235) (lf 16040960235))) (node (node (lf 4093911069) (lf 3359035) (lf 4093911069) (lf 4093911069)) (node (lf 93696104730989123072213014) (lf 9298023791147809767454) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1108007568553951430) (lf 9298239993616737894484) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372026984762366017710) (lf 8781442893991406600212) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 106113677910173) (lf 3211631) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723839311917) (lf 9371972902526925963304) (lf 68723839311917) (lf 68723839311917)) (node (lf 123709890928845) (lf 98415820800014) (lf 123709890928845) (lf 123709890928845)) (node (lf 16980549861) (lf 1062937480238071840) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 3154370575) (lf 115457138711704186634616894) (lf 3154370575) (lf 3154370575)) (node (lf 11745468579) (lf 9150666008041444212760) (lf 11745468579) (lf 11745468579)) (node (lf 141300197630113) (lf 7896071253637961613364) (lf 141300197630113) (lf 141300197630113)) (node (lf 130307497681061) (lf 120958292295760) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 14429708439) (lf 3383707) (lf 14429708439) (lf 14429708439)) (node (lf 7583703081) (lf 7896107269240841109532) (lf 7583703081) (lf 7583703081)) (node (lf 6376005711) (lf 8855473088855513284672) (lf 6376005711) (lf 6376005711)) (node (lf 68726792429613) (lf 8117360104038119899150) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 121508719730837) (lf 3227975) (lf 121508719730837) (lf 121508719730837)) (node (lf 1515577) (lf 7895981175048344272936) (lf 1515577) (lf 1515577)) (node (lf 6510256153) (lf 9372026971011221946454) (lf 6510256153) (lf 6510256153)) (node (lf 7584194641) (lf 8191075029336124031002) (lf 7584194641) (lf 7584194641))) (node (node (lf 2617548835) (lf 3359103) (lf 2617548835) (lf 2617548835)) (node (lf 139100906021037) (lf 8412526040109193527340) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364451415) (lf 135800021450778) (lf 69825364451415) (lf 69825364451415)) (node (lf 2039929) (lf 846766895268331556) (lf 2039929) (lf 2039929)))) (node (node (node (lf 5436219425) (lf 70927023841345) (lf 5436219425) (lf 5436219425)) (node (lf 7315267629) (lf 7822176177757792567324) (lf 7315267629) (lf 7315267629)) (node (lf 15302557900) (lf 8855446060660679245876) (lf 15302557900) (lf 15302557900)) (node (lf 1108012517094375590) (lf 1153057309192093790) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1269787) (lf 3195157) (lf 1269787) (lf 1269787)) (node (lf 1080969475564880040) (lf 8486466129995403804700) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6510223437) (lf 8855446071655795523656) (lf 6510223437) (lf 6510223437)) (node (lf 139104127590605) (lf 8781541969884674048014) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 88521357615255) (lf 3178841) (lf 88521357615255) (lf 88521357615255)) (node (lf 12416524441) (lf 8855247895680004816936) (lf 12416524441) (lf 12416524441)) (node (lf 6241869851) (lf 8855473108646722584676) (lf 6241869851) (lf 6241869851)) (node (lf 140753663525040) (lf 1062934181703188506) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 55528894341157) (lf 1080973869248479299) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564735) (lf 9298023798844391161900) (lf 1564735) (lf 1564735)) (node (lf 122610245099679) (lf 1112518861070893088) (lf 122610245099679) (lf 122610245099679)) (node (lf 16980598971) (lf 891809488611885104) (lf 16980598971) (lf 16980598971)))))) (node (node (node (node (node (lf 155653) (lf 16846119099) (lf 9445624775231123537968) (lf 155653)) (node (lf 88255274414894044227608580) (lf 7822131139562495524888) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228341807) (lf 8855337969871575646252) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918371161194654) (lf 90165322604580) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 5570207763) (lf 70927023743041) (lf 5570207763) (lf 5570207763)) (node (lf 11879686309) (lf 8855193845887406506012) (lf 11879686309) (lf 11879686309)) (node (lf 98531217821735768159698950) (lf 9150666023434607001652) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6913040425) (lf 6051198666989325418510) (lf 6913040425) (lf 6913040425))) (node (node (lf 10404369013426366930962) (lf 3375385) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 417811) (lf 8412724189696705167388) (lf 417811) (lf 417811)) (node (lf 14430150867) (lf 8855464086054305038408) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368015970476) (lf 1071934784022380558) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 122606352326807) (lf 3178845) (lf 122606352326807) (lf 122606352326807)) (node (lf 34638710399003) (lf 9297996775047603634216) (lf 34638710399003) (lf 34638710399003)) (node (lf 14967087323) (lf 9298276031209849946212) (lf 14967087323) (lf 14967087323)) (node (lf 2007267) (lf 7305649331493499338784) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1105927) (lf 141304224768221) (lf 9445624781828193304636) (lf 1105927)) (node (lf 3154452519) (lf 7896071238244798824472) (lf 3154452519) (lf 3154452519)) (node (lf 9371810785588751483038) (lf 9150593961442522431532) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 8657838173) (lf 135801497845808) (lf 8657838173) (lf 8657838173))) (node (node (lf 83418980840616371656237074) (lf 141304358969537) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11142328850567662002214) (lf 7379481341585722294300) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1646791) (lf 8412724206189379584058) (lf 1646791) (lf 1646791)) (node (lf 8120770601) (lf 8117261024846317568014) (lf 8120770601) (lf 8120770601))) (node (node (lf 33537319477275) (lf 3326245) (lf 33537319477275) (lf 33537319477275)) (node (lf 134702859460773) (lf 9372062967922403770396) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832803989) (lf 9371909876321398472788) (lf 14832803989) (lf 14832803989)) (node (lf 140203907735787) (lf 8117261028144852451348) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2214846489) (lf 3211625) (lf 2214846489) (lf 2214846489)) (node (lf 68723839311931) (lf 8265105207707556298792) (lf 68723839311931) (lf 68723839311931)) (node (lf 105181121531399715726983244) (lf 806234502782550030) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8121131061) (lf 8191201133424225517600) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 13490266265) (lf 9445872513900345131196) (lf 1071977664975962192) (lf 13490266265)) (node (lf 3288670247) (lf 8486466127796380549144) (lf 3288670247) (lf 3288670247)) (node (lf 106115691323553) (lf 8855392014166615818286) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504023779) (lf 1153024870713393212) (lf 15504023779) (lf 15504023779))) (node (node (lf 954862087519248530) (lf 9482770506747171569856) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 131404458745999) (lf 7379535384781250838556) (lf 131404458745999) (lf 131404458745999)) (node (lf 6241787981) (lf 8265105220901695832128) (lf 6241787981) (lf 6241787981)) (node (lf 16846282987) (lf 6936714440123032567822) (lf 16846282987) (lf 16846282987))) (node (node (lf 51131384569877) (lf 3277117) (lf 51131384569877) (lf 51131384569877)) (node (lf 2023609) (lf 9150539910550412492830) (lf 2023609) (lf 2023609)) (node (lf 6510272597) (lf 8412724221582542372950) (lf 6510272597) (lf 6510272597)) (node (lf 1974385) (lf 990873288056635412) (lf 1974385) (lf 1974385))) (node (node (lf 106113677893785) (lf 3424627) (lf 106113677893785) (lf 106113677893785)) (node (lf 95507501207548606221221916) (lf 9150666016837537234984) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 139103053717661) (lf 1112511163281424398) (lf 139103053717661) (lf 139103053717661)) (node (lf 16443416757) (lf 8781650066171335786528) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 113261375774854) (lf 141304358756543) (lf 113261375774854) (lf 113261375774854)) (node (lf 102266259734690) (lf 7895918118056491204636) (lf 102266259734690) (lf 102266259734690)) (node (lf 9445602264933327044768) (lf 8486403092794760036404) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16443547813) (lf 135804584968272) (lf 16443547813) (lf 16443547813))) (node (node (lf 2214797333) (lf 3293453) (lf 2214797333) (lf 2214797333)) (node (lf 106114751783081) (lf 9150485866255372320796) (lf 106114751783081) (lf 106114751783081)) (node (lf 5302181903) (lf 9372062987713613070400) (lf 5302181903) (lf 5302181903)) (node (lf 110016824868412175078228012) (lf 7305757407988951777294) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1302559) (lf 3195211) (lf 1302559) (lf 1302559)) (node (lf 4362543129) (lf 9150359772062875484200) (lf 4362543129) (lf 4362543129)) (node (lf 8120967193) (lf 9150612004428334268512) (lf 8120967193) (lf 8120967193)) (node (lf 8657969201) (lf 8781388854094412939290) (lf 8657969201) (lf 8657969201))) (node (node (lf 1368227) (lf 3539327) (lf 1368227) (lf 1368227)) (node (lf 106115557073053) (lf 7084387488397454164012) (lf 106115557073053) (lf 106115557073053)) (node (lf 105785658228184424395685918) (lf 1112485875721568288) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 1153058410315284664) (lf 999889283538616356) (lf 1153058410315284664) (lf 1153058410315284664))))) (node (node (node (node (lf 286727) (lf 68727732019261) (lf 1071953475720052784) (lf 286727)) (node (lf 99517413499043) (lf 8855193843688383250456) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341871) (lf 7896161321232462676012) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 1112510065246175268) (lf 1843297) (lf 1843297))) (node (node (lf 14161191059) (lf 70926889590849) (lf 14161191059) (lf 14161191059)) (node (lf 15906218149) (lf 6641602571436743295004) (lf 15906218149) (lf 15906218149)) (node (lf 127008023109831) (lf 8855301948771138011194) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121016393) (lf 666610815545278478) (lf 8121016393) (lf 8121016393))) (node (node (lf 120409073885339) (lf 3244315) (lf 120409073885339) (lf 120409073885339)) (node (lf 1466515) (lf 9298167905236374257692) (lf 1466515) (lf 1466515)) (node (lf 14430134419) (lf 9150620998433449492552) (lf 14430134419) (lf 14430134419)) (node (lf 62129856929895) (lf 8781641049076476379150) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 87421577519247) (lf 3293533) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819341499) (lf 9150449844055423057960) (lf 12819341499) (lf 12819341499)) (node (lf 14967070931) (lf 9298276032309361573990) (lf 14967070931) (lf 14967070931)) (node (lf 2023651) (lf 8781388857392947822624) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1171591) (lf 139105067049149) (lf 1071960072789819452) (lf 1171591)) (node (lf 11342766243) (lf 7896107267041817853976) (lf 11342766243) (lf 11342766243)) (node (lf 70922862567473) (lf 9150611975841031946284) (lf 70922862567473) (lf 70922862567473)) (node (lf 8657838161) (lf 1071953475719815216) (lf 8657838161) (lf 8657838161))) (node (node (lf 99516071190675) (lf 141304224751857) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040468655) (lf 9297942725255005323292) (lf 16040468655) (lf 16040468655)) (node (lf 745551) (lf 9150611983537613340730) (lf 745551) (lf 745551)) (node (lf 13282196226605524254760) (lf 9445426598155821203470) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 51129237069845) (lf 3309873) (lf 51129237069845) (lf 51129237069845)) (node (lf 9002857885867424759972) (lf 8264898036627138740254) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 9298167936022699835476) (lf 1761367) (lf 1761367)) (node (lf 140203907735759) (lf 8707583860102396117012) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 4362346525) (lf 3178861) (lf 4362346525) (lf 4362346525)) (node (lf 33539064438813) (lf 8855446054063609479208) (lf 33539064438813) (lf 33539064438813)) (node (lf 105181121517887267174711324) (lf 1112485874513608718) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 7852564565) (lf 8117459193125526880288) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 109962438312070) (lf 9445872510601273245884) (lf 1153043558988234832) (lf 109962438312070)) (node (lf 11342766245) (lf 9371909843336049639448) (lf 11342766245) (lf 11342766245)) (node (lf 106115557171361) (lf 8486511175887282241582) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504007331) (lf 108859637760070) (lf 15504007331) (lf 15504007331))) (node (node (lf 10268893331) (lf 3162371) (lf 10268893331) (lf 10268893331)) (node (lf 3288719405) (lf 9297996768450533867548) (lf 3288719405) (lf 3288719405)) (node (lf 761933) (lf 9298122889031309770816) (lf 761933) (lf 761933)) (node (lf 1941613) (lf 8191093037137563779086) (lf 1941613) (lf 1941613))) (node (node (lf 121506840682651) (lf 3408193) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564839) (lf 8855401012569777553438) (lf 1564839) (lf 1564839)) (node (lf 8120967255) (lf 8486529212276024311894) (lf 8120967255) (lf 8120967255)) (node (lf 62129856946225) (lf 1153002877057892372) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 864779649745649816) (lf 3449251) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557187765) (lf 8486285994806401679404) (lf 106115557187765) (lf 106115557187765)) (node (lf 9298167940976811278492) (lf 1112519959374577678) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1040503) (lf 6936768495413189017636) (lf 1040503) (lf 1040503)))) (node (node (node (lf 401423) (lf 9445881521099733975230) (lf 401423) (lf 401423)) (node (lf 128655344124066) (lf 9150296715071022415900) (lf 128655344124066) (lf 128655344124066)) (node (lf 811075) (lf 8265105214304626065460) (lf 811075) (lf 811075)) (node (lf 7449927751) (lf 130853897093200) (lf 7449927751) (lf 7449927751))) (node (node (lf 10268893333) (lf 3244303) (lf 10268893333) (lf 10268893333)) (node (lf 132503030833321) (lf 8412670146501176623132) (lf 132503030833321) (lf 132503030833321)) (node (lf 14966972615) (lf 8265105225299742343240) (lf 14966972615) (lf 14966972615)) (node (lf 139104127639781) (lf 8707709957593427836942) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 34636696870927) (lf 3342667) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953526453) (lf 8412499016312405999656) (lf 12953526453) (lf 12953526453)) (node (lf 12691900401952093700120) (lf 9298194964217533874272) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 141303419363505) (lf 8191147086930162090010) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 24741763391523) (lf 774704902311346204) (lf 24741763391523) (lf 24741763391523)) (node (lf 139100905971869) (lf 9297996777246626889772) (lf 139100905971869) (lf 139100905971869)) (node (lf 123710025195679) (lf 98417028759584) (lf 123710025195679) (lf 123710025195679)) (node (lf 8523849851) (lf 8707854084876131860516) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 9518817198302440767492) (lf 68727329366109) (lf 8781641067768174051376) (lf 9518817198302440767492)) (node (lf 125906229469349) (lf 7895981166252251250712) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575583) (lf 9150539918246993887276) (lf 12953575583) (lf 12953575583)) (node (lf 53332690051105) (lf 846775148047990832) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 7748434236364146507923) (lf 70926621089889) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 130304812916909) (lf 7822194192156302082076) (lf 130304812916909) (lf 130304812916909)) (node (lf 1035941177416278150) (lf 9298059835337991585850) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7584129097) (lf 8781316789903305113614) (lf 7584129097) (lf 7584129097))) (node (node (lf 837756402579759250) (lf 3440927) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 64325524299813) (lf 9298185919634883772444) (lf 64325524299813) (lf 64325524299813)) (node (lf 5704933397) (lf 9372026963314640552008) (lf 5704933397) (lf 5704933397)) (node (lf 69826438324327) (lf 9445732842930482954254) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 122608365592719) (lf 3244383) (lf 122608365592719) (lf 122608365592719)) (node (lf 138001394393243) (lf 9150485872852442087464) (lf 138001394393243) (lf 138001394393243)) (node (lf 16846119067) (lf 9372081032898448162936) (lf 16846119067) (lf 16846119067)) (node (lf 2056403) (lf 8117360113933724549152) (lf 2056403) (lf 2056403)))) (node (node (node (lf 10134610055) (lf 141304224653533) (lf 990900775847329862) (lf 10134610055)) (node (lf 11745419427) (lf 9371846792941266337816) (lf 11745419427) (lf 11745419427)) (node (lf 96718788228421268288241712) (lf 9150666019036560490540) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 123710025212065) (lf 103359462211635) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 117110136283283) (lf 141304224686273) (lf 117110136283283) (lf 117110136283283)) (node (lf 131404458762415) (lf 7896017197248293535772) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695949) (lf 9298276008120105762874) (lf 1695949) (lf 1695949)) (node (lf 8255283307) (lf 7305631307199385174030) (lf 8255283307) (lf 8255283307))) (node (node (lf 2214830101) (lf 3359031) (lf 2214830101) (lf 2214830101)) (node (lf 516153) (lf 8264916051025648255006) (lf 516153) (lf 516153)) (node (lf 122609976631495) (lf 9150621005030519259220) (lf 122609976631495) (lf 122609976631495)) (node (lf 140203773485231) (lf 792714903646765076) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6510092321) (lf 3309933) (lf 6510092321) (lf 6510092321)) (node (lf 35738221977629) (lf 8855464068462118993960) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053766869) (lf 891811142040076302) (lf 139103053766869) (lf 139103053766869)) (node (lf 16712114405) (lf 9445624766435030515744) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1207006484530167812) (lf 69826438225983) (lf 9445732885811436437596) (lf 1207006484530167812)) (node (lf 12416524453) (lf 8855464059666025971736) (lf 12416524453) (lf 12416524453)) (node (lf 106115288670369) (lf 7084387492795500675124) (lf 106115288670369) (lf 106115288670369)) (node (lf 7852630117) (lf 1071965574978715718) (lf 7852630117) (lf 7852630117))) (node (node (lf 10671546515) (lf 3326211) (lf 10671546515) (lf 10671546515)) (node (lf 3288703017) (lf 8855301932278463594524) (lf 3288703017) (lf 3288703017)) (node (lf 15906611405) (lf 9298167925027583557696) (lf 15906611405) (lf 15906611405)) (node (lf 68726792478821) (lf 6936768483318561112078) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 103914654638229) (lf 3547567) (lf 103914654638229) (lf 103914654638229)) (node (lf 2023591) (lf 9150666011339979096094) (lf 2023591) (lf 2023591)) (node (lf 8120885273) (lf 9371981935014948159574) (lf 8120885273) (lf 8120885273)) (node (lf 70926084202577) (lf 7305631313796454940698) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1008911880453079192) (lf 3391869) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 103916399665325) (lf 7822230229749414133804) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825498701911) (lf 1112485875318915098) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089207) (lf 8191147092427720228900) (lf 2089207) (lf 2089207)))) (node (node (node (lf 401441) (lf 70927023841401) (lf 401441) (lf 401441)) (node (lf 59926672416805) (lf 6641584557038233780252) (lf 59926672416805) (lf 59926672416805)) (node (lf 14228750536) (lf 9150548929844295155764) (lf 14228750536) (lf 14228750536)) (node (lf 131407143297191) (lf 1112518865097424988) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12416393365) (lf 3440913) (lf 12416393365) (lf 12416393365)) (node (lf 8855301943827497320616) (lf 9298113862040845713436) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14966972559) (lf 9298122893429356281928) (lf 14966972559) (lf 14966972559)) (node (lf 132507057823917) (lf 8117459183229922230286) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 52231030431759) (lf 3260753) (lf 52231030431759) (lf 52231030431759)) (node (lf 12953526441) (lf 7896017203845363302440) (lf 12953526441) (lf 12953526441)) (node (lf 6376104027) (lf 9298276029010826690656) (lf 6376104027) (lf 6376104027)) (node (lf 132507124990128) (lf 891797393983979546) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 29140078370853) (lf 1026906483658874908) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298023808194401697948) (lf 8486367059599694495788) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140202833862863) (lf 999887084515123232) (lf 140202833862863) (lf 140202833862863)) (node (lf 17114833147) (lf 8707709976285125509168) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 10872832134) (lf 114852675792889672658288700) (lf 9445732861622180626480) (lf 10872832134)) (node (lf 1026919682362613922) (lf 9150359763266782461976) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 17114325179) (lf 8855401020266358947884) (lf 17114325179) (lf 17114325179)) (node (lf 70925010329681) (lf 1112497971423395888) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 46732801155093) (lf 116061638510497148659695712) (lf 46732801155093) (lf 46732801155093)) (node (lf 61026184060967) (lf 8486276978811053899804) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436416071) (lf 8855392020763685584954) (lf 5436416071) (lf 5436416071)) (node (lf 6778593321) (lf 6493947546356924235790) (lf 6778593321) (lf 6778593321))) (node (node (lf 981886983952621714) (lf 3195173) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103916265447589) (lf 9150666010240467468316) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832804051) (lf 8412679184486756958292) (lf 14832804051) (lf 14832804051)) (node (lf 110620845065368920025317422) (lf 6493947549655459119124) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 8191210140627843072142) (lf 3514795) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548349) (lf 8855392010868080934952) (lf 1548349) (lf 1548349)) (node (lf 68725987057749) (lf 1112473779885522958) (lf 68725987057749) (lf 68725987057749)) (node (lf 9224480056518695862450) (lf 9445525687243228184608) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 13356032135) (lf 139104664527037) (lf 1153030364848586822) (lf 13356032135)) (node (lf 15503515783) (lf 8486457120597125791768) (lf 15503515783) (lf 15503515783)) (node (lf 96718788228420168508112928) (lf 9372062976718496792620) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 123709958095008) (lf 1112510066856788028) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 117110136348821) (lf 141303956119745) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226767) (lf 8855247889082935050268) (lf 12819226767) (lf 12819226767)) (node (lf 1925327) (lf 7896161332227578953792) (lf 1925327) (lf 1925327)) (node (lf 15906726115) (lf 8707583856803861233678) (lf 15906726115) (lf 15906726115))) (node (node (lf 6241394717) (lf 3391803) (lf 6241394717) (lf 6241394717)) (node (lf 1515699) (lf 8486403080700132130846) (lf 1515699) (lf 1515699)) (node (lf 1108007568553951382) (lf 9372026969911710318676) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8855513644349823500462) (lf 846758099175309332) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 123705863954589) (lf 3244399) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723839311901) (lf 8855473075661373751336) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103322218709) (lf 78073312182286) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980549845) (lf 1071944679627030560) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 9961593105864873598982) (lf 115457101795695841518534718) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12550791341) (lf 9298239960631389061144) (lf 12550791341) (lf 12550791341)) (node (lf 7121298999747529801888) (lf 8265006135112823734324) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15369789605) (lf 135804450734160) (lf 15369789605) (lf 15369789605))) (node (node (lf 14429642887) (lf 3178765) (lf 14429642887) (lf 14429642887)) (node (lf 7583834161) (lf 8265042150715703230492) (lf 7583834161) (lf 7583834161)) (node (lf 7449747535) (lf 9150666030031676768320) (lf 7449747535) (lf 7449747535)) (node (lf 110016824881924623630630988) (lf 8191147080333092323342) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 846764701413228692) (lf 3260743) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 4362543157) (lf 8264916056523206393896) (lf 4362543157) (lf 4362543157)) (node (lf 8120868937) (lf 9298276023513268551766) (lf 8120868937) (lf 8120868937)) (node (lf 7584194609) (lf 8781370839695903424538) (lf 7584194609) (lf 7584194609))) (node (node (lf 6644080675) (lf 3383707) (lf 6644080675) (lf 6644080675)) (node (lf 139100906021021) (lf 8486313016404165951532) (lf 139100906021021) (lf 139100906021021)) (node (lf 69825364418591) (lf 1112511164086730778) (lf 69825364418591) (lf 69825364418591)) (node (lf 991349) (lf 8781496945983028166692) (lf 991349) (lf 991349)))) (node (node (node (lf 1225023082331373582) (lf 70927023808625) (lf 1225023082331373582) (lf 1225023082331373582)) (node (lf 4094009381) (lf 7895963154052764991516) (lf 4094009381) (lf 4094009381)) (node (lf 1630279) (lf 9150593965840568942644) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 1112519965682810988) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 32437673631771) (lf 3227925) (lf 32437673631771) (lf 32437673631771)) (node (lf 1080969475564863656) (lf 8855401011470265925660) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6510223433) (lf 9150593976835685220424) (lf 6510223433) (lf 6510223433)) (node (lf 139104127590573) (lf 9445624756539425865742) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 88521357615247) (lf 3211609) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711622825) (lf 7822257249148155150376) (lf 16711622825) (lf 16711622825)) (node (lf 6376087579) (lf 9150621013826612281444) (lf 6376087579) (lf 6376087579)) (node (lf 1007733) (lf 1071941381092147226) (lf 1007733) (lf 1007733))) (node (node (lf 88253503491431971867082756) (lf 1080987063388209219) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592315) (lf 9371810775139363586092) (lf 4362592315) (lf 4362592315)) (node (lf 140202699612319) (lf 1112519960582537248) (lf 140202699612319) (lf 140202699612319)) (node (lf 17114816747) (lf 8117459201921619902512) (lf 17114816747) (lf 17114816747)))))) (node (node (node (node (node (lf 286725) (lf 9372081034554964132026) (lf 990888681219424304) (lf 286725)) (node (lf 95119098552483) (lf 7895918115857467949080) (lf 95119098552483) (lf 95119098552483)) (node (lf 4228341791) (lf 9150485875051465343020) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161129118) (lf 98417297195044) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 5570256915) (lf 70927023611969) (lf 5570256915) (lf 5570256915)) (node (lf 12685025453) (lf 9150341751067296202780) (lf 12685025453) (lf 12685025453)) (node (lf 127007486189767) (lf 9298239976024551850036) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121098343) (lf 6493920524759159963662) (lf 8121098343) (lf 8121098343))) (node (node (lf 87421711769747) (lf 3490073) (lf 87421711769747) (lf 87421711769747)) (node (lf 1482931) (lf 8486511165991677591580) (lf 1482931) (lf 1482931)) (node (lf 14698586323) (lf 9150611991234194735176) (lf 14698586323) (lf 14698586323)) (node (lf 9298226494919463764140) (lf 1152999578523009038) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 105014166282383) (lf 3195229) (lf 105014166282383) (lf 105014166282383)) (node (lf 67624059232283) (lf 7822284270745919422504) (lf 67624059232283) (lf 67624059232283)) (node (lf 14832853203) (lf 9372063007504822370404) (lf 14832853203) (lf 14832853203)) (node (lf 2007251) (lf 738678305187987488) (lf 2007251) (lf 2007251)))) (node (node (node (lf 4764852231) (lf 141304224768189) (lf 990895278289190972) (lf 4764852231)) (node (lf 2751782919) (lf 8265006119719660945432) (lf 2751782919) (lf 2751782919)) (node (lf 1581121) (lf 9298167914032467279916) (lf 1581121) (lf 1581121)) (node (lf 6510321697) (lf 1112510066051481648) (lf 6510321697) (lf 6510321697))) (node (node (lf 83418980840616371454885892) (lf 141304358904033) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879702695) (lf 8412499009715336232988) (lf 11879702695) (lf 11879702695)) (node (lf 647245) (lf 9150593969139103825978) (lf 647245) (lf 647245)) (node (lf 13282196226605658701896) (lf 8191048001141289992206) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 51129505521691) (lf 3408175) (lf 51129505521691) (lf 51129505521691)) (node (lf 134702859460757) (lf 9372080982320913285148) (lf 134702859460757) (lf 134702859460757)) (node (lf 134705007206549) (lf 8412724220483030745172) (lf 134705007206549) (lf 134705007206549)) (node (lf 140203907735783) (lf 6936696429023057936404) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 35736342749209) (lf 3228009) (lf 35736342749209) (lf 35736342749209)) (node (lf 33539064504365) (lf 8412679160297501147176) (lf 33539064504365) (lf 33539064504365)) (node (lf 105180088500219139439820828) (lf 738668412200583182) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8389566565) (lf 8781496943784004911136) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 11275534470) (lf 9445872513900345000124) (lf 1153042459476590672) (lf 11275534470)) (node (lf 3288670245) (lf 8855401009271242670104) (lf 3288670245) (lf 3288670245)) (node (lf 141300197744817) (lf 9150539919346505515054) (lf 141300197744817) (lf 141300197744817)) (node (lf 15772459235) (lf 1153057306910392380) (lf 15772459235) (lf 15772459235))) (node (node (lf 954862087519273109) (lf 9482770506746634698944) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8781505959783715618958) (lf 7822257242551085383708) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7315529805) (lf 8486466149786613104704) (lf 7315529805) (lf 7315529805)) (node (lf 1958123) (lf 7305649321597894688782) (lf 1958123) (lf 1958123))) (node (node (lf 6241624093) (lf 3309885) (lf 6241624093) (lf 6241624093)) (node (lf 1564851) (lf 9298113863140357341214) (lf 1564851) (lf 1564851)) (node (lf 8120885333) (lf 8486511197877514797142) (lf 8120885333) (lf 8120885333)) (node (lf 7584211053) (lf 999880487445594132) (lf 7584211053) (lf 7584211053))) (node (node (lf 123705863938201) (lf 3506547) (lf 123705863938201) (lf 123705863938201)) (node (lf 95509714830349899919622172) (lf 9298239969427482083368) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9298167940976811344076) (lf 1062947927880466446) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 9298276040562678857908) (lf 9445732852826087604256) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 113261375897743) (lf 140203773386943) (lf 113261375897743) (lf 113261375897743)) (node (lf 128654538801314) (lf 8264852999531353325596) (lf 128654538801314) (lf 128654538801314)) (node (lf 9445602263833815416992) (lf 8855337974269622157364) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1099008066820260004) (lf 129754385449040) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 3825410069) (lf 3326221) (lf 3825410069) (lf 3825410069)) (node (lf 132503030849705) (lf 9298059818845317169180) (lf 132503030849705) (lf 132503030849705)) (node (lf 7449862223) (lf 9372081002112122585152) (lf 7449862223) (lf 7449862223)) (node (lf 110016824881924623227781164) (lf 846754800640425998) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 52229017165851) (lf 3244363) (lf 52229017165851) (lf 52229017165851)) (node (lf 8120705081) (lf 6862972514117985091624) (lf 8120705081) (lf 8120705081)) (node (lf 8120770585) (lf 9298185957018279116896) (lf 8120770585) (lf 8120770585)) (node (lf 7583965233) (lf 7305703371390492999706) (lf 7583965233) (lf 7583965233))) (node (node (lf 15235080355) (lf 3277185) (lf 15235080355) (lf 15235080355)) (node (lf 139101174472877) (lf 8264979109117012951084) (lf 139101174472877) (lf 139101174472877)) (node (lf 105785658223678075989245982) (lf 1112492472791433248) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 1153058410315284664) (lf 1062939679261327396) (lf 1153058410315284664) (lf 1153058410315284664))))) (node (node (node (node (lf 286739) (lf 70926889492573) (lf 1153018270220681264) (lf 286739)) (node (lf 125906229436579) (lf 6641602569237720039448) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341855) (lf 8265096202707324796972) (lf 8523341855) (lf 8523341855)) (node (lf 6510338141) (lf 1112511164757819428) (lf 6510338141) (lf 6510338141))) (node (node (lf 10403111059) (lf 70926889525345) (lf 10403111059) (lf 10403111059)) (node (lf 15906349229) (lf 6862963500321660567580) (lf 15906349229) (lf 15906349229)) (node (lf 127008023044231) (lf 9298023806540972556346) (lf 127008023044231) (lf 127008023044231)) (node (lf 8121016361) (lf 8117234003248553295886) (lf 8121016361) (lf 8121016361))) (node (node (lf 102815008776339) (lf 3277083) (lf 102815008776339) (lf 102815008776339)) (node (lf 1482805) (lf 9371954881531346681884) (lf 1482805) (lf 1482805)) (node (lf 981902380739747986) (lf 9371981927318366765128) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 69826572574827) (lf 9445723835731228196878) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 105014032031887) (lf 3342685) (lf 105014032031887) (lf 105014032031887)) (node (lf 105016045559963) (lf 8412616109902717845544) (lf 105016045559963) (lf 105016045559963)) (node (lf 16846151899) (lf 9298276037806919712880) (lf 16846151899) (lf 16846151899)) (node (lf 2023635) (lf 6936768493214165762080) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1237127) (lf 141304224719085) (lf 1153024867290447932) (lf 1237127)) (node (lf 11745435815) (lf 8265042148516679974936) (lf 11745435815) (lf 11745435815)) (node (lf 70922862567457) (lf 8855473077860397006892) (lf 70922862567457) (lf 70922862567457)) (node (lf 6510223393) (lf 1071953476324278320) (lf 6510223393) (lf 6510223393))) (node (node (lf 117108257235091) (lf 141304224751841) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318524477583) (lf 6862999529118679597084) (lf 97318524477583) (lf 97318524477583)) (node (lf 876623) (lf 9298194943326812946490) (lf 876623) (lf 876623)) (node (lf 1925227) (lf 6051252710184853962766) (lf 1925227) (lf 1925227))) (node (node (lf 4093878299) (lf 3391797) (lf 4093878299) (lf 4093878299)) (node (lf 9002857885867424759956) (lf 9150341752166807830558) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839151175) (lf 8855464092651374805076) (lf 5839151175) (lf 5839151175)) (node (lf 140203907735727) (lf 8781370836397368541204) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 6509830173) (lf 3195245) (lf 6509830173) (lf 6509830173)) (node (lf 68723570860077) (lf 9150593959243499175976) (lf 68723570860077) (lf 68723570860077)) (node (lf 105181121531399715324264476) (lf 846754799298174990) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 7852564533) (lf 8191246169420499304480) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 13423149208) (lf 2089087) (lf 1071986461069115472) (lf 13423149208)) (node (lf 11879653543) (lf 8486511163792654336024) (lf 11879653543) (lf 11879653543)) (node (lf 106115557105825) (lf 9150611976940543574062) (lf 106115557105825) (lf 106115557105825)) (node (lf 1053968771944571042) (lf 135802974240838) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 10671562903) (lf 3195139) (lf 10671562903) (lf 10671562903)) (node (lf 35737416622121) (lf 7379562406379015110684) (lf 35737416622121) (lf 35737416622121)) (node (lf 893005) (lf 8486511185782886891584) (lf 893005) (lf 893005)) (node (lf 62129722712165) (lf 8707601871202370748430) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 103914386186389) (lf 3440961) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564823) (lf 8412724190796216795166) (lf 1564823) (lf 1564823)) (node (lf 6510272537) (lf 8855464093750886432854) (lf 6510272537) (lf 6510272537)) (node (lf 8657969263) (lf 6051252716781923729434) (lf 8657969263) (lf 8657969263))) (node (node (lf 1008894837821505688) (lf 3187075) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115557187757) (lf 8855220876281263800364) (lf 106115557187757) (lf 106115557187757)) (node (lf 9298154428528259072156) (lf 1112485874916261908) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 974951) (lf 7305703376888051138596) (lf 974951) (lf 974951)))) (node (node (node (lf 663567) (lf 9445881518900173848766) (lf 663567) (lf 663567)) (node (lf 1417261) (lf 9371657643955939688476) (lf 1417261) (lf 1417261)) (node (lf 14295867593) (lf 8412679166894570913844) (lf 14295867593) (lf 14295867593)) (node (lf 7449927719) (lf 130849870561360) (lf 7449927719) (lf 7449927719))) (node (node (lf 10805780631) (lf 3260687) (lf 10805780631) (lf 10805780631)) (node (lf 132504104607917) (lf 8486457122796149047324) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040714439) (lf 8486466154184659615816) (lf 16040714439) (lf 16040714439)) (node (lf 130307900350637) (lf 8781496933888400261134) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 52228882915343) (lf 3178833) (lf 52228882915343) (lf 52228882915343)) (node (lf 12416622761) (lf 9150368779262130241576) (lf 12416622761) (lf 12416622761)) (node (lf 12691900407449786056728) (lf 9150666047623862812768) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 141303419347121) (lf 8781442897289941483546) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 55528088969251) (lf 810733699330375708) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100905906333) (lf 7822284272944942678060) (lf 139100905906333) (lf 139100905906333)) (node (lf 123710025162959) (lf 87968916832288) (lf 123710025162959) (lf 123710025162959)) (node (lf 8389615707) (lf 7305757426680649449520) (lf 8389615707) (lf 8389615707))))) (node (node (node (node (lf 1204359) (lf 68727329366077) (lf 9445723854422925869104) (lf 1204359)) (node (lf 125906229502117) (lf 8264916047727113371672) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114341567) (lf 9298113870836938735660) (lf 17114341567) (lf 17114341567)) (node (lf 6510338129) (lf 1112492473865175088) (lf 6510338129) (lf 6510338129))) (node (node (lf 1220629) (lf 70926621089857) (lf 1220629) (lf 1220629)) (node (lf 130304812884133) (lf 7895981168451274506268) (lf 130304812884133) (lf 130304812884133)) (node (lf 1035945575462789254) (lf 9371846811632964010042) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7584129065) (lf 9445399576558056931342) (lf 7584129065) (lf 7584129065))) (node (node (lf 981871590655615122) (lf 3490079) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 93091568025198314593337380) (lf 8855473069064303984668) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7852499029) (lf 9372062992111659581512) (lf 7852499029) (lf 7852499029)) (node (lf 69826438324271) (lf 8781713106670514438158) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 8191075032088930599054) (lf 3277151) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325083) (lf 9371846801737359360040) (lf 12819325083) (lf 12819325083)) (node (lf 9224371956933029675162) (lf 135804584968243) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056371) (lf 8191147090228696973344) (lf 2056371) (lf 2056371)))) (node (node (node (lf 11208351879) (lf 141304224653501) (lf 999907975236288582) (lf 11208351879)) (node (lf 15503515811) (lf 7896161310237346398232) (lf 15503515811) (lf 15503515811)) (node (lf 96718788228421268288241696) (lf 9298239971626505338924) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 141302345490593) (lf 103366106153020) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 99516339658901) (lf 141304224555201) (lf 99516339658901) (lf 99516339658901)) (node (lf 131403519221903) (lf 8264952078723155656732) (lf 131403519221903) (lf 131403519221903)) (node (lf 1794253) (lf 8855337980866691924032) (lf 1794253) (lf 1794253)) (node (lf 7449960547) (lf 720654011073822734) (lf 7449960547) (lf 7449960547))) (node (node (lf 33537319477269) (lf 3408183) (lf 33537319477269) (lf 33537319477269)) (node (lf 466967) (lf 8855211861385427648542) (lf 466967) (lf 466967)) (node (lf 122609976631447) (lf 9298194957620464107604) (lf 122609976631447) (lf 122609976631447)) (node (lf 140203773452463) (lf 8117360107336654782484) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 87046201075363972919820312) (lf 3342701) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 68723839311925) (lf 9150611973642008690728) (lf 68723839311925) (lf 68723839311925)) (node (lf 121510733455517) (lf 1112497969141694478) (lf 121510733455517) (lf 121510733455517)) (node (lf 16712114389) (lf 990879885126402080) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1171471) (lf 115457138711704186634747998) (lf 1171471) (lf 1171471)) (node (lf 12416589993) (lf 8855473066865280729112) (lf 12416589993) (lf 12416589993)) (node (lf 141300197695665) (lf 8855274923874838855732) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315693605) (lf 1112519963132674118) (lf 7315693605) (lf 7315693605))) (node (node (lf 14429642899) (lf 3514795) (lf 14429642899) (lf 14429642899)) (node (lf 4362477613) (lf 9150449837458353291292) (lf 4362477613) (lf 4362477613)) (node (lf 1695823) (lf 9371954901322555981888) (lf 1695823) (lf 1695823)) (node (lf 68727060930661) (lf 7305703364793423233038) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 121506840682645) (lf 3162439) (lf 121506840682645) (lf 121506840682645)) (node (lf 2023575) (lf 9372062969021915398174) (lf 2023575) (lf 2023575)) (node (lf 6510256201) (lf 9150666042126304673878) (lf 6510256201) (lf 6510256201)) (node (lf 70926084202545) (lf 720660608143589402) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1008911880453062808) (lf 3416479) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 103916399665309) (lf 7896017206044386557996) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332690001951) (lf 1112497969947000858) (lf 53332690001951) (lf 53332690001951)) (node (lf 2023655) (lf 8781442902787499622436) (lf 2023655) (lf 2023655)))) (node (node (node (lf 663585) (lf 70927023841393) (lf 663585) (lf 663585)) (node (lf 4094042157) (lf 6862945485923151052828) (lf 4094042157) (lf 4094042157)) (node (lf 15302492360) (lf 8412724202890844700724) (lf 15302492360) (lf 15302492360)) (node (lf 1108016365720846534) (lf 1112518865231642718) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 12416458905) (lf 3490065) (lf 12416458905) (lf 12416458905)) (node (lf 1080961229026328744) (lf 8265105201110486532124) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16040714383) (lf 9371909869724328706120) (lf 16040714383) (lf 16040714383)) (node (lf 139104396091565) (lf 8191246159524894654478) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 86441664369572614550798358) (lf 3293521) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953526425) (lf 8264952085320225423400) (lf 12953526425) (lf 12953526425)) (node (lf 6241869907) (lf 9372063005305799114848) (lf 6241869907) (lf 6241869907)) (node (lf 1153054011731837104) (lf 990876586591518746) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 55528357437477) (lf 1080950779504255006) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808194401632412) (lf 8855301941074556616748) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 123710025097375) (lf 999887086193197088) (lf 123710025097375) (lf 123710025097375)) (node (lf 16980599019) (lf 8781496952580097933360) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 172037) (lf 114852675792889672121417788) (lf 8781713125362212110384) (lf 172037)) (node (lf 1026919682631049378) (lf 7896017195049270280216) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12819226783) (lf 9150548925446248644652) (lf 12819226783) (lf 12819226783)) (node (lf 53332689952801) (lf 96762392371248) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 46732801187861) (lf 116061638501487749844697152) (lf 46732801187861) (lf 46732801187861)) (node (lf 61027123601455) (lf 8855211860285916020764) (lf 61027123601455) (lf 61027123601455)) (node (lf 5436416071) (lf 9150539925943575281722) (lf 5436416071) (lf 5436416071)) (node (lf 8121098313) (lf 6936669404126758780942) (lf 8121098313) (lf 8121098313))) (node (node (lf 1286173) (lf 3227941) (lf 1286173) (lf 1286173)) (node (lf 103916265447573) (lf 9298239962830412316700) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510330785941) (lf 8486466160781729382484) (lf 121510330785941) (lf 121510330785941)) (node (lf 110621361578709332567638062) (lf 6936669407425293664276) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 8191210140077751713934) (lf 3195235) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738222026805) (lf 9150539916047970631720) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555767837) (lf 806232303759261710) (lf 53332555767837) (lf 53332555767837)) (node (lf 2007157) (lf 7305757417884556427296) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11342651527) (lf 139104664395965) (lf 8781650087062056714310) (lf 11342651527)) (node (lf 8486285992611741450374) (lf 9150539907251877609496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691421873) (lf 9372080991117006307372) (lf 106115691421873) (lf 106115691421873)) (node (lf 140752589668512) (lf 1112511166368432188) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 810733705035423890) (lf 141303419248833) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16040583343) (lf 9150395794262824747036) (lf 16040583343) (lf 16040583343)) (node (lf 1925339) (lf 8265096213702441074752) (lf 1925339) (lf 1925339)) (node (lf 16846266603) (lf 8781370833098833657870) (lf 16846266603) (lf 16846266603))) (node (node (lf 51131384602653) (lf 3440955) (lf 51131384602653) (lf 51131384602653)) (node (lf 1564857) (lf 9371846796239801221150) (lf 1564857) (lf 1564857)) (node (lf 1108003719927611542) (lf 9298276022413756923988) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9372026984762365821102) (lf 8117414150532183326740) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 106113677910169) (lf 3285391) (lf 106113677910169) (lf 106113677910169)) (node (lf 33538661785629) (lf 9150620980841263448104) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709890928797) (lf 135799216144398) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980549813) (lf 1153009474127659040) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 113811198828687) (lf 141304358985951) (lf 113811198828687) (lf 113811198828687)) (node (lf 12550774947) (lf 9298275989428408090648) (lf 12550774947) (lf 12550774947)) (node (lf 9445602264933595545776) (lf 8855301945472603127860) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16443613413) (lf 122052099571763) (lf 16443613413) (lf 16443613413))) (node (node (lf 7895918115861830975622) (lf 3195149) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 91882494649641645491191848) (lf 8412616103305648078876) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 5436465167) (lf 9298239982621621616704) (lf 5436465167) (lf 5436465167)) (node (lf 110016824881924623630630956) (lf 8707655914397899292686) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 990895282853224602) (lf 3293511) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 3825639449) (lf 8412490009113151242280) (lf 3825639449) (lf 3825639449)) (node (lf 8120868889) (lf 9372062999808240975958) (lf 8120868889) (lf 8120868889)) (node (lf 70926084186193) (lf 6493992588950267789338) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 11208532131) (lf 3408255) (lf 11208532131) (lf 11208532131)) (node (lf 106115557138605) (lf 8855247897879028072492) (lf 106115557138605) (lf 106115557138605)) (node (lf 105785658228184424664186958) (lf 1112519960179884058) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1056889) (lf 891802891542118436) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1204243) (lf 70927023808609) (lf 1204243) (lf 1204243)) (node (lf 59927477723173) (lf 8264898035527627112476) (lf 59927477723173) (lf 59927477723173)) (node (lf 98531217821735768226848834) (lf 9371954894725486215220) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7584145509) (lf 1153057310265835630) (lf 7584145509) (lf 7584145509))) (node (node (lf 10404224882845128286226) (lf 3277077) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 434227) (lf 9150548916650155622428) (lf 434227) (lf 434227)) (node (lf 7584096337) (lf 9298167929425630068808) (lf 7584096337) (lf 7584096337)) (node (lf 9298240007368016167116) (lf 990869989521752078) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 105014166282395) (lf 3227993) (lf 105014166282395) (lf 105014166282395)) (node (lf 16711622809) (lf 8264979106917989695528) (lf 16711622809) (lf 16711622809)) (node (lf 6107586587) (lf 9298194966416557129828) (lf 6107586587) (lf 6107586587)) (node (lf 111830139851395718072385586) (lf 1153006175592775706) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88255274414894044227608610) (lf 7084252369413516525592) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592303) (lf 8265042159511796252716) (lf 4362592303) (lf 4362592303)) (node (lf 140202699514015) (lf 1112485875990003748) (lf 140202699514015) (lf 140202699514015)) (node (lf 17114816731) (lf 8191246178216592326704) (lf 17114816731) (lf 17114816731)))))) (node (node (node (node (node (lf 548869) (lf 2072701) (lf 999895880608383024) (lf 548869)) (node (lf 99517145063587) (lf 9150296712871999160344) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523341883) (lf 9298059827641410191404) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918370892693662) (lf 90167940087844) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 10134659219) (lf 70926889590897) (lf 10134659219) (lf 10134659219)) (node (lf 15906250925) (lf 9297915703657241051164) (lf 15906250925) (lf 15906250925)) (node (lf 127008023060679) (lf 9372026952319524274228) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584145481) (lf 6936642382528994508814) (lf 7584145481) (lf 7584145481))) (node (node (lf 102815008792731) (lf 3162395) (lf 102815008792731) (lf 102815008792731)) (node (lf 1532083) (lf 8855446047466539712540) (lf 1532083) (lf 1532083)) (node (lf 14295916691) (lf 9371972920119112007752) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007367613317292) (lf 8191345238716696985614) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 122606352326799) (lf 3244381) (lf 122606352326799) (lf 122606352326799)) (node (lf 11585104751533025091634) (lf 7896071247040891846696) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16846135515) (lf 9150666050922397696102) (lf 16846135515) (lf 16846135515)) (node (lf 2007219) (lf 8117306070738196004896) (lf 2007219) (lf 2007219)))) (node (node (node (lf 4764917767) (lf 139105067180253) (lf 999902477678149692) (lf 4764917767)) (node (lf 6912548903) (lf 9150449835259330035736) (lf 6912548903) (lf 6912548903)) (node (lf 70922862567481) (lf 9371954890327439704108) (lf 70922862567481) (lf 70922862567481)) (node (lf 70925010313297) (lf 999895880608145456) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 83418980840616371656237060) (lf 141304358904001) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12819243183) (lf 8855220867485170778140) (lf 12819243183) (lf 12819243183)) (node (lf 745549) (lf 9298167921729048674362) (lf 745549) (lf 745549)) (node (lf 13282160192310947151912) (lf 8707556835206096961550) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 1946378261) (lf 3440943) (lf 1946378261) (lf 1946378261)) (node (lf 134702322458773) (lf 6420223629252828135454) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443416725) (lf 8855446078252865290324) (lf 16443416725) (lf 16443416725)) (node (lf 132507192058063) (lf 7305631310497920057364) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 4362346527) (lf 3309929) (lf 4362346527) (lf 4362346527)) (node (lf 33539064504349) (lf 8855401018067335692328) (lf 33539064504349) (lf 33539064504349)) (node (lf 105181121531399715726983196) (lf 1112479277443743758) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8389566549) (lf 9445579730438756728864) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 13423018118) (lf 9445872513899808129212) (lf 1062971565098647632) (lf 13423018118)) (node (lf 3825541157) (lf 9150548914451132366872) (lf 3825541157) (lf 3825541157)) (node (lf 141300197744801) (lf 8486466139891008454702) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369789603) (lf 108857020432435) (lf 15369789603) (lf 15369789603))) (node (node (lf 2080579607) (lf 9482770504547611443392) (lf 2080579607) (lf 2080579607)) (node (lf 1450033) (lf 8855274910680699322396) (lf 1450033) (lf 1450033)) (node (lf 663629) (lf 8855401031261475225664) (lf 663629) (lf 663629)) (node (lf 1925347) (lf 738668409583337486) (lf 1925347) (lf 1925347))) (node (node (lf 88521223397525) (lf 3350935) (lf 88521223397525) (lf 88521223397525)) (node (lf 1466535) (lf 8265105202209998159902) (lf 1466535) (lf 1466535)) (node (lf 5839167513) (lf 8855446079352376918102) (lf 5839167513) (lf 5839167513)) (node (lf 70926084202605) (lf 1062930883168305172) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 123708011454621) (lf 3539315) (lf 123708011454621) (lf 123708011454621)) (node (lf 95509714816837451367415836) (lf 9372026945722454507560) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8265136760400524181660) (lf 1112518859862933518) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2023543) (lf 8781713116566119088160) (lf 2023543) (lf 2023543)))) (node (node (node (lf 927837191354310790) (lf 9445881521099734106334) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 128655344124076) (lf 8412426952121298173980) (lf 128655344124076) (lf 128655344124076)) (node (lf 581699) (lf 9371846808334429126708) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 135805524607056) (lf 1892455) (lf 1892455))) (node (node (lf 10330428900450345598996) (lf 3162383) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132504104607919) (lf 9371846795140289593372) (lf 132504104607919) (lf 132504104607919)) (node (lf 6375989263) (lf 8855392028460266979400) (lf 6375989263) (lf 6375989263)) (node (lf 132507057873125) (lf 8117414147233648443406) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 52229017165839) (lf 3260747) (lf 52229017165839) (lf 52229017165839)) (node (lf 3825541145) (lf 7822203205952626606120) (lf 3825541145) (lf 3825541145)) (node (lf 12691900407449786155080) (lf 8855473106447699329120) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 141303419363565) (lf 792718202181648410) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1859747) (lf 3309953) (lf 1859747) (lf 1859747)) (node (lf 103915996946589) (lf 8855274919476792344620) (lf 103915996946589) (lf 103915996946589)) (node (lf 123710025195735) (lf 1112497970349654048) (lf 123710025195735) (lf 123710025195735)) (node (lf 136905708437688) (lf 1071946878650286116) (lf 136905708437688) (lf 136905708437688))))) (node (node (node (node (lf 548883) (lf 70926889492541) (lf 8191345257408394657840) (lf 548883)) (node (lf 99517413531813) (lf 7379472332187444281368) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575611) (lf 8486457131592242069548) (lf 12953575611) (lf 12953575611)) (node (lf 53332690051153) (lf 1112518861339328548) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 14161207443) (lf 70926889525313) (lf 14161207443) (lf 14161207443)) (node (lf 103915728511141) (lf 7084324429206577840156) (lf 103915728511141) (lf 103915728511141)) (node (lf 1035945575865450695) (lf 7822320309438543102010) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 6912811049) (lf 8191020979543525720078) (lf 6912811049) (lf 6912811049))) (node (node (lf 120407194820755) (lf 3293467) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538930286613) (lf 8486529180390187106332) (lf 33538930286613) (lf 33538930286613)) (node (lf 1744981) (lf 9150666034429723279432) (lf 1744981) (lf 1744981)) (node (lf 69826572574823) (lf 8707863079980758712334) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 122606218076303) (lf 3162463) (lf 122606218076303) (lf 122606218076303)) (node (lf 12685107355) (lf 8486403086197690269736) (lf 12685107355) (lf 12685107355)) (node (lf 14967070875) (lf 9372063014101892137072) (lf 14967070875) (lf 14967070875)) (node (lf 2023603) (lf 7305703374689027883040) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1368199) (lf 141304224719069) (lf 9445732868219250393148) (lf 1368199)) (node (lf 11342766215) (lf 8855337958876459368472) (lf 11342766215) (lf 11342766215)) (node (lf 70922862469153) (lf 9150620983040286703660) (lf 70922862469153) (lf 70922862469153)) (node (lf 8657838113) (lf 1112519961656279088) (lf 8657838113) (lf 8657838113))) (node (node (lf 99516339626131) (lf 141304224751809) (lf 99516339626131) (lf 99516339626131)) (node (lf 131403519221927) (lf 7084360458003596869660) (lf 131403519221927) (lf 131403519221927)) (node (lf 876635) (lf 9150666026733141884986) (lf 876635) (lf 876635)) (node (lf 7449976939) (lf 6493974567954688507918) (lf 7449976939) (lf 7449976939))) (node (node (lf 6241361947) (lf 3424565) (lf 6241361947) (lf 6241361947)) (node (lf 9002839869819446395028) (lf 7084324430306089467934) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6376054855) (lf 9298185950421209350228) (lf 6376054855) (lf 6376054855)) (node (lf 132507191861423) (lf 738671708118220820) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 53330676293661) (lf 3244397) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570860061) (lf 9298167911833444024360) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890978005) (lf 846775145766289422) (lf 123709890978005) (lf 123709890978005)) (node (lf 7852433461) (lf 8707755003485306273824) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 368645) (lf 70927023726687) (lf 1153051255569743952) (lf 368645)) (node (lf 101716705222821) (lf 8855446045267516456984) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197728433) (lf 9298239972726016966702) (lf 141300197728433) (lf 141300197728433)) (node (lf 1876069) (lf 1112511167039520838) (lf 1876069) (lf 1876069))) (node (node (lf 10268893319) (lf 3227907) (lf 10268893319) (lf 10268893319)) (node (lf 3288719401) (lf 7896071240443822080028) (lf 3288719401) (lf 3288719401)) (node (lf 1810637) (lf 8855446067257749012544) (lf 1810637) (lf 1810637)) (node (lf 68727060930667) (lf 8781388847497343172622) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 121506572230805) (lf 3506497) (lf 121506572230805) (lf 121506572230805)) (node (lf 2023615) (lf 8855446048566051340318) (lf 2023615) (lf 2023615)) (node (lf 8120885321) (lf 8855473100950141190230) (lf 8120885321) (lf 8120885321)) (node (lf 7584211025) (lf 6493974574551758274586) (lf 7584211025) (lf 7584211025))) (node (node (lf 8265006124671624773784) (lf 3219847) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557187741) (lf 6862999537914772619308) (lf 106115557187741) (lf 106115557187741)) (node (lf 9298167940976408625308) (lf 98416223453204) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 974935) (lf 792723699739787300) (lf 974935) (lf 974935)))) (node (node (node (lf 5436088335) (lf 9408965512754617893054) (lf 5436088335) (lf 5436088335)) (node (lf 33538393350181) (lf 6346436651858344083484) (lf 33538393350181) (lf 33538393350181)) (node (lf 15369609417) (lf 8486466143189543338036) (lf 15369609417) (lf 15369609417)) (node (lf 6912794663) (lf 135805658841168) (lf 6912794663) (lf 6912794663))) (node (node (lf 10805780629) (lf 3326223) (lf 10805780629) (lf 10805780629)) (node (lf 132504104607913) (lf 8855392004271011168284) (lf 132504104607913) (lf 132504104607913)) (node (lf 13893165199) (lf 8855401035659521736776) (lf 13893165199) (lf 13893165199)) (node (lf 139104127639725) (lf 9445579720543152078862) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 52231030431771) (lf 3211601) (lf 52231030431771) (lf 52231030431771)) (node (lf 12416622745) (lf 9297942731852075089960) (lf 12416622745) (lf 12416622745)) (node (lf 12691900407449651839000) (lf 9298240000213807661152) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 140753663541484) (lf 846761397710192666) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 29140078338083) (lf 864776894858919964) (lf 29140078338083) (lf 29140078338083)) (node (lf 7084401006900703232156) (lf 7896071249239915102252) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 140202833862871) (lf 135800424103968) (lf 140202833862871) (lf 140202833862871)) (node (lf 8389615675) (lf 846773492338098224) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1335431) (lf 68726792364093) (lf 8707863098672456384560) (lf 1335431)) (node (lf 810742502202319010) (lf 8486276976612030644248) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12819325103) (lf 8265105209906579554348) (lf 12819325103) (lf 12819325103)) (node (lf 8657838175) (lf 891809487940640816) (lf 8657838175) (lf 8657838175))) (node (node (lf 29139004497941) (lf 70926620958785) (lf 29139004497941) (lf 29139004497941)) (node (lf 1062952877965025444) (lf 8264916049926136627228) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1035945575865442438) (lf 7896161328929044070458) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8121000009) (lf 5903651735997144842254) (lf 8121000009) (lf 8121000009))) (node (node (lf 981886983952629915) (lf 3277089) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 93091568025198314593337364) (lf 9150620974244193681436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241820693) (lf 9372081006510169096264) (lf 6241820693) (lf 6241820693)) (node (lf 69826438291503) (lf 9445795893325266255886) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 8191210140627843104918) (lf 3318163) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16845856923) (lf 7896161319033439420456) (lf 16845856923) (lf 16845856923)) (node (lf 1810525) (lf 806225706689396750) (lf 1810525) (lf 1810525)) (node (lf 1859795) (lf 8707655924293503942688) (lf 1859795) (lf 1859795)))) (node (node (node (lf 13355835527) (lf 141304224522429) (lf 1062958370958999622) (lf 13355835527)) (node (lf 11745419399) (lf 8265096191712208519192) (lf 11745419399) (lf 11745419399)) (node (lf 96718788228421268288176160) (lf 9372026947921477763116) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 141302345474209) (lf 103362079621180) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 117108525703317) (lf 141303956250849) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745419407) (lf 8412526031313100505116) (lf 11745419407) (lf 11745419407)) (node (lf 1925325) (lf 9150485886046581620800) (lf 1925325) (lf 1925325)) (node (lf 8255299691) (lf 8117288046444081840142) (lf 8255299691) (lf 8255299691))) (node (node (lf 51129505521685) (lf 3424567) (lf 51129505521685) (lf 51129505521685)) (node (lf 516119) (lf 9371720695450234617886) (lf 516119) (lf 516119)) (node (lf 122609976533143) (lf 9150666041026793046100) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372026984762366017742) (lf 8191147083631627206676) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 88521357631641) (lf 3162479) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738221912093) (lf 9298185926231953539112) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103053766813) (lf 78070694699022) (lf 139103053766813) (lf 139103053766813)) (node (lf 16712114357) (lf 999887084515360800) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 2080497671) (lf 115457138711704186634747966) (lf 2080497671) (lf 2080497671)) (node (lf 828759099802173604) (lf 9150620972045170425880) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 141300197695649) (lf 9297996781644673400884) (lf 141300197695649) (lf 141300197695649)) (node (lf 15906676963) (lf 1153057307581481030) (lf 15906676963) (lf 15906676963))) (node (node (lf 10671546503) (lf 3547567) (lf 10671546503) (lf 10671546503)) (node (lf 4362477609) (lf 9298023790048298139676) (lf 4362477609) (lf 4362477609)) (node (lf 5436465223) (lf 9150611986836148224064) (lf 5436465223) (lf 5436465223)) (node (lf 68727060930605) (lf 792711605111881742) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 121508719763613) (lf 3211591) (lf 121508719763613) (lf 121508719763613)) (node (lf 9076653869361316282518) (lf 7822194198753371848744) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8120967253) (lf 9298239994716249522262) (lf 8120967253) (lf 8120967253)) (node (lf 8657969261) (lf 8117288053041151606810) (lf 8657969261) (lf 8657969261))) (node (node (lf 1335331) (lf 3539325) (lf 1335331) (lf 1335331)) (node (lf 139100906021045) (lf 8264952087519248678956) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825498701855) (lf 98416626106394) (lf 69825498701855) (lf 69825498701855)) (node (lf 2023639) (lf 7305757420083579682852) (lf 2023639) (lf 2023639)))) (node (node (node (lf 663601) (lf 70927023841377) (lf 663601) (lf 663601)) (node (lf 59927477755949) (lf 7379454319987958022172) (lf 59927477755949) (lf 59927477755949)) (node (lf 15302557896) (lf 8486511179185817124916) (lf 15302557896) (lf 15302557896)) (node (lf 1108016365720846502) (lf 1112519964743286878) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 828750302635278484) (lf 3178773) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1080969475564880044) (lf 8412679153700431380508) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1071978770998018190) (lf 8486511190180933402696) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507057627309) (lf 8707754993589701623822) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 86441664369572614550765582) (lf 3342673) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16711688377) (lf 8486313014205142695976) (lf 16711688377) (lf 16711688377)) (node (lf 8255152219) (lf 9372081019704308629600) (lf 8255152219) (lf 8255152219)) (node (lf 140753663541424) (lf 999883785980477466) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 55528894308389) (lf 1080969471201927232) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808193998979228) (lf 9150449846254446313516) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140202833862815) (lf 1112511164489383968) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980599003) (lf 9445579739234849751088) (lf 16980599003) (lf 16980599003))))) (node (node (node (node (lf 303109) (lf 114852675792886373586534460) (lf 9445804919216218685488) (lf 303109)) (node (lf 1026919682631073957) (lf 8486313005409049673752) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 17114325167) (lf 9371909854331165917228) (lf 17114325167) (lf 17114325167)) (node (lf 70925010329633) (lf 98418102501424) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 83417800140907063963435012) (lf 141304359002305) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 61026184060943) (lf 9150359765465805717532) (lf 61026184060943) (lf 61026184060943)) (node (lf 598087) (lf 9298113878533520130106) (lf 598087) (lf 598087)) (node (lf 8121098281) (lf 7305604285601620901902) (lf 8121098281) (lf 8121098281))) (node (node (lf 18143888236565) (lf 3260709) (lf 18143888236565) (lf 18143888236565)) (node (lf 101716973625493) (lf 9372026939125384740892) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916693) (lf 8855401042256591503444) (lf 14295916693) (lf 14295916693)) (node (lf 110621361578709332299202606) (lf 7305604288900155785236) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1318945) (lf 3309923) (lf 1318945) (lf 1318945)) (node (lf 35738222026797) (lf 9298113868637915480104) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725987057693) (lf 1112477078420455438) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389599349) (lf 846764696245076000) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 13490135175) (lf 139104127525053) (lf 999920069864292432) (lf 13490135175)) (node (lf 1384489) (lf 9298113859841822457880) (lf 1384489) (lf 1384489)) (node (lf 106115691421857) (lf 9150422825756193669166) (lf 106115691421857) (lf 106115691421857)) (node (lf 140752589652128) (lf 1112518862949941308) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 954848893111279762) (lf 9482770506747171700960) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16040452239) (lf 9297969746852769595420) (lf 16040452239) (lf 16040452239)) (node (lf 128657491869900) (lf 8855392024062220468288) (lf 128657491869900) (lf 128657491869900)) (node (lf 1941739) (lf 9445453619753585475598) (lf 1941739) (lf 1941739))) (node (node (lf 4093878293) (lf 3522875) (lf 4093878293) (lf 4093878293)) (node (lf 1515687) (lf 8265096195010743402526) (lf 1515687) (lf 1515687)) (node (lf 1108007568553853078) (lf 9372062998708729348180) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372026984762097385646) (lf 891794095449096212) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 123705863954585) (lf 3309935) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570810925) (lf 9298194933431208296488) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103322218701) (lf 990890333842407438) (lf 139103322218701) (lf 139103322218701)) (node (lf 16443547861) (lf 8191345248612301635616) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 95668115988614) (lf 141304358887647) (lf 95668115988614) (lf 95668115988614)) (node (lf 12550791331) (lf 9372080980121890029592) (lf 12550791331) (lf 12550791331)) (node (lf 9445602264933595545760) (lf 9298023803242437673012) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 134706081079461) (lf 122057803939920) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1253401) (lf 3244301) (lf 1253401) (lf 1253401)) (node (lf 97318524526761) (lf 8486403079600620503068) (lf 97318524526761) (lf 97318524526761)) (node (lf 6375989319) (lf 9372026958916594040896) (lf 6375989319) (lf 6375989319)) (node (lf 110016382146554406048989228) (lf 8781442890692871716878) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 990895282651873428) (lf 3342663) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8120639541) (lf 8486276985408123666472) (lf 8120639541) (lf 8120639541)) (node (lf 8120967241) (lf 9372081014206750490710) (lf 8120967241) (lf 8120967241)) (node (lf 70926084186161) (lf 6936714446720102334490) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1351843) (lf 3441023) (lf 1351843) (lf 1351843)) (node (lf 106115557138589) (lf 9150395803058917769260) (lf 106115557138589) (lf 106115557138589)) (node (lf 105784551419033653416149022) (lf 1112479278651703328) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 991289) (lf 8707755005684329529380) (lf 991289) (lf 991289)))) (node (node (node (lf 1543675923) (lf 70927023808577) (lf 1543675923) (lf 1543675923)) (node (lf 7315234853) (lf 8412471988117571960860) (lf 7315234853) (lf 7315234853)) (node (lf 98530627489893313900199942) (lf 8855473082258443518004) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121016421) (lf 5682263785514463297550) (lf 8121016421) (lf 8121016421))) (node (node (lf 10404368998033204142098) (lf 3293461) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 483379) (lf 9298122869240100470812) (lf 483379) (lf 483379)) (node (lf 101553901350691461298487368) (lf 9371954905720602493000) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 9298240007368016167084) (lf 999877188910710798) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 122606352326811) (lf 3277145) (lf 122606352326811) (lf 122606352326811)) (node (lf 9150449853405299277976) (lf 8412553059507934543912) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8255135771) (lf 9371981942711529554020) (lf 8255135771) (lf 8255135771)) (node (lf 2023669) (lf 6493992592248802672672) (lf 2023669) (lf 2023669))) (node (node (lf 88255274378863047984037892) (lf 7895909108658213191704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592287) (lf 8412616112101741101100) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918371161194702) (lf 846775147242684452) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 17114816699) (lf 8707755012281399296048) (lf 17114816699) (lf 17114816699)))))))
set_option maxRecDepth 524288 in
private def p40415 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cf28e6c045053208fc16e51cb802e08628e4c01500c1466615f86c523312ce615f8064922b266c48a4a298aa62b3a0d1cb39034628a28e3c0731f7147168d2879aa37b45c427184d7238245c48de84d522d146f627084d72379470e32786dea38301cc75a51bf80e63eda8dec0731f7546ee066911ca37316948dbc98512dd46d60c79150a36726b44e7896ea357133c8d548f9939e23e28d8c0df03a546be1a6845aa35746ac2e251ad8a42146c36051ab8a42146c8ce50f58fae43d28d4c0a511f7272447d5161a29a1804030850322c1469e0ef821aa34b1b1c25f51a38d924686363879aa33f079c00d51098b0644228cec6c1097d466e3eb90f28d831b0c360879aa33309ac00b8066a2e313548b8919500ee40d427391691de145c68b88077232613548cbc18722a545c603b9170a32b40f481c84e5206940f626d84d92079464e0358ef0a323163c08b518f83ce09aa89cc635227146364328604a31703d4129804ca3131e0c3c88848a30f217c39e51858f6221228c1c4cf216d46060ef8216a2ff00ac031517d81be06d28bdc37508b545e630885a8a2ef005c8aa5175895612944d589b3139a265c48388e301fe000c029517381e60d5a8b8c0731f5145be25590fca2db03bc023516b937a250a472c94711c945a60159167857e018a48bc9bd122d26164e78984a2cb1b1425f5163847e01128b0c0330a79457e4d890930b5145762c1885f0c6218128adc2bf22b31b1486551578112212a8aac6c504d5454e0158060a2a302248a7c58f022945363eb87d30c11452e25a84b322931f5c3e985fea28f0d1c3cc8676a28b055c0ea5143856a018a8a0c07d017d24364de890ca27f077c14b513d8ed61cf289dc1df04d544e642f8604904b2094418879aa26f00c42518492a26b0a24899c1df043144c614782f0a25f445c4c5512d888e115c1ab512b86160c2400d5129a0d61b82316c6210c5a3efa893c0f5008d4496464872d118524ae4cb892aa247061c3005053a246449430a862120a5449689190450c1a412a891c6170c56188c81f5121a0ce0d5c2498495045613ac00d850b0a75447e267852308e5423e269908ea23b0124023837901ed446e0c0818506ad4466266801d00a641ac36f5117932e26ca303c6070972180a391c72b0e4612fa88ac0d50a7524ce3e9841b126521ae3e9886aa2270f643fc8842a2231fac3e588750e22215a887c305016a0dbc196510d825e3e4a885c341067a0672884c6330b9525ae4b584b092ef23944a38976a20f01b47f747e98fa21fa2882c3730089440e4e789aca1b3436418b47e586fa1f921c4c13b1ed10bfe17f80fb0711276e17f838893b3276c4ec510180ea3b5a87fc57b02da03fa87ec08101fd43ee83c89aaa1f303fc87bd06d11b543d606c90f38a0614f2878c06d201925464a8895313ad24be4e5892ea1df026c18b493993b624e2876ce8500da3cca875c2310cf11f8e3e887e2a1d31f443f250e78fa20dec3f250e58f262112871c41f0e750c5e17e8316a1c31f4c3f98866a1bf0c141f0836b0f7a0cb286dc7d521b53cf63ff886886630c141984199860a0dac1964195832a0d340cc4f1d9e3a04bc79e48d791ae254286ec7d10f6e0dc43f150db8c8619e286cc94b125b275449649338ffe21aa46cc8d912660ce2839c33920e6240a86bc2390e5219ea86ac79506ad24163e0832e91ab235448250d3860e1f4c3ff879a86570c14195432f860a0cba1c3c2ff070d43463f98868a19f1afc86550cd82aa0752865c1df04c9432650d8557142123f64de88fc9097162408a4329860a0ca2423c84b0f02211a863c7d701a2140c29d50c58fa21ecc51e50c38f722124860c7910cc942f63e890bca17f0ff421c833920e625225d1c7d117452e2e3ea82350c9619da5c2cb8b170e15145c244658f021e4c294446188ca0cf423050bd86f61ed43f350bb99aa35c444a8d74a173336c6c688791b1d42de0aa85230b8d42d60448114a16706241ab50b188aa11141ab48d191a2269a857c34b08b942b61bb87e8a1570ce449389cb126d42a63e8837b0fd1429e1b9837903a542964d689cf1345428e1bc830b0196419a850c2310cf528f61bd87e6946f28dc51e8a470a8629425d6c37d0fd12e8e1be87e6973b2e5c5d48bad0a862e725cbcb97174615145cc4b978a96155c5cb4a37946a29042a28a36946b152c2ab8a34a13f08e43218676a13b1ecc3f0509b80c2018c024804701b210741bc9066a1330aac39d50978b5242564709093937a2622848c5050f35423e35f84bea11b1ae425f508b81de02f2490c997124142262c5879aa10f0e340be8112a10b163c25f47e58f621f92841c2a900c54206024804720ff0de412b507d86ea118a83dc9d5138141e64e68954a0ef005c02450758e961b7a839c9db126541c6128804891cf2734473506f81da0d5a836c9cd120d23a648489cf11d141ae4d9899711c541a646f891d9392247219bc6550dbd0cd619a8337086902a6054801aa0cf1f541188356a0cb106c3ff8398a0c713d403342098412006a830c0d10a7a415c27580310086124a82fc375038603da82ed05d1b0e1a545de505d8cfa1a0c5e1505b8cfa1a046875059846219da51cc5570ac6152c51c4d1b86b60bf40fc83b1062928e651c8d1b20af034429d50558072125a102c2050035) (ReplayFast.packedGroup 6 0x13bc8414995937a265287cc12721f148de08e81551e76007487cc08121f2014a46ec8dd20423fbc91ace39245e48c2919c01904ba0462918c0310946133c23a8047009211cc290851b0cca190c8308494a45f00c4128922d89460122915c283219548a671a826d03be086410b87c10659489e1ab80f1244b0c7c05e5223842e1f040cc5221899e14843318478a43f13b425f521d909e363a8f4c58723d1486e0ef801aa4330954126817d02f20d5a90bc03101de48562518046a42702540188e350946133c23a8047009211cc07682510a42146c3328093120f191c00d48dd9fde38e471a88dd1dca00ac483811d241e3cec0938f6f02f6212c02f808d05620ab41ab921181ea483612a8044920f38e471a920d241e3cec4838e391c6a05ec2c481172402454c42586370c6613d40489115205a409c499902b0a5e213c580520f81de25568ba8255049a446c4aa81ca920f241c814520da052052c0aa8f3b120f3dbc01591631fb209fc32a84cd003a014c46d89cd120e020488c84af055203fc0b1805ea41314bc258847f12c6273c4ab5207896612e42e3520584fe448c7ec520182f6212c0e88015011a110c229805f23e70ab41ab49bf932e26fa891c26d2245458e14191238552077c13190cb09761b241cc8064a20f14ac297902709e6160c3199122935b13d48a14955a236110c17183570066017a46ec9551fde40a4266863708b200942338e391c6a133c24f88dd023a07440ea80ef01ea03b479d81271ede16240bf817d0b8e172c81391df06ae148428d8807104614bc126832d0f3611fc02481e512ae11c44e7821b135a3f6413f88eb8caa1b9246ec4cd004a441c0e881d502c603bc79d801d2402255c4ac89cf13922374475805300b609b413f82991fb209441785107899a0094233814b02aa3dbc79d8081003a48044ab8959139e272446e88cd1376014c009826d04fe075c7ec91ef04a240ac178866b0d5e0a6438d50b781de481a79ec11d1c7238d4295852f204e160c3018f6f024e483479d460382fe07443008603022e110c2788f3c934f114c8ef49a18cd640aa4aac0552052269c7f7849f1342133c239850f216e0094233847f12aa27344bc811d205a1f7402885670c16441a4d0d0b7099e0474816802508ce126423f89550fba27344bc89a122c6182c0289106a2c704742b6856701be143c04c84791e76193c05f86ab002a458a883d02d0fba38e471a910701be07542218453215a477c02282e905de30ca8efc02d2411441e2b6856b0c2e143c8ef9026a16f133c08e852b0a5e409c2c18633221242dc2e387bb1e76210c09387f31ede05fc3034daf88860acc17c49a7a20e3b4c7778ee5134e13146d784cf223e3a1c239801d0a42126c31584ff12de273c46e805304da09fc761918b04a2077c1968216934f3b9424c84c50fba18ac27f896f12ea273c4cb88dd134e47cc029801d003e3a1c8fc8ec2a3e709b413f8ec304a2077c8f78219240a3bb2883d10723e54836077920b839a075402281890306114c904c02f06ad481e8fb80bea3f7005c1315107a20e1264036902d0fba47ec266920112ae25544e789cd11ba2684029826d04fe3f6412881df23de086481592058c9e480e33586a4a403133c012846708fe1204297866b204e40ac8ffc58309e245928fec1d723dd47ee00e801f1e763f648fcc15501de148c05f825123ef005402251f583be47ba8f9d1f300da40b28f9c4cf00da11d423991f31c72427424f87dd15c616f467d51f3899e11cc23a8e391c6a185c81385830c16427424f87dd1a1e2b8c3b785c309e246aa8f8c7b9108547be36282ab04c947b640b85a8a0f70ce43be907b12690b0601a82c100c547ae0c58356a3d316143cd5065a0ca479a8cad19509be13848245185918a46144634909939e24228f3c2bf239d476600c80c0a31f1b1c8c74fa18b1e063c8ec4f519ea2048409d8f709ea33e840978f50a3cb273c46e51e3a3c604c40a18e7ea3c73a340948ea2a3c30c1c83251df8b06171a8eec5590b55476e1b981d4a3b3472408a51d78ffa21aa8e6c8170dc146f628b80a0a32f0aec1ab5175805601128b8c86105861cf21ccc30708320e627abc1391ead457e15f90629eaf05140968f56894b12b425584a5102e457a5d6c7d1175943ce31485a896730c1c1cc49b3901e205c78649898d921e6a1e2d17109ae0f1426a91bd09c63b9426f9027030e138459c902a9287188c2d443c5a37a45c427184df09ae465c77f8f01078a05fc750812d09ae138c26f8eff09c23c0c0bf8ea10306058c13b8dbd09aa12b425291750dc2201c40788171e0a3bf431a885f0b0617fc26790f30b890f168b884e309ae465c1e2811d025a04fc0a28ea11d16455c77e43c5a2e2138c26b91971e02138478184df1dfe0f148de43c983be09a21e2c277058e12b425584a523ae3bf440b86e1135a26c44d989cf137a265c49489431312238c2d485ab00a6182c287801d003e3a2c76380ef03a610941e283c907020c3406086c503be00548e6826aa3af135425684a50c66160c8ae918d1e0a203c37089b3132e238c029801d23ae0554745453d8fae14f28cbd1bd22e213548b49196a3af07440e6837508b9465e27084df09ae13548cb9048a3ab193c355515fa2be1b828e9c297057e4746362913a938327043be51cf8d8a)) (q (ReplayFast.packedGroup 6 0x74407784591e7640b44238141101a188c5854fa1825e05047b791511e75279e2668e351c7204744f3906500a6007400f8f3b1fb203bc1288fa0a0cb38d471c826d04fe3f6412881df042e08643e0910f1f43074c02289a78886269a4f3c02508ce1abc26688e311b626fc83c89350ae6409c335871909062134295860691bb40a44f388dd0eb63fba46ed06511ba13547d08ee5030e409c27284df2056408401b9142a47f03bc02249e791ba135483289e71dca48ee0c3902709ca137c8159235a04200dc8b3518d899e148c23c49e793ce40a426688dd095641940b184e7204e05fc7b789cd1e76138c90b9020a0cb237426a906522e3454c7725065a1363e8646e84e3246a408246ed02911ba48fc8c688dd0e863e848148e350e8a40ac91d8ee509ea05ec8b89065057e43e28b8c74522e240aa91dd09b22e31d0c26680f122e238d471c81d5019a03bc07a8f3b2492465491d524982c606240be90271ede491e2bd89cca48b033407a841d24870a941ab5241839647d64d3804481e309b413f91f51fb103a607480f106ad463646e9029231a48fe31b915ca4770d5c15782f8a46313b4248518d91ba40a48c6874b205648c4772923789ea454a918c06b23190ad615a921389ea01928c6d0291f4223747f781d122e311648ae48dd9f4240a42668e351c72279c46e82c722e23b948c6817b1ede40f479d80ef22ea481488d825306e60dec14b81d50c6e40b43bc9160a40b00ac163822d049608ac031829723cf12ec132518da2e23b9446e82c71f4240a42668e39231a18dc319902d204e454c01584b909ea13bc02f902b0eea408414c86af109e119c883871d137225842bd8f6f1096045c88a89331ab146368b88ee51f4238d471c81cd03a203d4076802b00be104415b8356a2e301ac46e51618fba30ca89fc089017d44e62c285870cb61e6a87cc6c522aa44fc133429f8d5e0a7c38e4fa1a05213340a58f6f1f4243e425584d522721d7c13c874b205a48dc815816312a6409c27384df1dca4584810513989561d0c0a58f6f02aa3cec2668e351c723fbc89c8ee509d2139c815902722e2058c0c481b9030627348ca826d05f545c64a9915d8eae40b289ccf6f099a28d4902903ca1f33e843a181551e76052c814914721f21d2c81591391ede133471a903d09ea41948cc50f9823a40a426681551e7600747d0914700a6236c836814b1ede02047f7915d023a052c7b79029099a055479d801d1f42451c02988db20da020487f90270b0618cc7f787431c6a38e48c69171031206e40c1919505f20aac87c5195849a09541ab5171a2e218028c6c11d02963dbc81484cd02aa3cec00e8fa1228e014c46d906d010243fc81390791c7214ac8c690210a6e14cc049905b24614636012847f0d0e120a8b8d02909e243e28aecee5207a45728b7c4ef22c300dc030515d8552019402f84bb09e6005c1359027070215ec081514784da09fc13c8fd91fde077c8f790f98e8a40aa7d0c1551e76052c7b7801d023a40a426689e700a6236c8368fa11fde43e426a916f02c6454c89cc06b1dc943e608e9029099a055479d801d13ce014c46d814b1ede43e4772903d22a613cc27a84ef204e40ac810857b0d5e119c49a50f99f42426e0358feea0c3133c23a505b8062486a81ec163030e27342bd90269f43047481484cd02aa3cec00e89e700a6236c836814b1ede0b1c46e916f02c628d477284e32426408251ac4d500ca018415a80372056138481049e7a05209b413f82791fb23fbc46e81df09aa47bc81584e109ca13a481090271dca061c01b82a900cd279618391c493ab13cc8b049d38056426a4e7c50320c1273600e90f893970a0c91d49c989ea45c24e3c4f122712716278918c9387158c51a48598f96216242ac7cb10a9216e3e5885a90af1f2c42b448388ce120a23ec46708f912062338480938319fc82d431585fa0c5218cc2fd063111fe233847e92cf259c8ca49bd89ea479a4cdc4f31f41259e26b903c92a713c48ae493f92a624fa4a3c9cb12cd0ce64e5833891a7251c4694923928e248a488c947122124064a3890091df251c4774965939e25924b0c9cf12c1004e4e780129237273c48d45819336160247ac99b11e926de4ea89c0932f27544e9493b93aa24ea320c9970c8126964cb89e6928b265c4a2499f937a27924bfc9bd12fd233e4e488ce933b27244d2497d939225f24acc9c912b124d64e6893491972734465498f939a26da4c0c9cd131d1df64e3877c92d327143be496793861df2320c99f0c8125964ce86408b0326042c044b192ce12c24b1c965096125864b184b0926f25a4258493592c212c219cc9370671233649a83388027233400948d391a6004a467c8cf0025232e46580128fcb1f443f2511188164442875c7d521d544562859114a1a31f4c86850d786f61f8a856c7d521ad42763e8909ca1431f448564a3d8fa228f284fc7d5213d346e3ea90a090cf1f4c433486f8fa621ba434c7d310d11f9e3e887e68fc31f443f0486d8fa621b2049c30b01250cb6182832c8cf31f5433c46758faa19d23d6c7ad1a3541663ea90588cef1f5433b467b8faa19ea82bc7d720ad14e63eb85388a831f5c2a0453b8fae14ea29fc7d70a7d0b0627a82c08f1f1e3c8a3523d9156439a867c28b219d48ee154817b00ca12ec8655239806e) (q (ReplayFast.packedGroup 6 0x7c7ec8251008a005406b802f11da3dbc0be8147244d23b62bc80ff121a23b4258805b0d5a0a64915408591ba40a447188db11c224848498b351e76021484d4e378af20402719c51f0f35021607790251c6a38e404289ef823a04bc7b7817f02fa05e48ca804523be0aac229871d0c720752042c16311ce03bc83680f1099a38d471c89ef095e1ab435886b3055648ac7ec801f010a3dbc0be8179028e02248ca80bf0e3a143c816880d0b5502161558e331c6e040407f8381001a0024042915500b6005c2018045070e08fc49e81ff0ca6251a59ac8db11c2424c81488dd204a426c26680f1249205040b18e351c7227bc25789cd1ede0aac0bf8179204e465438e902d101a45e238ec4590ed60be2204d02902e62374204909b099a03c48128a691e7603bc3848b35205a1c7408e8fa110b718e40e6471d901a13345348f3b00a61c740018007028e3dbc2bc87dd0c4616a44c58983134a41b449a889d113643fc07f81030d660ffc42d838713c724fc4f14b35899a03c45348f3b01de11643b581d3039618d408e8147204e014c7b7801f02da3f641418b3494d3050400e805281e309e40788fee8813102484d49f7863e477a4f4c147227d23ae32d86630f3511a62c789c68813236c4c088e3222e05cc46e90252052133471a8e3901e211a425786ad055648ac7ec8409023a04bc0a08fa11ede3cec8138089216a044c25c8591072a1954372880d0b3e40b43b5873d0e7621342ee852f204219cc33880e921a6235e29380be90131ecc3bec6430cc91026266902501e211a415586b30d6212bc16388e12126067c7198e37101223ac30585a50b521e9c406902d08b21dac5538a6915a6102421b851111ae1df2404c4cd204a03c423486ad055648ac7ec801f095e238484988db20da238c4908809028e3dbc475860b038e16a440686d3205a1dac31a82f9204e08fc87f800d03fd23ae26680f108d21ab4155922b1fb2238c88b89e911d527d6403880d205a11643b5894390be2312404c4cd204a03c423482ab095e23848498f3b02be250c404902713d218342d449e99c6a38e4403880d205a11643b588c503a60be443089e781da46524a1c60b13e5202647090930b1e271c816880d128511a616388e3222e23940cf8e331c6e1b7c37087a5101a202481684590ed620044b5846b08d227d44fb877d07fe235c21b48018ae215cc4e3902682e723748129029205605cc84d86af099a38d471c8801023a04bc0a08f6f1e7605f40bc808900a2279c07791951356011436f802f244e19547ec480193d21abc26689ef1356200436f80530c9e007400f8f3b1fb203bc1288045002e48a6141821893df058c00789e71edd27a60b186af099a236c0358fef13ce3dbc097800e93cf38d471c817f02fa05e481391950ae624d4233902113cb00c4916400fa0da15e400780fe90031abc2668e351c7209b413f8fd904a2077c10c864f0db62034816845924b249141784173a13640a481588dd204a38d471c89e724a605cc38e812f02823dbc79d808901de072c05f80bd0886114c3e1924104a20caa38ec4cd1c6a38e438e8053003a007c79d8fd901de0944400471d9c6a38e413f8fd904a21c7407788018396110c920471d84fe3f640ef826d0432085c3e09229033203d40e54173858e1abc266819f1c6a38cc71b8e3911c6236c88b871d0dbe1b8432787a5101a202481684590c6a409c2b9893508ce11ac23490210efa235c0b9812f02823dbc79d8089216a044c25a84bd1006164423c84750a4e1e6c0f3864d0912006a0b9c9e913de05cc21b471d91c626fc35784cd10020a6415282a70e3a014447090930c161abc71a8e331c6e38e49318f3b01d227947b78089216a02fc2b8850f0b492796470909311b615e44f285a50b521fbc20387a72499498e3059263204e15cc4f9c5170b49200613f8fd903be09b446d84cd2196098c25e838110023cec85a8f6f025e279683685790206003e0078934900309fc7ec81df04da098c1c090cb100212f425b84bb11c2424c46d906d0c16133471c814124be3dbc08a809113ca498c8138573126a16a436c866313e5498e3058635205a2034930c5170b59497e2bc925d8102040a929d02920561abc46e9025099a04740e381c524a649640298001000e007400f8f3b1fb2051c1288f6f008a01342bc803109322584810895724b719ac24052598d5e09b413f8fd904a20114178804d004600c414c8499204219ac92bc4810e3649564df895ca4a70474305902920561abc46e9025099a238c46d88e1222e41b484992530dc220348168635204e15cc49a85a5001e145c87f8f3b028e3dba929c8db038a40a413f8fd924a64084018924ea4a740a413f8fd904da071c81586af11ba40942668467126a15cc813924b8c6a1dbc8a8c25105f5279e46e90252052279c8a85065909a1c624f3d02b13ce408481484cd023a492c018906500a6007400f8f3b1fb24946077924f84a20112925c11d2056279c81090290d5e237481284cd1c6a38e447188db11be445c4df88fb24961b84406902d08b200c40e980df01da03bc07a8f3b003a145c050800f126a15c42b9902709d6181442688630e3a1c648ca83570532199c0f1823ca49b41b42bc893508d6003c23481030efa24fc1c3524ba0ca40a24f3d02911ba40944f39151839a) (ReplayFast.packedGroup 6 0x134403f86b924ce3f641388fef24e30aac3b482670e0620b417b87f90886116459c814b1089499e35c84d104da1984933882d0e0a1c043b388450ff20f22937c1d704d1499e13686bf24cd01fe008807f09a238e4251803111da11d423980490cae41645a0c9cf09292cee268866103e3128c23a407fa0560044268826d1c6a38e4810807f03e23fbc1388fd90cc21afc86781df105a1c1425f826902161fdc2fdc417167107c60f880110d7e009481284e900221344136811d1c6a38e433592691fb212fc2b885fb204e20b40858f6f02da127c306852f090227862ef8915932a256a085c10b0b22164c13481e70f3520b6268865d0e0a1eec23c45fb802209b433584d11c6a38e42c7858d0b16057c077849f0902257446885fb02ea1d0c3a687030e0240b441686570f3517ee00887d90fba40b43b684590c6a231c2fd880080ff408402a84f700fe426a0f5c0bb065901fe815826d1c6a38e403f87430e9a40b422c863505ee0bec153919501da060c400407fa05613a4008826d097619ac08e81f1204a49a47ec84b9004a01fc79d80ef093e12044ae88d102ea1f643ee902d0eda116431a88010bfa231a0bac6a903ea1a9203fd02b09d20044136866b023a07c481292691fb2007c2e880250996067c04a851702be03e40bf849f03d6120403e807f12ae25744af811b130a26fc47783971676016c38d871f095e1adc20685ab0b4a05d443b891513c2216259dc4d1053201641328b8b16762d445a084710eda49b6382926b8f762112934c0250996134433087050e0211e423a88070eda143c24c902d0902255c4c286230b5907c600884d1023a05540a58f3b1ede007404086bf03e2408493490270b0613ac84752698102007487f890b11f6128c476847301be143c05041f1804a13a4268826d24ce3f640f587430e9a1c0c419902c83d7119c335849f0902255c4ae801311a207ac0f886a6a4cf134433092658e0a170c23c52638a0e024a930c85f0bfd496627a9168a4a7020409580fea49b200c1cc524586ae490606980d7003548ee40386e2a46b1324406875f0dc948b631a9026a44f0054023521583ae4552842c4f1210948162b88573097e13c4813517188ea11cc8a3c7bf0cc9450e30685a4a27f008410180a50c9e448e2878478946b095c02249f5a18e12424f7c1d7070209a2467c26504ce075c1c088cf1216040a4cdc97d130d23760e9885b81be0282204c5790ae63dbc4cd902682e70a6402f40f1a3be0112074c859128e277a042c0a503de234a008d02911ba40940b9801109aa0214204902b01d23b940c3902709be48d2074c409205603c40b184ad09561d0c26684e309ce4084813817f1ede04bc4e68f3b228603a484d440989ca13a481381871dc9021600884d502e61d0c46e902520521334042902b01e210248b88a691e76139c8a189f5204d102681481730022135446e902522e2021481584ad0956138c2739021204e1d6c7f789f501d3238484988e3222e03c426684090dc616ac2879122810b1d2c2748fef146a3b92008c8dd204a40a42668e351c7200444f780f1010a29a479d885b1dca06140bd8f6f025e014c00f82c11fb2446c074825322e9216e81484cd11ba40944f780f1010a29a479d801102e61d0c71a8e39228604bc7b7817d02f2426c0779195008a477c22982ab05f102164f7801102c6237481288db010a3b940c3817b204e3dbc2b9913e802327bc91b89ef205223748128173228e1d0c2668ee5002229a479d80ef228604747d0806b1fde216c8aec4590395450e0778e351c72014c035801f1fde3f641288daf008a0134869c015002e477c18f821b08e20302008c9ef205223748128173099a38d471c88e12126004425786cf21a6047409781411f423dbc79d9027216a02242c8859302260e5407780bf017a143c3e185a30f36182c30881e7039e40b400d845723bd434e36784af099a16a4306902709e21ab43a187570eb640b47f7885f05561cf2400c45903a50046470909311c6445c4f7902911ba40940b99147099a434c810880100221b8c891850f0b56168c08e8fa10c1a409a891c64f094611da008d029099a236c46e902513de238484990d32042200449a80070022238c4908173228e1b5401884a30eb63fbc024823f04a207fc7ec4801899a15c42bc88011ede40b481e880d1e7605043119260a1a740a426688dd204a27bc46d817308ce24d4400915ca07b051c85a49efa05240ac3a2817382e63b944f784d5247627bc26a817322e127be81481731dca27bc46e9025099a38d471c912302c6061c0bd90271ede15cc097913f11b640f40298f3b003e434c7ec8fef005603bc022920504a6446a4f7c27913de3fba89fc8dd204a04bc81484cd20da003c08086af070240ac15f915509ea43e400b9142a24705cc77288dd204a40a42669153005613cc27a84ef00be409c8159021053215cc3578467126e26fc335871aa1a7007c7ec802b24a127be13f8fd91396448a0b9c8dd204a40a40b984ad09d2138c273902b2042409c4f7909a93eb04747d049ef81e2133420486e1136a239453492171e7523b60189214881320344fa8635205905ce84d902902e603c42668409010a23748128a691e7603bc71a8e3913de23b259ac2ab0e3923b62668a691e7603bc0b18e351c72014c0008003000e)))) (q (q (ReplayFast.packedGroup 6 0x37c23384e124f2480400488f70141448e2b5802b135a40ac03f8e351c72483c79d84990946255481080df0086441c96092c30a1e11c489152c389c219ac23e51238022134c00e807f1c6a38e44ab895b11f225fc8918f6f0102049c05052c18022134c03f84790c0612e42e385cd03921bc437d82faa5671af4951c6bb0f3548363ee921ca40b02f405f87c3065547d638184bf100e15c42d551678f820cc281ec081024e43fa576d02d13431db441987028ad73b9484d89a10ad6409426584a3204200442688ee5093201fc7d08fd9003e2bb407791f520561ae43b4903d22ce236c4c18053025e3dbc0449205210a02fc813850f08e2183437e88070b45459e00887690d723b9401284e322cd47d600886bf0946408401284e3093219ac240895d11a2255c8f280ef00223e847ec801f204a132c268807f241a014c0978f6f050e022441680bf256211c438291f50e012bb60088fa11fb2007c4d0856b204a132c77284a32042009427184d109323cec0a08aed0d721da481e805311b6459e83c84810cce426281ec7690d7209b48b391ef0556078c9594aeda042009427180110d7e2bb27d0c4d10cc20a441288479043e08643e18017008a03bc07a832c93433b9484d8499094615ac81284bb09723b94810802509c6004426892a31342481427890270a5e183423f895b132a177c0b1816d207a3dba4d0c499094626847ec801f0976132c7729021004a138c03f902b09ee19ac240895712ba4794468920d1f42014a906c0ef1fb20044268849900fe09b4416920d08e2459c3a1876d258605d2906c0c5017e0cac00a920ca54712ec81284cb2042126479d81410a2e2bb427890270a5e450c23f926992b2261a576d0251e76145c0a084cb20420044268849900fe40ac335848112ae4794534826d105a2bb4238846522ce1c148fac76d10892bb6268847915da195c33a49a189764084772807f002238d471c806b1fde47d44d084f71f4304bc7d0817f1edd268627180111c6a38e414891f5134249a22b5cee50ad6426a944d021204e4b1c297860b0c6e11fc816895b0fba25fc9608566a41714bc23f456b8946004426884990ad6180c23886bf050e4a8a79ec2910cc24884128821f04320cb41b780170089180e00884d100fe38d471c92a708f115ae7729021004a138c00884d100fe38d471c84b9259240ac27b866b221218cc24088332306171c4ab895d12b640b479d850f0a3623e4468897f0e9a1f7400e86a9047e482c06f80ed0ad614f479e860325120282964c4b920420044268807f1c6a38e48fa84f1204e14bc23f895b12fe4b1c962850f258211e42e680ef0cae197441380bf01161e6a963d021204e14bc00884d100fe172c2e388391066146c3f0902d0a721f7430b8d48a58b182c31b856725871f7481652c19e760044268807f0a1e11e42e3865d0c1618dc3f08331205a1f742b6809901362af295fd1e90f361af425f52bd850e1c0295dc69715094ae615f826aa56f25844c852b589a212fa93cc46700fe102426584e10cd612044ab890924f22582959d0db0e754ac62c9839702314a562689294a55f022c28652ad80320862955c6bf050e0992954c4cb030e05ec8138f6f025e450a953c4d10cae197423891e90b9a1bac25f52a58b221e6a951c7050b66423a950c2bf219d4a7e0bd903ca40301fc20484cb20da49e449a5123a402182c8918568a4f301fc20480110d5a0a1c154826704ca0e0400b805f02c605ec7b7812f020149d60b190fd824e43f2938c6b9052249e28b3c26d0d7e1c024f7c9910bbd274e24989d3092105ce277806280ff004471a8e3924ea01fc25189ef1dca49c40b949ef802201fc71a8e3913ab2754949909a93ab004471c8b41213501fe00892751fb238d471c89ef1dca00ac9388fef02e601fc81581b789ea459a0b9c02b008e01240db80f500be0adc12b407fa042138400f801109a201fc08e84990ea219ac122817300a6238c46d88e111a241e484986a90d4e11f43ee854b0a8a193c883852f205a11e481290270c6a16940c3857113a905ce270802b023a129c25484cb204a05540a591071e763dbc23e808112ae257448489bf01fe1c6c0b18172a45b238c46d88d120f21aa423e87dd0aa6152c297902d245a2932938c02b05524a7402f49efa042004493a8fd9003e27bc815909b09a21afc1439270a4eb0a2c93a49efa1360094271846700221afc03f811d050e19ac24f848112ae47944848053094e132c812815502963cec7b78081002627bc081529d805606dc0c2818125374654022529989a64a5e41986fca52b198423a52938ed213b435c803109a2128c47684730092124407a80ed218e448443282b30e792d0601884d1094623b423a84730092195c1268677168147d614891f4a5230db43e1832ca51f10940e9528d900e1bf2945c66108f14a260408f6ea50f232446392858fe621ba941c41b0ffe21ba940c6430ced49fe25984bb0e0149f6030803306ad49ee281853aa4f31da43805277921a12c203fc07f1dca09b40088e351c7249dc7ec82711fde1afc1548265002e078c02f81b9223609541785277802209b493ac4d10cc211e435f81df105a087410c836d03d549ce2bc8102a3eb1da412882f51b5e0bec157906f23e9499e2b985a4a0df03d483751438ae6450a03fc26d0022) (q (ReplayFast.packedGroup 6 0x1864297895b23e626547b785df029e058c85a508391ca014a4b5d2cf1dca13cc5769021005601fc7cf8e351c7225ac841808925c3006c0f192e100560aa4979c05f031606348ca92f186ae4bbe0799174a10701fc31d9021204e14bc7cf86191ede05740b28af514ca3fbe06c853e92d74b3c77284f3204e12cc297807f1f3e186427a902b097213544b5801f223e148c24c92e523e6255c7b791e50112053c0298115017e01cc2e685c704da01740218fef0c7a22c417a4aed80fe3e7c5769029a0524b8283ac6af20e940a69678ee519db00ac8414aed9e76408403f8aed02c201fc7cf92cf1dca13cc81390250c2615cc26584f52056145c2d2898320f24b9431d849f15b52bb679d92cf1dca13d481584f3204e12cc26a9021005601fc7cf86190a5e4bbc8148ced25ca2bb44ad84a7132a177c0b1807300be0aa47f74ceda042409c297902b08ea11cc32b851b0cea14e424f8cec95db01fc7cf80e325de40a49678ee509e6409c297861909ea40ac25d84b312d6007c24c92e512ae256c8f2897f00a615b4039826d0fba2bb47f752efa59e3b9427a902b09e6409c259896b003e133413f86af00a6236c83c92e508ea193c976c74522314ba63dc8664a5cb12648ed52e180e63fba7ecc4e5126925ae9678ee512d613bc0158e350946274a4b5cfd9259e3b94015807f1f3e38d471c902100e63fbc97292e9093225ac07980eb1e7a135427990270c3214bc8f98f6f0112006c0ee8357031a0ac402f51f3824215ec0b285df1322264c484895901fe002423f4f3d80c247cc031496b80fe3e7c0398fef1e7a25aa96dc36f06593cf69678ee50056486c9678ee500fe3e7c0398fef25d2094400c808d01ee0dbc141821692d740842338f3b1ede020403f8f9f026600749678ee525d2037c4b59025099615e428b86250b4a0284480c901131925ae7b7807f1f3e3cec099801d1e7a40a426692e100a623944b592daa5d7077c1458218a5d300ac9275197856e465a973c19103260d5a8f9c41d23e525ae9678ee509aa13cc27a9027205615ec357896aa5cb00ac83852e38a1614f2933c61324cd4b869678ee504f2458c7f752df8012028296dc4cf24424b3c772802b1c6a38e496f918d0cb647a425f92db0116486a96fc8df11f6236c8368f6f099e488403f8f9f1e76056c071808125ae0284813850f0b06171c2e68479097e18c43fa866110854b760a78089023114d629a850ca5b738d471c86c911d54b66106801aa5af05942bd80fea5ab00cc01a8356a4e3134493852d391d611e292dc4e124b547ae0c691eaa5a30a4410f52cf80fe01a47cf52cd81e6477a965c01704354b2601d8356a58f0204050522983be48a2292c4d3107214942e652af8d724212954c1e70c994a4e957879aa4e3198493852898cc24632924c26504d208b420b82c4a43f1ae490f522d8062012284dc8fd11c12d060158046881305b44e6407f8022102403f909b01de03d40768b41245a00ac26884730092095c116822b00be006c0bd9262a45b102494a8010a3b714bc9614b419c7238d403f909b01ea25540769107005610248159027002238e45a08049204214fc68d9123893e14bc676c66b19d9426e03f802b0812011a56cc37304ad01fe03f8ee493ab0a94132456b8ff20e6203fc409002238d471c84d108ea195c32e856b01de2e8c4ea8f3b00221344239929500fe40842718025093e426c81285290282140c56c8ae30a5e1f742a59027205a18d456d509ba042127c00884d100fe38d471c851b23d21e6c94488272211180e9498b408ad70044204929509a211d432e807f0ad6426c026804704aa005419580bc8ad7102479d856b204a132c84d807f1c6a38e4026804704aa005c8ef84430396492420c841d04da098a2b5c0110812134423a865d0cae11cc03f8e351c72146c8f4879b104e44242e58637205a42743ee88ed204e408429c852f093e33c2204c56b220e409c30190250996126471a8e390946102481080ef01ea3cec4aa81410a2e29ec8155107830e2e96279915294f714bc8a192692585255627a82c12236454a204c4a32042180c81284cb12aa3fbc2b5802b093201fc0088e351c72011411f8a7b1fb2007c13884091e7649648158d1b0ea21384335922d00a604bc7b7817b216a12e48a9440980fe102426581410a2e29a447090932552169430581cc94f700ac02284d10cc2092c129911b22a6017c0e581cd0976104422e88bd116a1bf2301c01109a625547f7856b00fe128c8109107224603bc02180f501da3cec8ed8fd904e2091430184710a42466c5d18b59174a29ec5d48691024e1f745d38f6f205a1bd42c492c58c6e172a8edc66124420cb48d3512392aa15ac015807f002238d471c80452246476c8c685230cba0314960c36d0655476e71c8e3500fe15ac4aa802b008a448c7ec823f09464084883801109a63fbc24c86030a1e146c29092b323b640ac3a8866b258625744ad88d112fe1aa496287dd039a07548168185030205ec22b8357012649e60f1801aa3b713d416084bf04ae16bc8ed460384e2408400884d300fe11e43018657097213d433a85cd20561bc437d8751240319ac61651238056092c129911b00be072c0e684110c6e11724aac56b2246409403f8e351c72483c79d8141005626b4815801d0932128c28b89552042) (ReplayFast.packedGroup 6 0x1cd603580771b723e7a2a0c7d70fa2270a06bc4b9097a161c15a815702aa45a4518919904d228dc15582970e6a035c0e984570b6a16142c188eb0692228c2a087e71385415606a801a8e6b28c451b82ab056a055c25e919904d20a5c2db815520aa228c39a91a6a3330c240f391e8a0ab066419683712249228e2c28589097200c482d912b0126035482a91e88e6b12e425e82b522d228c40ef826901ae16d451b85b711464aa451e8734914716142c191e921d60d242a081d31146270a51bd19f146d28c62c48587056a055c1e6d36926ee074a15ac5870b1212e41e682bf233e4e7415a919910664f5c9268a31146d4f763388496a33f12f425c8ceb8faa1f4c3a043cd8b1207341e6919f19d649329c3c7c3065d467e1e685830b12073425e826904ce0c240f382bd033a0d548f4882f0a42172276ed19f201201b476e519f80ee01ac7804fcb850209fc7e543cd8b1207341e680d7105e467a1e6d24d079a0752920d24103390b36069801a81af16242c182cd033a0d5406b80d3270e28da8cfc1d50b12160c228844708b206741aa80d701a6006c0ef8259052e28dc51893d699d716242c18451106e0fdc1fa85c9060a1f0c20c819d06aa035c069919f23d128c641787bf0b9128b620e841922a928ae5208a2b19d628b42a58a3099d7154c2a68cfa945729046758a2b0ac633c2520d3dd27be29042af8a46a7bf15942b08d48a7bb15242a7855114a10b361a7841d146d088e1668223217d4f6e01284e300b541563389054a783136430a84fe971b4f045c653d98daa2f729ebc4bd096a4f563b386fca7a71a3458a53d1927227429e7c69f0d12342a350c6870d3a1a845de53cd89ba3b529e5c49f094239229e4c4bd09724f1e3ea87d30e6d4f1630a8f0ea78738a46e68e231b5613142044d19897a09b413481e723d20a0413c8e14914712f425c88a311721cda51bd155231e0c248f447358e6a1ca445f49c3946e270c68c854d0a8e34a268ccd210ab235224e1c55d1386154c68c53c1a7824f0c350869317694f0e9e08bc30d3636029e0c69d0d461a5c5d94b8d971a4f0468186991a1d4f0634a869f1a092e365c88b930d222e3215ac5870b1212d425c82bf056a466492690f8a333073c9bb9198a77f1abc26d8934a27b217c89e53bd84f21d2c37053bb825e15e407f53b982c6074a9dbd0950b4940a681488daa76b15cc26c89608b9f009424045c98b9212d42e753b381ae033402353b18ff24da29d7c047009208b483f5129899a44a402953ad889a0bda9d5c189030646529d4c14b10954e9e29793a5804a11fa9d1c58f02fe1802929c57924a54e8635f8268a73f145c8a1539d88a207529cdc8db00a54e6626f852f23e54a6e0778443089a114c90291df010e4a6a9cbc17b22a54e5614282f0a72703cc18e80bca72304649c7c01904d14e360238049019a46529c5c08927130e3c08c538784b2006a4d6c4f522fd1c1e01589ac8dff1bfc25b8706a70b006c895823306ad1fde3fa87f7097d4e0e161818500c94e0626784bea6ff431485e8476a6fb231c46287b114794dee362922aa6f31fc44ed5377881e2ce20b9c03702e54dd63f58856a6e71e9c1b183b521dd4dc63de87f916720cf420b90cf06554dbe43c936d880210d29b5c3ff08690fae1f5910ea6d3041c1cc53678d721c0a9b2c7f310d545e62b99178a6c7160c27884bea6c3209c7cf532f88ce4cba9afc60f09fd458e3359162856b0aa436284f5135a0ad425f801702f649348aa51638d4e23444ae49cb9396458a9aec7f904d14d6e210886ea6b3189c3a984fea6af201c2e253558d5a201c3815353926a26ac37051bba37642d2992c58326494d4625e8700a69f052c2c485c6a69b12f42e3534b8c624982719c5271c654d262c48118a68f201c2e5526189e249829a2c12f0af21692258c4b12126168a9a1c14702fe42d2951c7070e021fd4951533982964ce29a0c47f1dca4cfe2a680a0a67b13cc0c38060a677450c2b98f6ea67305fc0e853378b8a1aee35e86bb266b1484999c51b0f354cc622c82faa65f496c3578962a65b14347cf532b90661712968c66125a14ca633e81fea64f25644b8532589e61802991c57912c14c8603a807e8b33166427f531f91ae1e6a98ec6470c86006c24a849309d6445298dc6310b954c6627590c6a62f13ac24953158b1e066a989c6c521094c4635c873ca5f71f0497d52b98d8a4ae2987c64f261b201c382530b8ff22ce2984c4a313a54c1e79e930583220182981c01501814c062c686c9097d4bfe2c6858b1f3d24de88b8936a5fb13cc030496392b2258a97dc21506554be6279819322a54bde276919c93a713bc01889d2a5eb203431485aca5df058c07f52e58b96171c3dd87f50f354b8604092d6a59f1ffc20d8868a377106408c502b82c640a64c085dea04f13cc0c79152a04b25fc4ad50218b2616447cfc6570cba1e6a7b7d093096127be48489ee9e7746ec0234ee58aaa150c23f4e398a5e33ba71ac95912151356251911e80ff01fc7cf92cf1dca1354277902895db00ac79e919525dd135603f8f9f09aa04cc79d81211ede02249678ee5005638d471c92e092d7148c8c680bf01861f04079832a89ab135403f90291f3d13565769021259e3b9403f8f9f09aa12e427984f5204e40ac4b584a70996409488f849925ca))) (q (ReplayFast.packedGroup 6 0x98a816c58f02920452811c6bf0716099a7fbc49f27493e9e30c852f09be177a777c1631c8b0a6402d49d393a640b2721c37d0fc5274e4e9806d1ddd274e72284991c8612744e990229c8b01b477780771fee1c1c81884db005601d47d3933d205e131c7228e430c2a1d3c27f896d20f2526c1549418a93700ac7228e43008a012407a80ed09463cf481184f309ea40bc8ed9030a93308fc0ff549789d612faa4ac4b900c1524e055801aa5c316c425f411f823e4b82986c5a90d5a4c32a48c6c504cd523e08f92c6a91b1ed43f0548b801607fa8cec51b0b5e4672a44c4670ae6137c49a53438b1e4d0a899c661052244caa43c6bf04c94a2e268928aa49b128c239411182224932a42c025093e4cbaa41c5030a713f662b98fd8a903127492d547f8d5e1d1436f547d837a117a39fc4070fe20e1c4f188568e731cfc25d8738a7ef183c9df898327ed51e60448112a417137c905537b89a219929b7c0d101ed3d5e4368933082a0fd24a8c2ab26f51fae3f5895126dd206e3f7881a8f4b1e94a3c4f519eae3d42a3dc7c301724b6aa3cc6d90fde0eb440c4859880e2162a3bc3650f3e0e8c3f7843512a3254440c547580da3b4aa39c7a3062951c61b5946f8f7a0caa457c8af06ee43a2a36c0b501ed51ae05a815aa8d3055ca2d546784a20862a32c7b10fc1518e20f886c9f9711947e554618f662e8a9d5d3ab0089517e8348200a8bb18cc0e7545b906e172aa2cc36d0f82084c19748598fe2175c42c54578f6e515a1b8c3710659515e1b887e6a8ab0dc43db832aa2d745ac47054538eda514641a8702a89f20fc381544d899a014a9d9c41d008e01249d98f3b01e608b41ab544b8f6a2e8aa24c86303121812a23cbad21520132474c16d21fe23a49ed54458462095aa21c37906ad51060bd9236a87f0c6c1298216a71316249c4543d907a1e6aa1bc58902a250daa1dc357232e0e2c131538b829a4e2aa1ccba303a950de1c78116a86b22cc0ea543386de0ca2a18c39504c54ed626193b4a85f009492d542d8986188427f542b8a2e15a2a14d1b70b51509e13d8052996f221465b5425802e2e2c2495423909e35d2a10c0310925507e3218674a83b09eca0dc31117b550660158255049a446c02f5145889a4512a0bc17d0395505604681790229504e1b68328a8230c8410b540f8512432a8dac14d236950360a9845107ed502e12581dd042d502604380eb0181501e14a86bf27e9501632f86590f35500e228844d0eed4d4625a935086330d7c18c5401902e1abc89453ff87ca211a9fec38f04cd4fee14583c8a7f304f430993f78ae613248f653f583be0e3c13446e989a612f437485cca7e7195c32e91e90b894fc60ef8262a7df036429d53ed81a244729f5c0910a194fa69db8052a7cf1eec29453e5906a1bfa224c449049e0bea995c5830c624caa9f1c583211d3cb603a8f2ca59300640468a2d033500e601c92c8a7c3077c10e53cf806e13bc248445f86ea117a9e1c0d10a794ee69658044a6074c0c0225387899e11e298bc4e3274944960ac80c49f9716ec3dd88409a3314f498b853a86d31f241b480c706712fae056801a951f0edc1de83ab18a52a365468b9315160e745474b93951a0e841d38bd0971f4f3c5c98685171d2f8e6018bff0d2230125e7c081003a040c87b8052951b2a345e783b317c52f8618383051f9528de0ab83f4946328c45fc8be1073a2faa518ca3117c60ea45e84a3187460ed45e747c5a3c21cf2372c0cd03391b7605c9386879b033c065801a856b1b7425486e4802300442c28589096a03bc07680930f8a11e4239803f2436006c0f382b5106620bc33242b5a33e28c400885870b12172415a83cd03862324892876721f11f162c48585002203bc076809301ea4ee45188587097216cc29093e1118622fc0de845126ee1d9c8a98011277228dc3e28a31056a162407785830ae24f0c68c8edca7c31f4c430919927bf477c00d53c39dba4f649e18dd2a7b301ac03b8dbca7af055429180c2a7731e1c1838a37057e0aac45140c9819242fa9b4c2b9057a0d5a8cfc15722d320dc2e44fcb82ae114441b83f29c3f09145d94a3194622e8c00848a39146387a518c7b50f6616da3e2c2b90e6b0af483745b7896a11e22a0c90d12e50f368f0937711850ad622c876b1191035e12283110405004606b877f0972161c15a91690b6e16142a080110e6a4f5a008c2b502ae16dc25c84bd0b12161c0aa91690a823f2c16380d70b6a15c40089221052d00461638edd079a09a40ef806b00ee00442668ea11d163b1c18889cd14621f149dc4fcb858e12d41368eeb117309e476e45418b12161c15a8157079a12d425c84bd22d216dc45c854104da099c1558eeb1f963b72775c76726cd22e691080d68a83035c3c184b9097a16242c382b502ae05548b485b70b6a16142c1854111720aac3b5871d0e7608c4476867897b301b477548b99dba0a5c8768a3111722f640368ec106223b4a5ecc07f17a70c447e748b9852e1f140e9910b06522f4a3e2c45706521f145f08bd911724f62518c7c10f6628c45e9cbd717a615645064a319462026c6098563181928c68648a148a831e1c3bf8f9f27ad035e25c8587056a45a42db85b50b0a28c451b82ab0a82035c9eb919f1f3e387e70f806d1b51467e2c285870e69228e03580771b71) (q (ReplayFast.packedGroup 6 0x3bc86655c9a0de03c2ae3c28f05f50d860a28360ab8b0a1417b55c38566218439c55c185060bcaa53c26d294d56fe01b8490a1e7203487955bd8f961f3438c55bb8b1205442e5551186425442431c863118d2626135918f131154d6a9a95b98a721e1428195452812054c1955595824e56549cd55b79a8e072466355b58c3254f2ad6c4b3097213cc90395ad0b9956ce25e850d0d8156c68f2896f278156be01594d912a956b641b863ca2d305648b4550f8296543aad5c1550b9156a6a3880c4a9f7052c2c494faab4f05044069128a9d3137ca7455a583c2006aad1c3050181568609981211e8a063c790559f847219eaacec5890235563e00484808b03136cac74083810602042c04fdf84e23f7aacdc6c904c956661b58356ab2f0c74062559589ca53a2ac9c6330b062712ac8c02b00bd563e357871aab1b46cc27f558b9ff619ac80955898fae1f4c303558785824e0c27a830506d649f2ac2c277102e0ad2ac1c20f0189560633586a6aaff05eca1b557d82a60c84062557b902e04c42d454a9829252a29afc4d926bd55e644f90d0aaef25c49e05575a8f60cb43de85c8aae720dc46454d981ea5362ab8c22d04ad55be27f956da3660ad2ab5c41108b955a62158fbca5af242496b5567803202f2ab2c6af09c224d2ab1c6af09c22582ab0c8bd08c14d4e13b881726a525a620a886c8b0316044b4555fa5521e6aaaec673092d50ee043943aaab70784326531b8b064c6aaacc6af0dc1555e31885c4aaab0a7483d555390922302aa8c4f50fa61f5415f86c50e8148960799224a74f15e49d3551daa3a13fa529ca531b02154c6a6554fa22e0ad2aa6c08d0035552e26b84d91ff955261a08256aa8f07b4009554581d6021c05f554381e60c74892554184a6092c1ab553f829a0462a9ec52f2a2954ee005920aaa7303341ab552d83be54b2a9bc01b010e465aa9ac0eb010e0372a99d41f1a1154c60ef952f80c612ec279801b04d6017c086c0d3021954b61449410aa570a248ad551784a6545aa94c019042d4f8614493e0a9fb13bca7e552784ee4732a92d115003554862bc9520a6a71abc3a59352a42b0e0490a5523801a0292a90c1250b49212e066808d1095546e7f38fe31ec23e14a8d8f2eaa3f260c9fc551983be5462a8ed3a712d9546e3579276aa330e3c1448262aa2f0c7c10b551582ca15ec2ef52778af649dc08f5513909e337aa88c089029a02f2a87c589022d53162c794c4aa1b0e3c1fa52e5a5ca12fa9d9c38f032d043620c810d032d45fe0159153276645fa96ec58925b9542e09c813f1e515426015912aaa0f04e40a28fb4aa0b4254029530580664c12a81c579025e16a2a80c44d07ed53fe25a84bd0e0553f63ea87d7006e125aa7dc17b022d1ba626986ff0dd21c12a7cc4db0ea618ac27f54f78562061402f54f581de45d2a79c293107e1bfa95ec6bf25790b36166817305620ab48b784ef005650048ba912b01e62bb4a3e94f18faa125a166c25502e60ac4156916f09de1c1c015912b28fa125c3ea8b8b059953be149944ea57f134c95f52678276499aa76c4d30dfa12f42e254bd896652f2a75c4db0e9e13faa74c57b1269539e2d494e58af215cc7bb530789e600ac98354e38af604060b28100a9c31afc1548266a9bf1afc15493fca9bb0c2c18381189f0f034c06680bc9e9b3e1c0978f4c9e7b01840c58f3c81fb040c07e857b02ed536e279818f00c145ae029916b078547260a5817b2392212aa6cc2530089535e044814d0642030aa6ac02b22d917ee13485fb04c9534e10e93710e0952ae35f94aaa9a3006408953e186424f82a67c4b5299b12f438254cb8fba15baa64c63903a1531e2798066a98b022408d54c3896612ec38254c18f820caa93ed11b24f9521693f8060a8fb1f5c06c8356a8ef134c41f8157221151264c7896c859b00ac1669194a80303ac8ba53bf819a03da9dec4e129091fae43c87ea86c30a04a0040d78042035a111c36104454c763c5931c821712f408551f389be47ca7abd0e11ead4b264459476832b4b240ca4b93899a4ef2547ca8f172510262bd8408979f049c5e753a7898a4efa9acc4db26b10a7e3a5829e939f1f5c4e74b8f8c6a5122350c4e3274d19063508b8e802318dc008446b88d619024b2c46b12c9408e1469022a8e7104ca3e435f86be51ca2e7c4e30b9d0c663d18318a7eb0a249fa53dd89da4f728cfc637233d4dc61eb9370a6f3101c9bc538389ea4e0a534c4cb14d111a60bf8468a4bf04ac92f547187c251c29fdc6bf27f54aa636392a88dbb0dbc36e43eb8f7a0faaa5fc0d1233544563eb9114a1af1ecc86b54bd89761c0a191c79b06460872a5dc2a720dd513e269944ea973113417d54b780da01faa5ac5890296172aa59c1bf275152c641f9086a95f1afc38154ad8ae6177aa55c38f271e044a0bcc089206211340a3938b071e0a1425e947904d20fbc1338179002e0c749c254a9871e51e2a53c2ab05ed505e8b680ef028e279c4d39416a94b0aac9fe54a381de27a2871d0e30e6d52860be844303a1527e3219058a93b0c0c17e801d02820292a4dc583274b18cc2e351a9a352237a8abc14f22ad4cf62c38f9ea10f16240a885cca063052484349e7a062011c4f38048a06300bc016906f232a01321e8c3d107b6072a816c17f205940be142838b054e) (ReplayFast.packedGroup 6 0x4cc02f8163248e014c7b988e1031a062c48b9195036a0114ad0967105261db403f842d207559be70782a92cde3ee4015806309e63edc335805f26121c1cb52852f2d3f00ac02f828729c2568460c84192d4159be70782a92d3e129cb375631a09618f43ee862f149a58c46b456a59a3619ec022833f277d59be015805f1e761264335816300c613cca8d966f1e895a7e00f969ead47193c23c569f8cd600ac03184f300be1c1cb4f8f471e8a0a1ca7096890a5e568420c8b8b18325a8606c9194ad3f00ac02f8f3b093219ac099805311b641e4961852f2cdf00ac02f8f3b00c613cc3839047050e5a2407195a11716010c50b51db893e476aa39c02b00be063403184bb050e4ff417a82f10eda51cab09c4a72a3714bc7d389152585268625d84b31341383e9848e0f04fe546c3a484c504da4c24015870719da0aa425d84f300be099c20c938d0932584aa8dc26d0e0e3f74266828108ce138467682a900fe12ec27993fd2a355686022966f05e1383e984802b2b42383c2628745261200ac154806309e65a6498487072d3b1274b09c0751f12584cabbc9592aed5a6603a8f829c1f1d143578f851e5e3f74266801d0266014c88c88e311b6193c4df90790e8a1abc23384e10cd6559438d87190532018c25984f308ea3f8c24c8e0eab031274ac055a18caa1d14ad0823f0d5e00ac1549698ad3724244c88fa6ad33007c26686df135e24740ff81d72a5d568601580490932128c3a286550552018c02f84f32b421314ae989ab135e445c83c899d12ea53ac03a969927823eb2b4cc66b2586152c35255a1893219543a286af003e133436f89ab136a41e447280532b423edc8ed8fa8ab4304ccad091db1e7d5a5e327850f270d5a5626785caad2719545ae56918f26210a976c65525d904d601081350622027ab47c52f1a8d5a36068853eac9f0c44100545f827e0c44a2f8052824714bc0b295150af6048c4c8899312122564b2780fead1713cc676568985524aaa6acc84f1ab15a1e33587dd0e9a361a900c74f24015a1647e891ead0703dc0225681a8b20fc2b3fd43300992d766148b5d0d1a30aab3ec1271ee159ee30c9398ac273e0c7c491db1f154e561549394ac171d84b05540182f6584a872c78521c93c8e22c863703a93c7678e812d028a3c8a978d40125e159e63a787611f9159de48283f0ac2f0a4cb3b547388be011271fc2930eda585a707c5d925850dd613682670832584491582f505e201141ba80cd032e0d5c9fe94730eda383c13d8e3ea3cf33b415491e6acef1db4b155675acae3822addc83f2b7559ce17a82f1089e1dba976c27f0d5e4bb2a1ed02327192c2e415943c909705444254ad195a22c2c43c8b0ca1ab1e2486a56718056017c17c966f819a59b61ba80f6acd7442c0e5566995c22b7c3428ae2ac8f591c75b81391dcd599e28e808b017d2e463208d0f1a121a345c85665825e3aa2b31d1e500a54ab612492acacc34c5408c565f87ce0302b2ec62b2995488e12881df244657daafec07d2711472e0f986aa849f09448e5821f249e0c34afe4249849e09241ab565b82fa0e34a875431854e50c28a0c5a52776143c8a0565983ae232ab2bc27b00fd53ce0ab844d052620fc1fb94f328b252e2b2ac351067e03dab29c06d00d23ca2b28c0751d6d593e004920aac9b04cc09f8eb0a6bb01b40348fb8a34301d475d483d8b12055c1c78a37023220ac41e80190122468413445fba6ba17ea949c55d0ab2308a558c3b515611f963f288af03a9149626985250b9a209c949564b850e1c0a9d2c58302aa4e92b23c13b028a3ac2a82c1452a0a591ab24c153089a0752b23c81122f14f9614993e4abeb12f42e6529b81de57d494d5645902216b2b21c0892c83051c05e531f83ce033498f563f87ae030ab1ec2a7204558ee07880eb248558e641f84d30e0958de0978f78ac6b20fc37452cd80924b3402651b3aab246cca7c563380ea01b4758550baa1601fab10c2af2c41568e18595a2ab5b0564ad6563186fa4efab17c13300a558b60a690b4ac57113c17d5629860a0c2410b5627ac4a011407980eb007e0d5c0f182a523de099411e86c70ce95896153843d05e142663629098ac470944a96562185660d5ab0cc2a92c314e260a89388ac370a14b0d5599860a5662b0fc2ab22a9473e15591ceac3b41e446d561ba71612f49fe561985060bd2b0bc44f05ed585617884590edd554e3bf87890fa6554ab09c14903955846183830904d5583e0a2812d1ee94a1e943937d147a1e04437560d823a44a2aacc80f2ab144c62269130ac17186c27f49cb9396113415482f0abf70a14afd5609901a5562179c2ab050a0bcab03c28523dd553eaa788e2ac0b005c02352db8f824b6ab01d0930b5558060188494abff1d0c8a855fd81be029aafdc2a505e157e632795f783be0a0ca3355f5934e493aaf9cea1024e3a2aaf8c27f05023b0aab3c3212acd57be00c80c2aacf559ca0855ed82aa42daaf5c62b0eba13faaf4c97709fd55663a39558abcf193c91455e5827e014aae3c44d2b8d578e3e887d3118d5786895906eabbf05fc0a4838f23215776aee81d4ab8b0aacae255dd819a0742aedc6372bb317240ea944b1191575e29794acabab1abc3a486e0aba71abc3a486deaba3193c37155cf89661802ae6c6670b9d572e0b193daa19b))))) (q (q (q (ReplayFast.packedGroup 6 0x6343168aed036a1c1c7dd9049119a3dec491c49f2cf52336466818c86eb0dd408f418d83020632166c57b13de43f20c6c1b50e0e06347f380751f1506360da818d0e0e0b34b458fc28a8313cc9f142cd80ea1c1cb459048831b06d4383818d1e5a3d220c6c4df005606d438382cd1f76131c24e818d04da09fc13d8fc705523e9435f805f27fa38fc0b18f5b1f9215ec87e85412c15063638381b5059a3eec263818c922f05045349095273d0c4e149802b2b7618f44d0961704aa3cf20c6c1b50e0e00ac00f82a900be54bc0b181d7248e3d6c0c6818b232a51ccad08fc7050a1954a2f8fa4859b1c1c16684c7099a132c82690430c32127c29791f31ef60c4c136827b29be01fa189c61901c617440158ced05520a1cb50805e859b01d4099802b0e0e0b34136827f04f6413403f83cf0552537c1c0805f1ef6538c0b1857b2d350b36099801f00a61c1c46d906d023e3dec46f88fb20f200ac154805f031a062c9c6919509325684071920b050a002409a807e836b54240da420189c2213c30b852f0bc506d60da862d06262bb416682011f5a01d481a43cf850e5382100c1b50c5a0c4c57682cd00561c1c7d98201098e01d47c18f530e9e128430a93c112de25b48f28ced055254bc02f8b8b02c6187c7ce8fc10c763eac09783ce8c3f04b48f34201836a18b4189802b1f662bb416687071f523dcc30f812102ca007c30c8ced055254bc25c84bb00be00645c58fef040218ec81984cb079e236c4c1805323ce539c933826d04fe01fc403850f04ce40dca61850d07223e7a1e7c57b09ca260400785e10e261c546254201859a2bb401582a900be3fbca9781d7003233b425d84b909663ea430c801f0242148c8c68fc10a1a193c03f827b0402014c2669037050e3e7c1e782668403059447188db11c22484836891703fe0804a71823f073a45f48ba48cd80563eba316caed059a00aca7b94f5241e465412a929d2a690f3e4d087f90c7a1712189c1b515da3ecc623866b079e3e247ac8fb7003e131c3a7849d062618b47df94eb0af204bc4b7897512da47944c288d120f2014c2d281750a8a4b0a189c1b515da3ecc0158c47079e3edc2638f89003e37d46f98f59231a193c67682a92a5e078c7e0805f03ae3e8c0b1812d04f60c4c8f3446b8d4e248c4d443cf80ea06d45768fb30056311c33582cd0e0e3f8c7bb849f024233b4154952f09762e2c235863b207e189467b8b0502ba0a141339627079e010c66681b1149911ae1668aed00560aa402f8fef02c61c1ca978b8b03ae078c676801f1cba39843358523231a3f04327807f04f60c4c8f384cd208e0a1c32e89a11832303c3f0863d0a8615146114313893e19ac47188db124241b483c81ff04024b0c92d823f048e0904189852d0a62002497880ff07f212bc2bf88cd08d626da576c4f3260a4c1c19e8aec988f3ecc01581b5059a1c1c2e882a92a5e017c5c581631fde3cecb31866b09c2119c7aa91db0a5e15ec4ab895b188e26542f287110e2a213c6a789611f7a13343b68fb89e770b342e8802b0552017c7f781630e0e54bc5c5801919da19ac900863b1e75480688f8fc1093225ac08e807500fe3f1446d92012c26479a900d2011ec1479e00f94269f8b41e48ed4fc18a4656b27d9c02b036a3ebe044801b00560aa40f192f29e7718642978d44836b06040da4e0f8cd6138435786550dbe26ac4d7911720f226744ba92c30d4a29462a584fe8e1711f438593c083034c2401594f70e0e0aa402f9419030205ec022906f03c6006c11e80930f2e19d24ccc7dd1ad924463b692bc86eb54544888998836b0dd40da861f26125a6230fd3091fb906d61ba802b0e0e11ec0da84c70552018c279874f2d3906d62708375036a09b4707802b1f0a0aa4031805f09e63cecad0951b1fc6126412a824d00fe18648f581231ec10dd60da826d1c1e00ac383827b1f820dd4154806302e612ec27980751f5e3e747d682671c7e20b49418fb30c7a1f843ee861b28450dd6136802b00fe33b4154923923ce12ec279805f1f5240dc79f81e3206a50f471f882d06ea40ec31e8a3d00861f7430f80e314a13f060da8e0f2c620aa4015806309e612ec02f84c708f609ec136870700ea5684b528fc1105a28f433595771f4638fc31e8fc50fba18ac6b44fc1aaee3f02b18c1b504f6383c03f82a92a3700ac03184f300be19ac23d826d0e0e5684b528f3b04aa0934021849923d6546c7dc8fb71c7e408c2978fbd215251f43ee8d50aa3719aca8d8f45208e038c71f9630aa37058c335951b1c7e18f430c852f149a47cc0718f20aa373de4900c57b2a3506d60da84c72612383c01592010552018c02f84b309e6058c3a780751e4e3ebc7d692471ea606340c5938d232a126402295a101be59c49e086f30eda25c423c8fb312fa143cb2e52019c1e06d415480750056018c279805f26121c1cb5296631f8200ac02f8f3b0cd6018c25d82872d3e5684900882d04aa010c3b687e3142e154c6175663898e55de24e874f2aee476a0dad309005606d47c28f2f1fba007409982a900c6017c27981631e763f8c24c91db2a36255c2539662836b4c2470782a92cde40dc015806309e64c2481a8f3f1f52017c00f80e30c3206d42659033050e5a8679d95a11342010c31e8a14836b00ac03184f3206a3ea430c8f3f01c6) (q (ReplayFast.packedGroup 6 0x19ac35784e10e354c562bc860d260f05b44f0530582a60a5a53dc49f14f54bce00a8048a5bb107437252cb82824bb27f5c27104f23faa962d29d21724ae694e92c499c3338485c929d2571338643d888310ea3382962c88f1b254a7644a887f25394ae643d887319b94a764458d90a4c321cc43e8cd298532b640264bff98522ffc3458c2a9bcf0b94ab847318b12053c2e346498e6208e432445938b26379a7d3c1f1094600c498e8fc88a4b47a42924915a41624547d3496b8112053c291896b1f7f3efc843523b90664b1291cc47508e61efc87a473b89e21d0439d885f0ef11af635e84bb006249347d285030921483e2c79496a4031aec9c051ad89d6461e0188493293e01228bec5232749451e35f90f58d8e1992869c6af09921d2ca9350bf82fe4ea24a1c6351285420e8d68f9c9dd720d47754fc983e2451c9264fc78996540a7e1c4d326553f0601594c68c9708d432586789f7f0564044963f25b93ece29195ec9f63279c077925104a2434a7d7c1df2a6d2786273852f13c24c5a7d6d5b90a7d3eae3da85030a5139fe068848725c619e401f8ac1846a006a547c12d027e39fa546ca8d151e2b04556839f155d2b061d883a515812f265e48fab19a2220c6ba4fab910222646714bc9912a224c43d8cd4819f0c8410e40cd819a033c0304b6997922d6c1658b6897930b3c1698bc881a7034c08280b124c53e967cf81f09f47160c93090f512a53e7626793629f17018c20e80609f134b2c0254f838fe20e1a7adc6610431372610c836d2a82477caa64dbf89a620cc775450b8a1603540494da38f6a1f8a2ccc59900da368c6ccc2831c19365e18483070506098a2cccdc504fe36743ac865500da3d6c6cb8dfb1b66119c26b8dc90b3244646df81271e5a36626e4c6af1c7e37227adc06d1b3a0c2c18293d71b7e007c6e2827f098a03bc7ac8e7b1eb602f27b1c03709de124a6e2d5091ec601b46e24f639c1e3d4a7adc50f023a36642bc80530c424eda7acc305061603bcb204f53aa12228a79ec4f1230d3cee1888b789e5b052c6f04e7d8d72134c9b14e7b81de568a72ac26d1ca939e635f96109cef0c2418392b890df21bc45f4e75807a006a72bc8350df9384614a8e109cab0c2418393a09b530d1c1a28309060e098c13486c5058936766d480791b39393e1da83a318a936768958da9005601c46ce4da99b5201b47274e51895e16aa6d4c1811b51393e03a8d9c9c830084b274e3f86120c1cb0f4e3d8a46568a1a4c34506920c1c1858113262a5372718c2911c19384618483050cc20872707c309060e0a1c9d04e0d84a258a2700cad707522b026d4d5091b5137ee018912a9bc31624a6e4da99b5201bc6f04df5806e13bcadf94252a4937ce327923b0b89379e04483932a7d377626682812ab1192632486769bab00040294d959a36507c5c582188217197408583972659354e2688159107e447c291918d254e352e25c85cc9a93130c9da896f26bd33de1b7957499db063c0334ccd899e48849c3864f0cb61b6c8f493568b33050400e84c714d244a446d91e5126a25bc2cc48cd898e2332625c44f2ae5311e26995ba97e7130c9ac4bcb8b0a4cf2576c5832aad29361c783f093df132c82049cba3d2133c31885c5118a146c42e879a936f1afc95a49a98c7e3082466c6212bd229a2429c18f29891f1e044953e8e0f420c4da462d8992582230ed25b21f61b7a2f0c143102e16b20dac7dd0a5e35220c0c18104a206d414189ca86274accb1c41b5830200ac1549530831b0074b17418180561c1c0c094fd031a384472a8e6f093a135c26381b51bf6441c73b852f0c2a0aa402f816302f637742bd85df132226548f289730c3e582c9e08e411cfa1d6471f8e7a836b06040c6870700ea39ba0c6c055030253f4015818d220e06d43838967098e0c4c7008e4f0e9e128430a93c112de25b48f2910313020aa402f816302f637542bd861f0bc238c44278e571c7e394413f86552ba50c4e02a818129fa00ac0c69107036a131c1898e0d0cd61d3c24e82a900be05ec30e827f04f639d471e844d1c7e4e5473c823f29f21f744ba88d10d5118766ed849d0e9e131c30e94eb29f2182c73c84592bc61db47078e748c3b19ac6ca819f0fa21f1c3ea82c712de25b48f290790c3e496c71e8029004e11341428bf3185e2f2c1b287dd217d0c4e02a818129fa06348839663036b067c3e987d10faa1f5c1638e4d1cc619ac2978d511aa601ec3ef87dd10a623d4738894f08b210e4662418d831a0604a7e81b500ea379a0dac1b5031a060467684f300ea37da0dad663031b06040c6968b1cc506360c094fd1c9a19ac0c08def0ba200ac1a783550faa0aa402f8197031a0f3c143838f020e59d403f813915350636704878b0efe1f543eb86651cce19542978d4a830300ac895818d0c5a06020c6c313031a06d4383930900ea3ec2189c18d036a1c1c9849038831b06343168aed036a1c1c30e84c1098e13342658fbb20924134821849f0a5e18648f98f7b01120c4c0a7896a8c3b06343168aed036a1c1c4d4861d00ea3f0a30ec9a9031a18b40da8707119a26dc7c58f63093a18749cc49b7919a26a4383847b031a2bb44b3862d036a126c29780751eb60aa42bd861500561c1c02f81630bbe26444ca91e512e6187c9e08fa52cf21d6471f8fc69353) (ReplayFast.packedGroup 6 0x2a6a586c36f286602aca2a94c1022a08bc4018a6305da0b9c8fd943303c6524a22fcb0d0cfe1a6422f4b0d98722a7c1d78be895572d6c34c8c2294db2c5c3418a84878329b41d683c114ea1a645644a6d94da0eac5438699164129b6656868317052996b308112900708d44014a63976641746c094e31af50456207836f022a0cac3bf94332b32078c1b78aaa900708eca4945d383c600d4a97445f95022d7c1e08bbe822b0dbc207811508b6077c141845f21aa0a94acd445f86de103c08a845b1006174c22f8a6504262c3453688bd14c658640cd4a63881e045422f8b0d14da22f41b781df08b6200c1418ed314ca084c3188a631b62379601f94929b631f443ea864115064f4c58d4b0d86de103c08a845b03be0a0c7698aab860a477ca494a6da8f64a2ca3d840f022a0dbc22d88030ba6044453687d30fa2077c1418ed3064e117c42488bf05ce0604915819b09764522536d2070406452491582a903352996afb845a9007443c3e095f68ba7200c1b7840f022a116c0ef8283054a3b4cacd85d326ed200e1b7840f022a116c22f959921aa1dfc9bb832d221e455c85a8283097a163c86582e70552298c40188b529fe29946f880691b81299653680691bf229946f24a6d9b8e36c4532c281102e2a82401ca630fa61f5c1e1880294c7298c71d81391be1298e09d81451bc9200e6fb80691b85174e1a98327060a42d440185910ba6524c3cd821504764aa208ac0ef0229174e25e9493046e432a260c05116610f0e1e184c115ea176c58644c18bae175458043c394ca298c2e98a6c822b070c0de81c906de103c0ef838128f61094186832d19ee437c3bf87810f8256649bb8f8d04da083c145828304b63fd486084c1096a045400a823d0cce11dc1e18941a832384a1e1c4991dba128c1e18145102e45ac5438aab003a0b3c87643c3a6420f0c8b58941003a41e47a085cf1d194c8609f8f4300da3a32860c36f065a1dfc3c0878528f60c149694ff5806a017a7f6c4870a793e36207836f065a1e043bf93770f82077c6e4c3051b912a5e54b8aa10b362a4a769c36f065a1f04a334925a5b25302117c22f21810a8e20182cb05460e1c49d89249c2b1314a8e4e1380fe4c847c68e13220e51d2709ce1300fe131ca528ee909463fb403695772a2a3b4a709c07f28ea3ba49908f8d098e385470993091fe23fb4abb8ff4a94b00aca5b8ed2a35b46b4a5252f589924bd28eec579099647747e3551b8c4620347e35179901a45e2a8ac1b71fe9510e3ee8d8685831f8484e87b10df9033627a802b0582011c0248f8b019a510aa81c9330e7153deb2c826aa9d30aaca48534d8ff24dc442152d7841e2072860c22b0035046e7f791150a72142408d47fb8ff6219a855c52f0c2e159a846c22d05891b1e0ef922b0506566c25b86c711d64b4c3cd87c304390c06180830311a53e0685582a0922b13d48464203896e4d320fec6bf04cd0016101800503f9048e26f812282cb18642bd8165093e137ca9e89151322002496b4a3f8caa3e022f8c781218106c62f88fee834706c40d14a0994ba28fc2a28a488363069c0d88a08a9cf4df417c54e38d122ed280fc4c9203d2ecea7194e7176619fc5dd54e78d321a346bc54e38d3e1a143488bb0a6a3445400d848d01b614fa80dc51f0a4e4a8a7cdd2ff26a13b867708f9b203540360c181892a81400e35c84f125693b86770900d2612400a9e8c4d12499407e2b9913d2a3d403680693d1098e4964abb901ea1e305b41664f9ba1e23e6aa70d269273d537e3608f9ca1e3441c770d0f11dc13e6e7cd80752019537613594c78032046a9e8c06d1dc1418e1619062a6db1fbc40c881fa7a2276a40ec36d28dd1dee40e877b103d4a16182836d06ad10ee20f9284886f0fa41079454866710ec1998436a1b30d6c86c936ca98b220c6bb4c53877e0eb462954ab872e262260fc8a910d92cde43f888317852cce2e8905296632cc460b8b330bb6309a598cc1f1662174c59b4c1f8baa175c60f4c57873e0ee41d88c56a53b338485c929d19bd529601884a311da0124863949f2c01525e32b92be9f4b13447d2517d899e45f2a4ac4a30062012a670c84d19c1498643f926092d7133c4b5523b89a648ea48bc4cb122d51ce1429624a87b119ca74542b898a57529afc4c326bd4f9614694aa88930a3c22452678996499a964c3fb25910a7e274829ea37702248dd4f83880e3e0a984d50926114e563b693e4a71b0624ac952e38d8a4e328cec0d92729035606a92e29bd736746f54e659b8a39922dcc5b923394fde26193f6a24300e4890532f89c24cba7f9c7fb097d2f665ec807e93e7130c31089f297b32f6403b81811fe5509e3df8528a53f00ac0bd9495253d27a62c4852322ae460c0df89e8a8471834a1545818e92160289ec4672ac9449e278913c9fe300ac89389549dd301fca0c8ff1030201b4774541980ee01fa4fac1f108ee12cc4fa53fd811623aa9d0c4f5274124de357893720e94f8e3cb866484e709cc0ff50e38e6e438c8eb442f885e274a5c9c6af17254ede3cb87830a514ea684e948d08f14e860db86c5057e005c25f8065022245529ccc729213d4e562f8927aa71b0a14a524fdf84f23f7a1e4c28907914d6607781530395425e0a0909714d14d5e3ee849f1a1d4cf60a291e6a65b50bc92a932b8e8a))) (q (ReplayFast.packedGroup 6 0x298453c8e3b0b36016478342c986de19dc5c5878329260cb2151c36f28f6045434b8ca9069e080c349822914ea2b7c1138447064e12d425b848d059200fc15142c986de51ec08a869719520d3c1018693045229d456f8227088e0c9c25a84b7091a32ac97d803f14ee0eb45518a910592384a246c30509321a6c4e087c1124a436c321848c888f0dbc12b803d040e006a193cadf0d2629d41018ca908260d3c655822728f60c141938add0b92111c34d88b5054600fc02f8489090e29c45438a6114f222242cd805903523c348968eb6890f1a645898aa514ce2bac2cd8059090d12265788b2115521a8c542859b090f0b3c76c4485890a29b45884485890a29fc33f8a80890b1a3434c8b0e888f111c01f836f0f820cb4a60820d2925111ea3d8472864f1a4c53a8203195651ec1b783270f825304244832c864f080c3498a7505c232ac113811506de0c9c19587830cee19e45d890f8864f080c3498a75171a0b84654841319561a5c1b78327065a2ed43c186770cf213b4243873d097a182407b81c9088e414c45a43278d2608a4654834f19561a5ca3d803f064e0c14a4995a50c962e2c73f84850d1d2b7e1b7946f21be2b7ca3d8cab04061a4c53a836f28de437c769848917c62e32244c697041a084c17090db0c8619dc276873d292612dc24484729da7089c86f88b301de118271dca890bae29826f2c55714f135f6268847896b7156c543804315c92b7e103803d29252b0e3d087a7164129d60e1946a94d7156c53a80431585270656f8b5a8d4729ac02c8aa88d371a8c34d92ba8d472c443518a7e8d2732a4209811506de1a4c25e89c1022d1a4e1b789c10d25352e2c485c495bb0724ab042a385462b7245acb0916061a6453e469399560454654841328f244eca1942039952104c08a836f023a080c0e488b528f203da343c6930d0d22d61b7947b022a089c65582030392118445e88b5023a3d445dc8d4b04ce44ec14b4d4ba5324bec2698702947f12cc6a54203823a32a42098cab022a51ec1b78d7d147e51e47a885c9040644eca374d259a4a16742cf8d2e9a4b34942d08d649b6307843cd4a3f9afa28fa6bfc11d19ee46441e04d7d9952104c655811501de35f2038cd7f1b0637948f18db100e23d0a6f2cee700e201fa6d8d1e3025201c47ba4d839c263cd40948f689aff35fc6c180711c26050c0988f1a9b07478c743812b1d3935fe03f814302623c826bec11d1782044c08b8019097a09aa6bdcd7b00d635e26bdce8d027e3b9a6bcce13027e3cd2696c1451c2534165cc85a1175d340625984b50c0932b64e98ee90c3601fa654c22706de32a2655c22706de1044654c45b2b321dfc626c0ef065908a61b780ab04512ffe93c959897d300ec276955c8dd31ba44438873163d2f8e01f81df2925082e105801a9783047467b83c0976b0dbc5da4bbf83ba08621e0c3c11e3a0504b3e4bb9896e57d25dbd19525992ed667b81c901ed2ece14193f09723580424884ed17152c763e887d3117d1ba658e8b2110f62c92347d5b30e79123624686e8844f515c11343ad95ca2b0c1d68a908c831a3c5c886410d161a8c5dd4bb18ce61ae427686970e790b8617082e315021a1454142e38d3e4f4a170ca8516361a2458b4227844e045417082e305da4fc256fcadf0d161a8c5404adf94ee1a3456f4b97896612e42e6863e8dd31434402879a8d2f1f4c20a959885c70b8c11382e105ea08541b78a6304162e345d8823b29260cb411383270f0a1ba4171869705c20bd410a8b8d14c651ec51f81c91fda2e5c34f8d2d1a9a150c6b04bb18faa0dbcacc8443007e2c36a4980f685c31a5c17182e105ce2dfc53187c1221e2c3434f868d185a014458a4b0d961a1a14540805116bd2c36541805116c11a5e171869705ce2dfc5868a6296ff10443ea82392b312c36113869705ce0b8c1b783050f820cb40558b0d0d1e00fc96c4b0d8faa588484f468f972219046c3868f17851a5e11381150d2e2c349f844898c86200c244867896b72b8c542868f162d2c3617186e9044e082c10a829105da2c445c68d811bca1ba408a8cab06de437c6c183af17b21d5c4e9845901ed27060e1946c85c7089c08a82e28dd3089c08a86e905c70b8c174820704c51a4e4e086931a161a446844a3f86de03da374d5e7044d1a5e05a905e88bf0584ace815a878304fc78e42a394ee1a645714229865a1e14049422786de0cac3c1877f286602d4a389455298204541828b0d2b3242c420a841108be09b4374822729d219da113c3c1044e32a45878d7b1afa35fc1d5887313a5089e113868d16fe29fc5b58bb717721fbc1d582290e2e0a8a113ccab1b0a2ed45888c4d1b061fbc1d58717044e0a8a1e0c3c113a61a5c341867f00a22a1234bc6970d322efc4398bc08d2f014458b4681947e1a0434d8697177928fe51f868b0d1e2ed251fcbb10d4635ea374c36f298251ec02184768d0f1ba43438d790d3a35ea343c68b0d0e3602374cd051a021a1468146938d261a5c6c3445f882a0dbc195878328aa530422f82ef05d2010c5f186e917fe270434b8c2e8dd3416433c84ed239d117ea1980b50156104c089841506de0cac3c1947128aa5304a3d845f0cf219dc27691cf05da53a222fc44314c60bb45ae845f16b61ba45ec8655147e04847af46e98dd23d425adca9f0cfe) (q (ReplayFast.packedGroup 6 0x4540fa81ad2b310f0e2438de300ee37ba0fac03500e202e41b7843f01ed06b63c685288227104c208959081f708bc12b407188ee00d41ee83cb06de01c43e887b70fc6114422080f72b3203e6055823680e301c41e18115006a0f741ef83e101f2044c16540f9807e01c407d83c3022a03e401a83dd06de06b424681c903e912368088e25202a00fc1b781f5200a18ac036875d1db23084ac3877483eb118c7c98413082201a402f8ed8835b0f0c038803f0086045407c803507ba0f7c1e5836f089a10f40c080f701560c84532863f0946524c3258b5d090a2aac0fa8655035a3d320fad35d1e1101c61e180fb03ea01c408a80f9006a010c246901104fe44d47e8448d86de00d41ef8043007e113407b84a32926192c028848483eb0454089c1c90c7d01c608a80f9006a0f741ef83cb07c20dbc08980f701560c84021803f088e123421e818100e207d45ff8ddf00d2369a038cd2500e1123601f8ee108c6104c20a841100be099ca4884bb097a181476e90530eea20343ab8d6e822706f401a83dd07be0f2c0219135091a045c08984bd271d12360778035087e0f741e5836f060a0cbc3bf878520de024c11bd27903c608dc13142cb952e0b2c3478c24859716842cf8c0c81f700d40219135006a0f7407d80ef008610fc0de81c9022a03e41ef83cb07c20dbc197877f0f0a0b2c7f582d3088f111c34b859f0b3629e2223cb9f175e167454342cb81de00fc02182cb091a024c2db8116859701ac03b8efd22a612cc23c40fb858e0f0c08a803507ba0f7c1e583e107360dbc2318043007e0fe420984150822017c22382cb05a62dc45b38b2714e22dbc5b58b6516da1eac43986d901f5111e223863f152e1a4c5b4444780e601ac75b43c3822a03e401a836f08a203dc0558043007e0f0c1ee83df06421104227845107c2111c5ff469b8f8e164c95246979a0a29f2246ca97091a1a4e2cf868f8b3a3052246d38516d112266f880731c49121e03980751c45111e3ea8485088e349424386551bfa01cc6ef4487827637e2223c7d51c4a39cc70582712d250f0e01a8451088222f41b780f714c60ebe3ea88032b310eb62089384864f16242c28092822b04540e482c9270d0bfe208826685df0c14acc91df03cb079400d4115806a0f7c1f085c90dba0f7408a823384962efa08ac03501f20c1408a844d087e41bc22887d50fa2133c23a80430ef2298a08ac03507be0f8416485c881f30c1401a83e107be0f7407c8697022a1bfc11988bd059258d431f42c986de02e407b42a3864203da119c03507be0c141b783e107ba03e434b811504661044811423387be1a5c1f083dd299e530c37f83cb2b321dfc8a48233032e1f1c9fd832e84671f5c08b823305460f0c7148df700f2398a151c7d700a22cc46ed81211bed08ce3eb82ef04661f443ea8ddb1bee04842424115a986072422681bd087e41bc8a98115054638a40358dc285471f5c119c4c1078503ee07d936c840701cc101422780ea01dc0368eae840701d480240f9806a0f7407c8bbf0dba35f208ad4c31a02533430240f9806a0f7411583cb045a098a038cb1315d6166c581403586de089c101834b08b600d4077824b286500d61b7822704060d2c22d832706de089c101834b08b60b241b7822704060d2c22d81c3039251ec2e48115075a00d40388ca70aae32ca038c2a306de089c101834b08b6070c0de81c9022a168407c8ca5170201c41678c3f046e08cca49832d0a861e146508d7f20ad03e6151836f044e080c1a5845b0392045407c855716f903e62d0836f044e080c1a5845b038606f40e481150aae01c41698be525f61a646514071890e03e40778d82806b0eb41b7822704060d2c22d81c3039251ec2e482a308ba21c40de80710b421e9c1d787ef088e274449c80ef065a1f0411480350aae2cac34c8b4c806b089c70982a306de080c1a5845b037a117459682d916a6229c01a8b5501f24de2114c40505fd01c61b7822704060d2c22d81c900e235cc5d7822910061a346b5422986de0cb43e086991ac901c61518489075900d6a1981dd0452006c01a80708913089c1b782030696116c0778115044e0dbc101834b08b606f40e181c928f617245e0859d0226045c00a84b900c235ea243cf6928f235e21d6c2a306de089c101834b08ba116c0de81c9022a51ec1d68d2b1a7a327c5a28b9f01f6121c1d58c1525f61a64697448790e2384c16c8d39114e350442c89e326f10eb61b7822704060d2c22d81c3039251ec2e482a308ba21c40de8115075a2e646948b3f19321e7c20280fb075e1fbc4ed8e13127e0b4c4eb8c0d0d32111c97d8d24875b0a8c1b7822704060d2c22e887108b6070c0de811528f6167c1d68b43193a101407d83af0fde276c7b8893f28f2275c196879d088d0eb6151859f06de089c101834b08ba21c422d81bd03920d4c08a947b0f3e0eb434c80ef065a1e143e08d7f1471111e1d7881a875b2ca45bd840501f60ebc3f7881f10350b263db8c4c8547515c151836f044e080c1a5845b038606f40e4947b090a2dfc7fa82c9064f03bc86f42c9916a172424484871bc90a8e1b7822704060d2c22d87c11899080ea2b869314ea08a41018ca9082632ac34b822728f60dbc56f8447064e12cc25b82a3124a019c24282c90e7a2b742e488b51a0212242438a71150e) (ReplayFast.packedGroup 6 0x3392055c0f91caa02aa07cc115015609b407c8772822b383c08a87870f32199473280ab04da0c241838305068a0eb46ce82ff089a1dac1f8878f1156098c17282a90d0216621d6c27f1c090d1613f82811bfd0bfe22682fe822b02ac1368e0c815704540c080aa85ff1e543c38307060a0fc41f78157108102ae17f8db9022a02ac173cd991c0902ae05581151c1e3994357874306120c1c182801f068a01fc142826305ce0fc41f788072c190d1600f80ab0e860c1418583611cb201a46f58f2d1bae4f5c09692ed1b9d0bfe08a82d99bf61664036849b1b6502ae08a8309060e0b640558e6b022a54242cc84990092126c0188e5285b30b941758262859726ac4c7932a85470fb40ea4267860a0c2c84541f592960cca08ac0ab0ee602ac1a383451cf2542416240f99cee36a2055d5091c7e228a038c49b09fd00d607c945700e200d41ef83e106de0c14055844d087e1144077890528b204540fa803f23be1f5494a87790c8107d62e4945908e2012208ac071015603bca2c87c1006a0c140fa811508e208ce017804883eb0c141b7803507960f7c05581bd087e03bc0388905041a515c07c844d08a20f7411983e104ce07d477082cb1e6a0b64151862b20090b660938f692322045c8eb84c1201d0b2e77082cb0c460144151cae915ea15145844267860a0dbc01a83cb07be02ac0de843f01de01c4482820d28ae03e41199459173908ce3eb91df003644548c8850a83eb00d41ef83dd01f20f84055845105b20b4c165836f089a0c1403580771cb63bf4883895520a61ddc61040ab806a0dbc15180350466110403887c106de0c1436e80ab007e477c3c581f4815701c41b789050156006c32386dd01f200d41199169089e515c3e083dd07be0f2c1f081f500860bfc1d6826685ff0bfc165844705a6121c6f142ff8fae38947058245173908ce1b78035054608ca164c2c92ca63a02164d65300ea3a2a119c0710f8200d41ee83cb06de0b24119826685df1b9c87a4267a28e099a164c03507960dbc038890501560f841ee87c128ae0bbc17f82c9007e006c323937b0cca451c38142c9887a241418282c906a62eda164c2c92b310bfe231914705fd0bbe03887c10426516402186dd015611cc01e801b0c8e4dea164c7d50c8103e601a81c901f20b241ef83e1172e18f431f8bb90b064e02171cbb701ed08de78280751d7d08ce20882e708c503e61d78233046e03e42d082e3115200d443881c90592515c1ee83cb0736100c36b812f05de2dec34f8c9c85df101c3cf8d3f05de4de4699893b16fe27748888c44880f4db42038d3f0d3e2e82201cb570d3e304a1d7c36f006a11041829067046608dc07c85a103920b241ee83af00a2303a1d7c03500e251640558043088208cc11b80f905c622a443881c90592515c1e5839b075e08bcacc43af8b421f5c09783af05de325c647854f19390ebe69f8d230a9e33a2177c4070e1e4de44f1937481f30b8c4548035088221c40e482c907960f841cd836f060a03e464f8d4105de2e7c8338d350e1e1cfa177c03507c2072416480f928ae34f434f82e281f30b8c01a945707960f8407c8cb305de1a7c5c142ef806a0f841e580f928ae32cc021855b192503e6454803508820724a2b83e105de364c07c95990fae15146af40f986de03dc01a83dd079603e2177c2e3046e08cc45e8035088221c40e4839b080e1fc4177885713ba24ec097937885df515c01a83e10e221c3c1d782ef18a22dfc6c543af806a0f741f0836f075e014461843af860a2dfc8338b6e85c708dc11988bd03920b24a2b803507c20b8c6c685a11a6d0b8e11b8233115222f401a844110e2072416483cb07c20e6c1b7830505c60ebc20185a11736010c1168ce72b321f5c2a78d1e880722f469c8bc50086156c68843af880616845e28c4f1b2232c483383af1b11100e5cd8c431a76326c8338d31075f1c5c39f42e3806a072416488bd046e08cc220836f01ee1a3417185a1075e34c2171c8bd006a11040e482ee846f22a445e8035088221c40e482c928ae0f7c1e5839b06de12342018b1f05c62a9c39f8717046e2c52171c03507be22f4a2b81c90592100c58d8aef16fe0b8c54180430ab62b82201c03507be0f74a2b81c90592100c5498a9f0d3e29bc021855b1521100e201803507360f841e583df28ae07241648871117a12342448b2115e616745ad44898fde1b5c40c8ac30f3e2bc2201c03507360f2c1ef945703920b2445e848d13a224e4244823f0b3a1fbc34f840315522dfc170459d917a00d422081c928ae0f7c1f082ef164112264e889d9060a0dbc01a83e107960f7ca2b81c9059221c422088bd115212342448a87164a419c20387f110ae1c3c58c448993a224e401a839b07960f7ca2b81c9059222f4454848d091227444ec830506de00d41e583df28ae07241648871088222f4454848d20ce010c2ce8b171646101c38793748b3b1a74b34448d958e2b14564869f14d512267c18a888807100c1c342ef806a0f841b7869f0d1a362411bc3af01ed08ce0e4836f01ee08cc05580350882113c0e483dd079608dc2449598846700d419088bd0882072416480710f820f741ef83e11772513c119878b0cc908ce01a8321015601c43e0836f05de19920fad37b08e5045621f81ad20dd01c601a83dd00e21b7411980b90f86)))) (q (q (ReplayFast.packedGroup 6 0xcaa56fc35b15bb515c6334a3d8c1610941ef81631a0e182c0d98d1309fa226421281d31f7a231434a87b1147a2e52564cc9504b63102562cd1319fe13f403f4ac38b06172a3dac7b509112aae96a806695535a5423242398faa08e41ab4aa78e6e08e439e4aa589a219843804aa397161dac8e74a97a6024712549c4d108e52356325801a8c5318a4b2248b591aa22d2544c35104ad2a1e35c84d309ea4f1c8f4891494e320d41908295281929b614a86fe94c34b740e8472ba31a460c91091388a3b463428e88ea819f20a441d928b0cc2147c6d880ce8dcb058c0e543f39ada35bc4458cce83cb18dca2d412794c2049c0f2813f00fe29b40998493023a1cac7be8451106e18dc3728a7107e6230ca2b828d07ed0fce91d858728ee467c22888370c6e4d6c94181cf07e628dc14a86dc94e31d9caed46e588a220dc31b8dd91bae29c454388c310be21840ea81d101ea25543724a87a33e114431b8a838f6a50e2538c451106e18dc3b995d88e57298409381e51ece04cc249872b220e1722395ca61024e3ddc30b887103ca3d9c09f807f14da1d8c3ee8a770e5620fc7bc877904f235b461985bb07d234dc04e8c828e5729b44388a61024e04cc249813f00fe079453b87dd1ece1d8c6ec8dd70e56112c5388f7710e23dec3bb896924391cae536887114c2049c08e8133092604fc03f81e51eee29dc3ee8f670ec637646eb8095150e3dcc2978a832be62a240e581d50362291c6648d551ab6026443c87771a42357439585b6951303d4b4689550eee3552543c87114ee133c251803114fa01240f8887128b20fdc1f98211126642e47d3921f0eed29c64aa85c980d63a820f2c13f14c201fc5368133024e124c0c08ea11bb2375c04a811d03ca3ddc5388f730b923df4541c52f093e1a844ad897f15031f748558099127d172622688370b9129c63018a8483cb133c2268dd91bae0792530ca6d0266049c249813f012a04742638a7103020b9c03680511d3a366c22684cf14c207962c186332212171c0ea81d12bba146c07a81891616024c8ef81e520dd29860c0809515023a9c7528a851d3e2a0c74f849b1d4a04743ac93c112e225f45438f231d56298453b87dd01322962543c7591d4a3a7c297968d050a306a542c4cf245e3e9a541c7430c2a060424d852f278225c44be95771d521dac7558a610fba02642b64a818302366ca3b94f30c063a943b48e9f2aee3aa22e4c63703a217247918181099e148488486e5084229fe5d188c294fb133c926851b0a4207c401884a30972161c2478dfb263a1e6a53cc725118529de84e948d270d29d6228894294e3131c0998127092601b403b8e9b26123d948838f6b005655dc0db8f6c94db05040938a6b9eea01dc7b4818100da3a8a533c49f0d4129867558a398fba42aa4f1c75713bb195415a49db851245624ecc6bf051a513a4ebc51b13a347a4972448f8fae1f5424749a19796533a49fc7dd0c2e15b23b8c83f106e1dc249dcd751aee222c66a49318ed24d9a492d1e90a361b049c046f9813a0c5a375c6eb0df212fa46ac8d517f221cc5fb48d590fe21e461c48b5987a2fec4458c3a9153597c05f48a7899e148c7df485989421884a754857a5fe400a40fc5830c623e8c2e2481b88f619aca0f8d869033116c8bd910490070dac1b9821a819f0a5406747f192a23ab23f7c1e3056e521a3e3c57d24b917e62fc93ee8f5702d4a1947a782924f923cec58328d11e664c2896126aa16a20cdc14f0b12455c8dd819a8f0f0a1c4d0908e8eeb1aec94c473f8bf61c0a114c7ef04511c5e8808eae864723ac19141ef83de0292389c3d507ae2ee2385c2790e1601dc7dc4711aa5a021caa046c98d920e441e4451d81160564190851d01851c2e38582710e211a6e1c7826903ce1a6a388c0771f091c2e136827528321b9ea0386a38d7e13449fd81df0cc2534a349c7dd1a1d06d630b81b48ce7146ca4b44938d263d5201dc03b0ce6124a34ec4c3237213fa2dfc4f50b7d168e2b991430776168a34bc4d70a5e18542ef46938d2601dc7a746939eaa06040368e968d1f0f3407b468190ca0acc3a0461d889e23022dfc5bd0b6a170c8d545b98d5e1d1424f861c8b6f14842dc459d89a23e9428f924c8b330f2c178455b811a4ab2260c5bf25c1123620f87f326ca43444228e7d108506861b281a126d512261bb87e2890f10548eb4447ac6601fa21ec41d2489104620e9538880f1ea41da831488071ed472143e1845e012a19ac363126224b446a894b066a039a1b8c7b706e1036e06d9054806b0f3401a43df975a2e8c3d888c4875f140c68c43ad87b64c2a1a3c7fb21c21c0a182c52f095e12a4256849b0c2a0c144ca85dd0e1a1c4c9e0932708f90c1624d852f095212b44ad89730e150bfe22c894285cf3d4c16cc18105b20b9c1a281811b720c1472c84cb003e0d1c6eb812f0af2383c71f8dfb1cca39ac724827f05fd0d1e6dc8f59068d0c16182830b27ae0d1a1a2c3451c1e39921a3c0691bd50d163c3833b0fce02ac3cc83470d960d146fd8679075a0ebc5318665051e38321a2c34500fe37ec1a28dcf003a0a04266813f00a6236c83c81811b7239249e5802524b638fc73543af808244aa1d6c0ab0f321e1c320868704a219921a2c18105b10bfe89e939a84c71f743ab81158a5e355207ccce1258a) (q (ReplayFast.packedGroup 6 0x4dec25f40ad9a2a32e467f85631466152c67a81a10f460d940f5892d129606cc05641eb858e0c540f48245172a0de4a2289ce815b32e40d0889706ca10d465c83fb192a0c1c1fc85631466104416b80ad06f22e520d0c3b3076a2b9c68b85630aae28cc674854b016e170c3dd8ac08193152c67a8049006252fa05ac41105ce32e40cf80c91812068468a81eb19fe088463380b503aa07442ab8ce90dba084c1038d070a9619fc73a8cf51a1a428c0c491148443225c1b287a307620ccc4a6892f0f5a0c5c2ab85631a0e02546748a330a961efc67a87d70a06431ca5f852929be46b205ac1a11a2a32e40f58cff112e0324604819f04420fac05a8d17118651641dc8d0713a61b641ea92c9192908860d08d1503d62c0a107c563146507ae0d08d15019230242088cb9033e07ac68382df038a06ec5198b3d041e0e6c1d8839f0772319c64a8d1706da1fe42e087bd10920cb40a39370841f0ffc1b28431129a24bc3d68c67041e157467487c30631083e05d85ec83d732e40d08d1506ca0324604841103d6083c4a6892f0442319c3d18317012a0b7c0e28a3321de33a43df83198b7a2bba16fc0c905be3022110c1a11a2a32e40648c0903d61044107894d125e08841b694c128b2054c16fc05115cd08a626d8e14844307a4109835f18cd083e1b2819f066610c4438889511160ff46898d1718821bc4172877883d70ee41108d16834303242088cb9034207ac58c8c09041e345c36c864f0772067c16f8d130dfe223c5ec8333129a252c497899704521e943bd8c67192a16841ea8ae685bf22dc85441a1819230242088cb9033e33fc0d0923d218a341c51e8b3d05be0e7c1db8c9515ce0bf6083841907590b7e6898cff19722264208819f0666253449787ad15b908861cd83b118ce084c40e41a199fe0dec6048cb91a2e22441dc8333129a252c4978997034207ae8628d0683430ee444887ad0f4a1b646338c950ef61edc2cf859b15ce33a41ea81ea8193104465c80c91a26068468a82df19fe226427e82fd1a2e23141108ee121ae2b141498d070daa413a17ec0c91a2632e420881a11a2a0b7c67f82fd158a0fb41ef81d485fb10dc63383b315ce2c4c59e90c514790b7e1bd82df10e2223c58742df833e083c68b822106662534497945718ce2c64114c7a906b64dcc37c422186f60e6c1da8ae918cd083e45690e68343032468984110342083c3488d070d0a08443dc86fb0efa3432107ccb91a2622541b287d9033e345c460879f1dc20b7c62084390d222534683892f04221a146868643046219dc86d84ed262219943df87c119d2319c1da8b26834332e468988950fb233fc4638ee105be1a4468382110aae33a43df86850a96343467a8643046219dc86d848b26221992064c41105ce32e40cf82eb019233fc0d08d1506ca225c77088c30bce319c1ec894d125e155c2a58ce919ea1eec281856314660bac10781e904220c6404a90610a51083e1bc825706a20d4c1a5822b1cea448406a854b19e906860648cff05d610441738cb9033e1f441bd923d1a2e224456f945718ce0ed4199894d125e101c0f4825706a20d2c5888ba3217a44843c28ce92786150c67a40c9997203241ad836518ce088468a40c985d6104465c80c918ce0db410785e71a2e088468a888b05fa33a42ae8a33038a06fc5738b3d07760684709894907a624e41148c9487b310e45928ac885fb1f0c36e832b14660f9c0e5919d0aa633d2110c8b721b9032606487a90f46345c91e8d1481930bac2088cb9033e0f6468b83b515e221c445b8635066634544a6892f164e33a40648a33008e154c016927b19e903260cf82eb07b2345c1da8af110e222dc68a8333129a24bc5938ce90f9218d417e8379037e431c5958b0b167a33d411080c918812c9e2ae86f98df228cc0e28ae695e33b8444590a91a290f6645886f5164e0e6c1f683d915ce32541fd8af0964f211c70985c107662b9a2f6c55d19d1179e1f492d6882332e416d8d1305ae2e541688c4105aa30242f3841110e20b1c8548d151116345c37a87788bcf0d6459644119652252449c894d125e32e41688c4105ae2e5416a8c0905b6344c163841114662c2c1a0837b1a2a158c2ae8cff19d2154c67a927b0bda179c31a87790eee1bdc8b24b0b845a095c1078c6716622c9a208c2d118820b5c5ca822d05aa302416d8d13058e0de412d8c9508222cc463380ef16152cc61ce8b4288230de4055822d07362cc42088b3d167e319c5a1cb2b1a2a48f468b825703d2101a59fc39b07ce0fa457382291a2d2cc61bc877f0fa234545958c67041e03bc1974b2b86be07a412b4b2999720b4462082d7172a0b5460482db1a26067c595837916522cb61ad8c67041e379a595ccb905a2310416b8b9505aa30240cf8a3306c62ca65928b2784b63252592c3fb086a0e6c1ce83a318ce4b5c68b443985a20ff421c4b1199fe28cc5928b1096270e6c5894b25809a33fc5198559163342f46744b13837232e41ce83b5192a4ec468b4b118ac63452587d0e91a2d2c2e1079412960728cc2b18cfe95e7070c8bd4af18862253449783170df2025467485bb1f950dce1b982e908b52bbe2a98ac18a52140c67a40ad8aae158c2a58ce9146633d49b794bf0fae034428180ad00720d5c5608d1888670ff42194aeb8d323452574c7b7041e) (ReplayFast.packedGroup 6 0x28a35ec4a30d7a483a378c6f10ee5084e1b682132981263eab5913a846b08d411d801a9027475c7f9886a87bf133c27983de8d1b0074093805287f71b147ce438988ce15cc9044339893e278216fc58307f50b2e1658224848f091c0908388848f44342494225899a51fa064c285044a0ce480580c9048e3e4416f8069036e3b5a16fc02b00d23b5a123c2851ff2402c362828d20120a247e78655003e090412384cd1c463d4c11f826d0d1a005400b8023005a00bc01582df20de0d5c76b804d0932263c02988db11ce41e42e786891025263e08e93931e66049c0a0898e90273b5c2e786690cce4c5c2719009099a388470e88e3222e0ad436f86b30d4214c429690071f3a1cec816900505323d9c409805b02d641ea4c7d38920091a36142923f1e6606dc76b8ff90d8a388c7a9828d04da011402480ed01ea12649b4868d200a29a448b88db200e41e4ae6873a8d1b1b140ab8f9d200e06947b3838f0b120bba2ecca7911910ce619c84c7044a08fc146828504da01b41138edd1dbe1d6436289e51daa135c24e856d1db63e7476c88cd0c423a149a18153216e3a6c2878579025e1a722b6c49d09ae08fc9e0852f0c2a25b44b8907912fa482c23e80230d1a011406f856c8673089414682850672496480e4339850a0a341128f53047e1d6403a8339005606dc3b98f991c5e441c80c80450a5e185407680f51a8e465c0df9590867300ac0db93092001032601884ed17d24f7424880c9092d08961468285047e0a241368ac1044a0ce42ec89e51ff2249e0368ed48bb31d142668a3d1f9a3fe432a807528fe3e3c88b910712ea4f047fe43399dba28f47ff4225844a3b7480484c700ea3e5c8839577202d0896270866b099a1d1435782251c3a3f3c710824704821954a3f89ab20f2263c92d942f159108963a284cd09c201d403682251d821954a3f82a1935626bc88b9079133a25d49618a51240508963a284e1005608944d5896d28fe13fc32a8f7f220e18547e942258d5e1d14270866b20f2263c89e925b258656f49958719044a009c2ec82990816018c15084f3124e3f4c713824706712b269958719004e2b162058f80958308fc24f8499050a48b42508ff8947b128c9e74a33871e0524a68826a93a309ac1e98264939f11444644997868246ba4a6c343069e11724a5c62b0c463f824a4c23120dd24be1a1834f08b524b69ec8dab00da388a46ccff90cd6402a44cc1c920f9224e0368ec091172e8c02248838fa21f4c460460580d23e4206cc53d01b21812440d10f249d1e9601087a484cf099c94d43ad8d7e0eb20f2c15703c92166261885885ff1dac17f48498526514a3cec6310f3920f61ae90ee903b00c45c845d3856e174a3e4c4c922f11eee1eb934c8f6f0ee462946f991061be2373c4df2b691a8e14a86e68bf30a2c3514509882a307a183c5090bf100ee276803a82170c1c08547ad807e5782181c01d2b29020e18180828f5315cc9fb46bd896e1af23d2c27b28bd1e7e796883c8efb0074ad3477b898a46ca37cc7432571180626590968be718c47d145ed8e9e56022f4c2832445179e250965c8b431f44aa9459f899243ca2cdc4c92a4d15a6233956289173d64a0b40d784de035a1e5c16d09250dae207836b0796117221cc33f215d10de1468704846f01b411b8181086b01dc77044338f860cc2218c00d03f510460358f04834b40f471a86a081cf031c0d280e6880f00c4016853c87fb40942b443fb896a162c23a942708e50d161a2919487d738041ce83b515950c2e077830b0c6607140df83eb07f612dc25a84b300320ff428584070c110ff61ca9190861703bc076830b096613ac278847307f603542838093029605fca8791090c0e106cabc81d086170c2c07780ed07fa11d423983fb0a42141c2c1938101264524322814b13a10ff600c84b707fa062468084078836107c13543fd89a2452c185801501de03b407a80492242550406a93a301261e143cb85070cca11da1f5c30b002a03bc07680f50c66012483383eb07f612cc25a8609284203521fdc47508e61efc1fcc5070a510fae076830b01ea005402490670c6a03bc3e985f30bde17a483789e72a8208b41fc83eb10d211dc54985f087f3400c39d83ed896e48e21f5c6010c1218cc31a846510d10f9e09f91e687bf160c290851b152d0f663c2969087ab15e409589f2877718cc86643b38d7e0e3c14694c704d10eb61c7828d2721048e30c8122873f1364b0543658ec23b821afcaa721b61cda1adc7d50fa2190218cc31906b6309c43d8c2286b722044498c3a863330cc61b887d18410c5ea2b90bd01810c56018823b0cf10bbe08c801904d50b7e15e86c504d609941c5829684431afc37e420f89c2495a103c1df051250fa0fad0c90ab2158c60941eb9f2618847c841b3aa2e006491241af84a6013483b836f042d0686016954c8193128c33c40b9818e0ffc46c40b59e66055480240ad9a2a02b46338cff041e33fc2ab8ce90192155c67480b90a9602d467a40ad9a2a33fc056855719d102b668a8cff1972225c2a58cf50fae158c51981a10f460d9428190c7297e13ac05681b3172a02d404a80b7062e2b9c49681af03e902d61bc80d1016a03da0d9cd150f460d94575869f0d1a341c6898d0d0f7e190c05593990f3631042c68433129a24bc18a81e905de))) (q (ReplayFast.packedGroup 6 0x56bc3c495af09ea2454883878d272e16524b2c0ef15951f6e07795108d4b1a944b287da94db20fc5364c3789a652c2618d41102b20c84af74c27852a58e2612d48325151c4619081df0d8a0a241e48207281e502c1c59369087a477c38883cd01b6037260fc1df0d924f849fe801a821b060401581df246e54ac8ad801b021a474a60acdc9043910b626987670859302691093872ab64cca5ffc7dd1aa92fee2bc957a97f305241c9811685eb585417a4399ab3e365433a959105121e448c7817b07311f7e28d928a824b04942bc859e8fb71f7c3ed907a97d301345f2c4710b892f8e1368798978b0604767485390a6097c7e04bc19dd23a1c9a18e9c977f3c345d08ee697731344419863729fe2c7499b8702976f06047764bb588ae1f9a5d8d37d26612ebe31b8c468a4b197432b8524846f0aaca7482372a052e8635f8848973f407435f84d128a11ffe3b482ab050e47bca7482f70c96110c22c90990e7213c43ff886a973310848314b97934217325cac08102520292154c28705512e460c08eca970706047644b81a726477a1ddc15504ce0eea431c29327590f3e222886285530f3cb4482a9002e0bdc031805f089a52f40bd856a96ff20fc35f84f713424e025bec0df16e12dee2c481e496e30c4409f80a296df3b6c73e8ede95972b2c4a981552cce060c29e42c982a60b225adc17b16b52db615d8185830a56425b5c0812cb12da62bc8bcf01020e04a7b473d90ca1cf25b3c91b08622b7a5b2c1811d992d761228b4c96b70a64ac84b55a292420a5a9c705106a1dda5a6c021028609bc1888b4588622d0e1378311227d2cfe0c08e8296631b141559126953703bcac190b6947b00bc91f49a9a73a3b82361c4f10d8525de2798cec91031b149fa46c38b1a1b0c25f47f1a26a51ec8d347cd8b121f323e7c6bf051a58e23e6c151075910b635c929684cb0994770842d1c250dce08983728eeb1b142789301212212fa006c00d1c8118a63e687cf08f9179e27893c9229108de27887f7046d111e28788571af910be18880a2827b04f431442c9aa8a0d5c079959684cb10a42174247857e099211bc4f1278e422425f41eb83d608dc0c0806d1d6508de0f580771f1d07ae26b81eb00da091c24e823705923aec22387f100da133c3ac849d098e007c32a827f0d8a4d8c75c856d278225bc4b6891b20f254ec0ff444780da1fc40368eb70eb2131c00f865504fe111c9718493025e51344bb942c888f09fc2239647102e1156aa791e6859306040f5423783d6091c268927103020b2422a8761046e0a1c6df445583d6091c938806d09ae131c24e81811d5a1da435c84d1059253bc223827b003e179c419929908aa207c32784ff1d7225bc4b6852f0ada246c83c948b08fd179e11b8a770c561f746b693630c790b260368ead0ed2127426b846705921d8411b82ab050e47bc17b9367113e28f2164c06d1d6e188400f87690d72131ca16896f23ca0b24136805104f61e64b19857925c6124a164c0532c8e0a4c42489a8848f01b426381eb1b3a060475e8d9f0cd61d3cabb8eb9048e3aec2f38eb705423ab4128922103be48a414182170c9e507ca2b877505922cc422382810b722a6c01188809663077c12882072a5a51cc34780f08eeb08dc3b79442859318c42c184cf023a4c6c2e388370a46593416442a18d5e12743a784c709ae195415083368bcf01b475e8ebb0d5e12743a784d7285a25bc4ba896d220626fc83c932b24b60a6400083612c660cdc7568251051e59ca19bc27f066d091e0f5818100da3af426395771d7212743a7866b1b3e36745988247046e53e43ee897512da25c4468907912fa480c354925b0c9e08fc0119387008a143c06f85e6843f094410f42478eda3f0c12384710ee92cc626881eb030201b424e8ebd0e9e19ac26b8eb7285a18844ba88d1050e1afc4168b311d5a2cf6128913296631afc1438b310eda2444424941f088e09ec6164b31846e18fc3f087dd02ea308a596c28f2c552cae3ee8175185d091e268876d2a6611d210fc4cf05224a2c330851b0d761c14413821e83d707ac11340cf852a033c38241eba4b2089c26381eb0d9600ac03b8f990e92126c3b9866b2aee3e5427980630532567c99589bb137e25644ba92c329d6152c2a1854d1b0e34c4a258a5483d7131c26b83c300ee3e5c7cc849d0e9e55dc7ca902709e613446ce86bf0a8212fc0f58f93048e15c497f869d0a1e35f2594c5eb160916662cc8bb2964f1314af54b258bd20bc258cc08f28092c4ea6d8492962304240ad4b0f8056077c14590cf2a2e3eba585d4132cfd0cde2628759066d2c0e32a85b895e315cc34e4aef8af64c1a575c2592b212ba62b9860f0b512b9e335824517752b7e47c891b227d275e91084cf09ea11d4239865b0b7e16dc4eb473f8d7e1cfa56ec64f05692aae9738aaa9597160c9a54ac9828a47b2560c817098a1b84252958c9547058c0c792530925087e10c821f03c21f0c3cd4a798112006a27dc7c306da0cba118c23121b51156305876d10662c743658dc509a6198432b865d23d21714291851b08e21aec7cf94ef06622a8c27e84fb18ca115430a8ee888ab34441da83a9196a324422a87ff14f12a8e58e89cb08aa217453cc7e7117d294647d9522947b1dac39c8aa309da192a053d0330c1a40d2051c0a70006) (q (ReplayFast.packedGroup 6 0x39465380e509ea1ae415f93a1036e019400b817b048e1bdc4de40e588f61ffc0724919a6863a8247ec145025e3a7228ac0ef231a148c0aa8fb304260312288c5150a22251a474c4d106621f0c3b3c65d08f1111e18883e70f4a294446f43d5824e2a3c74343d180420c4406b9685014905bea4185390b0a1732072c0e509ae228c496847b00da01dc2638ec1093a007c1ea8e850a4a3b6431083d11c2605bc74d8579025e23a42238767106a29d2223c6211dc21d84223869c91d3054c2688edb0a5e23a42288eeb26b209b40b1902900a523a677093a90c721f7458443d18c42007c24e84c709a2135c23d86b904f605148f388e311b623848f2892120f2424c4b7862709fe3b843a183d11db613c49a1885f1d360d7c9468fc687a314bc1e8842d8d1211f21eac0e500da01dc24e8ec109a2135c2168ed902820f5470988e9255e3a6c2bc86210a2e27cc34e898d0ec223947708a6904da3baa474c0e500ee01b4760842d1db20f547098141093a134426b8edb0c1e15cc28b89170d3a09b43b08eeb1dc10f560368077098e134413d83e711c2424c48b8edb255e0f5474d442d81ca01b403b849d098e228c49688e928ee3b6c2168ee10ec20e7c3ee856d12ea25c4468897d0d565a5c855442d89a210b45e581e491d301b403b8ec10e12384c5b78857898e0f9c8f2896f11b641e424e84d7241614bc9e0800b08fa19f43d246278c4e1d8427f46c382c627821e5c2992b96181a0fdd3410b49039626880e5114624b41e581fb1dae3b1c77e824504e2007c265849f11d201fc0b78ea1025e15e402988e311b62384490907921260f4477f88571afa143c36148e989a2127c265801f028a479c47188db11c2248483c909307a23bfc42b8d7d0a1e1b0c380d3430af23a82361c6b90b4a16ac311880727aa3c121e8d20b2286002c28796a303fd07ee26883cb01de0394451892d0d7201ac7e79005003e132c24f88e902a605bc7b3812f0af24c5480389a903f6014c136882d1dd63b849d4885720061b0c62887dd161235f438287011c6617ac1e88729231d07ee26888e1212607ec2d248e980d6127c2658fcf003e228c496807f1966051402988db20f2173c47e866710ae35f42938c508797134407286b919520f2c76b8ec71dfa3a2c13888e91d42421448b8efe91d33b1c76b824504e229a4471892111be23ec5a6807f11c2424c0a084cb0af202044e681630a2e02842d280df0c16188c0e984511e090f2e65484d101ca228c49686b900d632ac802814109960f2c03f849f11d23d9c8428c93200d23a60a0806b004a1344233847b0d7215e4040828d119e20b414c88e9200e215c62890ad0e010f2e072806b200a132c65581411f9e1344451892d0d72479c46d9079093e0f2c84288fc879701ac7e791e711be23ec6558311195213446728f67010202940fdc50f10ae11e20b7c15301de0224818939301f603c2098c13121fd03960fd876708f624b4451852501ca51dc0ab8a7702de1624a0a8c37188e14fc287860b079601ac7638eff1d162a1c122852f093e2ea46788afd008613ec523809718e50f2e8038ee10a5e127c3ee8ca112f2159a0b7ca7708f6341c76b8ec71dfe57cc54382710a5e2a7c57e86f329064e1a072ce7d00fe29dc269847b01ca052c2c49415079614fc0b78eff1d162a1c297813f15f923f6012806b0cd3482c80341fb89a6228c496847b0d7214940fd883f02ae51dc37e865d0cae47a40f285cd0b960b0428d84711f3e19a41c993492a1e06fc91346699a0e57cc543849f15c514968be852483f71ae473e807f09a611ec072814b0b12505491d83cb0a7e0b040b78ed71d163c14543813f0ec62c6a0b7c06b19563f3c8038311027e3292072cca91946341c76b8db71b763b1c77f8ea11d16091413784df0af60204188849f0a5e2b7c4ab920b08fa002c01480270cd207ec48c891f20da23f487e925d013e02940b7838501ca144c28c907a9a0f01ac6558f67200e341624f81a499cb33946554cf5899615e409793e8963f21fc58f49bd994e0afc4de81b723c245da676c9171e5110c621880a499d31c5c8e0807903d5339e473805a9353182c31189a88c0b01ac3024ce5996632e6035900708123d9a659c06b04f63f3a655c06b1e6532a600f801d1e5d329e35c81b7051a005c1234ca58a5e2aca1e5c4d306621f0c41c85cc82cf059c1e54ca3824e04b47904c9d84da09d464e4a878fba3c1232cc42d0ece196432f8a868133026457e452581de0554b338523231a14e42924ca1893e388c17384d320da41e498b8ed709ea472448a91531ece15c42c2858702c63e7c87e918d1e65327e2878f3329463d9a64ed44f00fd326e09791dc9933036c29f4c97a6863d9a64ac089028e48124e2c18913890eb60a483ac992753843504c918c463f1a2d1c60d0b45323e9548e331af9319e04580890b29314e47c891b1699305633085f90516077c9fd839518293146268900310ae1b0c2c5955e84cb01fc13295691f21313e2978cc294db19845364c4d850209e47094b2585062c92622c2512261310e1738c41a862477c53c4c318a4630c261fc12d1d4530f619081530179030e96c80c298774a540ef828b0bf23d6c0208a7898630a3c6184c398b2638cca6b40cfa516149c28f92b309a219840674acb828a3b9c0978bc08f1b) (ReplayFast.packedGroup 6 0xd2c19e84f7058a095c4f247678ece1ed6113930908891d9e3b389d9161d1d9e268887100ca0ba4414884d08962ac43f187b50ecd1a664388d6f05d220a443986991ad921ee154887100ca0d92154c2a90c3621c4032876110f6213c31e82e890f70aa403288628ea721d443d8d728d331ed4244865d29d90aa61548753109e186c438806505d21a64870887128ca2aea34cc6cb1b8a21c4032869912d232845634699961e1a6455dc7dd1b1d225e33094c08d3321c453b42e990e235c44b490e1112d0aa63b0861b10e201941548abb21c21bec1748b0f0b764e1a174c6ef0df613444388d61058235b442282e90d322eaa55dc61b0ec20aa43658dc510e201945528abb14ee2b1c229844303920ba40c080f100da372a563c4d110e2019407c87d30d1606045634abb80ca186c3b08b0f154b21c4414896921422ac2414c87115490aa655d8829161e16c42dd80650552423c9e884f6961f21c431c482990e2019455d84d1068e20a4566c8af13312b1e30184f695771344a574aa5959a225e65083f28f7b1ef4a628cd290c701d403681811d7920a64388acd0f6e0bee87382fa8ff73edc03990068e0701a40c08f028d171fec43387fd097d176e13687028a6b2e447e9445d805653641584449a9ca15ec7ba418590da518c0c242b182261172156c86305620ab4149844d05f61124124927d006649fca5e820910522c621edc06b1dfd0f5e00f827b2a090ef63458c3286ff2e2459b8bc686cb0d9465241f583ea0dfa1d5d28b154a1fd493542c5961e01941ed93fb0516433c20b908d058a4604975833f005e1f041eb92d90a6a022419643a79ae22d3c2ed8d46874b0e9454e8bdd074e2f9a1d2c3a5077a0eac62a43a5958e0e9455d484597921edc4228897110a363a422c7b71792337c43e8cda876f0edc1d58c8a87b72c3c65a83db09a24af232fc149022d0f6e587865f03be4fec86782a70ff22114226940707b64904a644cb5907e3e8243fccb51a1e21fc6894611a08618448244cb7a0a618e43db4b1f96362c7c5694cb38b8a071c2e646e98dd22c6a658c06b1e05329e6878d1310e63442587c28b161d32963a68763201532864368867067a1e043f14bfba91a4a2a587c6610dfd2b260a980ef2acd2abe25c90e28c4f130c3134aa380d6470210fce31043d223e2648ac8907b54245874187830e2a8a3c4c7930f111ef64478aae86c713245fd40cf9c22033a073c36301cd1eee3b595c289bb135c26e47af8f5e20f229ac7bd0f75042e2c585348213042408549cb9106272a40dc709103508a63a482288f131e24a55473b80ca1cea05cc36301710f8601783e098fb11c48d646e98fb21ba2363cd970d8d309e48b8f3e8a6b023c29a4c0d9266105c39c4bcb83d63ea20d7c049035e477a572c12d027e3c7a11bcd2d1ff502b6056823724c232da11bccff19fa21cc67d4065979608dc61380652542218250ac4e721e10dfe50a929318190c6e2768031191a00ec837804a84a7094c18d844b01ea0dfa558cd6d156235ba56ac0150a19083618d820d24892b366b88d6f10f2333a057c0af2a512ac64398d709453094c1b7804493fb2dbc03f4997932e59b201cc03b00712256285801a911b27f45148ad487e70fcc4468d73112a334a446c88f111a221c6684aaf90ea223466a4aad90ea223463e43eb95ca2ac456643a387d62ab455f83a3155d30fe03688fd187d24ee49d92611ae621e46684c8d8fae53c262fca191866154c60d42e3aa1256ba113c22705c50e767278c85073a32c262bd057246131460ef828b0439311eb07807e984f2cec11b4b6f828a04fc7a14a3190be18d446347b7979242ec6b6887f199d1be65b78a310f6e317c1d28c8c81f3338407c929d0df2221c6714bcb92a208da5d4d1d9281245ca5b7c42518ae28c201cd47d007248c25a6cf3302523d9a584c7dd1dc12ba63158ee095c7384c1888e8494a3130c574476988424d9239ecfd304ea3ba238bc28d13411ae60b191b08c0b1f7416086391ad908de92c823685c718148e08716846f29442768031046e019435c84d1249a128c48f88ed13ca48c4247876905b20de406882e3218e588439e4ad1803e145c2234a8fac8e479c7584a75ac2e43144604a51846e01942228ef100d23ea2037c06f03d5291e0358e8a937b0c7412b4765924e3b0c13a8ec086cb1d941b249a9924e3f3413a8fd688630c4409f843092f31ffc7264931a18e14ee29d95492929249e13d8926846f019411b891e924f09c4709491f90c2245625188ed13ca00ec83f486190c2464c7fc486180ee249a11bc2d90ed21ae443093c70c0608da26ec4d909ba3bd2430c4ed046d1ffe0368db48f1b01b477946f78a1e5022032d25900c9196608e816480cb1964032847b0dee181467446f788f60b6411bc76909a21ae411b465980ca16ce23d844580ea07aa11bc2ab050e47bc416893105ee192c0f38237113e1ce2166c2b310c21114a7342478c7233e2072c1411925019603286b909a249c49458661048e03949c191072a1200ac3c689152b5e536432c918d184e16d42d785b323ae3744731845d1ce201fc09f861715a1091e03b8246828715cc0a1869c848f019407286cb1b8a135c330927109a213d4a20910722a61e34ad78163231a374c6e68e290a5e185416640e580ca49c44968c1480cb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cc1b683e104ad02f629c827918be0a5c0a992270179197e087937f0cbe11ca4e8c257129b08b44e84937821e45c433284cf0f66197a492c2330c81197e25980fd0cbe1d9e1c6827901de1fea32fc0fd09661d9c1c6c02b275e018a0bec17d071a197a37fc92b040a33ba2dfc11315e5153e32a8e1e892f153c52c4205893e3bc201bd4fd09de00dc0319509003647a488a84bf0c92125a087c10f26122a8a087c0fd040a1bfc3ad94831546146c29185212a1200ac1e1807317963ca424f852f19de11c46a686551f0a24dc2df84f50d822bec49280612702049c08795a4926f2f2c7dd866b1a9e192cacf952e8dff1bfc551487ba2c6476a37fc205270e193c01580fd00e62f2c37f81b71f751bfe13c84cd041741d487d91da840b03f410582051545082ea41820b0c1a18ec3ad8d4700e614bc5e5420b8eb621ea102c63b01fa293c105860d0dfe00ac13c807317961d6c2978c211a8e5a3488a820522e91bfe13c80fd0416183426485730c7601cc7de8bcb1f0a1d6c23384df0caa308449b8297129a3eea105c02b0c763ed43ad86ff04f21864610968d0a7e4454454940904160a5a527ca4f04f201cc6764a4f8c763ed47a1875b0dfe1864071968d149d08ce86d8231046529561e1917e9393201c7e3496989ea45924a6c6c5036e0afc4e480170066484c9d99154925714bc77848878a5e3f7243dc63b0dfd111e09f844688470e54211483b805e00b4896482980d63bf23fdc06b0f8d1f7e82189171e911f1e74589171df90e9e1d390328f7b18dc6a34767808e00b429f88610ea714bc2b2ccef148a15946aa46ff9f6a40cc30c968e8b031b7427d804a874f3f7c61340fd81fa1bfc770901705ce0e9c2c0870380da3b6a2c0c7591c524c24015954b1ffa128423387031fa60b8ca6c90190d5e19ac2c0900f24421a4431b872b0fce3ba46268f37003a04fc894944d100e238c45f89bf20c91606310942d045225d42bc89bf1ed62d6c2c04703854206dc80c46ff80ee03f237dc97510b11bbe0218a550a8e154c69890bd1b0d0e5e251803120b637ec88a92312c0212443ea84b3097611d423986430cc6527c84f92810a0e1e6ca4a913b06a20e5c077809284130824a4a4699894637d234ac031094623b426a8489a7da48c21ebc63703ca09e414b8c2118060f5c2aa8c1087af18dc0f2829704f2300c61085610a9228648638c1a826b145c34e400d801a04d21d3c0751f290a761b18ee50b5503f61d3904720960f5c82486af099e401c3ad8e5d1cc2398c72f84cd04f212247f186951dd201cc7db86370e563d1409f801d223244a4a26864f0ca61944403880b11c6236c46f9387296a24ac83688fb0a1e3ddc04080a501420c341da83a901c2469c3e3823f128e0b74489806b053a03f234ad007099a41242448fe31cc6397c8df8691906e4884267845103ca467c31b85870b0a47a446488eb03c2515c85e821a8c3750949a84611802245921ebd007074e133c82583db200e13d48b28011237d0e9e1d3903f200e411c1eb8ee921a626d447289ab20f209dc3ad836100e629a40008fb700d63d1477f930929aa40d424c925a87af411c81f84c9200e0f5c7f1848984f2091432a801f00d651fc77f89af2612247481a81ff001616e21ebd00707b6401c13c87fb0e121d6c98490350cd60a241cc8c2c874f0e9c82443ab81de30f21d3d00700d6496477f4347961e0ab2162c9171e650ab64388065055a0d9416282e9909e185c17442c5858a0ab4154861700ca402c43883650d3220fc03f842b159a333a162c06510e20ab41b282c5109e414c17442c580ca21c415683650552402c30882c500ca1844268887105f63084377860485f7019413a827100fe1a8c7f342c580ca21c41b28aa4855b0ab4427861700ca0bea156c2ad055221c4032834721c2185c41f807f1072019443882c505221bec7f3918d1e920cc41888c7518f21a4434a8c7b21ce2dd2162c2e7058a109430d43478552019473782ad05ce13444388439074e148429186bb00fe52347a486fd0c2e1f74330869907e635cc7f3833112d20c4455642ad90e2414c03282ad109e0bee3a682e8855b0aa4268887100ca410c30883d7068e122416288af06320ab43818fba855b019473782ad1fce1134b2b42c590e20bec42242ad85ce21c416282ad07550f5e265806505260a4403f83d71fcd186e0328e6f107e01fc41c861b1fce09ec18c88af17e1186e26886610fbe4a8a244c6ff0cba134443883470c3620a42448ab08c371bfc32e84d110e20d1c30d87bd09121d4a30dc4d110e20d1c37f87bd1aee197444384891ae910e626893f329d90e9e17384d1052653bca7f933685530aa43b3887b10e22c3c2e085bb14ee4e1c37d87dd1636014461942a980ca186c43d88710ece438415486cb1b8a1ed441d94651ada21144a6843915760e9c33d882710722b1c58c851b0f363e7c9544b19a40e4e1c9538a92958f070c2e18a4f0aba349a1d3d4651ada43848728539074e351c0de8553149d2aee26881f118fa4f4241dc87110761f844cc476790f60aa430d887100ca1d9c55d84610c7a20a255dc61b055221ec3b386cb1b8a21c40328aa5161e29dc3f181c703922aec158802b22092aee4768871087225342688065058a13dc11092a718511f8e268887100ca03e4436868b030a) (q (ReplayFast.packedGroup 6 0xc6a0cad437032a4e22283c637219a20ec91f45039842300c2b085490aaa286460d90c7182108264648415117d02de01880b1016e082225bc55f184106b63bf81ac88df19547644457904623aa01ac077006909ce122865504e50ffe24d8e3887c32ed445f43a7a6be46dc52843358062141c281881d003500d601a91c7006a0cd482780fd074e410418e90370a5e3f941388e651cce02cc76e83dd052e306c16d875117de413422b895487bb18dc0ab845107a62a0c8cf43a7863a40dc7f282710a5e245c7a380871dba03bc7f28271074e1d4492c904c874f306c14b845102a65004b1b8afa866b00d419a91c6873312cc9264335806a0cd47338751209a0b8c76e4335806a03f418e8edd206e399c171904d0a5e19ac0ef83991932353a18ed3091db908d6049822e841718dcaf18690821f00440f240bb9fc20c447a140358eb600d2059d4830a7208c49c340878a7e0d047d64035821e00d41cb803d894600c47d384b3092244dc88a8235007a140c1188476807b415c29d4035821e03f401e808702e200d405993870176082c297903b0c6e09e4610854b0a9a30cca258a18817703f4087803d010e05c401a80b3270e143c8c6826d017640ec7248e4d1e7e1a4431b84cd003a01fc09f8243289a237c47d831d066a0f740a585c31ee6232420481c3074e3bc21eecb070a962c6a1d3c1df00560b8c022801b07321bbc03e867f014215346b643359ac2152c6c0431d9a8e2bec6aa814b0ac64b1c7b940bb81fa043c01e808702e200d405d80b28487515c85e91a6817714bc6a6823904da46349c3828900fe01ac05d8335063902ee2668e8b003a04fca268afb11b6052c2e18ea11aae1b4ca1e40b381fa043c01e808702e200d405d824303be086410e80410f86006c28380b30a51090e1218279183630441de854701de2862121c52f041709e460d40bb81fa043c04380bb2066029c2b98289048601fa05dc0fd021e00f40438171006a082c05d833580861fc205dc0fd021e00f40438171006a082c144807f03be14bc6a6823904da0c7403587fb1dfa051457d80bb0162469c020801a863b00ac17180451a3642f41d342398faa1f441d3420b84da11e4259820b01ea03b401f80ef008644ac1de852f0ff635345d380631f161a0c11c8d4e841709b41059033014e0ef42b982432afa01fa121ce4d111e262c88b90d320720b8c430420b833e14bc3218a451a3e515c2ac8c711a8e18e445d88ad066a331c1da8d56806b11c4331803504f211c412186630cb611bc327820b0a5e0c7468f8ba71746355416b85572b6d082e81d8e491c9a18dc8f484cd0e564d3c2e2820b1e7d0c762978643148a347c84e85590f79082e403954f0d1900d6121820b04f2306c6088b610a8e286416b81df230200d45fa420b8c9e0c74077826d04160ef66139032863b085432783bd213a1f9c22b828906390cd65228d1f18e2331c3d7809b06690c7603f831d0a5e291468f8c71198e15641da8d47115a355a1dec28900fe190c18ed033014e15ccac2912f111d090e02190c5042209e462f41718a7e077c06d4087807a126408780fd04f2021c05e831d0ea60a5c12183bd08a205c426793870c6e2f841e981e50a42578c3f384bd23d200448cc833f0cf619320b8c24307ba0254a7a80ef02e1090e2a78fdc82e30ef4228854f1fc2221c7038e031d8e15cc3068a45198e2e9c4f0836701ce0ffc121817120e50f7613c854f1fc2245c797431d84f2010c18e9387217a0f741de83d3052e317a1dec3bd1fd10f4e31b8837139d0c760218041063a42f41e983dd9fba195452943d38a5e35346aa86550cfe01ac6a78ec7036e346a1dec6550a5e35321d3cd550cfe353a18ec279225611e425984b7063a0e9c6088a190a8e306a1d3c2971152054c00c80c506da274218ec3a704f21fec321915300c61f441bd82b7223502f629f968d06820d440168a34810f09e401e810f01fa193c238846f046214e404380ef008602f41de4087846214e413c80fd0c8e021c05ec753052e467c81d8fe90a5e09145d3408781fa08c429c86470be2021ca2b87b30fce0ddc19e83e1294603140a9807f052e430c05e4087846214e42f8827901fa1d4c14b86ff115253d473d8687010e319c20887c1063a0fa41ee83d30cca220c8c791a526d213da3a9cb611836091444346ff87c203f2323c279218a191ca2c8c5f052e1bfc8cf83e08dff40ec7a5852f148a347c04d8c708c8f1a1c3e0836d0426199412b86470c8a2532343cc5f260a0312321c52f148a35542ae8d1e87c3193c1dec279074e082e10592590ff5082e266820b0fbd08c63c293e2807b043c07e803d04620ef423b87f11f12515c5c643bd81fa043c01e8231009a198c5d1892484634dfc1de80ef046211dc83093b721d61a1a1decb41046211dca4183d684634dfc108823104f2300c1de8c2c807b03f401e8477290611d4259838d07af01ac37f403d926e1e0c321803d07ae2e8c32043d7807a013205ecb390df100f649b86430c8e1e5c2f883ed021e02f4267911f07c203b401e907f1cea4ebc1a58327012612fc32f84f70e720f5c435465f82f63fd21f0c0bd099e11cc9bf89370f2e14e408780fd07c20f5c3a9903a87c316bc51540bd926e043c07e80bd01de4edc23984b30ecd02f69bf89370f2e043c32f93b7017a) (ReplayFast.packedGroup 6 0xaca418d4f0dde08e40224529806a071c24184d1066a019417d8529005617543a885da89070cd42418e4d1829176e297866b1a9e175eb46853f184a01141a08a888a5320a42eb8860866b1344251924d03e2197419a85288baf18342b984cb09ca119c03591db1d161f1c4ab814117c50bee17d87de8bab507c33a93b708f108e658a8bbb03860b5c66c41c7806a0194077849509b2071c82490350ea219ac0358eff29aa45d468d86ef1a9d071e01a806501de125426c85d5047245d468d85d7038e40ca2ebc0ef22ea346c11f94d509324a7c04a84cb0c1a071c7b98e471c961d4409780b90bae0f5c61d8fdc8baf238c47088d12126450c287854523aa35f205ccd47148a353c57d866d0171071e2978751038d0f5e00f827100a5071e3358d4e817306ec0e380b8847300d42ea841110520194077849504720f5a24ac4d1094649340f89495167600c428f865720b2125468c835112610f5e077806509b21d4404a91930c1a14bc6a385c9025e2bec0e38cc700d60b5c6dd8db7174e346c073423981de23b426c87512946147c2938f59028e13441eb8471047214bc430423995f635340a2823900fe4acc72b45d581de02540328e691cda0bec82184cb0c1a0ffc98494d522ea4a7c4b39039093208fc68d8f7b0a5e04bc26c80e70aaa30ec7f345558a5e007c02988e311b6248483c920b08fa002c99444d9a9064a2c04340e79a8e353c5228afb0376071c33780b99696331c05c890301cd0c16297849b060a119c2b98d49276a255c4c8847d0e1e1772241c3bd04e23f721ffc06519610dd635685da80bf017c14c959f1ace2d442eb85d50e3e49549614209841221ba09ac95f11de4f6a07ec52f06e903360a5817b0aaa03d40e64035819a00d407e831d021b40242638fff1dba4964abb901c819b04343da80cc821b03f401a8ee1021a03341ee84d900da0ffc98484a300623b648b686210ae643b43ac84a1028204d21ffc45105ce003c24183ff1ff6131432343ff8ae600ac26286130eb253641ff849926be25bc4c2869712aa1a4479885691e711a5e6e68691828227ca1ffc7590c1e15cc5a0968d24b20ffc80084a113f208a2309c573098a13641c6849924b21d649af896f12da440c30986af227a0cdc7e646139faa3ce4258c27f11990e360158b41071a01249d7908109ea56441a581bf250d120e03684c509b2218476c90ed08ce15cc30781410936145c48b869d0dae1b44258400f80da114426280ef02a64d640ea81630c16120c348857329aa1264228935902f6058c26284d924b21d649af896d13021a5c7b29001025e1abc0074483898a0b9c49688611db2119c2b9849b04521a5c76f89911326265448d93b512b225cc90593c10e22002c01180010da21b3476094990089033608680351dc203f42418f91044e00ac9848ff909be033441b84cf0c3214bc37f8f330266038c1ba8f6702a2421c0b78afb15fe27fc36a884b15ee11c488e40cd844e4c247fc8f91099a401409d8613019a126431d81650a5e3d9c3698f3301c64e7c4cd9422819b15cc11393091ff23e442668e2305ce295406684b3201611cc89e850f1306499a37fd11f114e12648f98f668da705340448af52d1a520c05f469582a60752326c12f13d5120e01a810d1dc203f419983dd20090cce18184a3006245b4799891704fe0e5c7e743039ff214bc7708451033e1334711839b06063b5c03d88f5129e0ccc2418f330282245c28b8a7b04fe402c1718fce890703bc0a9935928023fbc7b3812f159d0c0e24f84df0c1a15cc71182e7277a009498a89e120160e247b381630d5a05240e580f501da4da4519414f896612e40f2410d806a3b8407e810d029e0c0c22284cf249a1a541d3cc7d03e10c0e0868637029e133c18184a3006249340f888ed0a36315c63e4303898a0b9c626848300561934a6c8759074e386c39582e30aaa185479890011eca27ec18143a7989a185429783a686071abc181464d989a0a5c30a87591841120e43086150a5e1d641d3cc21074e351a22bc7d50929053e08684571c263e4409c8c4d044e4c247fc802b099a133c0b28f670b12030c799818d11b641e48ed89692015030e8c6896b0a46053c04480c288af18dc62684cd1c46384c17384571ff2137c29780b5027e1a1c46d907909063b5c92c91db2015120e31b84cf004a32e40a58589269e52d428d85212906208c54a879b09060a5c919866711d6468c32640b59c46165c1738f33016a148c86695ab01de1cacad44687803a579222bc637099e388c17384d5261249340f88f331dae143c28d864f003a10242238f671f9e115ca5a43a782e20a5a086c3a70f6a384c80284cd1f224fe40a28227131a4c244728ff923ce407c7e7810d20150e9e1d386868287145c0a143a79c263134262860126121d6425083a70d233fec323d57724b2404a300c06d1db215cc40b860f0eb2180432390ed093212748b6803110c11a1e6268e13200a133416281450ae64c247fc860d093e223c4c1898d20f223946ea920a858b31348028687094600c48b682c48d0f3b5c80285731c263fe4012860d093e482c934888e8cc71d141b046479db20e9e40b8145074d157e0ab8637106e11440e895dd118a10840ce4555829616240bd9415232e56422a4c3210056077c14482070036502ca1d453baa82))) (q (ReplayFast.packedGroup 6 0x1202294c4cf1be64e1a283c5830a0e3b821e9d0090c6a388c7a990050a5213ac1e98451057a1586251913705be2e3c476894913c90f4e804900b00fe485c1e94529a00a441c76b900b09d21abc26686351ff2119c012852908a20af4799801d0a2e15f47b385792646020449a895711ee260c05085a50ac24d022bec4510c6a0e32294d1071dae3fe40129005201613a435784cd00fe0a747b3934307a73ccc00e8662853b205c2338579264624d44ab89830539039e7118f5307a614a4802895302c611a42789009099a441c76b8ff90be6259401284e3233e3ccc03f8c4d0d0e236c4738e4501cd14a67118f530a520f4e31a84a307a600ec077906f05be2712294c4691ece15e480484cd0c6a08e42288943100e0af4799801d0a2e02042d58983130e41b447d80ff0d720282283c63523051256623934313f910e6251918720c10f4e42f80310c6a128ca4a923100764df429b912c8657127c99642c988a20af214fc73503a5070e01b91070386104214dc12d027e3df49a18f4a838700dc8838edd053e00dc88381c3053601ac77e8f03061e441c03f82c90d5e1d2c8838db9006213ac646827907a63a2c88c864f06550f4e31a80ef02aa141c0e68a9d201a0a5a195c4a320c10a6e883806b05360cac03f8451099a09e431a9107071a3a842bc82bd1d16007453485170102273446f816311f623721c6c17f0292074214dd10700d63c0c3a58361003a485c74541c3a20e070c14d807f00d63bf4187c4cf0f390a6e883806b1dfa0a6c164c12d027e0b2214dd1071e061abc3a585831b6e36ec77884cd04f218d40e38ea123063a2c00e80810d0e446489488e311b6237c327880b102a26fc89e88fb270e15f4287829a838f18d40bf90bf0296071c06a81d1113e181a14dc0a501424cac328830f01c20a6caaa41c78b0605fc85f94b501aa573a0e1c1c703850cae0a0812f0593246474541c7a20e01ac781845104f218d4aef81c70591070e2668279220e01fc0358f031de2070c23384e114d24d4c3808e8a853f00dc14f84f1220e01ac77e83058b06133c8b2429f806e0a7c018885f0c6a179c883806b1b72128c918803b0a6e44b4518894326fa1ec45d19494853f441c76e823900d609e414f42c994d23a2c15ec0ef0d290a7e23491071d4204bc2bc8db908a2250c40384cb10be18d42f384f10d8a3cf455382bd053e16ac4c688e514d20f5c74587111d8d0a7e6dc850f0a2e0b2474542398b2e217c31a84f10d8a1cdc55386790f061e448c483e12309071e76e88e3137e445c46d84cb1726201c462884d053e3bc475085792279070e471911721a63b720ddc8292009050e5238f3281cf1b143e290f881a73cdc79c95771e6103363108142817303bc24a4037806a019436580371b8a02e403b8ee10c6e20cc58e84390a46146c29086bb253211c433086571f3e47a4554908f03862aec27b40b9806e00d4268806500ee02e419a89670baa033480c900f1ffa3cdc3a7806d0cd618840a084a10a2e233476d8d091ace2c54698826d005606ec2389484819b12840668ffb1e6240042b98859236e1a42066c4c72aee3ce480986150a5e145c2b986910282260c4c3869d20f225f423e86850acd02e601a803700ee01940778495017240648078ffd0e9e01b4335885909423b6c4b694d522ea41e468d86ef258502e601a806501de125426c8967006e01dc77084c7094203347fd90010c2a15cc42c896f130a02e49458a710a1e08dc8a140b9a00221644b791e50e9e386470b80ef012a131c7e6886122ea4a7c68d8f65025e187c34e80b91c26151c0a98a00819b00d401b807700ca03bc24a896709b23b84263957700da12840778095098e1b2c76f90131c5a38ac8ba929f0c2a14bc11f8d1b1eda04bc07380cd18763f52066c55504da2e7c493405f8c2a0c1201bc03509a201940e3823900be3ccc7708f532016401c711801d0c6e20cc1ee8bb9087252d403f826d0a1e148435d8f67024e4a64040864f0cc2195c7e78311014a23fc47b892120da41e4720903d23b6075c76b80371ff1017e01a81c70472134402f904b1cbe398c7a2863710660f7421c94b500fe143c35d81271eee4a64040864f0cc20f447f1405f806a019455d8035038e08e41c6950900be3cfc726903b0c6e20cc1ee8439019a01fc28786bb024e3dcc94c80810c9e19841e88fdc80bf00aca84832b0ea208e426880650a5e127c8ed895711f2246c1e9801d00be39c435f8c1513b232747f4807f048a0c4409f8b4480bf19ac27284d10c6e20cc02f94b5163a3fbc09384391a9e2bec06988d487a73d2c6e8863710661afc21c9299290611c4677438d838e00d4430806509ee0cac3a8823909a214bc0358f051b7236f431b883307ba10e4a5a83d529062bec2da908e83872d040e1838c865708e4268806520a239bc7358f490c6e20cc1ee8439296a01fc28786bb024e3dec94c80810c9e19841e88fe68473463407792890a46135471e81550cba149406283430fa239c41e9832a838f00d403281c72016401c80284cb0ae6183411c8f33066a050428b8a7b1ff108e6803806520161394077849511b23fe426c84670a5e476c4ab895b12c226542ee870d0e2a353cacf8c48838f00d42688065038e0cd42ea8529209240fc81a8f4500d61d4424f866b0282145c77f8d091a62) (q (ReplayFast.packedGroup 6 0xa5c0ab949b200e04560598114848f025c1238ff887c300dc3ab80e7812e3f3c8028037101a09fc43885db0caa0ad44d889b521262394a8d8a691ece3ccc07780e6848f00dc438944726ad08e62678fa6837f14bc53b80b317fd06f64b7885880e3135c038409780ee06f401b88710472128c0df8a770ebe025c07780f50086091c0ab83e11e5e1f7458d812700d655fc76343e1806e1d7c0de8097008621c42f3424784f21d7c438807f052e10ac5b082cf17ea55ac5e64097837a00dc4388239094606fc53b875f048e055c21f852307c23cbc3ee8a591636025c0938c83271213ec8fb443f90e229dc26793870462526c201c5390fba296469b85471aa90f864388a770ebe11c4182c7dd0caa3602123c2790ebe01fc14b880f143230cc61a85630aba30842dd8c10837f1d7c4388fe120661f7432a83e1215201046c0881b00d6410c0db8efc837b08e413c80370ebe0c1421f8c03052e02543af8871048e133c0ab847315c2049c9c485892bbe50dc00a858118ca025c5178403037e06f443f87690b95091e3af8871048e441c4144247a0a6091a21fc43f099e11cc24b803704f20c1425b906105ce01ac2818205122a31f2281c871080603d40ab875f220e153c0c285510b76140c2b0c3e51089154637480f9024e0724a5a454faaa2255224bc43f006e133c239875f0a3641844388047009a101c86b85650aa2125a25bc2790ebe01fc14b84b70856203c61a88af17e910fe11c80370ebe21c421f80ed00d63bf49849107206640fc82986390a7e5a3a21fcb4110510c1611c80370ebe0c1488f8a47223e37446e784cf08e621c498491071fe23cfca418f451e92061421f44b780fe0a5c4078c35186616ec25b43059e8653544144239847200dc3af82790992145c1824239806e1d7c43882390a9e03bc79786230ac2010c2f3c7dd07c115862cb80370ebe21c467c8cab0c72441c745454f847200dc3af82790b2e176c2b08f2f048a1f742a74561901a165c13c875f10e2054c073806b0c46158488385e71d8d15860a988710c7235bc0e68c21057a104c2b045e79d422a1c09783e121522c6a2a7c6550d56429491a43e1848a153c84e8bc28473165c01b875f10e208e4077862319563a2c98491072d1a3cfc31c968f1e8908e624c80370ebe09e42cb85db101a2d04173892d008e489c017802d02860f84438815301ce4d649c990b30471176e438807f101e0dd614b83748873195421c45b58fba36322b0c8710fca4ffc9b28844887f14bc6ac44398eba2034ab68626886b4da44ed4375908e30d2182c141101a29a43be88e1095e580a11cc15310e2414c31c8d6f1842073c3b483e9221632dc6d180c481cf054c9a180890b26414c31c88d7108235ba01bc0e7086a00dc11c806501ce1b2c6e28abb09a20dd431a9107125a2184036849b1dbe1d3c33583051dbe1d3c76c86211ace175468d8a3d0cf50c167e188330d7610e423886fc847300dc8838edd006e441c11c8375125a3d4c770830509d61582182c037220e0dd4073823900da43b4770863510c2135c24d83051dbe1d2421f8ed90b06133c0e38e9b0102049c26b849b0e9210fc76c86af003a131433583dd189a1a3489488db11be4794403907911f625bc2e2847d09fe112e287933e887f050431088cd08222c1c62681491d350c1688384691d361d642788411060a3b6221cd53320c1104631085170af204ac34e43ff89e2184211cc0e7006e441c1ba917d047201b476c4239806e0dd477083d3006e441c76e8375006e4d0c0738ee101de441c476886109361884233910700da3a6c2bc822904723b7a1f0c44b087e0d5a1bac07701cd04b624894251129039e01b80e7025a3b847a98e230c6a0dd47e188330a42146c35d92990cae3e7c4e5885d07c10dd6032900b220e3b5c2748635200a132c268829b00fe20d4228857d1ece0af479983351ff2119c24f942f12ae4794991837514d10a6e80284390996019480591071dae388c1ff83351ff2127ca17895723ca479c14d43ff89a2132c8838ed700ca03bc9a18f6707fe3fe4275913703e2525432b905887ff01948058e23093e50bc4ab91e50c3e0a6e60a8fce825b039c01b812d023a0ffca3b858300fe48ec14d43ff825a00dc8838411092a18d42289107071a17240978828825b039c01b9107025a10443198065220e3f0c4198b1d15760194451886100d61aec78192990ea2081433584712a6504b601b9107082204b40738065006e441c31a883508a223241ff84d1066a1754430806b1dfa3c0c74585170ea219ac66c8d3105ae42f45dd43ff806e0f4c096c037220e104403f80e7006e441c31a85b5025a132c414412d80ca134419a85d504ea0ffc0968143003a1a1c46d88df20f223ec0358efd1de2145c3a8866b093e359c23e925b0a9a4b7a2dac03701ce019488380ef268613442da84eb226e5254a4f81f08b6b17241ff88290a0f04b4265857900d63bc461d87510cd6127c76383d7048a238c46d88e111a241e484986a908fa15140e1c54b0b4904b627484e11de1039e01b81c31dc2039c21c9005025a0c3c03f43d388a218d415e412d825a04fc1e94439828204bc1e9cc971e65039e01b81c31dc2402407383d3061e141c27584388a0f313403f91071dae402c27484cd1ff200942838f330d0e236c83c88d9093e) (ReplayFast.packedGroup 6 0x3260328f03220e0d1c82440978d7e0a34924403f807e0c7401f809701373b74883810d202d025e01f831d00ee00dc3b1803f1cce00dc4388097013629dc3ee8edd220e0dd417190471b1e213c826409b812e00fc81b803710e229dc3ee8edd220e04548234097807e410401b88710136188c3ee845d012d026e01f8fe5006e00fc820862310e209143ee8097175a4374854948d26062de45058b9b01363d1a04bc03f006e21c46b68639220e3b7201fc09701923d4c01f84cf249a07c4251803111da279463e824b24621f5c863938d20dd00fe07380c9006e21c404b8a77244200fc3ae81710056441c1ba862b29b2552c13b81570512126c0b7880701f22ac465381c1063105be4388a770eba0a240ab862b220e0dd426781bf02dd0a26438910706ea386c7fe82e30fba487480041bf82ae18ac3ae84c510e229dc038896f22061f7458d8d6d0b7606fa0b7cd8d02de03e45588d570392154c52d42778eba131426788711c260ac440780f90f6e210c2e085bb0ff22c7c2399387076e1264327956e82e300dc01f875d01ce0324438809714ee4884267817102ae09dc403910902de21843ee8d550a5e1c0a13bc157006e1d744388a7710c2135c315849b0fba2c9c6b68d8d163625bc2dd9103037f4e1c3278051056905c63ae88711c26203c43084d70c56126c3ee8b271ada36344ba85c11086269458d87f9113a0e84657403f81ce032401b8871012e29dc71187570fba00fc76b910706ea0b8c8038d8f109e402a01fc0c9006e21c404b8a7701ce1d5c3ee9221099e00fc0ab8b1b00a20a24619403f8eae3fe424f87dd1a1e21c403f8171101e010401f802d1b1a29641ec88430a7a1e446aa83150a8e298c2388d3682e31d5c3ee8ff9093e388c7a9887100fe31344078c331b1a444c1ec884303be26243fb801b053203549968d55201614bc278900681cf01dc01b875f019221c404b8a77099e05c4403880f00fe055c88480e7037e09dc1ba80f9039207045a08319a2a612ec51f847103be0a241e4836b043909de2678807101e01fc0ab9109072e133c403880f00fe055c884816f10e229dc3af83231aaa01ac4958efe82e3025c13b843904ee00dc0648097063205c4438910706ea29dc1d2875f04f20f842dd93870c9e0ad44d8899f0fba30cc44e83e504220b5c1bf43e18ac230820b8c319019209dc01b8097099e21c453b83a51056055c3af84150c6616ec2d882e7125a01ac969851d150e3a2c0b893eb024e2c6a18cc037012e03244388a7704ee0e9430583e1220e0dd442283e504f20c621f0c60b006e025c064887114ee09dc1d281570ebe09e4173892d00d61cac5438e8b0c2e30cc58d81271dfe0f941c643a58ebe10fa1bac7d305c6061213bc0370ebe0324438809714ee4884267807f07c2210c3fc8277006213544f281f1249a536419682110b860e9213bc097019200dc4388a770ebe0f8491088430fe61fe403f842b04ee0fcc1ba802b29f65364158884517ea17042dd8a9b19462b4a1bac42b04ee1d7c4388a77082a16ec9c3864f056a26c44cf8375113910561918d6c87c300dc03f842b10e2363466e806b07c10fce064803710e2025c53b92210c160fcc1ec88430fea1fe43f98845131e077c1a080f52316200c29e847113850fce01b807f08561d7c064887114ee133c6c68cdd10fa01ac6c88a87082a441c9d0886c837f21c42e583f3090e2ac2073c80710e2182c444889110ee172c66d84871b1d032604b803710e206fc064875d15d21174073880d161235b40368639220e3b62073c037037e21c404b80c90eba117424b8ae901ce441c31c899881cf21c40738846892f16d401b40c9806e21c404b81bf200a20343ab87dd08ba363406488468873128c018839720b637ecaef84eb191a124460f850a837f01dc01b875f012e21c421c827908ba094c14481be8193077c14486c901ce2104a84877f019111765d690dd215242749dc443f851209e461a4439806e1d7c04b8871108e01fc407842b19ba01ac8508d8d07c31174543437590e20c8e0358a86837f21c43f4916081cf1b24073877f1081039e0ef82891b521b2442080c98f0a1e0c19140b3898a2b0425284af285213fa04bc375099e3e9c1ba803701ce1d7404b887101663f340368ec1220e06fc7e940b386ea00dc073809704fe0f84883954b0c561d7413f84c510e229dc0598439093213fc4b789752206234421f880f1c261f7432a8c3301921aaa21fc27f13b910e6015911f20c22d0484093af009208c4076822f0cbe024a1f0c037012e039c1ba862b0eba1314430849b00e225d4468875d10e229dc3ee8655060a30cc3558d6d04620a5c06486330a710dd60738097006e0dd4984889309464c24018875d04fe01b476c891522da3b7c1f090ec86eb039c04b803710e22ba43ae84c506ea3f447e6849b00e2119c4b7806d130a3b04a8d91071eba14d4a20857304523f521bac0e7012e00dc4388ae90eba09fc03684391daa3fec883880d0c723ff41ba8d6f1842245c9ff82bd1e6110e601b80e70eba025c4388ae900da131426b84391db2126c038910712da403c83c852f08fa4964ac5443981ce00dc13f824789ae127421c40e7806e091c3ab823901cd0f86357877c848f00dc3ab809707c2133c7fc8fcf04fe00dc438824714ee1f741828c3308e2)))) (q (q (ReplayFast.packedGroup 6 0x56c476d409b81ce01947098ed71ff240247998025093e3134266868707fe0aa446d403f805a00dc07380650e86026c1258469007e384c626817700da30fc24e80b31db105de7098ffb046e05da01fc03701ce0194016824b10be11a431a809b1c261d0c76b90051ff212542668f67004a205c24f84e3189a15e414e86ad007e26ac46d8983056a014c2d58fc70c9e000c2878ee508f2255c680890925dd092e016809b049600b47098c4d00da180476d424ba0120b14803402d805a00c42518317051200b418b80370156019427680e7226e1c9490b8941039f092c0e7428985120c6216fc4a3006244dcb0083af0731073e27691370ce200c464684a3246200ec01e82971f9218d423482df0a6e34040af8b8f225a0c6c942937f151a15ac2ec40b78062128c077804b09da3234918803b0c6a403429b8d01225a07c492680b7039d0c663b98036862f128c2679061249a31f4267924d0a36148453e8031006e02ac2768c8d25ed0a26268833503e203bc05c8657009609ae2759059226d092e1cb8211894600c491884ed0a6e0b7c5c7824a82872044648402d80ee00dc016877309a2039c3a1807f042220cc31b94b50486050c0358f031de236f4750866b040a09d40938081182a3b1c474824506222b7c4ab89a325861aa42a58c771a362dd2121c5232b55084603f8037005a1dcc268874300d63bf47818ef11b7a19ac1028c151d8e091410885d51d1623a41888c5316ee318c4ab89a300864b0c3548553143d084677884cb028a141c8f38ea111b64d0c83c91db1dfd05de25080b3902e188405940d78d4238d487f403f91ce41e42e793170cce14ac1e5873a805b01dc0328289006e1d0c1e280e700fe00b42678637002201ac76e88611d16133409f868711c6236c88b892120da41e406b8ec7007e201ca5a881f1d423bfc2bd925d287a0e04356817681af195406b417783be1844397826a807f08146de8ef1099e02ac3a182b50dc2193c356938704860ffc30894831dfe1c9c4958c0908fa208c33f8d5a802318dc0089182805b01fc0328289006e1d0c171806b1dba3bf40a2802d1d161a1c28b8318805b21840358efd00fe019476e881727b200fc1718289006e1d0c1e280e701de00b4077820501561d0c0ef821129463a840bb88b3115622c44e181d301aa32640c4801b13ee03020bbc57901de08140a288171b7636dc0cf8317289a0004001829d0d621acc0bb85110b56262c4c1911720f2561423f86530a5a251a0bbc579028a277c489831d130641b483c93bb0206482c23f83830a6205da18ec70910e23f1c64d860d1dfe215442f8a5e862f03bc0a2881711b6238418c907921263f1c64d85430aae3b945248a5d0046035418b923e8423051440b850f0a4e11c42368319289a000418e8957130a440c108431d8d8a482c2408eff0cce556c3ba4319902e238c470911721260846728859a805b081401b80e70156011cb02804d005e00b49bf9541225a08446038a0f180a22c42b18bfc84230844516847703a6466c31a88b11dfe24ac679403f80ca0b8c03f80370e8601ac76e8efd1d8e051432a803f23cd0c5600e844685c713344f742c189ae4f32158c96f23ca479a154d0790cd109de0ef80ab13b6081c3968276852b134c419863701560a54a3b940303ca28dc94185870b0a533c46187d128090a2613a827917b109de15c81570c6e20dc22888c30fa210f40e8424b806213b4646853a83830c4409f809e837f013497994b2830b126c208417193663b9a08ac4a108210436458943481cf1de40328776817b09e41388fe4807f238c88b9584806f00fc0328abb007e02f40c2810d006e386c60a4037807e06140869295093200dc4388bfb01ce01941b280bd022a0324574866b00da1f7476c8d8717e619ec0178170830b039c01f8065006e21c41b280bd0056441c31582a92a9612847fe90190fba05c426384fe82e319ac4ba897111a225f490186a90c9e08fc6be816f808a143c06f856e821b04344308115807e00dc4388a7701ce01941b280bd1ea624b4064862b0fba35b440d8633270e13dc2d79200821b2184073803f00ca00dc4388365017a032424e866b00da3b0476c8bf312de25d44b691e511a241e4a4080230fba05d43548a69047e48fc87640e7807e02f47118c15021a02f401f8065201600dc4388365220e061480380e70fba213c53b8d8e821b02f47e7803f00ca23648058ff91c4600dc43883651ea604342928a770fba206c6c393871b02346c2908bc313b20cc40fb8c82821b02f476b8fcf007e01947fc88d9006e21c41b284d101ce0a6c24f87dd00fe173c4ae86bf051a234416081751865039e1a39006819301b476f40bd80ee00fc032803710e20d9403580bd25162fec064802b220e0614a6c80e714da0ac43f185bb1089039e4388bfb0c72414c4cc40c99b7a305205ec06b007e019401b887106ca032453b80bd01ce2764883810d10e201940c28a77022a5644acf816f241a40d20b7c66b2885045603f842b02f6328c3ee8cdb03722c6a086c87114ee03bc29181552cce100a073cef11d8e2a1c335824501cd02f601f803700ca21c41b2806b019229dc81c8f03220e1f74824852f017a3552064c4d110e20324086910720a61afc302410d89a201947788ec70cd6091435f8a870582039e6c38d1b1785) (q (ReplayFast.packedGroup 6 0xe6c0cf802d0162182c45288b7000a0eac19080d5037614bc043888d15fa2c040608ab2810f04bc2e440058ba211240a980ef012a11ec1cd819f010e02f4297806b26b23bf47508163025e00144468afd160203063d190d88163004401b82c901cd00b6008803701ce03bc03284510fb6590c05e830d057a182ca548163000a15cc0dd40058a5e127c26f85df13c226447808ec71236091432a8004802302c42678011220e4c2401b874301ce18dc060802d0ee620cca5a80cd0212384c0868ffd1e62131c57284a1003a4f044b791e50bf226a40294177a83e19ec46a8d7d06a2498a086d1072612131c069813f003a04347b580810bf23f4c18891e711be479447d896f014a027c2ac8070821b17e48839309098e034cabb88571fa9042603b80cd816200dc0738637099e00b43b98833296a0044984802b220e175c060807f019a02d48058b4d11b23fe48038f670a5e476c2bd8957121243f492e8163070256449fd90ad11d205dc7e740cd816200dc0738637099e00b43b98833296a17e403f80b1006e039c31b84cf005a1dcc41994b500224c2401591070bae259c06080ab0e8623a40668499021240d48248f451fc63ddc731866b027e00741378245062202040e78adf00a624a44ab89a3137212a411792c30d521c6c2a582d1156a06e462d41098c6e133c41994b501824c24055874304ea328c0848f731c9a3f7479f80810af609141888adf125208bc0b190fd121e0434485422f96da564414c82b705ba41bc94741cf91c6237c086c92111f62d0a084c0c1195218dc2678833296a328c13a84992612441c4b3802b0e860424297810d039e014c254866b258625744df88d10e361c6414c82cf109a564403186a909721f6491d81b91185073e7e288da82f71564052410d89323dec7f38081048a0c4456f8bd516e6255c379847d1afa31b433f90bd18e50426419863700563d2479791db0cd609144ab895d23ca26fc46891e70d5212a43ec871b0e320a64426959100c6230c25c81b9247503360158b4100922a4c84080ed0a3608d2060c63701de05540868242816300448839309006e1d0c016877312ce02c47098109018202e424c80cc82ef0c4463740cd82f6384c26180d3019a233413d81770e7906b628b811a8183441c98480c102f7404c7fd9663201d0306a6a8499253e53d407791070181046e3078af0818334b42618e130e8630ec0608fd3056250b2060c6bf1a5a130c70987430c1e4d7c2b9896f0d3a4794484850f1afa1bcc10991d9018209a403e838124e6479c7ae4109a61200ac88380370ee6175c4b380e700aa1d0c0cf8e211c3a401446c8ff92016401c2b9860d0a5e476c4ab895d12b626144df89950bbe17740b188512b220a64856871b1a8a12a435a88bd00f6331447985110b4502ee188852f18dd02c603b80b0817313440158b41009211d4239929520fe19741fc822e816301fc0588b6f005a004498480370ee613442ea910702ee23a405c815f021240cc05d90430cd62ae2084c27519521344265805311c6236c46f892120f223ec084848323b60bea05cc01102f6564401b802d0ee602c40bb88e9261213442ea807f220e09d405c90330176410c81f852f0cd631bc5ed825b023505de94581ad182902e6265807f04ea02c45b78037005a1dcc2688011220e23a4654805311c6237c49088fb017204267a28b5d1fc502e613a84cb16de32a402988e12126236c83c817b2b220adc5b680370ee6039c883802b261202ac2418573017241bc0228de715b20d0485381cb0a7e182c45885a50a1e35f437981090df102e68ed8e6e816301fc008802d253e311c01b877318764c24a7a8d1b047e535424c910709b24a7c07789670e8609d405c9033208640fc297866b10f6476c2248a431832193c4ae895b1afa23444ca80b10d52058c2b185de817300dc3b986bf18764c24a7a8d1b047e441c26c929f29aa03bc26880e70e86539426580b90fde095c56c834306da073c382817708e240d4824866b1832303c2a38a16839f02ac41086f1191d05de24c84d10e0a1be432784710702030403e81770386040c485890d12b2238402991e70002496c7ee41c390f63dca0bbcf7b1fce040c87b91e68173132c883929f29ca00dc3b98c3b29ea08fca6a84992612259c3a186f31afa143c0588163017240d48248fe30cd6479c47188db11c2234483c90930d52070c23e40b1a9ea03bc0159591045a096456c801b0162072a05cc4cb0c1a450c4c1898d130223942ef91e7110d00b692c801180220c5c0088037005a026e55d8772807f13440f8865701de525413580b8805b00dc0738011005a384c055806509da44dc3929217039d0046430802d1c26004401f809b006e1dcc064802d006e039c31b8833048643b449684cf296a131c03695771db63f0c2878c151d36020400e8e13027e1d94760868d15c646a204dc03701ce18dc2678773106652d41218e231dae3fe48058f331ece2d34012801d093e02040d2925b200e255c7e188f9182a143c5e980a4807f00b47098011007e00dc3b980c9125a131c0368ed910b205144b791e523ce3054760403f806e1dcc76b8ff92016401426581450536401c24f8a7b262a324c64f4011807e133c032802d006e039c0088edd0136039c70984c510c243b424e82811c261d0c1ff806d0d0e) (ReplayFast.packedGroup 6 0x134435f828d136e3e6c97f8b528183126c46640bd893a53aa05cc01f04fe1c1c19b40b790924e5432e92b2816b016438f40b1900e026e35f964a81232fe404888eb051e163c0be855b2059025e94586612035021ea908901291d01de75480651d4d01ae77c80651ded00fea189242807b1d241b04039871e02240a69479272647aa01bc321036658b48dd940b1f0e0d5a008c02b06e616fc022400f8056063c4298a78800b004401b80e708a202ac007877309a220d40028157052a079431b8243010d001601b80e7002200fc2be9107007200f40078773000a1d0c19a806a807f00e401b800f0ee60cd401c803d006e039c008800f0ee60014263874312ce034c04b80b9093200fc7fd8ffd028206b201fc0b9093220d42288743098e026c03b803e8137404cabb900e807f131c0698127035a10447b54039806e039c00883d3006e003c3b9803f0022039c01e8005012e29c441a8038812f218426380c900da55dc76d4087851a1f3c4d083f70686241203bc149010d00e614687ef012d003e0088039087200dc00880e7007209dc01e80050e864964440800f00d70b0403690ed10c23b640c28e9a801f496401b801101ce00e413b803d00ca003a01cd259002200dc073806500722184008803701ce01940668039007a0014160806b0e8601b48768edd1d823b6424e84b080d7004401b80e700ca033401c803d24b2003e002803701ce004476e806d07a6003c76d4039806213b46468038807b01dc002403989da44dc3388725094600c49188451015600f47e486350a6612d46808825138a00e42ec837b063500160028011006e039c228806b261200ac7fc8e4d01361dcc06084d1106a3f740588157029e079431b82432bba3e2c031832703aa03d49c240b184e2441c81a83bd2066029c077929f02a64d6426585731ee6058c09780bd07ad026e92c806b800a00dc0588ff9013602c4008803701ce00147fc8109200a02ac03284ed00d644dc39280b5016d04262678a7d03c902de804803701ce21c40088333200d02c601b80e7002202c43b984d1000a02dc0f28a7d10c102de01b80b10ee600148c9803f066902c6002803701ce004405884cf03ca29f48c940b5816e0842058c005006e0044035806505c602ac362940f11020f243978729070244dc726903720663dcc38882790af22f3c79f406b923e0016008803701ce1144002910700d6401c92c8773201613448ed895712b624244ca80b1200a053c5d781e50c6e02d48a98f670ae249d2058c9850a5e137c00884cb0c1a52b40b193590f4e3ccc093939e80d700148838011006e039c22881090ee6134441a806b02ae053c8cf81e50c6e454c290858703aa4d6c53f406b800a0424060803701ce00443b9883509a2441c3a1806b209240fc7f1849f0cd6132c35f828d0e0a1fbc3278097016205047a240c1806e1dcc351801080d700dc073801102121dcc41a84d10e8601ac7f09043048a127c43d864f0d7e10da05ec12f0996236c470906d21264502035c0bd099600dc073801102121dcc41a84d1000a00ac23d87430d7e0a3438287ef0c9e420424c806b025e025c17d866b01623cbc28b8a7a816309141eb86a7133a237a04bd4f5137a5032035cf7b1ec209140e14005802200dc0738451016203040028ed7200e3d9c31a830f200a04bc15e8f33010201ac3b9900b012e1a8c7e740978022114418790050c6a0af4799801d1dae00942338517093e50bc4ab91e511f2004c0f78a6880d7004418790050c6a114442f8e23002200dc055806b1f9e1b14a07820703be0ae421e843501b6181a035c01100ca402426682bd1e6600742bc80251c46119c01b80ab04fe29a44e686c511b6058c5b482b9053d00160588011006e00143b9806b28ee0f6a035c03701ce00440028773106a1344060806b1dfa3a84265812f0d463c0c335847b1d8e091400f827107ae1afc14688e30e0a2484327941f03fe2d7c0eb8096800b02c401b80e700220014267879d07b50306058803701ce00442be80bd200d02c601b80e7002202c408781b9200a03043b9883508f6174427b8ed708a21afc14692b5021a341a0dcc0b1021e3b5c2e8803701ce00448cf85231a0d030603280c0821f00dc0738011015604243b984d1106a043c0f2806b1b7a1c5a087c03701ce00440848773106a02c422886a31052174422484d108f613dc26586bf051a4ad4382941f021a01ac7508ec71d163c0c335824504e22f3c5af83812d010436077815307ea0e442ca8c670a0a02fa084c011006e039c00280cd899e043a060c0c1201102c6008803701ce00b40a48451017a401406080b12011030643885d108f60c0c00840bd802200dc073802d029211440028773016320d4043c28d2a1900b62678b7a800b496403282e3002200dc073845101561d0c0028087016200b41ed863510be01ac7808efd1b7a57cc7508e8b04f215e45348517139a23840b19093138e340430385ab0b1a162c96988071f56230a058c06505c611ec1cd80bd19520f6c234882900d63c046db95f31d8e3a8474582050caa0f5c122857901022f3c4e685172232238c46f84050d66248446888fb070e07fc35580a1127a07641b44087800a019445c87fa800b004401b80e7000a0f4c1ed402d8afa0f6a002c01102a603bc04a806508f600dc073845110e2))) (q (ReplayFast.packedGroup 6 0x3bd48be830f038e0f5212dc44d000e055c0c084cf270e4184290814f0b7620dc0ea876f008652e20a7c44d02ae540488486dd2cd60cba064c007099e03061d3924c817b509498c881c800f0ac4003818100bf0014222404f89e60322003c00700be013c003806d1dce0ac47798445000a02f47848fa1170609ec24e866b09a2131c14380c105ba3a8c30f88e323ca23444b7831329f23c32060c4d11dce3a3447485d5283502f6773800505020a84764849d0ef63c3422c806f84a257dc141864f05e20a64165404f800e013c02fc06d1e15013e02f8005000e01b4037804f167a3b22027c04f000e017c036806f093a19ac002814f05261344263844d07360ac435f8bbf109220b4a7c87dd0fc225d446886a902ea08fc6178c33215a0bc203bc7dd185d01be02f8007009e01b426380051e121abc3a482a11d9209441478c452b8e2b2414c876f0cd61274746932b041e55dc00e89b9137626fc01180091e0e23e44ac8975249e15f496180bd01be049c2a180a0809f0ac43c680078562130c00386cb09a23714027807700de00147d0806d1b9601ac7768bc5093a135c0a291e711c24794849896f0c4e3c6422c876d285a13f4143891101364cc417b864f100e09541268213054e2b442d683570dee3a4a03cc5730d8501be0f5806f00f2218c76f4077809e0304002806d000e1b2c6e582b100d6135c24e844d09a21afc424818500ee0a6c7494077800a1b2c6e28095082206f403b40c1809e218c113404f90b2017c00282b1000e0b3c03680c112da41e4a408023050e1afc41692110fce009c0148009093a136c31484d112ea23441898fa1062e014402789bf12de23e44c2866b0e9e119c16384c30c420c6417d82dd247e08fc2f686a90c9e096c171431989b61a4428b84af014a0284a4e871b0e320d745624317898625bc4b691e520f252040008a6900a655dc56540c19f42130c7718ec5028a03048f34313850e1db448893310c9e08fc2f64303a0de17f440042dd81de3e8464a834309a2528c2458089028e11c495880cc859f216416e82b1000e017c03682cf000a0a4c22684d112ea25b446890790d7e2cf442481850cd61274a40802324221fa414d82fb8baa2cfc5958e9485bb216404a82b1000e017c03682cf000a0a4c22684db09a225bc4ba896d23ca234483c8a690d7e2cf4424882d030a19ac24e94810046484419782dd05f605d408a8e9885f7136c08a82e38fba3aaa16ec149071e0fba167c005089a0b3c14d8e88859f1d3c0028db509b61b2c6e28095094210440de8e9e85370af49ac811b89a21afc424811a837b0a4c1d690210b220a6a0d6c10d0c71046e31c85eb0bea26da02fc2b10889001e003805f00da3c5202fc007056201d40f5800500be01b477c8bb7050205143ac849d0165017e0368ef909ae1d6424e805f04a20a3cae38ac90ede3a4c0a085170822046c754857d1e21017e24e8759178a007c13f84d71b96130c3108071119a25bc74991e502f25994a264007856201d40f580050986001c0368ef700be2f640a280c123ce2d9442c896f12da23e483c948100460004004924f24a2037c8de8e90818347940de405f856201d40f58005000e01b477b84db035a12740608b6504a20a3cae38ac90ede3a4402f84111e1e15f475340c1800e0ac403a81eb00da3bdc0d6801f093a19ac26d84c30c42216402f896f12ea25b478791e511a241e496195df1d4e15e4097869d00a615140ba400780da0ac403a81eb059e001c3a484c30c4201c44b791030182205c140942a81831abc26d87490c42130c0388975137e56f44b6907911a225bc4c28467093608a42ba85770af2017c6d68bc10cd6520499581410a2e233438c800b0052009c2d6840b0db21a9201ec0c11d0d001e7718817007a0a040a28007003a50ac3d48e8913563bd49a193a71d3d0b3e03682b100ea07ac00282cf05ba311414c932b2892216216ec2b100ea07ac002806d059e119c26182a1094255dc3108b91045215e4aef8e98859f1d2426d82cf1d8a094414795c715921dbc2508e89022a050428b8e9f023615f477a42cf8d5e0cdc88b86fa85630b3c15842d1867e1a3a167c4a3006206e400282d913ce45b44f2834d06960b7c9409059276e11da158c4a305620b2647682b7230e31f41cc42c585060b06128803103be46041e6836f16190ae601884a31f4e12cc89b861b09210ade01884a313e90ac601884a309d6124429b88ed230e4474a128beb08ed0aa67b1812d213e25da14fc649097d0a6e35f84d10e0a4f9c6be429585164fec86792eb18a21fbc20b9284821b0a4c08688350eda29d49ca42898ed6157a13cc82f152d09deacd8bb326ee0bc2138c83304931db404d41998c6656241418249230248a43e08cf703325172137d0cf18a20c7c7d7426bac421c7212dc9850af24c34991425997164aaa125c1572935090e11a8b3e846f51dc5bf423585021a1a108c127027e0842105c44d0ed6082a117c311141908465ec81bb889a06ea102c52f07f907be2678293107e055c5cb41d982fe543a0e7c27f05023f5a0e1c27f05023f6a0ddc2850f3d06e63eb8456835b1d3c78a41858e9e1d8478c414f8e9e3c2a087c9e9186e0e4c290851b065e0d0c7cf8312821b4a0c7ab883507e904263b68bb881a7148c39840cd8d7e0a1c488926c8193) (q (ReplayFast.packedGroup 6 0x6049e08eca833b067422682ff0c6a0a8a107c0151701037615586c509e233ac06e420b8946279c0c1c285071653a206ec4f1089a1b1414282ab2c0e53a41788019002e192c0f1838b232a1d04837818301ba17bc0e941f389420faa0f7c817038d076690c839529b9071e0af83c10a160e8c56b8abf1cea09741d88aa08387430c4238b31056d06763b5845910be18d45d8419984a2311410582b3055e29dc12995c88193254400340998fba24fc04c90aa8107133c2788583049618cc5aa405fa106092a003c007004f00143da4007804e001c02f8abb0106218c16c8b3d0211020e013886300be2aec0c080270106131c003851500be3e844748181004e133c26b806d093a3bb45e28e930622215c78885830c66061428780c91e3229dc3ee862b18f506161f388df11f6236c83c88e3124204fc188827b003e111c21880a50d06563a064c8330c6e171205ec76d2531017e0138863017a001c02f8181004e0b2c11c8082817b11ec02f8181004e001c165806d1e2a372c5e28759017a0324749852301de3ecc1dd9543233e43147888fad0ede190a064c75904fe0604013806d1b96001c263849d089a061478893c112de47940644185800e055c01384cf04960c3c319838d08e23c64093862b15b502f60138f150caa1d6423d8007270e02f418786371e22520c30a852f1a8502f678a8f190ede29dc1824071899e135492681f1292a196c05e405f80be009c431405f80be48bc0c080270106017c128922f000e14540c0802709ae1274263806d1e2a3a4c7768759003a08d446f91e511f625bc0388b2727823c6478881c71d5204a418682832301017e0038515004e08e40c0805f010701b477c405f8302135c263806d1e2a3a4c7768bc503861d6400e86870caa236c8f287a5088e41e44b7800b1dca01c2026c1c7217e05fc0ec92cf01aa181a013c04d08f6017c0138b3d004e1b2c6e2804d08f6001c0418109088905be26793870d761c120a7d41f120a0dbc52b410f83e6010c5de4109852620fc0c09477089a055c51b83f7021e04241aa8343069e1dfc0ce9359065d0426149883f089a28dc0ab83f7021e0604267852503de14840a74083809a11ec222874f030a001c013818100da14543658dc50d7e0a1c0848007009a009c24d84db098e13fc4b8897d12da41e44ba88d111d211ec33594810106008c3ee92030d52193c11f816f270d061603680070a2a009c3658dc5009a1afc14381090cd6001c0c08027009a23a423d862b0107133c74a8ed113a60c4413d813f17b62a2ca0f9264804f0134013847b00bd009e026847b000e009c04182511f661112041c007004e148c8c6804d030211ec26782310b6603bc7d9851522fa11348a29125218a467c27b85390d161dbc19286650c8a130407c806d030a190c7894027809a001c01380830e9e488416c818108f6131c03a806d03d6085cabb8f0f0b0618cc107814b282a05fca508198841f11ec03a81eb2442085c0c0806d098e55dc78786330b0619ac6e3849b05b206be1289221099e57dc0ef82830452083c15386ad035e17ec5f2421789361abc23d807503d619ac107c25103be0a0c114821705320cb4107802329b108de2f482512bee077c1418229042e0a6415392db059e06ba114c2511649020e3a780270302013426d8007098e01b424d808309fe25bc8f2817b05422f641f38e9082f73b0c1218b6481070604036849b098e020c00f82a117b23a4409f91e70622236c46f907911f6520496180090a9a027a041c60b030201b424d84c70b2e3b0c5b28b3f1b4a0a0411a813f0d5e007430a88e311b6237c89491191d96445c83c913d11f61fb440a86510b0614a49618083089504a6040812902f6027a014d167066214849c34027809a11ec01382cb0889009e3a78181009a11ec003802709f201d403681eb005255dc1144029830200a2114c62b1d960c3c768402988f601d40f5806d054218ac9e2830f1e2d009e0c0804d08ce11ec26d8007050a131c03a806d03d6126c27f896f12ea25b488189bf11a241e431482371b4e2d946d0866b29024b0c0dd86af04524cac296800b0052009c12d8e990e3215fc205864f0d4908de003804d08f601d40f5815700da131c14281810cd608dc6e38e91042255dc0dd8f0f04b618cca0f8b04846f1abc19b40c983761a32026c0c9009a2aec02f40c9809a2aec00380c9046e14542224237800e148c0c08abb0d963714267883f052605642e687ff134103260268b3d009a060455d86cb1b8a001c06486570cba0a1c03a81eb021208dc474897923d2423c27b8633055201b43158efa855301b47628e891dc60c4413d8bd6846f1b2c6e28287000e060455d87ff046d03260c086cb1b8a133c9c385210a361afc14392bd0e0a209c4bc879b03ce4aa485692aa817b128c05e80c926de034419f867705bd0326b0082d12501013602680c900bd0a6e27782a91be901360c080c9009a01b477b404d819201d40f582d90302001c26286af0e920a6c91082511f660b2cafb8283230217a48a892db065a1dbc02683430c6e11c466689b500da239474482351dc50b8e06f8800859f11c40e98ccd02c6339c4d542cb84a2060400382b182ae113462295c70ede18dc791830f005a298214dc7490d5e13140c0806d09423b1419b80b9222e25d4a7c93c11df6) (ReplayFast.packedGroup 6 0x1ca8543f7800e541a1fac00720990fce0038dd887df001c73343e7800e396a03fc00700fd0f960038fba87c3001c6e743db800e39aa1ecc0071b750f5e0038e0287ab001c6f443cd800e381a1e5c0071bd90f260038e70878b001c73743c1800e398a1dec0071bdd0ede0038dbc8763001c7f243af800e40da1d6c007208d0e9e003904e874b001c7dc43a3800e3d1a1d0c00720110e7e003900a8733001c7114397800e41021cac00720890e4e003903e8717001c8254383800e3eda1bfc0071e890dee0038f4886eb001c7a14373800e3d2a1b7c0071ba10db60038f2886d7001c7994369800e41221b0c00720850d760039050868f001c803433f800e3e4219bc0071f790cce0038fb48663001c790432f800e3a82196c0071ef10c8e0038f7a863f001c7b0431d800e3dda18dc0071ef90c660038f72862f001c7b34313800e40e217fc00720690bf60038f3e85f7001c7ee42eb800e40ca16fc0071ff10b660038e4c85a3001c81d42cf800e3f8a165c0071f9d0ace0038fe88553001c7c242a3800e3f82150c0071e5d09760038fe684b7001c7024253800e382203dc00700f5091e0038e8a8487001c7814229800e3ad210bc0071dfd083e0038ec68403001c77e41ff800e36e20f9c0071b6d07ae0038ef0839f001c78041c5800e3c120e1c0071dad02d624f802524b6256c4ca895d137e19ac274874d109e02d4100418982aa06220dccc450451067600380051f21062613390cc82f70a1c95582e50e7d04563b6933081db134c1384037829a00da06ec005044d0036071800c81a3145c2f040c985ce037205cc2e7015901d612895f705064b6c8c0406d8c664ce2035c031094606e44eb8238804f14444ef4007800e009a01ec4cf26c6420c35691c3270d001e0038065030200f403691a1030200f4003806500da371c16c806b041601d2056c44d26b2054c0778189041e4eaa03ac181007a001c032806d00d601d405c8f170ec202b205cc44d0ed65712035c181007a001c032806d1b8e01d42cb82d917b2051403584a3006248bc47689e722da070c766943308863a4431084a107d60c440e28c6080d7001c01e818100da1c24035800712a200f4003806d00ea01940c084d7093a2f6426381451d9a479c8f2896f0c4e3c5c46d907904f650b45988f0f0a5e10b42aa40838a2e061203ac0c9007a0604003806500ea01b48d04075807a131c16c8181000e0194384806d1d9a3c2411c806b093602e40418075278a3c3c78b852f073e1d843ee897512e215b4468897d0d565a5c2b340b9800e019401e84cf03022f6428a8e9110ae47fc78740b38ed6113417f8a31033a20c45d140758ed60f7201ec007007a581c00b818305b201d425184ed246244dc47689e501a20954833407580da01d43ac803d088a02b600396070c96165c14294e90702079c97182ab0d8a254426382d90302019422680dd05e20bdc26e86210ed642a449986390e8212cc8b88499008613fc0e981d512de058c17e811d121224ec71b8eaa80eb001c01e9607002e060c4a882d9030201940368075094608e40dc89e72ca101d62228007007a581c325806d0eb2079c0eb828529d24b8c15586c512a2131c16c818100ca113406e82f105ee137411f876b12661d0425984b922e212640218075003e195413f81ff124224744718975135e513427f82b5023a182c9a3905280eb060426e844d17063b1476882171d323b2c0ab862b12da14bc2bd902b039500f60368759015a00f405984c70302001c4a880b900ea3ac440b95f11d5a1954aa78a8e8173001c032803d09da44dc33889511f9212d415586c500da1d6405680b3094600c40dc9231098e0b640c089e722da23b44f28b0b0886070c0ec81ef07aa3a747618e87017212b408a40b3800e00c4251806520e208e2056c06d007a001c03284ed226e19c44a88fc9096a060411c8ee705561b14251803103720b6403a88ed13ca3adc07780ed2866070c8ca81d908860f540af81f2807b00f40038951039e02b426381810eb201b47718ec5028a205c32a8454807b02b403a81eb093a1d640c0806d000e2544af882ab09ae02cc01e8ec301de50b400f824712de274c8f2871d289a095464a88fc8167051405940ad815a11120b8c76b266102b63ac806d000e0b640c0895102f602b47798dc108de12740b889e70ed60d2c3dd90db1a0502b60bd80070556254403682d903020194267851520c245c423982330be21e2c0f3918f13ce47bc20d840f067a1eec1ca87390fd247c41ea82eb138216f40b884a1015a3bea0b8c49d02e105ee00386c50eb201b42638181093205ec7718ef30a2a3e747448ef52b6208d20bdc499000e0aac4a88759098e06040b88b310e3a0954021817b1dce3b24783885727823a344b78c9523ca187c751417b85561c7411f8b3108b21dac0c089512be2145431b8f23059a074c08e814b02c649040eb817b003e19540ff9069289905ee59f8ecb248e3a620b8c4d70302001c4a895f10eb205ec786846f02e255b4593417b8302001c4a895f10d8a1d6426385151f3a05ec59f8e8f1d2a3a1c32a93c1101e55b20bdc4d70eb2131c0c0800700ca090c27f896f12ea4794468817b046a19544e98ee90fba15b43554243803a135c3ac84c7195a08d446d91e520f225bc10b8655088e1e940058ee4842f))))) (q (q (q (ReplayFast.packedGroup 6 0x122c9a1849907120b3a042c085044e021400982a909d200241b6833302824bb41d280e111b641e421f8335179503860a092ed074a1afc0708a6880af020402b925281c31c2455d84d11796212421f866b093e0cdc4ae80a591a205d2004c36d0666145c0a084cb003e0f541e5807f0482058413d831111c6236c46f89171242251447388fb070610c40ed8b95014a0384249807d0012163c08c914f0702058c1e3916b00b6204411141d7a12a035e2d684a70b4d0216002801305ce07dc06b81d7082a08d202bc057010908d626584d1046a0dbc30182fd087e19ac24f895712ba479446886bf048206f4424833106e604bc0ba8052848310b48f3807e846b0cd411a824105b2145c0a084d109961afcb1e81bd1092279c18c82d1093215e4040874d0fba188c2d2898b130e263446888fb11ca029453481f9239509060a084d1099601fc568864f08f2119406642358a2e050426584e908ce009421f866b093e06144ab895d12be01fc8f288f911a229a4042808102ea134435f8849079206f418d41758e9a1f740ba41d787ce0dd4384860309a20bac2ea843f0cd6127c4ae88d10d7e0a1c41681d710920e543f0874d1655075e03f88e92839035e0fb8235082a1c240eb80d705fa4b2c1d740d7804a119c26584e901ae10fc24f81410a2e06144ab895f19264bb403f91e512120eb4534826d2bbe0cb492f932301020e04356926f11a508d63848375072e0f9c13f865525da089421689ab046a41e421f82ea83ef0a8c15081f705460504265851704a6180c26882fb087e255c4ae91e5130a2344534826d04770a8c53d82cf093e094c35f823b0566252c3a687dd0b5a4c3c901423b8d7e1db422c8911022a18d48fa824d218a0f3c18188c683ef0a840a084cb0a2e094c20a87090762198c03f81f705f608d601880c1094612cc25a89e702fa04b20fbd3bd14f615e416795df063d076e216842f00fd075e4f280c1094623b4259942505720c2c73a41c1916a0144591416ba1ba5234062401380260374173918d0c9e133c0b581c109aa031c5e5827108a20cda0e0c7090382040c28a41c18e1205ee29184cf274a055488f8499231a13547d980ef0a2a13dc8629649224a3c8c226868b0c161dbc19293590cca058c32284c1097e03e42b882d113c20e2a0b5c2e7231a193c88f849904a60aa426a8fb30776149417d823f059e0ec43a2887a82130c4405a8547014902d600f81c080b3133411a401381ba05ec00980590f9a02d411c80c7874a05ac5e540b58472133c2c481e5089a01b405a827f0caa08944d59079087e0b640dd40b5874e0eb405a83ae80b3004c0bd80c700b200a41b6807f04f60c442678271050e11a419b405980521624384814b247610d453b807f04f6052c2c4923b01fe0bf41b9843f0cd6127c3a687dd12ba111446886a9050e016207fc27b029604fc18882871515031e063823901fe3c947958f2704f6096207fc3f901fd031e11c8029029601fc00f870901ae04fc18892ed13da0ebc012843f0cd6255c55c941f1a3619ec11d88d5156e29cc03e9546802705ec00982e70e12031c0818abb052620fc26782e7077a2f2c0b7864f04e2276419b87430895040e21a8108818f08e406381031e4e3cac0b5c025099a09fc5814103824e03fe97683a4818f08e406380d788ae09fc1d140c78472133c00f812725da027e19683af010210fc24f80d712ae0eb447c824b0c66143c42d9144802705ec04f870900fe106c1b692ed074a00a455d8012813f01fc3848029086a075c267827b0836004c17e843f0cd6127c4ae88d104e20a1c1b98a770e9a1f7422286a900b307dc5ef401384f60c4400984cf04e20a1c53b845d05a1004e18884cf04f6007c2748467004a10fc335895712ba257c8f288f9121226fc18091e7094e12a42368081172a03fc0818adf0026027c2898519018e01640b5838506ce09040ed87210f9641ea236c4cf04e20a1c18d846994ee11763ee8bde83af09ec20d845725da075c24f83ae88af0e8c17e8259899a19540f6c0250b71075e267827b003e0c44976832d075e02042338025087e19ac0d28957075a23e456f80130c66027c5ca812903da157463d8c75101231da0bdc2e7055205ec0eb8253037505ee0bd82a1063e113438484cf086a0bec084843f093e06941d88957059e133419591e50f3a1a3414c876f04da0bda0ebc14b0b120a8403f8415027e1c2421a82fb087e19ac4ab91e508aa0ec491d82b314ee1d343ee8b1b162e42b412c417b82f60a8403f841b082a0c7c040807f0e12133c21a82fb08ce009421f849f034a255c16791e5002618cc561845503ae0ec435f82870bf505ee1508415063e020403f8253023a1c2421a82fb08ce009421f849f12ae06948f28013059e075c2c1863308aa0ec435f92ab050e05ec4ea94ba82f7133c35f828702f617ec5f4926488ab0a04a2640fd8c3203f2117c0e3045d04d609a843e88a31d34225c7dd088b127c222843e889318bca654447a8ae43148c0444592ba2344901443f893e50ba21cc66b093e300221bd517188209de0ef82832a2e09dc153963a84ef077c1418276801b09f40064435957608e2003c007188d10b600389fc8837001c6514415800e32a2132c00704c9104600394e48807001c54340a7800e029a1ffc00711b10ff600395f287f3) (q (ReplayFast.packedGroup 6 0x37ac02a852f093e4c5c4f0895702ce2614447821300fd08e62768031094648bc4768491056e08c482b41ed80ca0e9448b822704fe25441544195802601a40ca83e48337127c51c419580d206541fd8382832b065402a822700d2124c2bd816700ca0e9426681ed1796127c35089e1034a255c305861706da479419b876b0476254403f861f05510656267931300aa089c034838300ca0e94267805503da2f2c24f86a10a5e255c4ad895f132a23bc0ca91e5074a08e40cd4195a3ca034c0ca4239a3ca0e9402a816322ae06561b68059032a01fa0cdc63d0ed6182c5e5838309ce01542f193db109a0a6439c864b0342066c1b6805900fe20dc11c844f210e42f417c42598b1212fa129c35f10d6054c1a590da849b4a244b5424189a21af210dc24505f507860448c390642544432d81e11cea086a11dc44f189645a485e82f2847320dc30e4237940e280c2a28a0483db07b411c422592a20ec210ed2e300fd08662518031091223b2006c6550019005e10c807e8027004c00b8055044d004e0348012843305341a48213850a02249c5961b0b2605341c784bd0b220a9c532947904d20d5498f41f7a0d608920f6c251058a5252038c2851499004e00b8055002601c49178bca80e3005c10983a503da0ccc038836d099a1abc1de8055002607dc2bc84930506077ca8b8c4283db005c109807106da0e9426680550026094461884d5231a01fc5e5864f050207b2109c055167a004a038c219002e0e940388333003a01540098663042601fc5e5828f0581086600b83a500e20ccc00e805500260944a4a8bcb04271abc26580550026005c331832b03ee01fc14c85792a32124a038c0550026094400b83bd0e12087c03883a517960cac21f829912ae479414186c71766460491580590a361c4c03f421184a20a0c0ef952d086d025e148809683f304dc3578747101a4bd44c58987222e23ec31686db03f2028a106c70905d1005e0cf8055002d06e6264829c80230f8c00841af893e21ea035d50900d5034626480d0835b137caeb4179aa121522079c14101e505ae5d6816a82eb17441564153897a2aba09ac7950f11034e26780d2823716449f5411586122ea2079c4cb15a103ae2798aaa81c3438443387fd0b89031e10c92910439005e00b800480df182c171401780262cf400b82e7002648bc03782eb245e0b641d782510e120a0c0ef82f5054a0a9c7d895c905fa50fc00e866300fd027e6228207089a0a3c12881df2bf610f4075406fa45e0b64384806f09ee4884128922f0506077cafb82f51932196c15282a723d2279c837938108e2011456a91a280df48bc1d784cd0d5e0b64274870904a23ecc14180f323020bd401182a5054e28a4ae4401780262cf41738013013e11ec384849f087e19ac4ab9103018e47e49288015002e00bc1d58c990cf601fc0378145021a0eb4297931515f2051c196406f872e0f9c14089a700dd031e21f8957130a127c07083a3075a04541cb84cb018d045621f895712120eb481e832d0a5e0fbc335847b0e1216240a594150a7e0a0c1088d9515f103ce319825105064604afb82f5054a0a9c075820d046e17a4aff409f84a210fc4ab9103013e47e49289343002a0eac03f80f3021a0fbc13b410d89961abc3a28281239903ce12883e704ed027e21f895723ca127c128870901c20fbc1d1809f072e29a413682f5053204d40b180eb84a20a9415395c920de114c92581d2813f127c07083a3003a0fbc335847b0e12133c2c18633009a049c04f82830bd257fc0d740e1a65a0a640dc40918b1e024481640c782824e7a042c65d0a4e35f203bc8c708762322009c077044e01dc00982a9010a0ccc063870901c22aec5e540e189a20ccc21f849f0cd6255c4ae91e511a2033403f82930d7e20b442487e10c7e0cdc31187dd02ea308a063c01f1bd60ef438483a5018e198c03f88ed0946279406080f301d644842599425205d01de03b8004814f054c22680ad035a0af203bc07701c20214009921705ce132c2748709022a0b6407780a7089a054c056964905fe18e42b9810d075e1abc13f86550e8a1b7c4d5828502f224d43268318814f03bc16c801f00fe198c06683af11c2134484982dd0632050c168876d0232026c05389c8822b10fc4ab91e5019a01fc226843f12b626544ae88d109d203bc9ac964902c6182c09a95d70532046c335849f0e120a1422682f105ee08fc3a1876f0d4e0f4c32a83ac819b132c99e407781c2021400982e700ee11341f380ef11da02b49ac964905d60e4c0b1860b093e27842b8857b271629aa03bc07f04f61c2407788ed05d60094335823b072e134416e8287019a10e403b876d022a244439f821308e2476203bc395275201da066c4d10cea507c3c880cd1af908ee2668b02816f134405b4235a92649040e542238b563b942d441f789d2119c4b1843e82330a1c22c86350eda074c39f8017275503860428013000a0a8c265825b04a613a438480ef01c211340a980ad2c924d64167860b0c72058c2b9810d07621abc47682fb08ce4adcaeb40e1854601fc07083b1028a132c14386bf01de096c12982dd0c06134441682fb087e255c4ae898511a208ec28784790c9e046439f801723b24b0491f41198e861db422287dd056503860a280ef0996094c27486af11da0bec012829d063e) (ReplayFast.packedGroup 6 0x4d0c00a807f085a0a044a8841508aa238c46d88e1222e41e484980092686017c40b808d06e6278c150408d902e002428b80d10b56182c31184ab27460b442958ff680bf0e541518757101e277200ac58f09e205fc8a6934305ce1134816814902fa005400c808d01aa072c4f39211068a18243d69621047a1c9417c403b89e2160c319914905ce133c02f403180120014004804109e2016c034803b0932026404e8951091e0b9c90b89e511da00c410589e7092201fc4238b0b088607ba04cc4f1091e0b9c90b89e511da00c4917820b13ce1244598807f108e2c2c2218395101e071a01dc0090082016c03484f1013a254417384a3242e2794476803b091e0954837820b0652026204ecb310081026603f8007108e057c22183ea80d305fc278858f229a0b9c25189e70556110c432842280b70fec020c04100120eb41f7800504720ebc24f86a112b625fc034805b01320cb457781a50c1606241d14099800a08e41d783ad12d616240a583a3282a14fc07a849f0a5e0e9c53b809880d30104004800504720ebc1d6849f0d42257c477802509ce0fbc1cb84cb262a0cb404e80e50745016e034800880830024002804100b602fc208831d025e045c264800904720bfc271802512a20b3c00f944d11b6238483c90932a36088c1c5881708b21dac098d5c500fd0316097801d0a2e29a404088db11be238483c88fb212607ea05fc05b008208e417f83c10b2e002405f837f01de051c13381d5018a18e208bc27f04d502fe24f84e30992254416780830439016e020860d0992165c004823900b618e405f8117036a03bcb24807f05022544098411782824e7c4c1906d207a0c6424f8c92817f165c31c80090c1a15cc05f80ef028e528c0e6816b03aa520c0b182671482278416c40bf817e245c140821c80b71dac00484590c1a165c02d891702aa045c0b695c5026315cc264859700fe001c4478983131a41b4472944d23ce000c098831e82db1dac22c82e704a22cb46d785a11f610556004805b122e18342b980bf01de051c8ae8163018a0ce416c40c581de051c8ae82e724322cd205fc60d0ae60bf424f86a112ae2614447821c80b71dac22c94a680a314e46aa4041808201441ba839309ce0f9c004823905d6009424f852f0d42256c4af899511de0274535816d0af62bbc2f2805b0c162ccc426829908b21daca73409d801203bc173814704ce07540e5863902c6486411d805a80a30e4c11c82eb093e1a840d28957046629aa020c27100120b9c11c809d00820f040c1837e808301440048055036a447c291851502aa03bcaf6819b017e03142268041069e006411a41b586e6185c08b419b80120b9c0c1c5230a2a0554af695450306465208bc2fd0662127c577405194ee002426789e90b12052c1bf837305fa50543ab849f0fba14bc29f86a11aaa2bf44ab895b0e460144881897f1aba30740cd82ed0a1e33249c3887915b902760048239099a0b9c04e81ed022e01fc1098199037e185c15981b50635084e1f98d0505b107b609384cd063a0bfc1c5875708ce00944a882cf04fe1954346911911b612bc1558226837f133400482e7022e01fc0cc81bf0a5e285418f849f04fe0766134961d0d1906fe26682fb063206d613f8408822f133414080590812236c18c907914cd027653b80090472133c17385890296505429f809d296a4d3ca509365022e0f041c589e70eae1f742388951059e09fc32a83051856358c6c282ed110a335a08bc0090296528453b811705b206d41e4411780120b9c4f3849912a207b204ec0090296025453b809d07820e2c3ee8951022e0b3a04ec009047216240a594150a7e29dc04e81bf05b20f24297849f0d421f744ad8afd12fe084a0dfc58900120b9c4a881ed093206fc1f689e705ca07620f6c00903da1a844ab8233a3ca016410e42138a5e2a020f6c14b012a29dc17d82d10fba045e0dd807f005204fc1888abc813b002411c85890296505429f8a77013a0b6413183c8813b00240a5858904720b9c4a8809d093241840df89e7046648646068116813b00242c4814b282a025453b82e7013a1a844ab895f23ca23bc02c807f089a596c1a282f905320abc0f693da813b133c17d82d104fe1d5c3ee821318660c1458d84710be2173469b91f1013a0fa4641427184e2002431b876b08b208e486683dd05fa0dfc03f849f0d4203d44ab83310836479448490ff00061152138c01d001218dc3b584592bc61334173823907ba0b3403f89e70502016409f849911b6237c83c88fb01ea09a418e82ff01024c5c084826b92a20b3a134c4090d420c6207ac6370ed61164af182e70296074479195dd243203d4135423b85321c72113c01d01022f3c90a88ca8433033484a888e84271d5c34941d380121ecc8628ba305f23bbc0e941eda0de1b92034c95100090026009806900120f920cad0792126088a0b3c80d0eae1b6a004c055044e00240b38069032a0ccc03283a500aa254459882a9066e09fc32a880d0eae0ad44d889b521262394a8d80cd002e124a004c055044e01a410c8bcb03da0094271846700d20654199836d0282007424980810af21b144a882ab119e0aa4142800883db138c034819512a24b8c00482a882cf0154113805500d20654199838303da0db403283a502ce08e45e5416780d2065419985730c1a))) (q (ReplayFast.packedGroup 6 0x1f9c2424039819a23848498fc70286201c12481c48067005400783b70402090c01981472686085c30684e5242e03bc13381eb0396476c297816312b62654a564033801e0804265801504860cbc2bc812f242e07ac24f8033039e4cbc011800124a200941074033801e090c00a921703d603bc19781ff076e080426880a700fe3e8410780cd11b6238483c909323b6050c10b81190389009613f865503ee014a00ac0dd001f0604002800f04060cca007c005002a00941d0800f06d60cfc07181370a2e1324312839f0d5e00740158087062e4c24a6d82df12ce0d1c233933a801f00541d0839f001e00cc18b91b50c7646d41a3814d09920cfc31286af07323d4c09d81e113e20b2c7ec827f003e4e6a019c579067e13241cf802b26120b7c2b4899113721b9c1a384f300c60a649954025800a00540128073074a0db4019870b122e409c1c1403386da124c095857909920f94015870b003a014c48b88db070644f42798bcb094604b2012c073002a542400783e5074a0ef40158025092600e40f18a78804b0ef40bc82a9003e1c2c2648579025e014c46d913d26122f2a00ac00f004a0e7c7a9833f073200541b58517026e132c19a82df14f6013c1a34015804a0cfc007813b010a0e647a986bf051a0054027869b05be0d1c0b28316804b01cc019836d0e160092019c073001e1c2c1f283bd09a2033c1548751048a00cc1c1863b0d3218345e5852f035e193c23c828d2906305a019c3bd1bd6013a007c00f099601fc019839f067e0e8431286af26120b7c233901f09c20d1c81383170af23dbc1b14033899601fc039930907ca0e94019802b17961abc4d5913d291215e4589838280670f9486983a4801f132c03f800f00660e7c7a9839906d6145c98482df09c2127c0c28009059500ce007807f04ea01cc1b68025805629a448b88db070641b40c392fc801f009403f83f7067e4c2416f802b0c4a0e641cf883d0ba60b2c06688db20f20ffc33d91db068e13cc00792fd136e0574594402580fe01cc1e183e526122f2c3a8849f0cd620f415480cd048a238c46d88e111a241e484986a92586476c2a2854b0706004c0078492802b37eca7e84ef136e16742c686988027132c9a24009a5161984351828b03be031c13780330529001e14294e88007004c00183db078a001c0048005002a0dec26886030a4a0c4c24f8361014e119c271802509963e8403f825d028a033446d88e111ce41e484986a106d24d0c1918579028624d4111835d0d5a201c3b6863508b223240e986fc802b004c0018007001200141ed83c5012a007426886030626127c23384e3004a00541b084cb0a2e0504649836900820974041807f009a0c8c2bc80c50d7e21241ae86230b4a260c4c3898d20da23ec02b404d800a0f6c1e281bc808300141ed83c50c060c4c233801d0cc20a447d08031049e519c1918b6b11ed00560018013001200141ed83c5000e180c189849f012a087c081825d005201fc13d831101fe0c8c0d283690b060a1c3c3846906b9001e001800900260fd4266800706c2005412e827f00820dec90b8313093e19542718025009a01fc40b8145019a238c46d88e1222e41e484986e3095e088a026c00901de00140018013078a02e4226964906d24d6430580788083004c001801504ba007c1fa827f000e0d840048a6911b6237c470906d11f6424c0268323008201fc32a80f2809b145c0a084cd000a15e4040951b24a61694050835d02c601ba020c005089a245c1b4838d0afa182c1ae880d00bd00560018013001200141ed83c5002a08441bd40158006004c0048005245e0c4c24f802509c6001c1b083f5099a05046498369002a01fc40b828100b2238c46d88e1222e41e484982230b9e12bc371867d0dc1005600283db078a027a003c009000a000c0098055000e0dec8fc817a800f000c00984cf01820c4c1fa800704ba005403f805911b6237c83c88fb093e04fc00e80030012004c98b86a102120da403e8081217e0c8a00ac0130006097426780c10626127c0048157000a09fc0018013099e030426683c503760a140ec812715220da432a824b08e22a62003c01d012a000c0098009000a133c0608313004a138c1fa805504a2127c003807f027e0a0402c88db11be41e447d86a106d218cc026832301024d04141922900ea2ff4238844703e9001e00282510561000e032800300aa3b740018e6507de0104278800900b60e5c2658b31000e0e9c1d7862308ce138c012849f002a0cb42bc8069074602e403f81431306263483c893511ca173c35680cd0cce0ec43408fb080d304bc2bc8467003a145c04080c50b4a09b44c191fd119500561d7849f268600541d1807f01060892003c3971cca0fbc90b806904162cc4251944700fe001c423815f074e204404c405f8282145c0eb8a68806305fc173809080070024002803100b601042668b31011a027403f8281000e017c40b8951017e1d5c3ee8623094a03440008003003e0f5c1e6831f05f6546c0dc849f1316260c35886b3222e26948369079056a227444d93bb08fe173c3298427080205a4296866f20f5034640b828108aa44a447084af2126223a05fc2d106360acc27180250af2187c46d819511c1017e1408a6b12a20a8c02f906b0c3d0276064800881331f74590408d8012010459884cd09e2) (q (ReplayFast.packedGroup 6 0x7c13f84cd07b207cc2cb813b001e0094a26802711c6085c88b8b3102ce0712016c003003e09fc35686af04864b8c197812102ca513410b88e116623e7484981c5024a0802006c0030caa128c0f5801f04fe07a426680130272115401288e311b6237c4708243222e24844c088fb2126003412382ab0d8a00bc01682b50eae0714598821727f21b9c100896b065d00b600183b703fe205c3678201007a00b2017c0030dc61b7c40b880f0e8608040e28f3d005b25ac10b86e7065d008610882468027000c010820f005a000c009807f045200841078fa1039e48bc0f583d903e647e4123802f00772544121402f80b2236c83c88e3137e445c00e813f0502133424f86af265613843358ddd0e8a44f4a3f91db258644a438c87ed0a021944329840b01d1004e0018021041e004c016c951001d004e0018021041e0a3c1288229005a07140b88012805b000c1148021041e0944ae383b703fe21c401681990edd00b60018021041e0edc10f4021800608a401081c5005a073c032824300a600bc2268293107e055ca3b8f572a02100c10b9457109e0702017c003005a073c0298065048607a403f851500522aec2018a77048e07ac07f83110cd6320433d802f02ed00b600181c5076e07fc0168201007609fc028824714d2050447188e1222e424c31687c90486085c10580c880a3000c1db81ff01de59240568638807701fc001820104fa203432a8757056a26d447280cc805b000c0e2827f005a01fc28a880f048e0164471911713c500b600181c5076e11340ab802d14ee100c01d8757163602e403683fc8077000c10b86cb038a07a45428a77080619543ab81eb1b0214bc1188050805b1b2c016803b0edd00b6365876f0006113413f86cb038a07a453b84030caa001c1429607126630ac0f392e911690086001822900de017c0e78021061e00b41448012804301bc03481e900fe00a4001806f099e18dc034824700b2237c47d8021065e052c9a78f230a1e2df2010c05911be23ec47189210d96133c13d8311027e00840f4808102522e5408480b5227e31ac28780df047e4e1c0228231080d01be001806900a6073c037807f04fa000c1008247001e245c598821680df000c034824700a6073c13f80030402003c48b80b3042d01a60018459076e01a4100806f0c1618d4007821700ca1dac0e781310ae60862037c003076e01a410080ef08b20f640f9964903aa01fc08e801f04f6014c0e788ed0cc607ac0078b31004e085a034c6370311017e076805280b7000c1cc81c30d764ad427784f305be476c1a340578006003a029c00300ca003a013c4c900a6137c29784c90c1a15cc46d88e11302522484981ad0bba1ac435991430f9216a4206802726e9013e01581b7001d013652d887314b1010612281ae807f1e4c2c6803901b217fa01cc58d1fe500ce3aa951280631afc1469450802f1dcc01a40158f0204d2009c459099e055c31b8f23233e0c3c0f2883703a2512c2c3935b1185003e00a800f03fe0edc10082430996005c1238517003a00cc00982290c4a038c043832f0062073c01c820f051e077c1039519034200fa01cc01d0996145c31280e3010e0cbc0a081f904fe0714534805f089e237c40388fb01460c340384031801e080400b8247003a132c28b8013045218940718087065e00cc0a080150486134419a81eb0baa19ac53d82170b1e0a4c26886bf136e0ecc41688490bea1f8402040138066003c00b8247002a0edc10082430026073c02685730af2085c19780310072083a026c4cb2596083c622922f053207ac99585691371004e00a819f00660e6c0078201002e091c16381ff076e090c19a81eb08ce13840268013037a0cba009c517099615e4009898300f641b449a88f124a6497c35b8939080a0e1a026c4d10c462e840e2403984fe245caef82168067003c00b8247002a0804121807f007208a43128033039e205c140805e806700540078201002e091c28b8243007208a40718033041e05040b082510522198419a92d11b2a0dc4242403980fe091c00e82010072198c0e7403980fe0804123851709960cd47d081eb041e138424f8184806701fc066909b03b5005e0078015006600e400b800f040200cc114813b09960054121804d039e198c0868055000226ac1079079245e07ac24f925a809b00e40078201006608a4312801503fe0edc12184d1009e083c1488b3b012e07ac6ca876d0cd60132027c20109a20224114813b0c4a132c06688db11c241e4849804f03d619ac24f925b2586008c29588d5009a1db402b850f0162035a02bc76d09a207fc1db8d7d02363e7c410809a809f07fc1db93d10482143c8a182168073003c1008033045204ec2658015048600e402781cf00aa588c1074055803e0092027c039001e090c00a8033065e0804114862503fe0edc067820f003e2aec0f5866b093e013c287851f19ea004c05b898b014a0712027c00f006608a4197820102760edc01c81ff002a18941218abb03d6059410b849f0cd61384233829309a215e42658d7d283e4bfc02680b70eda022c28687990a56255c961404d8c7e4ea4020c4031ad100e6007801500660cbc1008579045218940ff83b700fe057401c81cf043208441074039801e00540198201045204ec312808509a200e410782910cc2094459d81b31b2a) (ReplayFast.packedGroup 6 0x3f0c9c085c5004e191441780d524361992010c021099e49340038181000a2f2c01dc07305bd0086267924d0a7e00dc0098473270e193c0038181000a00ac010803d008606741c180410075010e03f853f0932001c0c08005005610a41a381230a5e0c5c06183f906d6038c021965500c2436c0d384f507fe2d22021c9ff0b8229241dc83b51426287410a8028807b01fc0038181007a10a41a386190a5e069c5a3403da70e193c0038181000a06741c18041007900869c3864f000e06040028021033a0e0c021804180ca4a2c1f282a900731d440204021899e11cc9269387000e54240c08005005600e40218065251620cc32b865d283e008440c805380fe220c8f485cd00a614bc6638cc500a243143448b8680a3332c4609283191201441d487ab18b1014e1a383690ea219ac66c4021a70e1974419928b00ca001c37988bd116e0084ac840519992288c2ae8cba804301fc0038181000a00ac0108061147e1eac37c825f01522c4400d4021899e49349c3941f00fe001c0158181008a4b0401081a317de0efc62c4043800e060401ec02b0077457c00b4039800e0604002802b007600e401e90c50f66222a01ec007030218641a3802b1386010cac88061173a12e427a81a905a6171400b80770dea2cba01dd17b08b60ddc4e14039997a330c2a2854719a2518451240378026133c9268007030200142308265066e0b4401b80390a7e18f41c58619189d00e65d28006806f001c0c08ee1099e493453b80e7000a004c1328461006e15041d3875b197e336c2a28557198e06c466740378792001c0c084cf01ce49349c39509000a14fc0cb863d006a046c2c493610b89004e0098037000e133c0c0800500723b840398336807320dc8438aed032d00de003818110e200c43ee803680630d940328030806f133c9268473000e21c453b818101ce4e1c69b803914ee001c0c080e7099e00145e5881b07ca019401b4039800e060443880e7000a00ac3178d6d036218f42fb8d5509e6160c2a384bf14b2010c44c806301f2336c32485c103560b8201bc4f52a5625a436285f10b06094a009c00700564bf400940318ec61d5c1d0402f805e049c1b6402f824e0484198402789e6160c25f93250c1218c4399803910d1004e2679387249a001ca84802b030214fc00980271386018425c84f5240e17140ac905f106e20fc8708771005b211400b4027899e1f4453b87b322d220dc2e28327120e47a2011c00703020c5c0ce8121004500965e5852f0705004e26780070302001431e8837210e21c4926853f08e64e1c015806109ea28fc00b811d02b24a2c009804520be03dc1be828d004600945c282d317ee2fbc2a28bec804b0b5416b8b5916ae15145b14023800e060418b8347033a059416f40138d96001c015806109ea507c0c0959107364314021822d04ae2b64146803106b2229400980218046151c2a28a1b144e008452b40238046154c6998c1300423302011ca211422008451d40138046004c6058cbb00423472011cc1d19923544010c2d507fd004e3d0855d144628245258237034e1faa007d3bf15d61a3a006d50907bd001e06e8003000e073c032824300260edc0ff800f043e2aec10781eb093e19ac006824701c6008403f8293107e05bca0f802301da42742018a57029e342c0878c808047000c00381cf00ca003c55d81ff004201fc14983b7107e05bca0f865d0026003412380e3048607ac3358a170872010c5d19617080630ba010c0030026003412380e3000e073c0328243001e2aec0f5866b093e0edc10f820f03fe0e6c13d831111d200846be850f0d762dc405e88f9038a25ec22440218cba507c6318a1f17b6010c5d186f316ee320434f8c7e801b000c00381cf00ca090c0078abb03d619ac1db821f041e004c0ff824d0a464634197941f0242059410b8fc3038a4274201874d1b0e354c379807f04f630ba003c0230006001c107800d11c6133400983b703fe0634010400d8006001c10780232bf20032011c003000e083c12883b703fe09b4140807f03be4604103902f00460d5c15285988047000c003820f03be07fc140807f040e0edc81791df00361b24afb808f11d500360018007041e00940118247001a44644a887450485008e0018007041e094401182812a5a01fa011c003222e001c1078025099a008c12895f705060a9c32793f10dbe103c3a195c0804b000c357803a8047000c003820f03be000c0118007041e09441418003076e07fc057951727bd008e0019117000e083c0068251099a2544afb82832302090c3278a6f0d5e1b7c34f9457153d00360018013076e07fc0998121027204ec123832f00fe08042c4828f006d001e001800d003e09fc2668013000e080488f9061099e091c327847301c604cc0c6850f11be0c5447d807f291e0284afe832e800f000c006801f04fe1334009813b289a238c47091172126001c03f881727f2085c01182431662071409e859f0a1e12bcae884768047000c2cb8709001d001e0018597001e000c13f801f002604eca2688e12126236c83692e3000e0cbc09281c4800f000c971800716620cbc20883810202085a006c0030026128c0f5800d00fe00b432a827f099a009410084cf004e090c02a85b902660484011824701860cba013c00325c61b149b1832f1246085a012c0030caa)))) (q (q (ReplayFast.packedGroup 6 0x1182017c00b04ad00ae0158006805b13cc003402989de001a011c969000d008643a804c8037001c27793cf1ec605cc8b78307053d006615f80068023003419b8005800a002e0c080068003000400582450caa11ac139400d803601cc00780570a42146c2678019001a001c0c0801100fe0e646f08589071e50dc8d182ef00ba0962006c0070302015c013800f0a1e067c017807307320c5c1b5808101c6007405088f720da047c00683468033004403f805702a200642518073000e060402b800f07320034011401980ae004403f8151004e00843e7800f004e004403f805702a216f40108007030200ac0cf92950536006401484f3290628acb2a90808053001ca84818114a9008602b80070042001ca84818100ae003c01484cd00e60e641cf82df062e0dac1ef86af08ce138493b83468053001ca84800f07de0fd41d1832d075e0f7c27080fd0759009e0039259001e148c02b401f8f7e19ca008c01f0022000a010c4cf005601ac0f884a305350046008807300410096a7e82d88043001c0c08399004220f401080070a82001c0c0836b00420d1c003818100ca0e7c007850f16764a5416f849901c6186410291da8043001c0c08139001e143c01583a10a460dac00e80e300b2237c47d80a100fa486a008c0070302004200fc003001e148c0038181001e07a41cd801f052e01942a0807305ce0dac013839f068e23dc8369079023e0c5c2c4805a803f0e6c0f4800f0866001c0c080210272007c014802508aa237c47d8073004f003c28780070302009c1b5402982720e6c0f484330a8201cc1b583470622186454585bd17ad009e0718b70804b0e6c0cf83a307420c441178429132e2f42010c39b124d000e0018020801f000c0078021809e001a00dd259000d00669bf87b31746012a008c0730595003e0039509030200142679387249a00441a0834d06aa003c0738a7708c60064910928b0cb647a401084f527021b04085801a80430d040038181000a0d3423180e7004221b431e802c80430d54279810b152d00661a08007030200141a6846314ee039c1a890db06aa193c267950900320084279858301d64e04130819101b6009a010c0070302039c002886d0c7a21141688ee107160acc01c835c8033001c2679509003248da00dc0350c7a204c422401986aa0d441a092e702a625a2007c007005606dc438801106aa133c9c380072a12060400d8631002e20cc32b865d23d217340078341270e056444b9408801f001c43884cf0302006c3188017000a4e1c008928b06820d4412b883306aa542432b865d23d21734007801902b6062cac84019800e21c42678181003618c400b8005270e0044945834106a2095c41983552a12195c32e91e90b9a003c926828d03fa521c1c880191f3e14340d89590801f0d54a8486570cba47a44198351069a0d04847805d25e203c434789050196003c12f94bd08be22f41f8401b90e200441aa84cf270e001ca8481810026005c2798583021609e42e24013899e00a2008c4cf270e001ca848181005600441a7801b002600844388025002e00a641993f2804b0b0c4d64021899e49349c380110696436c003802b0302039c01082c317321ce2010c4cf14ee001c0c080e7002649340158011003614fc19e800501c2270c07b81131f16034c4229207066e0b4418d86590715004e003802b0022006c0c08005002618f200dc4f303260aec0334013800e004c9c38011067a54240c0802b10e220dc22086310036108420c8021004a005c27a8f8a804b0cf41a7928b1aa61bccb3b401b8c62004c0088871000e0cf41a5834f2a120604002802b20c6005c9458d5304ae5a0a009c011067a133c9269387000e0604015807f0026006c318853f0052418c00b8037084a009441993870cba0cf43f388c1083e564201bc33d099e4e1c00d86310026001c0c0802b0052418c00b865d0fce542432b834b2516095c419924d21b600ec089863100a600dc5c2403b8026006c3188029067a4e1c00381810056418c00b807f004b009420b9590806f086c16f4029803618c4009807f270e0cf40038181082610742108419004200944d68016804b22c444b8040804300d4419865d0fce230200dc0070302001497c863c8027133c9c3800703020014015887101ce29dc31e801b25f900462679387000e0604002802b00260044438846104ca039c53b8031197e009401092fd0c7900860038181000a21c423082650042336a012c00703020014438846104ca336c65f801b0043155c667401b800e0604002887108c218f42fb84f30b0603e43fb87b90dd6210a008c01300fe133c9269387000e54240c08005005600dc010801b0a7e065c2c480c3023600f401f8065251620cc32b865d283e00a42e681070082010c376801111061e6c40288a100aa009416d82df068e0ffc1b580bb0595009603f80070302001402880530076009202ac39d00a232fc2a28cda808752f437c892f257d010637988bd0df100fe00385890302001400d84cf12d2005a01ec0070056162426793872a1206046a585c7104620bc4198105002e241caa8879a8037133c92693872a1213cc0c785830c623f0c01f93810b8a171c8a48645105e19943cd801b0116056a00dc02b00364b640ee811502b5008601b84cf249a4e1c003802b004213cc2c18fc10c62) (q (ReplayFast.packedGroup 4 0x31fc3358bca8043019400b84d30c6e0044018842b00b20084188805700a500866348c5d1906321401d81c90aba008202cc03104b6014e8f487dd1966336a01dcc5d0a12321a01ac035002d00ce03f8065002e515c0198661218a427431b803580b60f941548751048a3cea019c02d09a60882009c17500fe00b426980110442174403280130a1e009c269864f0cc2195c23882c9283e520c01985871552047401a803b224600141f2403b802e2f2c17d94b507a2020418c403580b2448c02e40338a422c74019933480272c7426985c529da004c2c3865d00670cec3f38208805b00b401f8839106612340328005001a00ca016c065005620cc4138035005a00ea01ac00d10ce0014019c017006a014c1c183e500660cda031c5d104190086403802080031d6c0004039807216da030c70b002d017e01383f8808f00ac023404980560122022c02b008900c64388030803300648e8405d804e0dea02dc02706d9016601382fc80af009c1f04025801a0e9200bc00d00ad001e01280068017002c00b40098012001a02bc00b0339015600580fa8063002c018405380160992028d52b000d013e1ef8006809b457c003404b801641fa021c7ef000d01062e98006807f1504003403d836e001a01dc063000d00e627a8006806f002c3b940358016) (ReplayFast.packedGroup 3 0x14bc327866b035e306411f968d0089002601f800700ca02ac269800d07ca01fc02f8bcb0706003402d801d077a005c38591db12ae0024154824506222d9a003c9d9001a001c002803f0705001e01384d3005a001c94a82210cae19748b3807f00ca004c2e88011002a00d431b909d0c8200843c786750052007a00ad295004e134c01682210022195c015912b08e6146c99a801506f2011a00ac02f00aa0d44116822b002a024a008c34306a600bc1ad4007805a134c11080130066009c03f80650ba200b433084710cba195c8b380310c6e008400887d5078a5a1c0034031802e016c1f282a9006a0c443a8949f0946))) (q (ReplayFast.packedGroup 2 0x5c015803d00820f940098011008e12642518bcb0caa19ac00085b88027009400b800d07ca1d2c02484a3179619ec01b8ae6802301040254009801a37ac1de800f000e013c01c863d10e2002a003c00509a6001c251801a800f002400380650e8600fc3e7828d0086436c00b800d07ca1c2c00683831796) (q (ReplayFast.packedGroup 1 0x240158007002e00940068deb077a133c000800f0eb6013c0058023009a0144088801880170e0c1f2803700c6002a000c00d0552001c01284cd00c2) (ReplayFast.packedGroup 0 0x3000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40415 : (runProg 6 (evenMask 217) (s40415,get4 s40415 0) p40415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 49] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h6 h8 h44 h52 h66 h68 h85 h98 h104 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u70 := (R u6 Z247 6)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s40415 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z3149 121),Z7658,(R u1 Z3 1)⟩,⟨Z908,Z4917,Z908,Z908⟩,⟨(R u27 Z1560 27),Z5468,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2430,Z6368,Z2430,Z2430⟩⟩,⟨⟨(R u1 Z411 1),Z3272,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u6 Z1115 6),Z5083,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨Z1788,Z5644,Z1788,Z1788⟩,⟨(R u52 Z2650 52),Z7038,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R Z642 u5 5),Z3420,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5171,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u57 Z2076 57),Z5774,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2802,(R Z7149 u104 104),Z2802,Z2802⟩⟩,⟨⟨Z755,Z3739,Z755,Z755⟩,⟨Z1447,Z5360,Z1447,Z1447⟩,⟨Z2299,Z5857,Z2299,Z2299⟩,⟨(R u121 Z2931 121),Z7400,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3186,(R Z7697 u104 104),(R u1 Z43 1)⟩,⟨Z936,Z5003,Z936,Z936⟩,⟨(R u91 Z1598 91),Z5490,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u44 Z2446 44),(R Z6463 u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩⟩,⟨⟨Z481,Z3296,Z481,Z481⟩,⟨(R Z1169 u21 21),Z5100,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u52 (R u44 Z1835 44) 52),Z5684,(R u52 (R u44 Z1835 44) 52),(R u52 (R u44 Z1835 44) 52)⟩,⟨(R u52 Z2666 52),(R Z7060 u104 104),(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨(R u6 Z673 6),Z3495,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨Z1350,Z5190,Z1350,Z1350⟩,⟨(R u98 Z2160 98),Z5793,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2832,(R Z7180 u104 104),Z2832,Z2832⟩⟩,⟨⟨Z780,Z3793,Z780,Z780⟩,⟨Z1503,Z5389,Z1503,Z1503⟩,⟨Z2348,Z6113,Z2348,Z2348⟩,⟨(R u57 Z2949 57),Z7438,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3205,(R Z7805 u104 104),(R u68 Z177 68)⟩,⟨(R u52 Z993 52),Z5029,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1636,Z5550,Z1636,Z1636⟩,⟨Z2511,Z6528,Z2511,Z2511⟩⟩,⟨⟨(R Z509 u66 66),Z3312,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1193,Z5127,Z1193,Z1193⟩,⟨Z1905,Z5722,Z1905,Z1905⟩,⟨(R u101 Z2738 101),Z7083,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u6 Z689 6),Z3598,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R u91 Z1381 91),Z5280,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2222,Z5816,Z2222,Z2222⟩,⟨Z2858,Z7259,Z2858,Z2858⟩⟩,⟨⟨Z813,Z3835,Z813,Z813⟩,⟨Z1520,Z5411,Z1520,Z1520⟩,⟨Z2371,Z6148,Z2371,Z2371⟩,⟨(R u121 Z2981 121),Z7480,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3246,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 Z1081 85),Z5057,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨Z1656,Z5610,Z1656,Z1656⟩,⟨(R u98 Z2586 98),(R Z6611 u104 104),(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨(R u44 Z569 44),Z3376,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1229,Z5153,Z1229,Z1229⟩,⟨(R u37 Z1970 37),Z5750,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2777,Z7117,Z2777,Z2777⟩⟩,⟨⟨(R Z723 u70 70),Z3661,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u27 Z1399 27),Z5323,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2241 44),Z5839,(R u44 Z2241 44),(R u44 Z2241 44)⟩,⟨(R u52 Z2876 52),(R Z7312 u104 104),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R u65 Z866 65),Z3885,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1539,Z5441,Z1539,Z1539⟩,⟨Z2406,Z6302,Z2406,Z2406⟩,⟨(R (R Z3099 u108 108) u116 116),(R Z7540 u104 104),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3166,(R Z7664 u104 104),(R u1 Z9 1)⟩,⟨Z913,Z4935,Z913,Z913⟩,⟨(R u27 Z1570 27),Z5472,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2434,(R Z6372 u104 104),Z2434,Z2434⟩⟩,⟨⟨(R u65 Z437 65),Z3276,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1126 85),Z5087,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1801,Z5655,Z1801,Z1801⟩,⟨(R u52 Z2654 52),Z7044,(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨Z650,Z3443,Z650,Z650⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5175,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2102 121),Z5779,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2806,Z7160,Z2806,Z2806⟩⟩,⟨⟨Z760,Z3746,Z760,Z760⟩,⟨Z1470,Z5369,Z1470,Z1470⟩,⟨(R u101 Z2311 101),Z5864,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2935 121),Z7406,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3193,(R Z7709 u104 104),(R u1 Z104 1)⟩,⟨(R u27 Z954 27),Z5010,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1620,Z5494,Z1620,Z1620⟩,⟨Z2451,Z6476,Z2451,Z2451⟩⟩,⟨⟨Z486,Z3300,Z486,Z486⟩,⟨(R u85 Z1177 85),Z5112,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1876 37),Z5693,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u52 Z2672 52),Z7066,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z677,Z3546,Z677,Z677⟩,⟨Z1354,Z5199,Z1354,Z1354⟩,⟨(R Z2166 u108 108),Z5799,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2839,(R Z7194 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u8 Z786 8),Z3800,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1507,Z5394,Z1507,Z1507⟩,⟨Z2353,Z6122,Z2353,Z2353⟩,⟨(R u57 Z2953 57),(R Z7453 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3209,(R Z7810 u104 104),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨Z1016,Z5034,Z1016,Z1016⟩,⟨Z1643,Z5562,Z1643,Z1643⟩,⟨(R u121 Z2525 121),(R Z6570 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u27 Z531 27),Z3316,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1202,Z5135,Z1202,Z1202⟩,⟨(R u37 Z1913 37),Z5729,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7089,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z700,Z3614,Z700,Z700⟩,⟨(R u91 Z1385 91),Z5287,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2228 44),Z5820,(R u44 Z2228 44),(R u44 Z2228 44)⟩,⟨Z2862,(R Z7270 u104 104),Z2862,Z2862⟩⟩,⟨⟨Z822,Z3854,Z822,Z822⟩,⟨Z1526,Z5424,Z1526,Z1526⟩,⟨Z2378,Z6162,Z2378,Z2378⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7488,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u8 (R u6 Z355 6) 8),Z3259,(R u8 (R u6 Z355 6) 8),(R u8 (R u6 Z355 6) 8)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5069,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5621,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u52 Z2597 52),(R Z6621 u104 104),(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨Z592,Z3384,Z592,Z592⟩,⟨Z1238,Z5158,Z1238,Z1238⟩,⟨(R u37 Z1974 37),Z5760,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2781,Z7123,Z2781,Z2781⟩⟩,⟨⟨Z735,Z3668,Z735,Z735⟩,⟨(R u27 Z1404 27),Z5333,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2245 44),Z5844,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2889,Z7337,Z2889,Z2889⟩⟩,⟨⟨Z883,Z4123,Z883,Z883⟩,⟨Z1544,Z5451,Z1544,Z1544⟩,⟨Z2411,(R Z6317 u104 104),Z2411,Z2411⟩,⟨(R (R Z3103 u108 108) u116 116),(R Z7545 u104 104),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3174,Z7675,(R u1 Z17 1)⟩,⟨Z922,Z4957,Z922,Z922⟩,⟨(R u91 Z1584 91),Z5477,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2438,Z6396,Z2438,Z2438⟩⟩,⟨⟨(R u65 Z450 65),Z3280,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1134,Z5092,Z1134,Z1134⟩,⟨(R Z1813 u97 97),Z5668,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u52 Z2658 52),Z7050,(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨Z660,Z3449,Z660,Z660⟩,⟨Z1324,Z5180,Z1324,Z1324⟩,⟨(R u44 Z2118 44),Z5784,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2815,Z7165,Z2815,Z2815⟩⟩,⟨⟨Z768,Z3752,Z768,Z768⟩,⟨(R u85 Z1482 85),Z5378,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u101 Z2320 101),Z5871,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2939 121),(R Z7426 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3197,Z7732,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z971 91),Z5018,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1627,Z5501,Z1627,Z1627⟩,⟨Z2464,Z6500,Z2464,Z2464⟩⟩,⟨⟨Z492,Z3304,Z492,Z492⟩,⟨Z1182,Z5117,Z1182,Z1182⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5703,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R u37 Z2706 37),Z7071,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z681,Z3569,Z681,Z681⟩,⟨Z1358,Z5214,Z1358,Z1358⟩,⟨(R u44 Z2179 44),Z5807,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2845,Z7229,Z2845,Z2845⟩⟩,⟨⟨(R u8 Z794 8),Z3814,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1511,Z5403,Z1511,Z1511⟩,⟨Z2358,Z6128,Z2358,Z2358⟩,⟨(R u121 Z2973 121),Z7459,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u6 Z261 6) 8),Z3225,(R Z7817 u104 104),(R u8 (R u6 Z261 6) 8)⟩,⟨(R u68 Z1027 68),Z5039,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1648,Z5584,Z1648,Z1648⟩,⟨(R u52 Z2542 52),Z6592,(R u52 Z2542 52),(R u52 Z2542 52)⟩⟩,⟨⟨(R u91 Z548 91),Z3326,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u8 Z1209 8),Z5141,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 (R u98 Z1937 98) 101),Z5735,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨Z2757,Z7094,Z2757,Z2757⟩⟩,⟨⟨Z707,Z3619,Z707,Z707⟩,⟨(R u91 Z1390 91),Z5303,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2232 44),Z5829,(R u44 Z2232 44),(R u44 Z2232 44)⟩,⟨(R u52 Z2866 52),Z7296,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R Z827 u72 72),Z3873,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1530,Z5432,Z1530,Z1530⟩,⟨Z2382,(R Z6204 u104 104),Z2382,Z2382⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7506,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u8 Z363 8),Z3264,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u6 Z1107 6),Z5074,(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨(R u98 Z1752 98),Z5628,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2632,(R Z6628 u104 104),Z2632,Z2632⟩⟩,⟨⟨Z603,Z3392,Z603,Z603⟩,⟨(R Z1248 u72 72),Z5162,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z1998 101),Z5765,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2790,(R Z7137 u104 104),Z2790,Z2790⟩⟩,⟨⟨Z742,Z3691,Z742,Z742⟩,⟨(R u91 Z1424 91),Z5339,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2276,Z5849,Z2276,Z2276⟩,⟨(R Z2907 u116 116),Z7347,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z890,Z4163,Z890,Z890⟩,⟨Z1548,Z5457,Z1548,Z1548⟩,⟨Z2415,Z6328,Z2415,Z2415⟩,⟨(R u57 Z3118 57),Z7638,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3180,Z7680,(R u65 Z31 65)⟩,⟨(R Z932 u66 66),Z4962,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u91 Z1591 91),Z5483,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u44 Z2442 44),Z6459,(R u44 Z2442 44),(R u44 Z2442 44)⟩⟩,⟨⟨Z472,Z3284,Z472,Z472⟩,⟨Z1148,Z5096,Z1148,Z1148⟩,⟨Z1818,Z5673,Z1818,Z1818⟩,⟨(R u52 Z2662 52),Z7054,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R Z669 u69 69),Z3488,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1331,Z5185,Z1331,Z1331⟩,⟨(R u44 Z2133 44),Z5789,(R u44 Z2133 44),(R u44 Z2133 44)⟩,⟨Z2827,Z7172,Z2827,Z2827⟩⟩,⟨⟨Z774,Z3757,Z774,Z774⟩,⟨Z1496,Z5383,Z1496,Z1496⟩,⟨Z2332,Z6106,Z2332,Z2332⟩,⟨(R u121 Z2943 121),Z7432,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3201,(R Z7774 u104 104),(R u65 Z129 65)⟩,⟨(R u91 Z980 91),Z5023,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1631,Z5506,Z1631,Z1631⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6504 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨Z501,Z3308,Z501,Z501⟩,⟨(R u85 Z1187 85),Z5122,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1895 101),Z5716,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2729 101),Z7077,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u6 Z685 6),Z3589,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨(R u27 Z1377 27),Z5266,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2217 u108 108),Z5812,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2854,Z7236,Z2854,Z2854⟩⟩,⟨⟨Z806,Z3820,Z806,Z806⟩,⟨Z1515,Z5407,Z1515,Z1515⟩,⟨Z2366,(R Z6138 u104 104),Z2366,Z2366⟩,⟨(R u121 Z2977 121),(R Z7465 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3234,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u85 Z1069 85),Z5051,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1652,Z5600,Z1652,Z1652⟩,⟨Z2574,(R Z6606 u104 104),Z2574,Z2574⟩⟩,⟨⟨(R u91 Z557 91),Z3341,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u8 Z1220 8),Z5149,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u37 Z1960 37),Z5743,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2771,Z7112,Z2771,Z2771⟩⟩,⟨⟨Z716,Z3645,Z716,Z716⟩,⟨Z1394,Z5319,Z1394,Z1394⟩,⟨(R u44 Z2236 44),Z5834,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u52 Z2871 52),Z7302,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R u1 Z833 1),Z3880,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1535,Z5437,Z1535,Z1535⟩,⟨Z2394,(R Z6264 u104 104),Z2394,Z2394⟩,⟨Z3052,(R Z7514 u104 104),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u8 Z373 8),Z3268,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u6 Z1111 6),Z5079,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z5634,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨(R Z2644 u116 116),Z6688,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z618,Z3413,Z618,Z618⟩,⟨(R Z1252 u72 72),Z5167,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u8 Z2026 8),Z5770,(R u8 Z2026 8),(R u8 Z2026 8)⟩,⟨Z2796,Z7143,Z2796,Z2796⟩⟩,⟨⟨Z751,Z3725,Z751,Z751⟩,⟨(R u91 Z1428 91),Z5348,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2285 37),Z5853,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z7374 u104 104),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z901,Z4575,Z901,Z901⟩,⟨Z1553,Z5462,Z1553,Z1553⟩,⟨Z2421,Z6340,Z2421,Z2421⟩,⟨(R u121 Z3138 121),(R Z7652 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z3150 121),Z7659,(R u1 Z5 1)⟩,⟨Z909,Z4928,Z909,Z909⟩,⟨(R u27 Z1564 27),Z5469,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2431,(R Z6369 u104 104),Z2431,Z2431⟩⟩,⟨⟨(R u1 Z415 1),Z3273,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u85 Z1122 85),Z5084,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1791,Z5647,Z1791,Z1791⟩,⟨(R u52 Z2651 52),Z7039,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R Z643 u5 5),Z3432,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5172,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2093 121),Z5775,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2803,(R Z7150 u104 104),Z2803,Z2803⟩⟩,⟨⟨Z757,Z3742,Z757,Z757⟩,⟨Z1450,Z5361,Z1450,Z1450⟩,⟨(R u101 Z2304 101),Z5860,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2932 121),Z7402,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨Z88,Z3187,Z7704,Z88⟩,⟨(R u27 Z941 27),Z5004,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1603,Z5491,Z1603,Z1603⟩,⟨(R u44 Z2447 44),(R Z6464 u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩⟩,⟨⟨Z482,Z3297,Z482,Z482⟩,⟨(R Z1170 u21 21),Z5105,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u98 (R u68 Z1848 68) 98),Z5687,(R u98 (R u68 Z1848 68) 98),(R u98 (R u68 Z1848 68) 98)⟩,⟨(R u52 Z2667 52),Z7062,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z674,Z3496,Z674,Z674⟩,⟨Z1351,Z5191,Z1351,Z1351⟩,⟨(R u98 Z2161 98),Z5795,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2834,Z7182,Z2834,Z2834⟩⟩,⟨⟨(R u8 Z782 8),Z3794,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1504,Z5390,Z1504,Z1504⟩,⟨Z2350,Z6114,Z2350,Z2350⟩,⟨(R u57 Z2950 57),Z7439,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3206,(R Z7806 u104 104),(R u68 Z187 68)⟩,⟨(R u52 Z996 52),Z5031,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1640,Z5555,Z1640,Z1640⟩,⟨(R u121 Z2516 121),Z6530,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z510 u66 66),Z3313,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1194,Z5128,Z1194,Z1194⟩,⟨(R u37 Z1907 37),Z5725,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u101 Z2740 101),Z7084,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z690,Z3602,Z690,Z690⟩,⟨(R u91 Z1382 91),Z5282,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2224 44),Z5817,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2859,(R Z7266 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z815,Z3837,Z815,Z815⟩,⟨Z1521,Z5412,Z1521,Z1521⟩,⟨Z2374,Z6152,Z2374,Z2374⟩,⟨(R u121 Z2982 121),Z7481,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3247,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5065,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1657,Z5612,Z1657,Z1657⟩,⟨(R u98 Z2587 98),(R Z6612 u104 104),(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨(R u44 Z578 44),Z3378,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1232,Z5154,Z1232,Z1232⟩,⟨(R u37 Z1971 37),Z5751,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2778,Z7119,Z2778,Z2778⟩⟩,⟨⟨Z724,Z3663,Z724,Z724⟩,⟨(R u27 Z1400 27),Z5324,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2242 44),Z5840,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u52 Z2877 52),Z7318,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z3886,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1540,Z5443,Z1540,Z1540⟩,⟨Z2407,Z6304,Z2407,Z2407⟩,⟨(R Z3100 u116 116),(R Z7541 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3167,(R Z7665 u104 104),(R u1 Z10 1)⟩,⟨Z914,Z4948,Z914,Z914⟩,⟨(R u27 Z1571 27),Z5473,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2435,Z6380,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z441 65),Z3277,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1128 85),Z5089,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1808,Z5659,Z1808,Z1808⟩,⟨(R u52 Z2655 52),(R Z7045 u104 104),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z654,Z3445,Z654,Z654⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5176,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2106 121),Z5780,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2807,Z7161,Z2807,Z2807⟩⟩,⟨⟨Z761,Z3747,Z761,Z761⟩,⟨(R u85 Z1475 85),Z5370,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z2313 101),Z5866,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2936 121),Z7409,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3194,(R Z7710 u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z964 91),Z5013,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1621,Z5496,Z1621,Z1621⟩,⟨(R u44 Z2452 44),Z6485,(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨Z488,Z3301,Z488,Z488⟩,⟨(R u85 Z1178 85),Z5113,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1879 37),Z5695,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u52 Z2673 52),Z7067,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z678,Z3550,Z678,Z678⟩,⟨Z1355,Z5201,Z1355,Z1355⟩,⟨Z2170,Z5800,Z2170,Z2170⟩,⟨Z2840,Z7199,Z2840,Z2840⟩⟩,⟨⟨(R u8 Z791 8),Z3810,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1508,Z5399,Z1508,Z1508⟩,⟨Z2354,Z6124,Z2354,Z2354⟩,⟨(R u57 Z2954 57),Z7455,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3210,(R Z7811 u104 104),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u68 Z1018 68),Z5035,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1644,Z5567,Z1644,Z1644⟩,⟨(R u121 Z2529 121),(R Z6571 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u91 Z541 91),Z3317,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u8 Z1204 8),Z5136,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u37 (R u6 Z1914 6) 37),Z5730,(R u37 (R u6 Z1914 6) 37),(R u37 (R u6 Z1914 6) 37)⟩,⟨Z2753,Z7090,Z2753,Z2753⟩⟩,⟨⟨Z701,Z3615,Z701,Z701⟩,⟨(R u91 Z1387 91),Z5288,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2229 44),Z5823,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2863,(R Z7271 u104 104),Z2863,Z2863⟩⟩,⟨⟨(R Z824 u72 72),Z3861,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1527,Z5426,Z1527,Z1527⟩,⟨Z2379,Z6164,Z2379,Z2379⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7501,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u8 (R u6 Z356 6) 8),Z3260,(R u8 (R u6 Z356 6) 8),(R u8 (R u6 Z356 6) 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5070,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5625,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2600 52),(R Z6622 u104 104),(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R u68 Z593 68),Z3385,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1240,Z5159,Z1240,Z1240⟩,⟨(R u101 Z1995 101),Z5761,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2784,Z7125,Z2784,Z2784⟩⟩,⟨⟨Z738,Z3670,Z738,Z738⟩,⟨(R u91 Z1421 91),Z5334,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2247 44),Z5845,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2894,Z7338,Z2894,Z2894⟩⟩,⟨⟨Z884,Z4131,Z884,Z884⟩,⟨Z1545,Z5452,Z1545,Z1545⟩,⟨Z2412,(R Z6318 u104 104),Z2412,Z2412⟩,⟨(R u57 Z3106 57),Z7554,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3175,Z7676,(R (R u1 Z18 1) u5 5)⟩,⟨Z924,Z4958,Z924,Z924⟩,⟨(R u91 Z1585 91),Z5478,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2439,Z6450,Z2439,Z2439⟩⟩,⟨⟨Z455,Z3281,Z455,Z455⟩,⟨Z1136,Z5093,Z1136,Z1136⟩,⟨(R Z1814 u97 97),Z5670,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u52 Z2659 52),Z7051,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨(R Z665 u69 69),Z3463,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1325,Z5181,Z1325,Z1325⟩,⟨(R u44 Z2121 44),Z5785,(R u44 Z2121 44),(R u44 Z2121 44)⟩,⟨Z2817,Z7166,Z2817,Z2817⟩⟩,⟨⟨Z770,Z3753,Z770,Z770⟩,⟨Z1483,Z5379,Z1483,Z1483⟩,⟨(R u101 Z2322 101),Z5872,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2940 121),Z7428,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3198,(R Z7770 u104 104),(R u65 Z125 65)⟩,⟨(R u91 Z973 91),Z5020,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1628,Z5503,Z1628,Z1628⟩,⟨Z2465,(R Z6501 u104 104),Z2465,Z2465⟩⟩,⟨⟨Z495,Z3305,Z495,Z495⟩,⟨Z1183,Z5119,Z1183,Z1183⟩,⟨(R u101 Z1889 101),Z5705,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 Z2708 37),Z7073,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u6 Z682 6),Z3572,(R u6 Z682 6),(R u6 Z682 6)⟩,⟨(R u27 Z1363 27),Z5215,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2207,Z5808,Z2207,Z2207⟩,⟨Z2847,(R Z7230 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u8 Z797 8),Z3816,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1512,Z5404,Z1512,Z1512⟩,⟨Z2361,Z6134,Z2361,Z2361⟩,⟨(R u121 Z2974 121),Z7460,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u6 (R Z272 u5 5) 6),Z3231,Z7836,(R u6 (R Z272 u5 5) 6)⟩,⟨(R u68 Z1029 68),Z5043,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1649,Z5587,Z1649,Z1649⟩,⟨(R u52 Z2552 52),Z6594,(R u52 Z2552 52),(R u52 Z2552 52)⟩⟩,⟨⟨(R u91 Z550 91),Z3327,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u8 Z1213 8),Z5144,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u101 Z1939 101),Z5736,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2758,Z7107,Z2758,Z2758⟩⟩,⟨⟨Z709,Z3620,Z709,Z709⟩,⟨(R u91 Z1391 91),Z5307,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2233 44),Z5831,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2867,Z7298,Z2867,Z2867⟩⟩,⟨⟨(R Z828 u72 72),Z3874,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1531,Z5434,Z1531,Z1531⟩,⟨Z2388,Z6248,Z2388,Z2388⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7507,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u6 Z367 6) 8),Z3265,(R u8 (R u6 Z367 6) 8),(R u8 (R u6 Z367 6) 8)⟩,⟨Z1108,Z5075,Z1108,Z1108⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5629,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨Z2639,Z6664,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z605 68),Z3394,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1249,Z5163,Z1249,Z1249⟩,⟨(R u101 Z1999 101),Z5766,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2792,Z7139,Z2792,Z2792⟩⟩,⟨⟨Z744,Z3692,Z744,Z744⟩,⟨(R u91 Z1425 91),Z5344,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2278 37),Z5850,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7362 u104 104),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z894,Z4167,Z894,Z894⟩,⟨Z1549,Z5459,Z1549,Z1549⟩,⟨Z2416,Z6329,Z2416,Z2416⟩,⟨(R u121 Z3132 121),Z7640,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z3181,Z7681,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨(R Z933 u66 66),Z4963,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u91 Z1592 91),Z5484,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2443,Z6460,Z2443,Z2443⟩⟩,⟨⟨Z475,Z3285,Z475,Z475⟩,⟨Z1155,Z5097,Z1155,Z1155⟩,⟨(R u44 Z1823 44),Z5676,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u52 Z2663 52),Z7056,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R Z670 u69 69),Z3489,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1344,Z5187,Z1344,Z1344⟩,⟨(R u98 Z2148 98),Z5790,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2829,Z7176,Z2829,Z2829⟩⟩,⟨⟨Z775,Z3763,Z775,Z775⟩,⟨Z1500,Z5386,Z1500,Z1500⟩,⟨Z2341,Z6108,Z2341,Z2341⟩,⟨(R u121 Z2945 121),Z7433,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3202,(R Z7775 u104 104),(R u65 Z130 65)⟩,⟨(R u91 Z982 91),Z5024,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1632,Z5507,Z1632,Z1632⟩,⟨(R (R Z2483 u104 104) u108 108),Z6512,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨Z504,Z3309,Z504,Z504⟩,⟨(R u85 Z1188 85),Z5123,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1896 101),Z5717,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2732 101),Z7079,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u6 Z686 6),Z3591,(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R u91 Z1378 91),Z5272,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2219 u108 108),Z5813,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2855,(R Z7240 u104 104),Z2855,Z2855⟩⟩,⟨⟨Z807,Z3821,Z807,Z807⟩,⟨Z1516,Z5408,Z1516,Z1516⟩,⟨Z2367,(R Z6139 u104 104),Z2367,Z2367⟩,⟨(R u121 Z2978 121),(R Z7466 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3237,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u85 Z1070 85),Z5052,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1653,Z5601,Z1653,Z1653⟩,⟨(R u98 Z2577 98),(R Z6608 u104 104),(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨(R u91 Z558 91),Z3372,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u8 Z1221 8),Z5150,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u37 Z1961 37),Z5747,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2774,Z7113,Z2774,Z2774⟩⟩,⟨⟨(R Z718 u70 70),Z3647,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u27 Z1395 27),Z5320,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2237 44),Z5835,(R u44 Z2237 44),(R u44 Z2237 44)⟩,⟨(R u52 Z2872 52),Z7305,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R u1 Z840 1),Z3881,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1536,Z5438,Z1536,Z1536⟩,⟨Z2401,Z6276,Z2401,Z2401⟩,⟨(R u52 (R u44 Z3066 44) 52),Z7520,(R u52 (R u44 Z3066 44) 52),(R u52 (R u44 Z3066 44) 52)⟩⟩⟩,⟨⟨⟨(R u8 (R Z378 u4 4) 8),Z3269,(R u8 (R Z378 u4 4) 8),(R u8 (R Z378 u4 4) 8)⟩,⟨(R u6 Z1112 6),Z5080,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨Z1765,Z5635,Z1765,Z1765⟩,⟨(R Z2645 u116 116),Z6704,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z621,Z3415,Z621,Z621⟩,⟨(R Z1253 u72 72),Z5168,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u8 Z2029 8),Z5771,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2797,Z7144,Z2797,Z2797⟩⟩,⟨⟨Z752,Z3726,Z752,Z752⟩,⟨(R u91 Z1429 91),Z5354,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2291 37),Z5854,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2915 57),(R Z7375 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z904,Z4659,Z904,Z904⟩,⟨(R u27 Z1554 27),Z5463,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2424,Z6344,Z2424,Z2424⟩,⟨(R u121 Z3142 121),Z7654,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3155,(R Z7661 u104 104),(R u1 Z6 1)⟩,⟨Z910,Z4929,Z910,Z910⟩,⟨(R u27 Z1565 27),Z5470,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2432,(R Z6370 u104 104),Z2432,Z2432⟩⟩,⟨⟨(R u1 Z424 1),Z3274,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u85 Z1123 85),Z5085,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1797,Z5648,Z1797,Z1797⟩,⟨(R u52 Z2652 52),Z7041,(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨Z645,Z3437,Z645,Z645⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5173,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2096 121),Z5776,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2804,(R Z7151 u104 104),Z2804,Z2804⟩⟩,⟨⟨Z758,Z3743,Z758,Z758⟩,⟨Z1457,Z5364,Z1457,Z1457⟩,⟨(R u101 Z2307 101),Z5861,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2933 121),(R Z7403 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3188,(R Z7706 u104 104),(R u1 Z101 1)⟩,⟨(R u27 Z944 27),Z5005,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1606,Z5492,Z1606,Z1606⟩,⟨(R u44 Z2448 44),Z6472,(R u44 Z2448 44),(R u44 Z2448 44)⟩⟩,⟨⟨Z484,Z3298,Z484,Z484⟩,⟨(R u85 Z1175 85),Z5109,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1873 37),Z5690,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u52 Z2668 52),Z7063,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z675,Z3538,Z675,Z675⟩,⟨Z1352,Z5192,Z1352,Z1352⟩,⟨Z2162,Z5796,Z2162,Z2162⟩,⟨Z2837,Z7191,Z2837,Z2837⟩⟩,⟨⟨Z783,Z3795,Z783,Z783⟩,⟨Z1505,Z5391,Z1505,Z1505⟩,⟨Z2351,Z6115,Z2351,Z2351⟩,⟨(R u57 Z2951 57),Z7442,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3207,(R Z7807 u104 104),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u52 Z1002 52),Z5032,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1641,Z5556,Z1641,Z1641⟩,⟨(R u121 Z2519 121),Z6532,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R Z511 u66 66),Z3314,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1199,Z5129,Z1199,Z1199⟩,⟨(R u37 Z1908 37),Z5727,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7086,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u6 Z691 6),Z3603,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R u91 Z1383 91),Z5283,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2226 44),Z5818,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u52 Z2860 52),(R Z7267 u104 104),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z816,Z3840,Z816,Z816⟩,⟨Z1524,Z5413,Z1524,Z1524⟩,⟨Z2376,Z6158,Z2376,Z2376⟩,⟨Z2998,Z7482,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3257,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5066,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1658,Z5613,Z1658,Z1658⟩,⟨(R Z2589 u116 116),(R Z6618 u104 104),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R u44 Z581 44),Z3380,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1234,Z5155,Z1234,Z1234⟩,⟨(R u37 Z1972 37),Z5752,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2779,(R Z7120 u104 104),Z2779,Z2779⟩⟩,⟨⟨Z728,Z3665,Z728,Z728⟩,⟨(R u27 Z1401 27),Z5328,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2243 44),Z5841,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u52 Z2878 52),Z7334,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u65 Z872 65),Z3890,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1541,Z5447,Z1541,Z1541⟩,⟨Z2408,Z6308,Z2408,Z2408⟩,⟨(R Z3101 u108 108),(R Z7543 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3172,(R Z7666 u104 104),(R u1 Z15 1)⟩,⟨Z918,Z4953,Z918,Z918⟩,⟨(R u27 Z1572 27),Z5474,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u44 Z2436 44),Z6384,(R u44 Z2436 44),(R u44 Z2436 44)⟩⟩,⟨⟨(R u65 Z443 65),Z3278,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1130 85),Z5090,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1811,Z5661,Z1811,Z1811⟩,⟨(R u52 Z2656 52),Z7047,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z656,Z3446,Z656,Z656⟩,⟨Z1307,Z5177,Z1307,Z1307⟩,⟨(R Z2112 u97 97),Z5782,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2808,Z7162,Z2808,Z2808⟩⟩,⟨⟨Z764,Z3749,Z764,Z764⟩,⟨Z1476,Z5376,Z1476,Z1476⟩,⟨(R u101 Z2316 101),Z5869,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2937 121),Z7423,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3195,(R Z7711 u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z967 91),Z5014,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1622,Z5499,Z1622,Z1622⟩,⟨(R u44 Z2453 44),Z6487,(R u44 Z2453 44),(R u44 Z2453 44)⟩⟩,⟨⟨Z489,Z3302,Z489,Z489⟩,⟨Z1180,Z5115,Z1180,Z1180⟩,⟨(R u37 Z1880 37),Z5700,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2700,Z7068,Z2700,Z2700⟩⟩,⟨⟨(R u6 Z679 6),Z3564,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1356,Z5205,Z1356,Z1356⟩,⟨(R u44 Z2172 44),Z5803,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2841,Z7200,Z2841,Z2841⟩⟩,⟨⟨(R u8 Z792 8),Z3811,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1509,Z5400,Z1509,Z1509⟩,⟨Z2355,Z6125,Z2355,Z2355⟩,⟨(R u57 Z2955 57),Z7456,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3211,(R Z7815 u104 104),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u68 Z1021 68),Z5037,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1646,Z5574,Z1646,Z1646⟩,⟨(R Z2537 u97 97),(R Z6572 u104 104),(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨(R u91 Z544 91),Z3319,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1206,Z5138,Z1206,Z1206⟩,⟨(R u37 (R u6 Z1915 6) 37),Z5733,(R u37 (R u6 Z1915 6) 37),(R u37 (R u6 Z1915 6) 37)⟩,⟨Z2754,Z7092,Z2754,Z2754⟩⟩,⟨⟨Z703,Z3616,Z703,Z703⟩,⟨(R u91 Z1388 91),Z5292,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2230 44),Z5824,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u52 Z2864 52),Z7293,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R Z825 u72 72),Z3866,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1528,Z5427,Z1528,Z1528⟩,⟨Z2380,Z6188,Z2380,Z2380⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7503,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u8 (R u6 Z357 6) 8),Z3262,(R u8 (R u6 Z357 6) 8),(R u8 (R u6 Z357 6) 8)⟩,⟨Z1095,Z5072,Z1095,Z1095⟩,⟨(R u98 Z1749 98),Z5626,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u52 Z2601 52),(R Z6623 u104 104),(R u52 Z2601 52),(R u52 Z2601 52)⟩⟩,⟨⟨(R u68 Z596 68),Z3386,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1242,Z5160,Z1242,Z1242⟩,⟨(R u101 Z1996 101),Z5763,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2786,Z7126,Z2786,Z2786⟩⟩,⟨⟨Z739,Z3689,Z739,Z739⟩,⟨(R u91 Z1422 91),Z5337,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2248 44),Z5847,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2900,Z7341,Z2900,Z2900⟩⟩,⟨⟨Z887,Z4139,Z887,Z887⟩,⟨Z1546,Z5455,Z1546,Z1546⟩,⟨Z2413,(R Z6319 u104 104),Z2413,Z2413⟩,⟨(R u57 Z3111 57),Z7634,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3176,Z7677,(R u65 Z25 65)⟩,⟨Z927,Z4959,Z927,Z927⟩,⟨(R u91 Z1586 91),Z5479,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u44 Z2440 44),Z6452,(R u44 Z2440 44),(R u44 Z2440 44)⟩⟩,⟨⟨Z459,Z3282,Z459,Z459⟩,⟨Z1139,Z5094,Z1139,Z1139⟩,⟨(R Z1815 u97 97),Z5671,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u52 Z2660 52),Z7052,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨(R Z666 u69 69),Z3465,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1329,Z5183,Z1329,Z1329⟩,⟨(R u44 Z2129 44),Z5787,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2821,Z7170,Z2821,Z2821⟩⟩,⟨⟨Z772,Z3754,Z772,Z772⟩,⟨(R u85 Z1487 85),Z5381,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2325,Z5934,Z2325,Z2325⟩,⟨(R u121 Z2941 121),Z7429,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3199,(R Z7771 u104 104),(R u65 Z126 65)⟩,⟨(R u91 Z977 91),Z5021,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1629,Z5504,Z1629,Z1629⟩,⟨Z2471,(R Z6502 u104 104),Z2471,Z2471⟩⟩,⟨⟨Z497,Z3306,Z497,Z497⟩,⟨Z1184,Z5120,Z1184,Z1184⟩,⟨(R u101 Z1891 101),Z5713,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2712 37),(R Z7074 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z683,Z3574,Z683,Z683⟩,⟨(R u27 Z1365 27),Z5218,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2209,Z5809,Z2209,Z2209⟩,⟨Z2850,Z7232,Z2850,Z2850⟩⟩,⟨⟨Z800,Z3817,Z800,Z800⟩,⟨Z1513,Z5405,Z1513,Z1513⟩,⟨Z2362,Z6136,Z2362,Z2362⟩,⟨(R u121 Z2975 121),(R Z7462 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨Z300,Z3232,Z300,Z300⟩,⟨(R u68 Z1032 68),Z5047,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨Z1650,Z5594,Z1650,Z1650⟩,⟨(R u52 Z2554 52),Z6596,(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨(R u91 Z554 91),Z3337,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u8 Z1215 8),Z5145,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1958,Z5737,Z1958,Z1958⟩,⟨Z2764,Z7109,Z2764,Z2764⟩⟩,⟨⟨Z710,Z3642,Z710,Z710⟩,⟨(R u91 Z1392 91),Z5311,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2234 44),Z5832,(R u44 Z2234 44),(R u44 Z2234 44)⟩,⟨Z2868,(R Z7299 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R Z829 u72 72),Z3875,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1532,Z5435,Z1532,Z1532⟩,⟨Z2389,Z6260,Z2389,Z2389⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7510,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u6 Z368 6) 8),Z3266,(R u8 (R u6 Z368 6) 8),(R u8 (R u6 Z368 6) 8)⟩,⟨(R u6 Z1109 6),Z5076,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z5632,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨(R Z2641 u116 116),Z6680,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R u68 Z608 68),Z3397,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R Z1250 u72 72),Z5165,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z2000 101),Z5767,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2794,Z7140,Z2794,Z2794⟩⟩,⟨⟨Z747,Z3694,Z747,Z747⟩,⟨(R u91 Z1426 91),Z5345,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2281 37),Z5851,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z2909 u104 104),(R Z7371 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z896,Z4239,Z896,Z896⟩,⟨Z1550,Z5460,Z1550,Z1550⟩,⟨Z2417,Z6331,Z2417,Z2417⟩,⟨(R u121 Z3136 121),Z7641,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3182,Z7685,(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z934 u66 66),Z4983,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u91 Z1596 91),Z5485,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2444,(R Z6461 u104 104),Z2444,Z2444⟩⟩,⟨⟨Z478,Z3290,Z478,Z478⟩,⟨Z1157,Z5098,Z1157,Z1157⟩,⟨(R u52 Z1824 52),Z5677,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2664 52),Z7057,(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨Z671,Z3491,Z671,Z671⟩,⟨Z1345,Z5188,Z1345,Z1345⟩,⟨Z2150,Z5791,Z2150,Z2150⟩,⟨Z2830,Z7177,Z2830,Z2830⟩⟩,⟨⟨Z776,Z3767,Z776,Z776⟩,⟨Z1501,Z5387,Z1501,Z1501⟩,⟨Z2342,Z6110,Z2342,Z2342⟩,⟨Z2946,Z7435,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3203,Z7789,(R u68 Z175 68)⟩,⟨Z985,Z5026,Z985,Z985⟩,⟨Z1634,Z5508,Z1634,Z1634⟩,⟨(R (R Z2486 u104 104) u108 108),Z6516,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨(R Z506 u66 66),Z3310,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u85 Z1189 85),Z5124,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1901 101),Z5718,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2734 101),Z7080,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z687,Z3593,Z687,Z687⟩,⟨(R u91 Z1379 91),Z5276,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2220 u108 108),Z5814,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2856,Z7242,Z2856,Z2856⟩⟩,⟨⟨Z809,Z3823,Z809,Z809⟩,⟨Z1517,Z5409,Z1517,Z1517⟩,⟨Z2368,(R Z6140 u104 104),Z2368,Z2368⟩,⟨(R u121 Z2979 121),(R Z7467 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨Z346,Z3240,Z346,Z346⟩,⟨(R u85 Z1073 85),Z5054,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1654,Z5604,Z1654,Z1654⟩,⟨(R u98 Z2584 98),(R Z6609 u104 104),(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨Z560,Z3373,Z560,Z560⟩,⟨Z1223,Z5151,Z1223,Z1223⟩,⟨(R u37 Z1962 37),Z5748,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2775,Z7115,Z2775,Z2775⟩⟩,⟨⟨(R Z721 u70 70),Z3649,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u27 Z1397 27),Z5321,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2239 44),Z5836,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2873,Z7308,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z859 65),Z3882,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1537,Z5439,Z1537,Z1537⟩,⟨Z2403,Z6288,Z2403,Z2403⟩,⟨(R u52 (R u44 Z3069 44) 52),(R Z7531 u104 104),(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩⟩⟩,⟨⟨⟨Z406,Z3270,Z406,Z406⟩,⟨Z1113,Z5081,Z1113,Z1113⟩,⟨Z1786,Z5637,Z1786,Z1786⟩,⟨(R u52 Z2648 52),Z6712,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨(R Z639 u5 5),Z3417,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5169,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u8 Z2031 8),Z5772,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2800,(R Z7146 u104 104),Z2800,Z2800⟩⟩,⟨⟨Z753,Z3727,Z753,Z753⟩,⟨(R u91 Z1430 91),Z5356,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2294 37),Z5855,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2929 57),(R Z7376 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z905,Z4910,Z905,Z905⟩,⟨(R u27 Z1558 27),Z5466,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2428,Z6356,Z2428,Z2428⟩,⟨(R u121 Z3143 121),Z7655,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3158,(R Z7662 u104 104),(R u1 Z7 1)⟩,⟨Z911,Z4934,Z911,Z911⟩,⟨(R u27 Z1566 27),Z5471,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2433,(R Z6371 u104 104),Z2433,Z2433⟩⟩,⟨⟨(R u65 Z434 65),Z3275,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1125 85),Z5086,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1799,Z5649,Z1799,Z1799⟩,⟨(R u52 Z2653 52),Z7042,(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨Z647,Z3441,Z647,Z647⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5174,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2100 121),Z5778,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2805,Z7158,Z2805,Z2805⟩⟩,⟨⟨Z759,Z3745,Z759,Z759⟩,⟨(R Z1469 u21 21),Z5365,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2310 101),Z5863,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2934 121),Z7405,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3192,(R Z7707 u104 104),(R u1 Z103 1)⟩,⟨(R u27 Z945 27),Z5009,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1619,Z5493,Z1619,Z1619⟩,⟨Z2449,Z6473,Z2449,Z2449⟩⟩,⟨⟨Z485,Z3299,Z485,Z485⟩,⟨(R u85 Z1176 85),Z5111,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1875 37),Z5691,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u52 Z2670 52),Z7065,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u6 Z676 6),Z3539,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1353,Z5194,Z1353,Z1353⟩,⟨(R u98 Z2163 98),Z5798,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z2838,Z7193,Z2838,Z2838⟩⟩,⟨⟨(R u8 Z785 8),Z3799,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1506,Z5393,Z1506,Z1506⟩,⟨Z2352,Z6116,Z2352,Z2352⟩,⟨(R u57 Z2952 57),Z7443,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3208,(R Z7809 u104 104),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u52 Z1004 52),Z5033,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨Z1642,Z5561,Z1642,Z1642⟩,⟨(R u121 Z2523 121),(R Z6569 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u27 Z518 27),Z3315,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1201,Z5134,Z1201,Z1201⟩,⟨(R u37 (R u6 Z1909 6) 37),Z5728,(R u37 (R u6 Z1909 6) 37),(R u37 (R u6 Z1909 6) 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7087 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z698,Z3613,Z698,Z698⟩,⟨(R u91 Z1384 91),Z5285,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2227 44),Z5819,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2861,(R Z7269 u104 104),Z2861,Z2861⟩⟩,⟨⟨Z819,Z3841,Z819,Z819⟩,⟨Z1525,Z5414,Z1525,Z1525⟩,⟨Z2377,Z6160,Z2377,Z2377⟩,⟨Z2999,Z7486,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3258,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5067,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5616,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2594,(R Z6620 u104 104),Z2594,Z2594⟩⟩,⟨⟨(R Z586 u4 4),Z3382,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1236,Z5156,Z1236,Z1236⟩,⟨(R u37 Z1973 37),Z5757,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2780,Z7122,Z2780,Z2780⟩⟩,⟨⟨Z733,Z3666,Z733,Z733⟩,⟨(R u27 Z1402 27),Z5331,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2244 44),Z5843,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2887,(R Z7335 u104 104),Z2887,Z2887⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z3891,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1543,Z5450,Z1543,Z1543⟩,⟨Z2409,Z6316,Z2409,Z2409⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z7544 u104 104),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3173,Z7673,(R u1 Z16 1)⟩,⟨Z920,Z4956,Z920,Z920⟩,⟨(R u91 Z1580 91),Z5476,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2437,Z6392,Z2437,Z2437⟩⟩,⟨⟨(R u65 Z447 65),Z3279,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1132,Z5091,Z1132,Z1132⟩,⟨(R Z1812 u97 97),Z5663,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u52 Z2657 52),Z7048,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨Z657,Z3447,Z657,Z657⟩,⟨Z1319,Z5178,Z1319,Z1319⟩,⟨Z2117,Z5783,Z2117,Z2117⟩,⟨Z2811,Z7164,Z2811,Z2811⟩⟩,⟨⟨Z765,Z3750,Z765,Z765⟩,⟨(R u85 Z1481 85),Z5377,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z2317 101),Z5870,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2938 121),Z7425,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3196,Z7726,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z970 91),Z5017,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1626,Z5500,Z1626,Z1626⟩,⟨(R u44 Z2454 44),Z6488,(R u44 Z2454 44),(R u44 Z2454 44)⟩⟩,⟨⟨Z491,Z3303,Z491,Z491⟩,⟨Z1181,Z5116,Z1181,Z1181⟩,⟨(R u37 Z1885 37),Z5702,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2703 37),Z7070,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u6 Z680 6),Z3566,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1357,Z5211,Z1357,Z1357⟩,⟨(R u44 Z2175 44),Z5805,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2842,(R Z7207 u104 104),Z2842,Z2842⟩⟩,⟨⟨Z793,Z3813,Z793,Z793⟩,⟨Z1510,Z5401,Z1510,Z1510⟩,⟨Z2356,Z6126,Z2356,Z2356⟩,⟨(R u57 Z2956 57),Z7458,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u8 (R u6 Z259 6) 8),Z3219,(R Z7816 u104 104),(R u8 (R u6 Z259 6) 8)⟩,⟨Z1026,Z5038,Z1026,Z1026⟩,⟨Z1647,Z5582,Z1647,Z1647⟩,⟨Z2541,Z6584,Z2541,Z2541⟩⟩,⟨⟨(R u91 Z546 91),Z3321,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u8 Z1207 8),Z5140,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 (R u98 Z1936 98) 101),Z5734,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨Z2755,Z7093,Z2755,Z2755⟩⟩,⟨⟨Z704,Z3618,Z704,Z704⟩,⟨(R u91 Z1389 91),Z5294,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2231 44),Z5828,(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨(R u52 Z2865 52),Z7295,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z826,Z3868,Z826,Z826⟩,⟨Z1529,Z5431,Z1529,Z1529⟩,⟨Z2381,(R Z6202 u104 104),Z2381,Z2381⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7504 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3263,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1106,Z5073,Z1106,Z1106⟩,⟨(R u98 Z1750 98),Z5627,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u52 Z2604 52),(R Z6624 u104 104),(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨(R u68 Z602 68),Z3390,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1245,Z5161,Z1245,Z1245⟩,⟨(R u101 Z1997 101),Z5764,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2788,Z7127,Z2788,Z2788⟩⟩,⟨⟨Z740,Z3690,Z740,Z740⟩,⟨(R u91 Z1423 91),Z5338,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2249 44),Z5848,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7345 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z888,Z4147,Z888,Z888⟩,⟨Z1547,Z5456,Z1547,Z1547⟩,⟨Z2414,(R Z6320 u104 104),Z2414,Z2414⟩,⟨(R u57 Z3112 57),(R Z7635 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3178,Z7679,(R u65 Z26 65)⟩,⟨(R Z930 u66 66),Z4961,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u91 Z1590 91),Z5481,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u44 Z2441 44),Z6457,(R u44 Z2441 44),(R u44 Z2441 44)⟩⟩,⟨⟨Z471,Z3283,Z471,Z471⟩,⟨(R Z1147 u70 70),Z5095,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z1817 u97 97),Z5672,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u52 Z2661 52),Z7053,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R Z668 u69 69),Z3472,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1330,Z5184,Z1330,Z1330⟩,⟨(R u44 Z2130 44),Z5788,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2824,Z7171,Z2824,Z2824⟩⟩,⟨⟨Z773,Z3756,Z773,Z773⟩,⟨(R u85 Z1493 85),Z5382,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2329,Z6102,Z2329,Z2329⟩,⟨(R u121 Z2942 121),Z7431,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3200,(R Z7773 u104 104),(R u65 Z127 65)⟩,⟨(R u91 Z979 91),Z5022,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1630,Z5505,Z1630,Z1630⟩,⟨Z2477,(R Z6503 u104 104),Z2477,Z2477⟩⟩,⟨⟨Z498,Z3307,Z498,Z498⟩,⟨(R u85 Z1186 85),Z5121,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1892 101),Z5714,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2714 37),Z7076,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z684,Z3575,Z684,Z684⟩,⟨(R u27 Z1372 27),Z5221,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2214,Z5811,Z2214,Z2214⟩,⟨Z2853,Z7233,Z2853,Z2853⟩⟩,⟨⟨Z804,Z3818,Z804,Z804⟩,⟨Z1514,Z5406,Z1514,Z1514⟩,⟨Z2365,(R Z6137 u104 104),Z2365,Z2365⟩,⟨(R u121 Z2976 121),(R Z7463 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3233,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R Z1037 u116 116),Z5048,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1651,Z5596,Z1651,Z1651⟩,⟨(R u98 Z2573 98),Z6600,(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨(R u91 Z555 91),Z3339,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u8 Z1218 8),Z5146,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z1959 37),Z5740,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2768,(R Z7110 u104 104),Z2768,Z2768⟩⟩,⟨⟨Z713,Z3644,Z713,Z713⟩,⟨(R u91 Z1393 91),Z5318,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2235 44),Z5833,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u52 Z2870 52),Z7301,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z830,Z3879,Z830,Z830⟩,⟨Z1533,Z5436,Z1533,Z1533⟩,⟨Z2392,(R Z6262 u104 104),Z2392,Z2392⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7513,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u6 Z369 6) 8),Z3267,(R u8 (R u6 Z369 6) 8),(R u8 (R u6 Z369 6) 8)⟩,⟨Z1110,Z5078,Z1110,Z1110⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z5633,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨(R Z2642 u116 116),Z6684,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R Z614 u108 108),Z3412,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1251 u72 72),Z5166,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2009 u104 104),Z5769,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2795,Z7142,Z2795,Z2795⟩⟩,⟨⟨Z749,Z3696,Z749,Z749⟩,⟨(R u91 Z1427 91),Z5347,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2284 37),Z5852,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z7372 u104 104),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z898,Z4539,Z898,Z898⟩,⟨Z1552,Z5461,Z1552,Z1552⟩,⟨Z2418,Z6332,Z2418,Z2418⟩,⟨(R u121 Z3137 121),Z7642,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3184,Z7687,(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z935 u66 66),Z4986,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u91 Z1597 91),Z5487,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2445,(R Z6462 u104 104),Z2445,Z2445⟩⟩,⟨⟨Z480,Z3294,Z480,Z480⟩,⟨Z1158,Z5099,Z1158,Z1158⟩,⟨(R u52 (R u44 Z1826 44) 52),Z5678,(R u52 (R u44 Z1826 44) 52),(R u52 (R u44 Z1826 44) 52)⟩,⟨(R u52 Z2665 52),Z7059,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z672,Z3493,Z672,Z672⟩,⟨Z1347,Z5189,Z1347,Z1347⟩,⟨(R u98 Z2152 98),Z5792,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2831,Z7179,Z2831,Z2831⟩⟩,⟨⟨Z777,Z3773,Z777,Z777⟩,⟨Z1502,Z5388,Z1502,Z1502⟩,⟨Z2345,Z6112,Z2345,Z2345⟩,⟨(R u57 Z2947 57),(R Z7436 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3204,(R Z7803 u104 104),(R u68 Z176 68)⟩,⟨Z989,Z5027,Z989,Z989⟩,⟨Z1635,Z5529,Z1635,Z1635⟩,⟨(R (R Z2487 u104 104) u108 108),Z6524,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨(R Z507 u66 66),Z3311,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u85 Z1190 85),Z5125,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z5721,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7081,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u6 Z688 6),Z3596,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨(R u91 Z1380 91),Z5278,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2221 u108 108),Z5815,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2857,(R Z7257 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z810,Z3824,Z810,Z810⟩,⟨Z1518,Z5410,Z1518,Z1518⟩,⟨Z2369,Z6146,Z2369,Z2369⟩,⟨(R u121 Z2980 121),Z7474,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3245,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1079 85),Z5056,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1655,Z5606,Z1655,Z1655⟩,⟨Z2585,(R Z6610 u104 104),Z2585,Z2585⟩⟩,⟨⟨Z565,Z3375,Z565,Z565⟩,⟨Z1228,Z5152,Z1228,Z1228⟩,⟨(R u37 Z1969 37),Z5749,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2776,Z7116,Z2776,Z2776⟩⟩,⟨⟨(R Z722 u70 70),Z3651,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u27 Z1398 27),Z5322,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2240 44),Z5837,(R u44 Z2240 44),(R u44 Z2240 44)⟩,⟨Z2874,Z7309,Z2874,Z2874⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z3883,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1538,Z5440,Z1538,Z1538⟩,⟨Z2404,Z6296,Z2404,Z2404⟩,⟨(R u52 (R u44 Z3072 44) 52),Z7536,(R u52 (R u44 Z3072 44) 52),(R u52 (R u44 Z3072 44) 52)⟩⟩⟩,⟨⟨⟨(R u1 Z408 1),Z3271,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u6 Z1114 6),Z5082,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨Z1787,Z5643,Z1787,Z1787⟩,⟨(R u52 Z2649 52),Z7037,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R Z640 u5 5),Z3418,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5170,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2032,Z5773,Z2032,Z2032⟩,⟨Z2801,(R Z7147 u104 104),Z2801,Z2801⟩⟩,⟨⟨Z754,Z3729,Z754,Z754⟩,⟨Z1446,Z5357,Z1446,Z1446⟩,⟨(R u37 Z2296 37),Z5856,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2930 121),Z7399,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z906,Z4913,Z906,Z906⟩,⟨(R u27 Z1559 27),Z5467,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2429,Z6358,Z2429,Z2429⟩,⟨(R u121 Z3144 121),Z7657,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40415 ok40415)
