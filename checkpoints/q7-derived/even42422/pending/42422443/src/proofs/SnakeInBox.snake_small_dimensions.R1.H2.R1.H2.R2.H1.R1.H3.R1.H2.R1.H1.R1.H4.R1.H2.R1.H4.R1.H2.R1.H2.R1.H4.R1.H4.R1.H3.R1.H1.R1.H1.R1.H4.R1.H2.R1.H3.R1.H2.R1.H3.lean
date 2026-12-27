import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s30928 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (node (lf 88521357631641) (lf 9371756733043346669614) (lf 88521357631641) (lf 88521357631641)) (node (lf 1581121) (lf 6051252706886319079432) (lf 1581121) (lf 1581121)) (node (lf 2007251) (lf 8707709964190497603610) (lf 2007251) (lf 2007251))) (node (node (lf 6198790635083801870468) (lf 1008901983707070510) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 8855473106447699329120) (lf 92919941079177) (lf 92919941079177)) (node (lf 131956429357200) (lf 666609716973174796) (lf 131956429357200) (lf 131956429357200)) (node (lf 139104664527037) (lf 9445615761434799013924) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5838725143) (lf 6862999529118679597084) (lf 5838725143) (lf 5838725143)) (node (lf 1482931) (lf 1112473780288176148) (lf 1482931) (lf 1482931)) (node (lf 123160135106716) (lf 81371242594318) (lf 123160135106716) (lf 123160135106716)) (node (lf 3178765) (lf 1153051255569760364) (lf 3178765) (lf 3178765))) (node (node (lf 51131384602653) (lf 9297933724652820332584) (lf 51131384602653) (lf 51131384602653)) (node (lf 12819325083) (lf 107764152909892) (lf 12819325083) (lf 12819325083)) (node (lf 8121016421) (lf 8707556838504631844884) (lf 8121016421) (lf 8121016421)) (lf 3178821))) (node (node (node (lf 1204357) (lf 864786790463569966) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 9372026952319524274228) (lf 11208532131) (lf 11208532131)) (node (lf 1153027620231151776) (lf 9445471630853560107016) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16712114357) (lf 1153006175592890394) (lf 16712114357) (lf 16712114357))) (node (node (lf 774704907479523460) (lf 1144037460319125600) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4094009381) (lf 806229004821676040) (lf 4094009381) (lf 4094009381)) (node (lf 14832804037) (lf 8117288045344570212364) (lf 14832804037) (lf 14832804037)) (node (lf 140754603131070) (lf 882808887366418492) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 18143619751945) (lf 8265105201110486532124) (lf 18143619751945) (lf 18143619751945)) (node (lf 9002839869819446395028) (lf 98416223698964) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1843297) (lf 990879885126008846) (lf 1843297) (lf 1843297)) (lf 3227927)) (node (node (lf 88521223348365) (lf 8265042157312772997160) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570810925) (lf 129749754937395) (lf 68723570810925) (lf 68723570810925)) (node (lf 13282160192310947151912) (lf 738671710131486740) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3293515))) (node (node (node (lf 4630814725) (lf 1026906486611935260) (lf 4630814725) (lf 4630814725)) (node (lf 95119098552453) (lf 8855464081656258527296) (lf 95119098552453) (lf 95119098552453)) (node (lf 125357748953220) (lf 1062924286098456584) (lf 125357748953220) (lf 125357748953220)) (node (lf 13872528070710259515448) (lf 846764698258341920) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1812127763) (lf 9371702677753190219800) (lf 1812127763) (lf 1812127763)) (node (lf 103915460010125) (lf 76973196337164) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101239497) (lf 8707709956493916209164) (lf 15101239497) (lf 15101239497)) (node (lf 70926084087873) (lf 1062952873535307836) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 12416393353) (lf 8412471989217083588638) (lf 12416393353) (lf 12416393353)) (node (lf 1368215) (lf 1112479278651703328) (lf 1368215) (lf 1368215)) (node (lf 17248821409) (lf 103360401735694) (lf 17248821409) (lf 17248821409)) (lf 3457315)) (node (node (lf 1302559) (lf 8855464068462118993960) (lf 1302559) (lf 1302559)) (node (lf 106115557138605) (lf 693629111150690312) (lf 106115557138605) (lf 106115557138605)) (node (lf 139104396091565) (lf 81370169262100) (lf 139104396091565) (lf 139104396091565)) (lf 3539297))) (node (node (node (lf 4764852231) (lf 1080950781652107294) (lf 4764852231) (lf 4764852231)) (node (lf 11342766215) (lf 8855473093253559795784) (lf 11342766215) (lf 11342766215)) (node (lf 13490495625) (lf 738667307118739468) (lf 13490495625) (lf 13490495625)) (node (lf 68726792364093) (lf 1062937480238186528) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 83418980840616371656237074) (lf 8412426952121298173980) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 7583834159) (lf 135802839924750) (lf 7583834159) (lf 7583834159)) (node (lf 1810525) (lf 990868891218182156) (lf 1810525) (lf 1810525)) (node (lf 9482761497348356702400) (lf 9445795923012080205892) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1286173) (lf 8855337962174994251806) (lf 1286173) (lf 1286173)) (node (lf 12953526441) (lf 990882084149420068) (lf 12953526441) (lf 12953526441)) (node (lf 125909316706469) (lf 1062970465587003406) (lf 125909316706469) (lf 125909316706469)) (lf 3408183)) (node (node (lf 1318945) (lf 9371810775139363586092) (lf 1318945) (lf 1318945)) (node (lf 4362592287) (lf 666607516339306504) (lf 4362592287) (lf 4362592287)) (node (lf 7584211053) (lf 720660607472500762) (lf 7584211053) (lf 7584211053)) (lf 3342703)))) (node (node (node (node (lf 548869) (lf 3539327) (lf 548869) (lf 548869)) (node (lf 88521223381137) (lf 8855473078959908634670) (lf 88521223381137) (lf 88521223381137)) (node (lf 8657575997) (lf 8117288043145546956808) (lf 8657575997) (lf 8657575997)) (node (lf 9224480056518695862450) (lf 8117450182627737239578) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7379454317793767399558) (lf 1008911879311720512) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 92919873962120) (lf 9372063005305799114848) (lf 92919873962120) (lf 92919873962120)) (node (lf 117661972979858) (lf 5903651734897633214476) (lf 117661972979858) (lf 117661972979858)) (node (lf 9445872513900345000124) (lf 90167336026148) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10268893319) (lf 7084387479601361141788) (lf 10268893319) (lf 10268893319)) (node (lf 1482805) (lf 738671706172063764) (lf 1482805) (lf 1482805)) (node (lf 53332690034775) (lf 846761396367736846) (lf 53332690034775) (lf 53332690034775)) (lf 3293453)) (node (node (lf 51131384569869) (lf 8412526037910170271784) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026805) (lf 6308806707) (lf 35738222026805) (lf 35738222026805)) (node (lf 7584145449) (lf 6936696429023057936404) (lf 7584145449) (lf 7584145449)) (lf 3293509))) (node (node (node (lf 1335443) (lf 1035937872303685643) (lf 1335443) (lf 1335443)) (node (lf 1859747) (lf 9298239979323086733370) (lf 1859747) (lf 1859747)) (node (lf 581699) (lf 846751503045066760) (lf 581699) (lf 581699)) (node (lf 16443547861) (lf 7231862355198526914592) (lf 16443547861) (lf 16443547861))) (node (node (lf 94568470126724) (lf 1144040758854008934) (lf 94568470126724) (lf 94568470126724)) (node (lf 7315365933) (lf 74771488727048) (lf 7315365933) (lf 7315365933)) (node (lf 14295802005) (lf 9445453618654073847820) (lf 14295802005) (lf 14295802005)) (node (lf 70927023841377) (lf 990895278289109052) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10330428900450345598996) (lf 9150593952646429409308) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93696104730989123072213014) (lf 806232304564568090) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 70925010313249) (lf 1153009474127265806) (lf 70925010313249) (lf 70925010313249)) (lf 3522841)) (node (node (lf 121506840682637) (lf 9371846801737359360040) (lf 121506840682637) (lf 121506840682637)) (node (lf 95509714830349899919622172) (lf 5682227753418909384712) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7449960547) (lf 8117414150532183326740) (lf 7449960547) (lf 7449960547)) (lf 3178845))) (node (node (node (lf 13221568645) (lf 1134992877669023772) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 9372026958916594040896) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504451858498) (lf 8707854069482969071624) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 8389615675) (lf 882793494203629600) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 8855301930079440338968) (lf 14161191059) (lf 14161191059)) (node (lf 1062952877763625100) (lf 1152998479011700748) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16711950537) (lf 8117450174931155845132) (lf 16711950537) (lf 16711950537)) (node (lf 141304359002361) (lf 107758448328772) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 85231410240267290920763402) (lf 7895981169550786134046) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515577) (lf 1112510064977739808) (lf 1515577) (lf 1515577)) (node (lf 126459139874978) (lf 107756837699598) (lf 126459139874978) (lf 126459139874978)) (lf 3260709)) (node (node (lf 34636831121423) (lf 9298239969427482083368) (lf 34636831121423) (lf 34636831121423)) (node (lf 139101174472861) (lf 882780298318823432) (lf 139101174472861) (lf 139101174472861)) (node (lf 138554573168812) (lf 8707854076080038838292) (lf 138554573168812) (lf 138554573168812)) (lf 3342697))) (node (node (node (lf 11208302727) (lf 900812294115098664) (lf 11208302727) (lf 11208302727)) (node (lf 11745419399) (lf 9150666034429723279432) (lf 11745419399) (lf 11745419399)) (node (lf 876635) (lf 990868890009583628) (lf 876635) (lf 876635)) (node (lf 114852675792886373586534460) (lf 7231970443788607258660) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 117110136283283) (lf 6346436651858344083484) (lf 117110136283283) (lf 117110136283283)) (node (lf 7583834153) (lf 120952453488654) (lf 7583834153) (lf 7583834153)) (node (lf 53332555767837) (lf 1152998479011495948) (lf 53332555767837) (lf 53332555767837)) (node (lf 3252619) (lf 120953661784134) (lf 3252619) (lf 3252619))) (node (node (lf 51129505521691) (lf 8855446048566051340318) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622825) (lf 90167940333604) (lf 16711622825) (lf 16711622825)) (node (lf 134705543946405) (lf 7382745102) (lf 134705543946405) (lf 134705543946405)) (lf 3359035)) (node (node (lf 35736342749209) (lf 8265105209906579554348) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228243487) (lf 666607519023661064) (lf 4228243487) (lf 4228243487)) (node (lf 925807) (lf 6936714446720102334490) (lf 925807) (lf 925807)) (lf 3424627)))) (node (node (node (node (lf 548871) (lf 3309953) (lf 548871) (lf 548871)) (node (lf 8265006124671624773784) (lf 8486367063997741006900) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96718788228421268288241696) (lf 9445453616455050592264) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121131061) (lf 990876586591436826) (lf 8121131061) (lf 8121131061))) (node (node (lf 221195) (lf 1008916277358231624) (lf 221195) (lf 221195)) (node (lf 12550774947) (lf 9150666050922397696102) (lf 12550774947) (lf 12550774947)) (node (lf 46734814781461) (lf 8117261023746805940236) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089087) (lf 1062939679261442084) (lf 2089087) (lf 2089087))) (node (node (lf 10671546503) (lf 9150449837458353291292) (lf 10671546503) (lf 10671546503)) (node (lf 93091568007182266614972436) (lf 81368558493716) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332690001951) (lf 84668703784974) (lf 53332690001951) (lf 53332690001951)) (lf 3244303)) (node (node (lf 103914654638235) (lf 8855274917277769089064) (lf 103914654638235) (lf 103914654638235)) (node (lf 33539064504365) (lf 1062970470351863900) (lf 33539064504365) (lf 33539064504365)) (node (lf 7584129097) (lf 8707583860102396117012) (lf 7584129097) (lf 7584129097)) (lf 3227975))) (node (node (node (lf 1409359877) (lf 711654512695427100) (lf 1409359877) (lf 1409359877)) (node (lf 88253503491431971867082756) (lf 9150485886046581620800) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042054213) (lf 882780298453483528) (lf 55531042054213) (lf 55531042054213)) (node (lf 1040503) (lf 8707601881097975398432) (lf 1040503) (lf 1040503))) (node (node (lf 9961448981879698046982) (lf 8264843990133075312664) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 59926403915789) (lf 74774777544712) (lf 59926403915789) (lf 59926403915789)) (node (lf 52232641372183) (lf 738667311011233804) (lf 52232641372183) (lf 52232641372183)) (node (lf 70927023808577) (lf 1153024867290366012) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 84122774184073) (lf 9150620974244193681436) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515671) (lf 1112492472388780058) (lf 1515671) (lf 1515671)) (node (lf 17248821469) (lf 990882084149297166) (lf 17248821469) (lf 17248821469)) (lf 3277083)) (node (node (lf 121508719730837) (lf 9298113868637915480104) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557187741) (lf 7231754255613330292744) (lf 106115557187741) (lf 106115557187741)) (node (lf 68726792429613) (lf 9445579723841686962196) (lf 68726792429613) (lf 68726792429613)) (lf 3293533))) (node (node (node (lf 11074183301) (lf 783713206245113886) (lf 11074183301) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 9371900862525073948744) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 74774173433864) (lf 1646665) (lf 1646665)) (node (lf 17114816699) (lf 990879885126320160) (lf 17114816699) (lf 17114816699))) (node (node (lf 1220629) (lf 8855446045267516456984) (lf 1220629) (lf 1220629)) (node (lf 4228243471) (lf 84665818103822) (lf 4228243471) (lf 4228243471)) (node (lf 1117015867118911640) (lf 9445615748240659480588) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 141304224751841) (lf 990899676470018116) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 85232590957989897410068490) (lf 9371720695450234617886) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120639541) (lf 1112518861070893088) (lf 8120639541) (lf 8120639541)) (node (lf 59930162520133) (lf 107759522054158) (lf 59930162520133) (lf 59930162520133)) (lf 3178801)) (node (node (lf 52231030431759) (lf 7084360466799689891884) (lf 52231030431759) (lf 52231030431759)) (node (lf 139100905906333) (lf 1062924286097997832) (lf 139100905906333) (lf 139100905906333)) (node (lf 62129856929839) (lf 81371243200532) (lf 62129856929839) (lf 62129856929839)) (lf 3260781))) (node (node (node (lf 40134926082057) (lf 1080956279210246184) (lf 40134926082057) (lf 40134926082057)) (node (lf 22542605918217) (lf 9372081006510169096264) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646737) (lf 1152998479010840588) (lf 1646737) (lf 1646737)) (node (lf 139105067180221) (lf 8707709969688055742500) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6641530511650192507012) (lf 8412471988117571960860) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1369155863667130412) (lf 16576659470) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 12839366271999406669852) (lf 720657306387382286) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3547567) (lf 140746079191110) (lf 3547567) (lf 3547567))) (node (node (lf 33537051025421) (lf 8855473070163815612446) (lf 33537051025421) (lf 33537051025421)) (node (lf 67624059232283) (lf 990895278289027123) (lf 67624059232283) (lf 67624059232283)) (node (lf 1099004218327990436) (lf 140746079191054) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3277117)) (node (node (lf 53328528777241) (lf 9371954890327439704108) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575583) (lf 6936669400828223897608) (lf 12953575583) (lf 12953575583)) (node (lf 8657969261) (lf 738675007592628250) (lf 8657969261) (lf 8657969261)) (lf 3375481)))) (node (node (node (node (lf 548883) (lf 783713201077731358) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 9298167918430513791028) (lf 1335331) (lf 1335331)) (node (lf 141300197695649) (lf 8117306057544056471560) (lf 141300197695649) (lf 141300197695649)) (node (lf 7852433461) (lf 8707854079378573721626) (lf 7852433461) (lf 7852433461))) (node (node (lf 1206988891270258698) (lf 1008923973939626070) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12483674284) (lf 16576659507) (lf 12483674284) (lf 12483674284)) (node (lf 64327135043605) (lf 6051252709085342334988) (lf 64327135043605) (lf 64327135043605)) (node (lf 115457138711704186634616894) (lf 9445795905419894161444) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1253401) (lf 8855337961075482624028) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 1062930883168067604) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825364418591) (lf 738678302235164686) (lf 69825364418591) (lf 69825364418591)) (lf 3178773)) (node (node (lf 121506572230805) (lf 8855301938875533361192) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311925) (lf 135804450881628) (lf 68723839311925) (lf 68723839311925)) (node (lf 8121098281) (lf 7231862348601457147924) (lf 8121098281) (lf 8121098281)) (lf 3162443))) (node (node (node (lf 2483134469) (lf 810733704497758236) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414894044026257412) (lf 8855446067257749012544) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940565910645915652) (lf 882780301137838088) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2089207) (lf 846764695573987360) (lf 2089207) (lf 2089207))) (node (node (lf 10805715081) (lf 8855148807692109463576) (lf 10805715081) (lf 10805715081)) (node (lf 15906218149) (lf 1112477078286237708) (lf 15906218149) (lf 15906218149)) (node (lf 16711868629) (lf 7231970430594467725324) (lf 16711868629) (lf 16711868629)) (node (lf 70926889590849) (lf 9445723861019995635772) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 101715094446217) (lf 9372062967922403770396) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466519) (lf 84668703989786) (lf 1466519) (lf 1466519)) (node (lf 141302345474209) (lf 1153011673150554126) (lf 141302345474209) (lf 141302345474209)) (lf 3178785)) (node (node (lf 8117414157133615939732) (lf 8855446054063609479208) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139100906021045) (lf 8707493781512778776584) (lf 139100906021045) (lf 139100906021045)) (node (lf 13429788191944845590572) (lf 8707745989688981749780) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3277151))) (node (node (node (lf 1006706695) (lf 963857191340261406) (lf 1006706695) (lf 1006706695)) (node (lf 3154452519) (lf 9150593976835685220424) (lf 3154452519) (lf 3154452519)) (node (lf 4899512329) (lf 1152996279988371464) (lf 4899512329) (lf 4899512329)) (node (lf 70926889492573) (lf 1153009474127577120) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 46732801155093) (lf 6862900449926877265948) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154485289) (lf 103358119960590) (lf 3154485289) (lf 3154485289)) (node (lf 6241869851) (lf 76973196492812) (lf 6241869851) (lf 6241869851)) (node (lf 141303956250817) (lf 1062957271447486532) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 86871888846994) (lf 8265006123018195828766) (lf 86871888846994) (lf 86871888846994)) (node (lf 12953526453) (lf 135800424349728) (lf 12953526453) (lf 12953526453)) (node (lf 6778560549) (lf 129749620408334) (lf 6778560549) (lf 6778560549)) (lf 3326257)) (node (node (lf 87971601793174) (lf 7379562415175108132908) (lf 87971601793174) (lf 87971601793174)) (node (lf 9298023808193998979228) (lf 5903624711100845686792) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13503521126143666995246) (lf 1153002877058138132) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3211631))) (node (node (node (lf 9740205152083657170950) (lf 837764098355052588) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 2751766537) (lf 8855446079352376918102) (lf 2751766537) (lf 2751766537)) (node (lf 16175079625) (lf 6936642381429482881036) (lf 16175079625) (lf 16175079625)) (node (lf 141304224653533) (lf 8117450188125295378468) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 7822230220957683957892) (lf 9297915703657241051164) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 434227) (lf 12013387790) (lf 434227) (lf 434227)) (node (lf 139103322218709) (lf 81368558239758) (lf 139103322218709) (lf 139103322218709)) (node (lf 3227913) (lf 9445795936206219739228) (lf 3227913) (lf 3227913))) (node (node (lf 33537319477269) (lf 7379472340983537303592) (lf 33537319477269) (lf 33537319477269)) (node (lf 11585104751532957909018) (lf 103362079866940) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 61029808136231) (lf 7231817312605183361044) (lf 61029808136231) (lf 61029808136231)) (lf 3375425)) (node (node (lf 10625756950164884652056) (lf 7896017207143898185774) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325179) (lf 693629115714191368) (lf 17114325179) (lf 17114325179)) (node (lf 1007733) (lf 7231970438291049119770) (lf 1007733) (lf 1007733)) (lf 3539321))))) (node (node (node (node (node (lf 90117) (lf 3539325) (lf 90117) (lf 90117)) (node (lf 106113677910173) (lf 8265006131814288850990) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592289) (lf 6936696422425988169736) (lf 4362592289) (lf 4362592289)) (node (lf 2056419) (lf 846761399723458586) (lf 2056419) (lf 2056419))) (node (node (lf 7379382255801213173892) (lf 864790094165835828) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716168319113) (lf 9150666047623862812768) (lf 101716168319113) (lf 101716168319113)) (node (lf 14430150867) (lf 8707529812508821061644) (lf 14430150867) (lf 14430150867)) (node (lf 139104664395965) (lf 990882084149575716) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 84023517438318590189256710) (lf 7084360458003596869660) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1532083) (lf 720657307662549012) (lf 1532083) (lf 1532083)) (node (lf 138553499295900) (lf 1153002877057400846) (lf 138553499295900) (lf 138553499295900)) (lf 3195149)) (node (node (lf 33537050976269) (lf 9371720700947792756776) (lf 33537050976269) (lf 33537050976269)) (node (lf 16845856923) (lf 107760126378052) (lf 16845856923) (lf 16845856923)) (node (lf 6913040425) (lf 693635713857699860) (lf 6913040425) (lf 6913040425)) (lf 3195205))) (node (node (node (lf 1335429) (lf 1008901980485607470) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 9371846811632964010042) (lf 1351843) (lf 1351843)) (node (lf 1153027620231119008) (lf 7231970428395444469768) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16980549861) (lf 1062934181837635610) (lf 16980549861) (lf 16980549861))) (node (node (lf 85771571798148) (lf 1080990364070707302) (lf 85771571798148) (lf 85771571798148)) (node (lf 3020201997) (lf 1112473779482869768) (lf 3020201997) (lf 3020201997)) (node (lf 16443482325) (lf 720652912501719052) (lf 16443482325) (lf 16443482325)) (node (lf 140204511772862) (lf 8707746011679214305340) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 31338296188949) (lf 9371909845535072895004) (lf 31338296188949) (lf 31338296188949)) (node (lf 9002857884217955877012) (lf 81371847311380) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 70925010329693) (lf 87967238717454) (lf 70925010329693) (lf 70925010329693)) (lf 3375385)) (node (node (lf 103914654638229) (lf 8486403086197690269736) (lf 103914654638229) (lf 103914654638229)) (node (lf 95507501207548606221221916) (lf 140746079191091) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7449976939) (lf 9445471637450629873684) (lf 7449976939) (lf 7449976939)) (lf 3342667))) (node (node (node (lf 9463472261) (lf 1035913685866692636) (lf 9463472261) (lf 9463472261)) (node (lf 125905692598437) (lf 8855473088855513284672) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276696404100) (lf 74774173237256) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 17249018041) (lf 9445579730438756728864) (lf 17249018041) (lf 17249018041))) (node (node (lf 5570256915) (lf 6641602569237720039448) (lf 5570256915) (lf 5570256915)) (node (lf 130304812884133) (lf 98415686828044) (lf 130304812884133) (lf 130304812884133)) (node (lf 16711852233) (lf 846753703142064140) (lf 16711852233) (lf 16711852233)) (node (lf 116061638510497148122693696) (lf 9445795918614033694780) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 6789122479188201341064) (lf 8855193846986918133790) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2023591) (lf 1112492472791433248) (lf 2023591) (lf 2023591)) (node (lf 6913040483) (lf 1062952873400696846) (lf 6913040483) (lf 6913040483)) (lf 3178789)) (node (node (lf 18144022454287) (lf 8855473075661373751336) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557138589) (lf 720650709317566472) (lf 106115557138589) (lf 106115557138589)) (node (lf 139104127590573) (lf 1062930883168223252) (lf 139104127590573) (lf 139104127590573)) (lf 3178857))) (node (node (node (lf 4764917767) (lf 1144001176435408926) (lf 4764917767) (lf 4764917767)) (node (lf 15503532199) (lf 9150620998433449492552) (lf 15503532199) (lf 15503532199)) (node (lf 1646729) (lf 846753699786244108) (lf 1646729) (lf 1646729)) (node (lf 114852675792889672658419772) (lf 87968312967200) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 83418980840614172431630340) (lf 8855148809891132719132) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362444841) (lf 4698038286) (lf 4362444841) (lf 4362444841)) (node (lf 68725987057755) (lf 9445723834631716569100) (lf 68725987057755) (lf 68725987057755)) (node (lf 3162371) (lf 1153029265337204804) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236565) (lf 9371846796239801221150) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526425) (lf 98417297309732) (lf 12953526425) (lf 12953526425)) (node (lf 134706081079493) (lf 120953661784078) (lf 134706081079493) (lf 134706081079493)) (lf 3424567)) (node (node (lf 18144022470681) (lf 8486403088396713525292) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523358271) (lf 8117233999950018412552) (lf 8523358271) (lf 8523358271)) (node (lf 70926084202605) (lf 8117288053041151606810) (lf 70926084202605) (lf 70926084202605)) (lf 3482023)))) (node (node (node (node (lf 90119) (lf 3178881) (lf 90119) (lf 90119)) (node (lf 106113677893785) (lf 8855274923874838855732) (lf 106113677893785) (lf 106113677893785)) (node (lf 70922862567457) (lf 720650713478463496) (lf 70922862567457) (lf 70922862567457)) (node (lf 8389599349) (lf 882790195668746266) (lf 8389599349) (lf 8389599349))) (node (node (lf 7379454317793767399556) (lf 1080969473349779520) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 101166412513416) (lf 9372081019704308629600) (lf 101166412513416) (lf 101166412513416)) (node (lf 1744981) (lf 6936669403027247153164) (lf 1744981) (lf 1744981)) (node (lf 9445872513899808129212) (lf 990882084283973668) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14429659287) (lf 9297996768450533867548) (lf 14429659287) (lf 14429659287)) (node (lf 33538661720085) (lf 846758097833058324) (lf 33538661720085) (lf 33538661720085)) (node (lf 69825498701915) (lf 882790193923571726) (lf 69825498701915) (lf 69825498701915)) (lf 3326221)) (node (node (lf 85837127663781805736230924) (lf 8486313014205142695976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738222026797) (lf 7986724934) (lf 35738222026797) (lf 35738222026797)) (node (lf 8121016393) (lf 7231844334202947633172) (lf 8121016393) (lf 8121016393)) (lf 3342661))) (node (node (node (lf 89070240841860) (lf 1080973869248479243) (lf 89070240841860) (lf 89070240841860)) (node (lf 1351717) (lf 8265042170506912530496) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 8707709954294892953608) (lf 680003) (lf 680003)) (node (lf 16443547829) (lf 738678304516898848) (lf 16443547829) (lf 16443547829))) (node (node (lf 1215988393071165446) (lf 1144046256412147824) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 7315234829) (lf 74774777217032) (lf 7315234829) (lf 7315234829)) (node (lf 121510330671253) (lf 7231862344203410636812) (lf 121510330671253) (lf 121510330671253)) (node (lf 70927023841345) (lf 103360401817660) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10330428896601853558792) (lf 9371954881531346681884) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1515699) (lf 1112477079225761818) (lf 1515699) (lf 1515699)) (node (lf 12987084341976450695200) (lf 846766893925957646) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3162395)) (node (node (lf 121508719763613) (lf 8265096200508301541416) (lf 121508719763613) (lf 121508719763613)) (node (lf 95509714816837451367415836) (lf 5903588682303826657288) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8255299691) (lf 846758100114833428) (lf 8255299691) (lf 8255299691)) (lf 3195229))) (node (node (node (lf 10000375941) (lf 1144000076923781148) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436549) (lf 9372062987713613070400) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027664485213765386246) (lf 990866692194926600) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8523833403) (lf 8707745996286051516448) (lf 8523833403) (lf 8523833403))) (node (node (lf 10403111059) (lf 8265042148516679974936) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 1153057303689166860) (lf 1433647) (lf 1433647)) (node (lf 1117015867253227720) (lf 882782499087351820) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 141304359002353) (lf 1062957271447289924) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 85232590831888008332066826) (lf 8264916051025648255006) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543157) (lf 87967238873120) (lf 4362543157) (lf 4362543157)) (node (lf 1876069) (lf 990899676335603726) (lf 1876069) (lf 1876069)) (lf 3309861)) (node (node (lf 52229017165839) (lf 9372026945722454507560) (lf 52229017165839) (lf 52229017165839)) (node (lf 103915996946589) (lf 74771488423944) (lf 103915996946589) (lf 103915996946589)) (node (lf 138554371768492) (lf 990873289264693268) (lf 138554371768492) (lf 138554371768492)) (lf 3178861))) (node (node (node (lf 91269532549255) (lf 1008898685172187176) (lf 91269532549255) (lf 91269532549255)) (node (lf 15503581351) (lf 9298239987019668127816) (lf 15503581351) (lf 15503581351)) (node (lf 1486246157188874250) (lf 76972122292236) (lf 1486246157188874250) (lf 1486246157188874250)) (node (lf 141304224768237) (lf 846766894597242916) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 99516339658901) (lf 7379454319987958022172) (lf 99516339658901) (lf 99516339658901)) (node (lf 1369129474180087848) (lf 135804450734094) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 68725987057693) (lf 1062926485256241164) (lf 68725987057693) (lf 68725987057693)) (node (lf 3318163) (lf 129749620604998) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 9150593953745941037086) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622809) (lf 882808893070671932) (lf 16711622809) (lf 16711622809)) (node (lf 1099008066820260036) (lf 140746079059982) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3440955)) (node (node (lf 53328528793625) (lf 9371909854331165917228) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341855) (lf 9445399573259522048008) (lf 8523341855) (lf 8523341855)) (node (lf 8657969263) (lf 7231862351899992031258) (lf 8657969263) (lf 8657969263)) (lf 3473779)))) (node (node (node (node (lf 155659) (lf 864776894657298443) (lf 155659) (lf 155659)) (node (lf 8265006124671624773776) (lf 9371846808334429126708) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 141300197744801) (lf 6936714436824497684488) (lf 141300197744801) (lf 141300197744801)) (node (lf 8389566565) (lf 84668704145434) (lf 8389566565) (lf 8389566565))) (node (node (lf 1155085) (lf 1035937875122503752) (lf 1155085) (lf 1155085)) (node (lf 12550791331) (lf 9372026979807314968678) (lf 12550791331) (lf 12550791331)) (node (lf 64327672045637) (lf 693631314737446924) (lf 64327672045637) (lf 64327672045637)) (node (lf 70927023726687) (lf 90167336222756) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 14429708439) (lf 9298023790048298139676) (lf 14429708439) (lf 14429708439)) (node (lf 103916265447589) (lf 990873288056397844) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825498701855) (lf 1062934181702746126) (lf 69825498701855) (lf 69825498701855)) (lf 3260687)) (node (node (lf 121506840682651) (lf 7379562412976084877352) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570860085) (lf 1112518865097424988) (lf 68723570860085) (lf 68723570860085)) (node (lf 7584129065) (lf 720657311621971988) (lf 7584129065) (lf 7584129065)) (lf 3293511))) (node (node (node (lf 2483101701) (lf 756690508969213980) (lf 2483101701) (lf 2483101701)) (node (lf 88255274414894044227608610) (lf 9371846814931498893376) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11953940565910847266882) (lf 8117450172732132589576) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 974951) (lf 738678307201253408) (lf 974951) (lf 974951))) (node (node (lf 88520417976457) (lf 7084261376612771282968) (lf 88520417976457) (lf 88520417976457)) (node (lf 59927477723149) (lf 135798813736968) (lf 59927477723149) (lf 59927477723149)) (node (lf 12618104422856248672278) (lf 8707601870102859120652) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70927023743073) (lf 990895278423507004) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 10268893321) (lf 9150666010240467468316) (lf 10268893321) (lf 10268893321)) (node (lf 2023609) (lf 84667093377050) (lf 2023609) (lf 2023609)) (node (lf 15101304993) (lf 90166262005774) (lf 15101304993) (lf 15101304993)) (lf 3293467)) (node (node (lf 121508719730829) (lf 8855401018067335692328) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472891) (lf 630578719320277000) (lf 139101174472891) (lf 139101174472891)) (node (lf 13429788193594314408036) (lf 882786895523250196) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342685))) (node (node (node (lf 13221666949) (lf 810734804009386014) (lf 13221666949) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 8855401035659521736776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4899528773) (lf 1152996279988240392) (lf 4899528773) (lf 4899528773)) (node (lf 2072701) (lf 87967239028768) (lf 2072701) (lf 2072701))) (node (node (lf 46730922074131) (lf 8855473066865280729112) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449600047) (lf 87964353036302) (lf 7449600047) (lf 7449600047)) (node (lf 6376104027) (lf 990868890010042380) (lf 6376104027) (lf 6376104027)) (node (lf 141304224751809) (lf 8707854102468317904964) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 102815008792731) (lf 8264925058224903012382) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543129) (lf 87968312614944) (lf 4362543129) (lf 4362543129)) (node (lf 7315693637) (lf 1153029265336860686) (lf 7315693637) (lf 7315693637)) (lf 3211569)) (node (node (lf 88521357615255) (lf 8264952087519248678956) (lf 88521357615255) (lf 88521357615255)) (node (lf 7084401006900703232156) (lf 74774172778504) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 69826572574823) (lf 1153002877058007060) (lf 69826572574823) (lf 69826572574823)) (lf 3309933))) (node (node (node (lf 9740061028098481635332) (lf 1116985076229275688) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3825541157) (lf 8412724220483030745172) (lf 3825541157) (lf 3825541157)) (node (lf 1974497) (lf 5682263784414951669772) (lf 1974497) (lf 1974497)) (node (lf 139105067049149) (lf 846766897281597476) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 7822122132367603810436) (lf 8486258964412544385052) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1369155863667130408) (lf 129749620252686) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 12839492374438441861148) (lf 738671705165299726) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3383707) (lf 1062970465587019868) (lf 3383707) (lf 3383707))) (node (node (lf 51129237069837) (lf 9372026940224896368670) (lf 51129237069837) (lf 51129237069837)) (node (lf 11585104751533025091634) (lf 103360401735731) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1099008066820014244) (lf 5903651739295679725588) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3309885)) (node (node (lf 53330676293661) (lf 8855473077860397006892) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114341567) (lf 7231817306008113594376) (lf 17114341567) (lf 17114341567)) (node (lf 1056881) (lf 8707601877799440515098) (lf 1056881) (lf 1056881)) (lf 3408249)))) (node (node (node (node (lf 548899) (lf 1008893184392585246) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 9371954894725486215220) (lf 2617548835) (lf 2617548835)) (node (lf 869299194305118368) (lf 738665111987978248) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16980582645) (lf 990876587799576602) (lf 16980582645) (lf 16980582645))) (node (node (lf 9887652997285959254020) (lf 1144031962760986710) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12483657890) (lf 74770213355528) (lf 12483657890) (lf 12483657890)) (node (lf 14832804051) (lf 6936696424625011425292) (lf 14832804051) (lf 14832804051)) (node (lf 140754603163894) (lf 1153011673151160356) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 18143619768341) (lf 9150485866255372320796) (lf 18143619768341) (lf 18143619768341)) (node (lf 6936804533563976614036) (lf 1062947928283119636) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12913288357932669026390) (lf 846764694902669326) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3195157)) (node (node (lf 103914386186381) (lf 9298023796645367906344) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221912093) (lf 7382745139) (lf 35738221912093) (lf 35738221912093)) (node (lf 7583899689) (lf 738671707447132180) (lf 7583899689) (lf 7583899689)) (lf 3195211))) (node (node (node (lf 4630618117) (lf 864776900026302492) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414894044227608580) (lf 9150593972437638709312) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 125908377215173) (lf 9445615746041636225032) (lf 125908377215173) (lf 125908377215173)) (node (lf 2023655) (lf 8117414157129253093408) (lf 2023655) (lf 2023655))) (node (node (lf 87970662154376) (lf 9371657641756916432920) (lf 87970662154376) (lf 87970662154376)) (node (lf 12684992653) (lf 98415686500364) (lf 12684992653) (lf 12684992653)) (node (lf 14430150809) (lf 846753700457709580) (lf 14430150809) (lf 14430150809)) (node (lf 70926621089889) (lf 1062952873400975420) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 10268876937) (lf 6346436652957855711262) (lf 10268876937) (lf 10268876937)) (node (lf 1564839) (lf 84669777731610) (lf 1564839) (lf 1564839)) (node (lf 2105569) (lf 882808885621522446) (lf 2105569) (lf 2105569)) (lf 3211553)) (node (node (lf 8117414157133615939724) (lf 9150593959243499175976) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 103916399599773) (lf 630578722004631560) (lf 103916399599773) (lf 103916399599773)) (node (lf 13429788193594314358828) (lf 882786898207604756) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3318163))) (node (node (node (lf 4764803079) (lf 1008893187614048286) (lf 4764803079) (lf 4764803079)) (node (lf 88859811084653856798556166) (lf 9298167929425630068808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477220814650114056) (lf 666609712007069708) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 70926889492541) (lf 8707854082677108604960) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 46732801187861) (lf 7084261378811794538524) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362461229) (lf 135802302988302) (lf 4362461229) (lf 4362461229)) (node (lf 6376087635) (lf 1152998479011299340) (lf 6376087635) (lf 6376087635)) (node (lf 9482770506747171569856) (lf 107759522267204) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 102265185861787) (lf 8855301933377975222302) (lf 102265185861787) (lf 102265185861787)) (node (lf 12416622761) (lf 1153057305031344160) (lf 12416622761) (lf 12416622761)) (node (lf 59930162274341) (lf 7382548494) (lf 59930162274341) (lf 59930162274341)) (lf 3375413)) (node (node (lf 104464343359642) (lf 8265006130714777223212) (lf 104464343359642) (lf 104464343359642)) (node (lf 1564735) (lf 6051198663690790535176) (lf 1564735) (lf 1564735)) (node (lf 13503584177088541573166) (lf 6051252716781923729434) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3244399))) (node (node (node (lf 9740205152083657170948) (lf 1035922481959714860) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 3825541129) (lf 8855473100950141190230) (lf 3825541129) (lf 3825541129)) (node (lf 15101141137) (lf 7231790286609372577804) (lf 15101141137) (lf 15101141137)) (node (lf 141304224653501) (lf 882795693226885156) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 7822230220957885309060) (lf 6641602571436743295004) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 483379) (lf 7986855950) (lf 483379) (lf 483379)) (node (lf 139103322218653) (lf 990873288056143886) (lf 139103322218653) (lf 139103322218653)) (node (lf 3260681) (lf 129749754937438) (lf 3260681) (lf 3260681))) (node (node (lf 51129505521685) (lf 8412490009113151242280) (lf 51129505521685) (lf 51129505521685)) (node (lf 12819341499) (lf 1153024870713393212) (lf 12819341499) (lf 12819341499)) (node (lf 16510673122) (lf 693635711173345300) (lf 16510673122) (lf 16510673122)) (lf 3440961)) (node (node (lf 10625756967207516225564) (lf 8264952088618760306734) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12819226783) (lf 8707556831907562078216) (lf 12819226783) (lf 12819226783)) (node (lf 111830139851395718072385586) (lf 846761397039104026) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (node (lf 88521357598865) (lf 9371846805035894243374) (lf 88521357598865) (lf 88521357598865)) (node (lf 4362575929) (lf 7231844327605877866504) (lf 4362575929) (lf 4362575929)) (node (lf 2056403) (lf 9445579727140221845530) (lf 2056403) (lf 2056403))) (node (node (lf 7379454313395251101828) (lf 1008908580776837178) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 828755251310133384) (lf 9372026976508780085344) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14295916691) (lf 666609718046916620) (lf 14295916691) (lf 14295916691)) (node (lf 139104127525053) (lf 90166262284324) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10268893331) (lf 8486313007608072929308) (lf 10268893331) (lf 10268893331)) (node (lf 1466531) (lf 720657312225951764) (lf 1466531) (lf 1466531)) (node (lf 138553297895580) (lf 720660604922314766) (lf 138553297895580) (lf 138553297895580)) (lf 3244301)) (node (node (lf 51129237020685) (lf 8264925063722461151272) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150620029082) (lf 135802840268868) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8121098343) (lf 9445426601454356086804) (lf 8121098343) (lf 8121098343)) (lf 3227973))) (node (node (node (lf 1204359) (lf 1080959575597277230) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 8855401027962940342330) (lf 15235063971) (lf 15235063971)) (node (lf 1153027620096901280) (lf 846751501434454024) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 16980549845) (lf 1153006175593021466) (lf 16980549845) (lf 16980549845))) (node (node (lf 94567664820356) (lf 1117019161089736806) (lf 94567664820356) (lf 94567664820356)) (node (lf 7315234853) (lf 1112479277041090568) (lf 7315234853) (lf 7315234853)) (node (lf 14832803989) (lf 8707583855704349605900) (lf 14832803989) (lf 14832803989)) (node (lf 2105473) (lf 882808888440160316) (lf 2105473) (lf 2105473))) (node (node (lf 31337759285257) (lf 8412724189696705167388) (lf 31337759285257) (lf 31337759285257)) (node (lf 466967) (lf 135799619043348) (lf 466967) (lf 466967)) (node (lf 53332690051105) (lf 1062937480237678606) (lf 53332690051105) (lf 53332690051105)) (lf 3424537)) (node (node (lf 121506840682645) (lf 8855337967672552390696) (lf 121506840682645) (lf 121506840682645)) (node (lf 95509714830349899919687724) (lf 630578715562180616) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7315742819) (lf 7231970434992514236436) (lf 7315742819) (lf 7315742819)) (lf 3408215))) (node (node (node (lf 10000343173) (lf 1080949682140479516) (lf 10000343173) (lf 10000343173)) (node (lf 125906229469349) (lf 9150666030031676768320) (lf 125906229469349) (lf 125906229469349)) (node (lf 125358554259588) (lf 1152996279988043784) (lf 125358554259588) (lf 125358554259588)) (node (lf 1153058410315284664) (lf 882793492593016864) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10134659219) (lf 8264925054926368129048) (lf 10134659219) (lf 10134659219)) (node (lf 130303739076749) (lf 135799082172428) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295834777) (lf 9445579719443640451084) (lf 14295834777) (lf 14295834777)) (node (lf 116061638510494949099438144) (lf 1153024867290693692) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 1269787) (lf 6420241643651337650206) (lf 1269787) (lf 1269787)) (node (lf 2023575) (lf 87965628260384) (lf 2023575) (lf 2023575)) (node (lf 15504023779) (lf 103361475477518) (lf 15504023779) (lf 15504023779)) (lf 3195173)) (node (node (lf 52229017165851) (lf 9150620980841263448104) (lf 52229017165851) (lf 52229017165851)) (node (lf 139101174472885) (lf 738665108095483912) (lf 139101174472885) (lf 139101174472885)) (node (lf 138554573168868) (lf 81371243003924) (lf 138554573168868) (lf 138554573168868)) (lf 3211625))) (node (node (node (lf 4765048839) (lf 774711504548495400) (lf 4765048839) (lf 4765048839)) (node (lf 11745419427) (lf 9298194951023394340936) (lf 11745419427) (lf 11745419427)) (node (lf 745539) (lf 882782497342078988) (lf 745539) (lf 745539)) (node (lf 114852675792889672658288700) (lf 1062937480372518944) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 83418980840616371454885892) (lf 9297870667660967264284) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7583670313) (lf 12013060110) (lf 7583670313) (lf 7583670313)) (node (lf 68725718605909) (lf 1062926485121908748) (lf 68725718605909) (lf 68725718605909)) (node (lf 3195139) (lf 120952588042310) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236557) (lf 8855401012569777553438) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711688377) (lf 135800692654116) (lf 16711688377) (lf 16711688377)) (node (lf 134706081079461) (lf 1153042459476590606) (lf 134706081079461) (lf 134706081079461)) (lf 3473719)) (node (node (lf 35736342749213) (lf 8855337969871575646252) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228341791) (lf 666607517949919240) (lf 4228341791) (lf 4228341791)) (node (lf 7584211053) (lf 8707583863400931000346) (lf 7584211053) (lf 7584211053)) (lf 3359091)))) (node (node (node (node (lf 155655) (lf 3211649) (lf 155655) (lf 155655)) (node (lf 123708011454621) (lf 7379562419573154644020) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362543137) (lf 8707583853505326350344) (lf 4362543137) (lf 4362543137)) (node (lf 8121131109) (lf 8707745992987516633114) (lf 8121131109) (lf 8121131109))) (node (node (lf 106507) (lf 1135012668878323776) (lf 106507) (lf 106507)) (node (lf 101166412497032) (lf 9150666049822886068324) (lf 101166412497032) (lf 101166412497032)) (node (lf 51132995625029) (lf 7231817308207136849932) (lf 51132995625029) (lf 51132995625029)) (node (lf 9335178535360133824700) (lf 8707854084876131860516) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10671546515) (lf 8265006121918684200988) (lf 10671546515) (lf 10671546515)) (node (lf 93091568025198314593337380) (lf 882803943187972116) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332690034719) (lf 84667093172238) (lf 53332690034719) (lf 53332690034719)) (lf 3162383)) (node (node (lf 88521223397525) (lf 8855247895680004816936) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738222026781) (lf 16576659526) (lf 35738222026781) (lf 35738222026781)) (node (lf 8121016361) (lf 720657308937617428) (lf 8121016361) (lf 8121016361)) (lf 3162439))) (node (node (node (lf 1089541) (lf 1080973869248479299) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 8486403099391829803072) (lf 29140078370853) (lf 29140078370853)) (node (lf 811075) (lf 846751504118808584) (lf 811075) (lf 811075)) (node (lf 16443416757) (lf 8117306070738196004896) (lf 16443416757) (lf 16443416757))) (node (node (lf 1215997189164187654) (lf 5829873772398985314328) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 33538124849165) (lf 135798813605896) (lf 33538124849165) (lf 33538124849165)) (node (lf 9003002017000365523092) (lf 738667309400621068) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 70927023808625) (lf 1062952873400778812) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 10330428900450345598984) (lf 9298185919634883772444) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564857) (lf 738675004706947098) (lf 1564857) (lf 1564857)) (node (lf 1585337444088922144) (lf 882795691481792526) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3195163)) (node (node (lf 103914386137229) (lf 8486457129393218813992) (lf 103914386137229) (lf 103914386137229)) (node (lf 95509714830349899516968988) (lf 6051162634893771505672) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1941613) (lf 8707709960891962720276) (lf 1941613) (lf 1941613)) (lf 3244381))) (node (node (node (lf 11074117765) (lf 756691608480841758) (lf 11074117765) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 8486457146985404858440) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736542807803314182) (lf 9445723832432693313544) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 17114833147) (lf 882793495277371424) (lf 17114833147) (lf 17114833147))) (node (node (lf 14161240211) (lf 8855337958876459368472) (lf 14161240211) (lf 14161240211)) (node (lf 3154436111) (lf 81367283171342) (lf 3154436111) (lf 3154436111)) (node (lf 1008923978503880856) (lf 8707745985290935238668) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 141304359002305) (lf 107759522070596) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 85232590957989897477251082) (lf 8412490003615593103390) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3825639465) (lf 135800424218656) (lf 3825639465) (lf 3825639465)) (node (lf 7315693667) (lf 107758448312334) (lf 7315693667) (lf 7315693667)) (lf 3326245)) (node (node (lf 52228882915343) (lf 7379481350381815316524) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100905971885) (lf 990866690986328072) (lf 139100905971885) (lf 139100905971885)) (node (lf 1135039063399366828) (lf 9445723839029763080212) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3195245))) (node (node (node (lf 1122313) (lf 1026913083681701928) (lf 1122313) (lf 1122313)) (node (lf 15503515783) (lf 9372026963314640552008) (lf 15503515783) (lf 15503515783)) (node (lf 1843401) (lf 1062926485121253388) (lf 1843401) (lf 1843401)) (node (lf 141304224768221) (lf 8117414159328276348964) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 117110136316053) (lf 7822176177757792567324) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124835161132335144) (lf 6308651022) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 68725718556701) (lf 1152998479011627020) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326211) (lf 7382745158) (lf 3326211) (lf 3326211))) (node (node (lf 33537051025429) (lf 9298167906335885885470) (lf 33537051025429) (lf 33537051025429)) (node (lf 1531963) (lf 1112496872717058108) (lf 1531963) (lf 1531963)) (node (lf 1099008066820260004) (lf 129749754937358) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3522875)) (node (node (lf 53330676293663) (lf 8855446056262632734764) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575611) (lf 5903651732698609958920) (lf 12953575611) (lf 12953575611)) (node (lf 8657969261) (lf 738675005982015514) (lf 8657969261) (lf 8657969261)) (lf 3539315)))) (node (node (node (node (lf 286731) (lf 1080949679992307723) (lf 286731) (lf 286731)) (node (lf 8265006124671624741008) (lf 8855401024664405458996) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115557171361) (lf 7231862342004387381256) (lf 106115557171361) (lf 106115557171361)) (node (lf 8389566517) (lf 1062934181703106586) (lf 8389566517) (lf 8389566517))) (node (node (lf 1206980094170578948) (lf 1117002668415320136) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 102266259734690) (lf 9372063014101892137072) (lf 102266259734690) (lf 102266259734690)) (node (lf 51132995510293) (lf 693631315811188748) (lf 51132995510293) (lf 51132995510293)) (node (lf 69826438225983) (lf 1153011673151029284) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14429642887) (lf 9371810766343270563868) (lf 14429642887) (lf 14429642887)) (node (lf 103916265447573) (lf 1112510064172433428) (lf 103916265447573) (lf 103916265447573)) (node (lf 69825364451415) (lf 84669777526798) (lf 69825364451415) (lf 69825364451415)) (lf 3293455)) (node (node (lf 86322065875085) (lf 8265006128515753967656) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738221977645) (lf 120953661784115) (lf 35738221977645) (lf 35738221977645)) (node (lf 8120999977) (lf 9445453623052120358932) (lf 8120999977) (lf 8120999977)) (lf 3342663))) (node (node (node (lf 4630585349) (lf 774704907478728732) (lf 4630585349) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 8265096213702441074752) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953868501719538221060) (lf 882780300064096264) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 974935) (lf 9445471644047699640352) (lf 974935) (lf 974935))) (node (node (lf 9731940489) (lf 8264852997332330070040) (lf 9731940489) (lf 9731940489)) (node (lf 12684992677) (lf 98415686041612) (lf 12684992677) (lf 12684992677)) (node (lf 12618104419007622332438) (lf 738667312084975628) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 70927023743041) (lf 8707854098070271393852) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 88520954912905) (lf 9298239962830412316700) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564851) (lf 990890334647713818) (lf 1564851) (lf 1564851)) (node (lf 17248821469) (lf 1062939679260966926) (lf 17248821469) (lf 17248821469)) (lf 3326235)) (node (node (lf 6936696433977169445004) (lf 8412724196293774934056) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 103916399665325) (lf 8117197971152999383048) (lf 103916399665325) (lf 103916399665325)) (node (lf 13429734148749317144620) (lf 8117450179329202356244) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3162463))) (node (node (node (lf 13221798021) (lf 864777999537930270) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 8486511190180933402696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 1062924286232985608) (lf 40136939708425) (lf 40136939708425)) (node (lf 70926889607261) (lf 1062937480237989920) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 29139004497941) (lf 6198817663272125448220) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468943) (lf 135800423710734) (lf 7449468943) (lf 7449468943)) (node (lf 6241869907) (lf 76972122750988) (lf 6241869907) (lf 6241869907)) (node (lf 141304224686273) (lf 990899677543759940) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 102814874558611) (lf 8855220868584682405918) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120705081) (lf 98417029005344) (lf 8120705081) (lf 8120705081)) (node (lf 7315693605) (lf 120952453644302) (lf 7315693605) (lf 7315693605)) (lf 3244337)) (node (node (lf 105014166282395) (lf 8855247897879028072492) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808194401697964) (lf 1152996279987585032) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 69826438324271) (lf 1062930883302752276) (lf 69826438324271) (lf 69826438324271)) (lf 3342701))) (node (node (node (lf 9740205143286557491204) (lf 1144006673993547816) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 2751766537) (lf 9298185950421209350228) (lf 2751766537) (lf 2751766537)) (node (lf 1843345) (lf 5903624713299868942348) (lf 1843345) (lf 1843345)) (node (lf 141304224719085) (lf 9445579732637779984420) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7822230220957885309074) (lf 8855193845887406506012) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1369155863667114024) (lf 129750358917134) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 12839492372788973043740) (lf 846758097832804366) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3178761) (lf 120953661800540) (lf 3178761) (lf 3178761))) (node (node (lf 51131384569883) (lf 6641602578033813061672) (lf 51131384569883) (lf 51131384569883)) (node (lf 94905178124558541550665754) (lf 103362079735868) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892455) (lf 6051225691885624573972) (lf 1892455) (lf 1892455)) (lf 3326269)) (node (node (lf 53330676293657) (lf 9298239971626505338924) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325103) (lf 693629114103578632) (lf 12819325103) (lf 12819325103)) (node (lf 17248952557) (lf 738675008666370074) (lf 17248952557) (lf 17248952557)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900812289282998283) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6644080675) (lf 8855473082258443518004) (lf 6644080675) (lf 6644080675)) (node (lf 1153027620231151800) (lf 8707601867903835865096) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16712114405) (lf 1062934181703303194) (lf 16712114405) (lf 16712114405))) (node (node (lf 86321394720901) (lf 1035951069262037088) (lf 86321394720901) (lf 86321394720901)) (node (lf 12483674274) (lf 98415417606152) (lf 12483674274) (lf 12483674274)) (node (lf 14295916741) (lf 7231844329804901122060) (lf 14295916741) (lf 14295916741)) (node (lf 1153061709118619838) (lf 882808885755805756) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 13745439023113) (lf 9371846795140289593372) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002857885867424759972) (lf 1112518860265586708) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12913153249393756520478) (lf 882793492458504206) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3227925)) (node (node (lf 121506572230797) (lf 9371810772940340330536) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311917) (lf 12013387870) (lf 68723839311917) (lf 68723839311917)) (node (lf 8120770601) (lf 8117306064141126238228) (lf 8120770601) (lf 8120770601)) (lf 3244363))) (node (node (node (lf 2483200005) (lf 900805697045331996) (lf 2483200005) (lf 2483200005)) (node (lf 95119098552483) (lf 9298167925027583557696) (lf 95119098552483) (lf 95119098552483)) (node (lf 125358554284229) (lf 990866690986786824) (lf 125358554284229) (lf 125358554284229)) (node (lf 2023639) (lf 846764697184600096) (lf 2023639) (lf 2023639))) (node (node (lf 1543675923) (lf 8486258962213521129496) (lf 1543675923) (lf 1543675923)) (node (lf 15906349229) (lf 135799081844748) (lf 15906349229) (lf 15906349229)) (node (lf 15101255881) (lf 8117414146134136815628) (lf 15101255881) (lf 15101255881)) (node (lf 70926621089857) (lf 103361475756092) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 101715631349897) (lf 7084306415907579953182) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564823) (lf 84670382194714) (lf 1564823) (lf 1564823)) (node (lf 1843361) (lf 103358791122958) (lf 1843361) (lf 1843361)) (lf 3244321)) (node (node (lf 8117414155484147122316) (lf 9298167911833444024360) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139100906021037) (lf 9445363544462503018504) (lf 139100906021037) (lf 139100906021037)) (node (lf 139104396091621) (lf 9445615752638705991700) (lf 139104396091621) (lf 139104396091621)) (lf 3342687))) (node (node (node (lf 1543626759) (lf 1026907586123563038) (lf 1543626759) (lf 1543626759)) (node (lf 11342766243) (lf 9371954905720602493000) (lf 11342766243) (lf 11342766243)) (node (lf 1646789) (lf 693631310173945868) (lf 1646789) (lf 1646789)) (node (lf 70926889361469) (lf 990879886334459936) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 83417800140907063963435012) (lf 7895918118056491204636) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362461225) (lf 107756703342606) (lf 4362461225) (lf 4362461225)) (node (lf 8255168603) (lf 990868890144440332) (lf 8255168603) (lf 8255168603)) (node (lf 9482770506746634698944) (lf 1153029265337073732) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 102265051635858) (lf 9371810767442782191646) (lf 102265051635858) (lf 102265051635858)) (node (lf 12416622745) (lf 846766893926080548) (lf 12416622745) (lf 12416622745)) (node (lf 130307497681093) (lf 140746078863374) (lf 130307497681093) (lf 130307497681093)) (lf 3391797)) (node (node (lf 104464343359638) (lf 8486367059599694495788) (lf 104464343359638) (lf 104464343359638)) (node (lf 4362592315) (lf 6936642379230459625480) (lf 4362592315) (lf 4362592315)) (node (lf 13503584177088541540398) (lf 6936696432321592819738) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3285391))) (node (node (node (lf 92919001325703) (lf 1080958478233501740) (lf 92919001325703) (lf 92919001325703)) (node (lf 466985) (lf 8855464099248444571744) (lf 466985) (lf 466985)) (node (lf 16174882961) (lf 666609715362562060) (lf 16174882961) (lf 16174882961)) (node (lf 141304224522429) (lf 8707745998485074772004) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 2080579607) (lf 6862963500321660567580) (lf 2080579607) (lf 2080579607)) (node (lf 417827) (lf 16576790542) (lf 417827) (lf 417827)) (node (lf 139103053717661) (lf 81370168852494) (lf 139103053717661) (lf 139103053717661)) (node (lf 3293449) (lf 1153051255569743966) (lf 3293449) (lf 3293449))) (node (node (lf 33537319477261) (lf 8486276985408123666472) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685107355) (lf 1153057306910392380) (lf 12685107355) (lf 12685107355)) (node (lf 135255434215590) (lf 8117261028144852451348) (lf 135255434215590) (lf 135255434215590)) (lf 3522881)) (node (node (lf 10625756967207516225560) (lf 8486313017503677579310) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114325167) (lf 693629116787933192) (lf 17114325167) (lf 17114325167)) (node (lf 2056437) (lf 8117414153830718210074) (lf 2056437) (lf 2056437)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (node (lf 123708011454623) (lf 8855446057362144362542) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362575905) (lf 720650711867850760) (lf 4362575905) (lf 4362575905)) (node (lf 1859795) (lf 882790194058133530) (lf 1859795) (lf 1859795))) (node (node (lf 7379454317793297612932) (lf 900825488254632000) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101166412513444) (lf 9298276029010826690656) (lf 101166412513444) (lf 101166412513444)) (node (lf 14430134419) (lf 9445399575458545303564) (lf 14430134419) (lf 14430134419)) (node (lf 9445872513900345131196) (lf 1062939679261245476) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10671562903) (lf 9297969746852769595420) (lf 10671562903) (lf 10671562903)) (node (lf 1466515) (lf 1112477078823108628) (lf 1466515) (lf 1466515)) (node (lf 1135030266232471708) (lf 738675003700232206) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3260685)) (node (node (lf 51131384569877) (lf 8855220874082240544808) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548349) (lf 120952453644339) (lf 1548349) (lf 1548349)) (node (lf 7584145481) (lf 6051252713483388846100) (lf 7584145481) (lf 7584145481)) (lf 3260741))) (node (node (node (lf 1335431) (lf 1008916274136809539) (lf 1335431) (lf 1335431)) (node (lf 1368227) (lf 8855446063959214129210) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 8117414143935113560072) (lf 565315) (lf 565315)) (node (lf 16980549813) (lf 6936714450018637217824) (lf 16980549813) (lf 16980549813))) (node (node (lf 94568470151309) (lf 1135033559599251558) (lf 94568470151309) (lf 94568470151309)) (node (lf 4094009357) (lf 846751500763291656) (lf 4094009357) (lf 4094009357)) (node (lf 16443416773) (lf 720652913575460876) (lf 16443416773) (lf 16443416773)) (node (lf 70927023841401) (lf 9445615774628938547260) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10330320810210796666888) (lf 8855446047466539712540) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516119) (lf 1153002877057654804) (lf 516119) (lf 516119)) (node (lf 70925010329633) (lf 87968312459278) (lf 70925010329633) (lf 70925010329633)) (lf 3490073)) (node (node (lf 103914654638221) (lf 9150485872852442087464) (lf 103914654638221) (lf 103914654638221)) (node (lf 95509714830349899919687708) (lf 5460866824533992112136) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 8255283307) (lf 846758098504220692) (lf 8255283307) (lf 8255283307)) (lf 3424599))) (node (node (node (lf 11074084997) (lf 1116978479159509020) (lf 11074084997) (lf 11074084997)) (node (lf 125905424130181) (lf 9298239982621621616704) (lf 125905424130181) (lf 125905424130181)) (node (lf 56630687899719) (lf 990866691121184776) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523849851) (lf 8117450185926272122912) (lf 8523849851) (lf 8523849851))) (node (node (lf 10403094675) (lf 8265006119719660945432) (lf 10403094675) (lf 10403094675)) (node (lf 130304812884109) (lf 1152998479011143692) (lf 130304812884109) (lf 130304812884109)) (node (lf 16711852185) (lf 882782497476739084) (lf 16711852185) (lf 16711852185)) (node (lf 116061638501487749844697152) (lf 990899676335620164) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 32437673631771) (lf 7084324430306089467934) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361316282518) (lf 135800424022048) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15504007331) (lf 1153024867290284046) (lf 15504007331) (lf 15504007331)) (lf 3227941)) (node (node (lf 52229017165847) (lf 9150666016837537234984) (lf 52229017165847) (lf 52229017165847)) (node (lf 106115557073053) (lf 846751500762988552) (lf 106115557073053) (lf 106115557073053)) (node (lf 131957302001836) (lf 990873288190951444) (lf 131957302001836) (lf 131957302001836)) (lf 3309929))) (node (node (node (lf 10134560903) (lf 864783497096069160) (lf 10134560903) (lf 10134560903)) (node (lf 15503515811) (lf 9371981927318366765128) (lf 15503515811) (lf 15503515811)) (node (lf 876611) (lf 76970511679500) (lf 876611) (lf 876611)) (node (lf 114852675792889672121417788) (lf 1153009474127904800) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 83418980840616371656237060) (lf 9371657643955939688476) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 7583834157) (lf 16576462862) (lf 7583834157) (lf 7583834157)) (node (lf 68725987057749) (lf 76973196689420) (lf 68725987057749) (lf 68725987057749)) (node (lf 3227907) (lf 1062970465587003462) (lf 3227907) (lf 3227907))) (node (node (lf 33537319477275) (lf 8486511167091189219358) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416524441) (lf 90167335870500) (lf 12416524441) (lf 12416524441)) (node (lf 130307497435301) (lf 129749620604942) (lf 130307497435301) (lf 130307497435301)) (lf 3522871)) (node (node (lf 53328528793629) (lf 9371846803936382615596) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523341883) (lf 8707529810309797806088) (lf 8523341883) (lf 8523341883)) (node (lf 8657969263) (lf 720660610156855322) (lf 8657969263) (lf 8657969263)) (lf 3391859)))) (node (node (node (node (lf 286727) (lf 3277185) (lf 286727) (lf 286727)) (node (lf 8264866511433774596240) (lf 8265006135112823734324) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8657575969) (lf 720650714552205320) (lf 8657575969) (lf 8657575969)) (node (lf 8121131093) (lf 882790196742488090) (lf 8121131093) (lf 8121131093))) (node (node (lf 122891) (lf 1144019868133081152) (lf 122891) (lf 122891)) (node (lf 12550791341) (lf 9372026978707803340900) (lf 12550791341) (lf 12550791341)) (node (lf 51132995624981) (lf 693631313126834188) (lf 51132995624981) (lf 51132995624981)) (node (lf 9445872510601273245884) (lf 990882085357715492) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14429642899) (lf 8855301932278463594524) (lf 14429642899) (lf 14429642899)) (node (lf 93091568025198314593337364) (lf 1112496870032703508) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 69825498701911) (lf 990876586591076366) (lf 69825498701911) (lf 69825498701911)) (lf 3211535)) (node (node (lf 88521223397517) (lf 8412553059507934543912) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723839311931) (lf 7382548531) (lf 68723839311931) (lf 68723839311931)) (node (lf 6912811049) (lf 8117288049742616723476) (lf 6912811049) (lf 6912811049)) (lf 3211591))) (node (node (node (lf 872488965) (lf 900803498022076440) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 8855337980866691924032) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 9445579717244617195528) (lf 1613893) (lf 1613893)) (node (lf 991351) (lf 738678306127511584) (lf 991351) (lf 991351))) (node (node (lf 1215997190170861578) (lf 7084252369413516525592) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 59927477723173) (lf 74774173081608) (lf 59927477723173) (lf 59927477723173)) (node (lf 1761367) (lf 8117306059743079727116) (lf 1761367) (lf 1761367)) (node (lf 70927023808609) (lf 103361475559484) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10330428900450345582600) (lf 8855473069064303984668) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1515687) (lf 846775146571595802) (lf 1515687) (lf 1515687)) (node (lf 1843421) (lf 90164651393038) (lf 1843421) (lf 1843421)) (lf 3244315)) (node (node (lf 121506572181645) (lf 8855392010868080934952) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557187757) (lf 6936606350433440595976) (lf 106115557187757) (lf 106115557187757)) (node (lf 68726792478821) (lf 846758101188575252) (lf 68726792478821) (lf 68726792478821)) (lf 3277149))) (node (node (node (lf 13221601413) (lf 774706006990356510) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113757855906) (lf 8855392028460266979400) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736550504384708614) (lf 1062924286098653192) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980598971) (lf 9445615759235775758368) (lf 16980598971) (lf 16980598971))) (node (node (lf 7748434236364146507923) (lf 9371846792941266337816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468967) (lf 81371846574094) (lf 7449468967) (lf 7449468967)) (node (lf 1117015867253129368) (lf 882782500161093644) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 141304224751857) (lf 1153029265336877124) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 85232590957988797898440714) (lf 8855211861385427648542) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3825639449) (lf 1062947929088426016) (lf 3825639449) (lf 3825639449)) (node (lf 6778806341) (lf 1062957271447273486) (lf 6778806341) (lf 6778806341)) (lf 3309863)) (node (node (lf 52228882882575) (lf 8264925065921484406828) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100905971869) (lf 74773099036680) (lf 139100905971869) (lf 139100905971869)) (node (lf 69826572574827) (lf 1062930883168419860) (lf 69826572574827) (lf 69826572574827)) (lf 3244397))) (node (node (node (lf 40133852209159) (lf 1035920282936459304) (lf 40133852209159) (lf 40133852209159)) (node (lf 1384489) (lf 9372062992111659581512) (lf 1384489) (lf 1384489)) (node (lf 1974473) (lf 76973196034060) (lf 1974473) (lf 1974473)) (node (lf 139105067180253) (lf 846766896207855652) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 117110136283269) (lf 8264898035527627112476) (lf 117110136283269) (lf 117110136283269)) (node (lf 1369155862459154472) (lf 7986724878) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 12839492374438441861204) (lf 693635708220506126) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3514795) (lf 129749754937414) (lf 3514795) (lf 3514795))) (node (node (lf 51129237069845) (lf 9371954882630858309662) (lf 51129237069845) (lf 51129237069845)) (node (lf 34638710399003) (lf 103358791122995) (lf 34638710399003) (lf 34638710399003)) (node (lf 1062975421309026468) (lf 1153051255569743886) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3195197)) (node (node (lf 35736342732825) (lf 9298167914032467279916) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575599) (lf 6051225685288554807304) (lf 12953575599) (lf 12953575599)) (node (lf 925805) (lf 8117306067439661121562) (lf 925805) (lf 925805)) (lf 3252619)))) (node (node (node (node (lf 286739) (lf 1134992876326060043) (lf 286739) (lf 286739)) (node (lf 8265006124671490523280) (lf 8486511179185817124916) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 141300197728417) (lf 738665110377365512) (lf 141300197728417) (lf 141300197728417)) (node (lf 7852564533) (lf 84669777887258) (lf 7852564533) (lf 7852564533))) (node (node (lf 1206988890263601156) (lf 1144024266179592264) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11678351522) (lf 16576462899) (lf 11678351522) (lf 11678351522)) (node (lf 64327672045589) (lf 9445426597056309575692) (lf 64327672045589) (lf 64327672045589)) (node (lf 115457138711704186634747966) (lf 1062939679395774500) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 7895918115861830975622) (lf 8486403079600620503068) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973625493) (lf 81370169106452) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364451359) (lf 1153006175592333326) (lf 69825364451359) (lf 69825364451359)) (lf 3326223)) (node (node (lf 103914386186389) (lf 8486367057400671240232) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738221977629) (lf 120958292443228) (lf 35738221977629) (lf 35738221977629)) (node (lf 8121098313) (lf 6936714443421567451156) (lf 8121098313) (lf 8121098313)) (lf 3457353))) (node (node (node (lf 1409392645) (lf 783712106733486108) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414891845003001860) (lf 8855392024062220468288) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940559313576148996) (lf 8707745983091911983112) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2040055) (lf 7231970441589584003104) (lf 2040055) (lf 2040055))) (node (node (lf 10805715085) (lf 8486213926217247342616) (lf 10805715085) (lf 10805715085)) (node (lf 11611185293) (lf 135799081385996) (lf 11611185293) (lf 11611185293)) (node (lf 135254360342678) (lf 9445471633052583362572) (lf 135254360342678) (lf 135254360342678)) (node (lf 70927023611969) (lf 990895279497248828) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10805780629) (lf 9372026939125384740892) (lf 10805780629) (lf 10805780629)) (node (lf 1466535) (lf 1112510064575086618) (lf 1466535) (lf 1466535)) (node (lf 15101304993) (lf 90167335747598) (lf 15101304993) (lf 15101304993)) (lf 3391773)) (node (node (lf 8117288054694580748428) (lf 8486511172588747358248) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 103916399665309) (lf 630578720930889736) (lf 103916399665309) (lf 103916399665309)) (node (lf 13429788193594314407980) (lf 882786897133862932) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3211615))) (node (node (node (lf 1105927) (lf 900806796556959774) (lf 1105927) (lf 1105927)) (node (lf 8412526040113757855876) (lf 8855446071655795523656) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4899528713) (lf 9445795890026731372552) (lf 4899528713) (lf 4899528713)) (node (lf 68727732019293) (lf 87968312770592) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 46731190542357) (lf 6346391615862070296604) (lf 46731190542357) (lf 46731190542357)) (node (lf 12752117926) (lf 90163376324622) (lf 12752117926) (lf 12752117926)) (node (lf 8255152219) (lf 1062926485121712140) (lf 8255152219) (lf 8255152219)) (node (lf 141304224555201) (lf 9445723865418042146884) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 837756402579759250) (lf 7379562407478526738462) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825541145) (lf 87968917078048) (lf 3825541145) (lf 3825541145)) (node (lf 7852564549) (lf 6308806670) (lf 7852564549) (lf 7852564549)) (lf 3309873)) (node (node (lf 855771900802187414) (lf 9371756731943835041836) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9298010295745849426076) (lf 5682263782215928414216) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13503584177088541573222) (lf 9445795896623801139220) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3162479))) (node (node (node (lf 9740205152082650513412) (lf 810742500590780460) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 335909) (lf 8855473099850629562452) (lf 335909) (lf 335909)) (node (lf 1974417) (lf 6051198665889813790732) (lf 1974417) (lf 1974417)) (node (lf 141304224719069) (lf 882795691616272420) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 7822230218758660702340) (lf 9150341751067296202780) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466419) (lf 7382392846) (lf 1466419) (lf 1466419)) (node (lf 12839492374438441811996) (lf 882786895388639246) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3211529) (lf 1062970465721352284) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 7084324435803647606824) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104750433446281242) (lf 103361475477555) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 7449927751) (lf 6936669407425293664276) (lf 7449927751) (lf 7449927751)) (lf 3350935)) (node (node (lf 10625612834976808796184) (lf 9372026947921477763116) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819325087) (lf 8117261021547782684680) (lf 12819325087) (lf 12819325087)) (node (lf 17181843692) (lf 9445471640749164757018) (lf 17181843692) (lf 17181843692)) (lf 3506553)))) (node (node (node (node (lf 1106053) (lf 783720897659125804) (lf 1106053) (lf 1106053)) (node (lf 10699552943005363372067) (lf 9298239976024551850036) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 9445602264933595545760) (lf 738665113061720072) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16712114389) (lf 84669778083866) (lf 16712114389) (lf 16712114389))) (node (node (lf 95118293082253) (lf 1135030261064368224) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 135798812950536) (lf 1417261) (lf 1417261)) (node (lf 117112149942421) (lf 720652910891106316) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153061709118619838) (lf 8117450201319434911804) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 18143619768329) (lf 8412670146501176623132) (lf 18143619768329) (lf 18143619768329)) (node (lf 9002857885867424759956) (lf 81371242848276) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12913288357932669026334) (lf 87965628104718) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3277077)) (node (node (lf 121508719730843) (lf 7822320299542938452008) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311901) (lf 16576790622) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282196226605658701896) (lf 8707601874500905631764) (lf 13282196226605658701896) (lf 13282196226605658701896)) (lf 3260747))) (node (node (node (lf 4630683653) (lf 954848892573876252) (lf 4630683653) (lf 4630683653)) (node (lf 99517413531813) (lf 9371954901322555981888) (lf 99517413531813) (lf 99517413531813)) (node (lf 116561655931012) (lf 74773099495432) (lf 116561655931012) (lf 116561655931012)) (node (lf 2039929) (lf 8707709967489032486944) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 8855193843688383250456) (lf 1812111379) (lf 1812111379)) (node (lf 15906218125) (lf 135799082041356) (lf 15906218125) (lf 15906218125)) (node (lf 16711868617) (lf 846753702068322316) (lf 16711868617) (lf 16711868617)) (node (lf 70926620958785) (lf 1153024867290562620) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 10805780617) (lf 8264898036627138740254) (lf 10805780617) (lf 10805780617)) (node (lf 2023615) (lf 738678303241830432) (lf 2023615) (lf 2023615)) (node (lf 17248821409) (lf 990895278289027086) (lf 17248821409) (lf 17248821409)) (lf 3277089)) (node (node (lf 8117414157133615890572) (lf 9371954888128416448552) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139100906021021) (lf 666607512983814152) (lf 139100906021021) (lf 139100906021021)) (node (lf 132507057823917) (lf 990873288056553492) (lf 132507057823917) (lf 132507057823917)) (lf 3375457))) (node (node (node (lf 2617368583) (lf 1035914785378320414) (lf 2617368583) (lf 2617368583)) (node (lf 11745435815) (lf 9371972920119112007752) (lf 11745435815) (lf 11745435815)) (node (lf 13490495625) (lf 720652908340822028) (lf 13490495625) (lf 13490495625)) (node (lf 68727329366109) (lf 9445723845626832846880) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 83418980732527781374738436) (lf 8264852999531353325596) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7583686697) (lf 107760126033934) (lf 7583686697) (lf 7583686697)) (node (lf 6376087579) (lf 8707854071681992327180) (lf 6376087579) (lf 6376087579)) (node (lf 9482770504547611443392) (lf 1062957271581818948) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 102265185853586) (lf 8486403080700132130846) (lf 102265185853586) (lf 102265185853586)) (node (lf 16711622837) (lf 90164651515940) (lf 16711622837) (lf 16711622837)) (node (lf 130307497681061) (lf 120952588042254) (lf 130307497681061) (lf 130307497681061)) (lf 3359031)) (node (node (lf 104464276209814) (lf 8855301941074556616748) (lf 104464276209814) (lf 104464276209814)) (node (lf 4362592303) (lf 7231790284410349322248) (lf 4362592303) (lf 4362592303)) (node (lf 1974385) (lf 7231844337501482516506) (lf 1974385) (lf 1974385)) (lf 3309935))) (node (node (node (lf 92919001391241) (lf 900815592649981998) (lf 92919001391241) (lf 92919001391241)) (node (lf 335881) (lf 9298185957018279116896) (lf 335881) (lf 335881)) (node (lf 16175079569) (lf 8117234002149041668108) (lf 16175079569) (lf 16175079569)) (node (lf 139104664527069) (lf 882795694300626980) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5838675991) (lf 8264925057125391384604) (lf 5838675991) (lf 5838675991)) (node (lf 417811) (lf 140746078707726) (lf 417811) (lf 417811)) (node (lf 138553499295956) (lf 1062930883167813646) (lf 138553499295956) (lf 138553499295956)) (node (lf 3326217) (lf 140746079191134) (lf 3326217) (lf 3326217))) (node (node (lf 51129505521677) (lf 8855211866882985787432) (lf 51129505521677) (lf 51129505521677)) (node (lf 16845873339) (lf 107759522054195) (lf 16845873339) (lf 16845873339)) (node (lf 16510673062) (lf 693635712783958036) (lf 16510673062) (lf 16510673062)) (lf 3547567)) (node (node (lf 10625756967207516209176) (lf 8855247898978539700270) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114325151) (lf 9445426594857286320136) (lf 17114325151) (lf 17114325151)) (node (lf 2007267) (lf 846761398649716762) (lf 2007267) (lf 2007267)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p30928 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa4148815ca0c71e0c37b4fed8a663fb23efc7bb0fbd418634985daa0bf0124250905d88c210fa82dc05104a14166327829aa0af023c37b870f00ea02ac08c81c1041d41560339054a09b02cc826505580d20d1a829c5a30bb5167e2bb859ea0a310dc827cf530b6941360d4904b8086028a045c48b01151bfe3bb86fe811712bc08c84cc8113064c0ac401f8112007c04550498942015421f50478cc213ca78ec05b1fb5095e19485fb1e3a1d82127c2570046093a395c72b0ff61ce40fd476786521dfc3b3472d8ffa1cb2822c02901ed3dfe1b0841a8f573dfc3d55043a086326c64581691979410e821816502fe37f2821ce3b02e6377203cc27f00f1410637b87038ffa1c0a81fc243051122362078659111940f602a8440a07700bc44347af8f5e1f743c35039881240d281bc6610b6d40d6017827f012e40ce79f82f4a0633cfc178502587e240940ee438586060fdc1c2502fa05e05f40b38181192140be817818902ea3222817cca102e2378a816c661111940ae7f88288a05314a4279502786060e12812c3310835408e32d86611ac9408639f81f6a03f1cac06f87fb0e31407620382f0a03704fc10a5019856e405e111829a8eb31ddc3ac488b84fe01ca443c27f1e491f9e3f385fa8e37012c0ca80c701f111ee01d85530dd111e623d847f08f2221a23dc88b08f628ba03dc7fd0e3501e603d800100f1405619e841aa02701647f3501181ca1c763f7871ca01f1cac3fd87808f4f1fd43d342538446094a806c72b0ff61ce2805c5310a05402620381faa00f0db414e500580921184220500384520a7209ec047027a0a0c0454feb809a3faa800c27f05e53ffe08c80729ffb0adc7b54ffb844609323b7c7fd0edd3fe629184f28827104c10a4ff7826a020a7fac02102b93fce22f84aa9fe30adc7aa4fef891613d27f2c04d04463f923b8c7dd0ee11c2e3bb870a9fdb12842804feb856e02a239fc7dd0e7d3fa63fe87aa9fcf09fc03b4fe5856e09327f1c18109e53f860d480a29fbf00bc04b4fdd8aa6156474b47c78f8e10da7edc02f00ed3f661be815a9faf05947de80bf1f491cc63ee87309fab088c14e4fd38092021a7a2c2771e893f4615a822304a13f3e1558fcd9f86025a7e5c4a901e53f2633082b3031216dc78480989f8f16dc20cc7d30f61104e2098419068d3f16183830500553f0e78485b69f8309d41184fbf84fe26927a1c02f04fe3d0a3abc7bb0ead3e8601d8fa08957014c255843e9f7b023401b817701293eee01b809b1e1216d23e9c7bb0fa5110e02a84429eef18e41fc8f768d3f18e434f4687877a193c3434fb9809211842214fb7860203ac1ae831e9f6b01d4386c70d0ff61bd27d9c331065a077a3d1c7a308d51be63f786f89f631c3c3e6c7fd0f993ebe30f864486eb0bec0a38374900f0bec1ba4805900e2012322c63706d219127d6c4df039a052a7d5c33d0845083610684209f533e7c04b4fa78e1e1e0e3fe87829f4b052c7d1cf0d0e013e8604a84351f3f1c2c3bb878a9f3b0d040eb48038f221fbc388477d8efa1dfc4014f9b8276020a3b4c8070ed13e660b98d789f2f05cc5f6431d8c460d8418083c5048a0c727cacd8b18f605946bc4f93990a05946c14f918c6e191230dc6370c353e3e24d86089f1b0fc42114f8b8c6e0da430d41db8c46076a7c4c18719210c3e17c830e9f0f18e4326869a9e8f18ec7a3432386020c8a0edc5bd0d0d07660ec833d03b53e166ef84531bc13e0e0fc8f818e063dfe3fe873a9efb35dc0b98da89ef7189c34446f18de21df27bcc52f0a011c963fa87248253034409447e58c6e18841af86448de71bcc3f285fa8ebb20043ae4f778ca21a7a3afc6f30ebe0ca278cc12906523c64391457f84d615fa30dc61b0c8935ce0bf8d729eeb18ac1904f738e4e31d40b48c7e8e4f05cc0b28d8e8ddf1bbc3934f7186020c72190c30106413dbe09d80869edb19241b9c2fb06e51a76326869c9ed7088c14b4f6981be1c7e3c3868f8fba1c7a18dc30106351a2e34785fd0d1517fe311868d0ae7180c2b6456f8c4a1a322a3c63b04ce151c2be44258ade17fc2b94421884a0cb42104f67947e2a1435e8a889ecb031c0ac4f6383523d8602780a29ebf18a42b54f5d86ce0a2a7adc1a11eb3012c05147c78f121684375c6eb0f8d3d5e1628f55809a02927a9c7cf0f0b1fbc3c24f51867610727a7c04b035e028a7a6c04f08813d2e02780a4851b0d841b3821484c7098c2bf428985120cbc1464f4984d63d1e2a2857c9e8b00e41518f43812e3d061778f3f8e061ff43a94f2588ae3c9279dc5ef1e753cf62138553006a10da374c0970e0a1ba43c284369e77154c2da4f398e0e3cde3ee87ae9e6b109c2ad8041086d3cce019827900ed3cc615f85c69e5f1e243a5c7bb0e953cb60308f2b85aa02b2794c25d050d3c1e01c8f07012f023404b4f27808209d422a8f2580b601da791c0231e430afc05240ad811e02b278fc04104ee156411a47a5810a020c1b38286896712cc2fd87a51e3b20043f3478d8ff61e3278dc5e50b693c66403875e9e2f04840fc4f1580461102789c06101593c463808f0f8ff61c32786c7fb0e553c2e39687fd0e1d3c263e987bb0e113c1e11a8f058e0a1d1e3f78746864f0c9419384109e07098c2be410b896e042c268422f86960be411783950619) (ReplayFast.packedGroup 6 0x10e28c2c06101551d8e3c88762a3070d040ee518184923dc28bfc2d5015d45f60ce80a2a2f7125485e87af214545e63888791100145de32c852909ed45d63c3878b0d1e1bfc8ba80dea2e300fc02d845522e145d600680748ddb1bb43c58436a2e702fc8a35171a242418c85e516f87ee057285ec03f2179227678d8419214522464488899088e227289fc1cb0a4a44fa8b6c55d0ac618228b4c05b0062115c8b4516b9e6e11aa8b4d12122cf1bd48b2c78d1001458e38787cd1e35458685191350e2e1eca8afc5d922bb1f7c38a515b8062016489086f522b33c3c89c515783861fd28aac55b1e37168c78d4133828204cc1a3506b89b2451c2928f0d20d5454e1ae831ea2a343ec04d514f82a60a7286ec22321b9428e29290a2a29b0664063815ca2971bdc38187faa2931c143c286a28edb1db42fd5147838a451626f814aa28714c427f50d582ee4354890514189b2070c841814aa27f44d40fc913d8e7e1c4a7b7c0451edd095e2d285a704ad44ee063912ea273070c0555137817e037a89ac1cb015544ce0639131808a44be252813b01e544962299124a25b01840e18165225702ac7888094a25309e4792512780b201d2892c03b0aa6448e87d8094a243048403a511f852e0a6c12f911d87ea0b5a88dc297004602a288cc0430166028a88bc2c5009a02a288ac2bf0151444e7cf8fa4a2231c74397510f8546025a886c2290a911dfe0e6877ea21743e47895109839a02ba883c75f0e4604b2882c4a501e9440e299820ea2030d6c7b850ff8aee112287ec03b0546156404b90fb9f3e10da87cc70f0e06025a87bc62b064543d605f816b0e4d43ce1148570a1e309341288565063d43be38587a2a1db1d843db50eb87060572874c45921b13f2e0298fcaa1cf164c872c70d00e5438e0148250a1c3159c81e505ba0b60c7a86fd0931e2503ee4018f1281eb03ec01080f4a1bb0ae41284fdb854609d47ef90411fb5436e14f85c6a1b300bc13c909720c63f6a86bc5650abe140c280866f1f1d4346868903aa1ab410404a50d385463c9c868d0411fbd433e0c284950fb943360e680aaa1970da414350c9892a037a863c453217d43167888f12a1871c0c04d50c18cf2171285fc559086d42f624a8434a1771c3c3818098a1731c0404d50b79e22026a328c64d0d410fe61fc86510d4142d602d8455100142ce2f48f42a1631d1c382809aa15f1cc423550ad84fe116403b90aba0c610d2854c4df0f461cd40a550a7893a129c30450a589b2053a851c4d309e142863c5909f8e16025284ec7010129426e2259099086942562ac8453212942663c68780a12f156422c8436a12b10dc2bb87810f1a1132849c2cb20c942461fa9026a11f0124254905ca11b1e3c845c703012941fe83f9088a0d300fc8345089817e05bc0a55087868e043608681110055421678780aaa1071cc438980aa8aa319642f885ba843f154410f50818b5e13d283fd00f1f4941f601280828e370c2438d507b8aaa168283cc4a9087d41de314856ca0eb00f411d80e50a96122c22250738cb217c42db50078432401a838c54b046941be8318436a0db115421a40a1809a0282835c7a909e141a62da8f531f49028615b80a08b27016479545918b22164c03b50678aee17627ebc4d30f453eee26c814c90131db44044fad830a00dc04d4329831a0ca22b4c5610ad218227d2c49508713e863ef85d890231364407c0bf029d20062bb844c8fff11342ec87fd8fbe1e4a3fdc02f01291fd602c80aa8fdf0aac7ef47ed80b202b2194c0c701e5087e10f83288fd7073439387e9801a02aa3f3c5a305aa176a3f1c0590e023c3c05647c7884e1f1a3eec08d1f411f5e0488fd68f3302347dd46e980761ba2085c63d02151dfe01b8fa488f7109c23d472781223eb2320c16b0e4d10d621384348873109c21c4433884e10ca21bc427086d0de617d83788c5f18bc32044b58c6a12d234cc6310d311a5e3188696889f10a4227437785f60dda0a8c09102a105260488148829f02440a7414d81220532224c42908911136214844c829702440a540af811e02ba186c2f906190c4617c83108163023c05840ab811e02aa225c4290895025604680948133023404c409b811a026a3b6c77f0ed91ca63bf87288eef1fd43cc47218fea1c82376c7770dd91dd63bb87748e9b1ddc3a647358eee1cd238bc7770e2d1d863fe8760803b1ff400e47458ffa1d1210fc7e3043d1e5e3f187968f7720043f347b590021ffa39bc8010e6d096e3dd825a8f431eec40847738f761dca3cfc7dd101d040e3f781028dcf1fbc37347918fde1e423a0c7fb0e811b8e3fd86e28f3b1fec3eb479b8ff61ed22fdc7ed0bf51e663f485fa8ecb1fac2fd446b8f3e11aa3b1c79d08d51d863cd846a8e9f1e8423547418f3211aa194c76506511c863b183288dcb1d84194425b8e9e096a10fc741043d040e3908102803b1b9400e46ed8dda0072373c6e700391b8e371801c9e93109c22c8553006a4142789c08f1e251a7602484408c7718e434e457f8c7615fa79ec63b1e91098e31d82628d47116479e469b8c721a6a350c6390d45185e31c86a0819f0c1c067431f86020c7a2bdc63b0af508be30b822e9e0718ec781457d8c7615f225bc63d096d3e2e3678f8aa0cb0ae47b547b98fba1ee27d2c08d02d602fc7d2809a8523)) (q (ReplayFast.packedGroup 6 0x1fee90687faa54705a495153119e0a08e2987c67d0a05452e0178059229601da986c35b0c560914190530b8a96448a984c05d00be1c82983c3f1083d4c161af831ea6071dc438353018cf6172297fc6850b913cfe1788f3f01354bf60ce81d8a55b02d495652fb800a052a97cc4a509993e6e0228f9aa5ef0bd479f809884d709ac16b51799e5a01848bc52f58a7a02e435286931142185c1f983ff20354ad695a851ca5e71c5c3de52f1839a1c9c7859224a5df0f1c21052ed815e4bae8d182f0a5d3102432e86c2a5cf05fc04c4313808e0c4c141824ca5cb3a8c1538ccc934f0aec4d352e385424072970c1b325914b7e0ce80a8a5bb00e488746838d0618227ecc19f1fb147860cb91e0a5b706547ac52d980624b5e090888aa5ab164c16a92d3a3460bba968c0b7259f0aec05352c9809a4b22966c04b057602a2051c0b701453d6e05b8f5aa597013416080a4a5930b040544f1782f63c5a954c40925514b1e1a08284a58b0d7418d52bda57a02b2961c061100149763f6825900b202ac017807501fa0fa492e52c186b2415295fc13b003d46e68dc807494631adc51852bd8e2a1f7c2ed52bb806644a295cc7950e2e02b295bc5450af54ad63de871701554ace14a802902b94ac608c852104294abe26c81c302994ab602180a4a2cf016c22b91671e494aae16a8f4101314aa632e83a8a54f1c3c38191eaa54b067482552a3838607ec39c8f0f015d074e06581d302b14a861ad831aa53f0604804529d8632093294dc2b51ed54a660d1841707b14a5e140822104994a561619276a52715942af8608a5230d44188528f8cc2168c7e1528d839648aa945c37d05314a2634285370356140a80dc0b90a7a406a943c2b9202d4a1616b832d07ea0a1c15c829aa5070b1c053528189b205a40a5527f830214942699046a4fb010c15d80a4a4f705f404d5279807610d286cc45900b2436293bc22306fa0a6a93ac05b089949ce1558096a4e30d8414544ef886a1ebc277526f8a761202936c0b71fe148160bf909f89e6427c3d943259f460252097d2050131049e0978325024d49ae1a8862ea4a710249295269833a1402933c07f06ce49941a0828aa4cb01fc1b38142a4c71fac380526186160a8447d525f830605dc71f525d86ae3c6292dc1710fd549660278444a4af118c09d84d08217042c265407988b201e2822c051208a095292ac22304a9494e2078e3ea4a305948f250978082425a927c0bf0e4d49360e687f4a497060c04a5249854e025a923c2ad013549160d480a6a4871a14341856aa48306c407a460f8c1e18ba531ca631a5a154c69a4a638ab215546a749a7836602a24d1ca63134e16144d1522b80b246e403b414f817e00dc915814ea45303b4914410982120414015523f8076025a7dac0591f6a02b291ec67d0a0d270613b89c0a47715ac15c8570a4731e0421a47eb9e1a3c3c3f55237886e48d6797823aa4670c2c13b823aa4634424908870f000a430a917c05900c22eca916d0631e49448e01d9122821f043c01548958b1a2252915c7310e0e026a914c62d0641489e15382a31ce1201640287bea44b0184058522384fe09dc60e492f8b1a24ba531c5990b12298a4e2c5870b2e166c4e2522180763ea421a521f80b201da90ec16d11e1486e02880f0a15b00d48565219807642b2374c4270dd1485e05f9210a42b0bc48d18f12a4273c3c7895211a212483e7858726a41b0164842d0850e01482e15592098bca16da3f4c7e9029502ce02180b30105481e0c291eb240b3ce427852038f0642f2900c061089947fe0b282ab013104460888107010547f601d91baa3f71a4c28f4fc39f86026a225c061089547e633084f4a113136484451f78f5e13d28fac7750f6547ce29f8417042d47c639a87b2862b1ebc278413982720c5407851ef8e121c5404b8001015547b60ae8029053547ae01b8185012947a602d844aa3cf05cc8f2c03b01294206213803b092a061404a87010e0a1c1c3a087851e6e420421c51e38242058c05f80df0e323c3c8ab51e1818e477e1be815ca3bb09ac2be47c184be0a1a394c12d0a5a1ca43e0426580563f141328346a3b703f40f5812ca3b308140ee51ad807215548d648078c96201a8ebc3ed204d1b2e36591d587fa18ea7dbc6270c9e409c19683f520ca3dc21f1c6ab07c610421f0c3e108210f3e1e78fb6870b054c1c24ff989a63fe28cdc08f039a137c8cd80aaa3a719bc27f51d180720ac404b51cf8aaa3c1a8d8c429236147362a585a0a39716843758792a3930ffc35051c78a6246ba8e2c6530b91470e3a087cb0b6d45be8b78f64a383064c28051bf809606bc0545121806244828dec02f237705fc04a51b9a10a1bd28dbc6e70e0946d63e985b4a3671d343ea51b19002168c3b150d580b600bc86a51af8cf213fa8d6c5b523573c2404b51a989b21d82854c0bf2151469e01b8096a34b0bbc05791a39e1e1d428d0c1cb015d414621385530bde41428cfcf0f2309021e0128086a33b1f3c3ea86f90e8e1d6411a82f5001e07bc039519b8e2e1e8a7d3cfa7086d460631591808e9f3e843a75199886e1e243c5874b0dfe465e11a9195801e01da837c455006a41ba8c9c64f204d464615285a3231245528c7c6ff00ed463684c8436a0df3c9c2ad906ea317003403951898fa61d3a8c3c0410ab6) (ReplayFast.packedGroup 6 0xe9c560801d16fe00ec213808f05fe0bf45c786e70e2202ac0e68b9a81c705841d38ac1003a2dfc01d84270e86023c17f82fd05f206140bb818302d62e545a98b77167614dc280850309161a145d08eb9012e4884380870508a21b8c38e878500ae01640719187155e04645b380b9008e020a75cc5030d0a2e84158927716cd3ac601b80949ceb1514781401d803a2abc22f83a71f822b0200ec3a7158200bc02c808f05fe0bf400e8e750e0100761d38ac11d722e54017809502e6062459d8b771d620e9c560802f00b21d0c04782ff05fa007438787ed05964a2a75cceb909562c7a75cc3a715823ae48588b529d7300bc0bb8eb90d1e1c1c7de50b1874e2b040178fed02c206ac5bb84a108ba412421e8b670a960ab48588ff69d8b00ec17f82f923d61254762510180a24a72808c03b222647aa7fbc2fd05f200e411c4fc1a0be01245ca843f05fe0be424584a9163e47ac01b8ec5830a40443824ba3884e1f7238cc2cb1ed50e9e3a18719163e012c0548719163e1d0c17d82f902c206840d68195035e2d4c5bb8b3b172a101c95787330ee60e9c32986610cba2e845d18db18bea172238cc743011e0bfc17e92ad155e016401887191d7e029c0548b7f016e01342138b5316ce1b8c09082750dea01ca38cc743255a2abc0188059011e3ac417f82fd0dc61b9c38c872f1b613afe02780a89b630bec0b08eb916a606a40c78db09d730bfc17c812101b9390e0cc8f648e870a7c17e82f91c860aec15f82b716ee2e845b38eb9155e15543a1803d00822c7c5bf8ff3172a198475f827704651d0e72182bf17420adc5b3829f0aaa023c17f82fd05f23ac411c87431d871b8c5c7c061171d3afe3a4877105f60be41d5816126c13ae604782ff05fa01640198ea70e8639d675886e29c870a7c0478ac11c862abc02c8e750e123f7a73ac02f053e1d2c7538b6705722e8473a8eb188522e3a753c2fd05f23f02721cac11c862e3a6a3c2fb05f205f46a34e43853e390c5b382b91742023c21480611cea00dc58f908f00762dfa73ac2ff05fa46dc9394e4380720bf417c80970e121d2c13b82309b632cec4088b949a8f101c1d14cc5854a4552617c19f0a0918a60bd917a8c3b0b1c052413d8c3a30bc09e8ea70c52423c6d84629a2a633146a38eb91d7e1874617813d1d4e012422f843f091618a47218e058a4a134c90346298c3a30bc09f8e751b62187461780b91a8e3ae47028ebf09a604f4753845f0d3a012421f86290916020c00f80670c8a3ac42788521099e127425b4eb1a2a633146a38eb90f661c2c8f54e758c3a30bc09e908f1d4d381630e8c2f027a3a9c22f869d009210fc3149153198a05840bf818502e6390c6d88e05017204d4063801f01e209148804d47827a4c4c753413da2a6331430e8c2f007604f47218d471f7a47f404a8db11d7205840b280452275351e09e8e431a8e1c047878eb100c24cfa5bec453224504f609e8d4696f701147fb413d8c3a30bc2318eb108a6187461780b922a6331409e90fd1cea011c0428ec504c64d2209ec4530c3a30bc05c9153198a00ec5be8b7b21fa39d409e905526c649cc761906526cf0fd4943536380c21c047878f2b1d894ca62bb87c6a27744ec70253138c3a417c6175153a2a618742318c2ea2a7454c9b18e0526ce4c4c99481d910ad4ca630e8c2f26c24ca46a353678c3a02d46175153a6c618746178043016a4d848a98ea7087e4ccc84784a7093a06e409f853d003e020c3228067096e133a9b1c61d185e118c6a3861d185e4d8c7588061255a0a7c0ce8eb926ce3b0c0478ebf09a63b142d185e123624d148a987cb1d4e16d42a5869ca6cf18746179365857e4ab29b1c61d185e4d8605a904aa6bf0b2c3f6535d891614029adc4a50a01415e02c9056a6b3016489a535789a613ca9aac2ab08f54d4e22c93528c3b3ac49aa86f50f1a1874753845500b6200476253559a8e18747539013806a1164809535384fe463c351517382c645ca89bc163226d4d4622e8f4ca69b1174434461da69a18747618ec50b464d446a385930e2a1f7c2ec85771d614d4616a8d46a69f01cc0078234a69b18742f78ec2a697152c78d53498aee224a9a3c02f20764104939534588524cba9a1c45723614d062a5843ca67b064c7f6461d9d62016c30e8cc5268202dc7218d47267a1bd4787933fa26a3afa99ec61d198a4d0405b8e43267a3ac402d9121267d4d0630e8cc522530afc7a5461da2523ae4758861d0f2a1bfc81d461d9d624cf48f484af08ba14bc25084cb087a133430e836b1f2144a6894933f9b6241e6029845d20f144a68f58eb10e0a1be422e90e11cea00bc894533d88ae3ac299dc4d309e94ce605b9244a66f0134051533588aa112a999c04f094210fa95ac1cb0a4a134c95a44ab88ba12aa998c04b0151463e8c7878aa65f134c3a0532d88ae2002995c2a301354ca60b08eb11eb6063c6d88e05017e3afc97882d51d894c9e16a92f0a2a7114c7584809817e4bc234bc3e70c960dcc4048696a087031c0ab4663830a060c61343e38c8e198c1f146658c921992817d02f208503b631680ed22a54c96305862ea647129427f53218226077a98fc74b0e12025a98ec7691ed91df630a830e8cc71df4331531b8c220c3298cc359262f189c7b8526b8c2249aa98ac3fd0c2d4c4e6a381cd1d7d))) (q (q (ReplayFast.packedGroup 6 0x1ea493f509586160eb283fc2c1220114160ce8504a0d701042ad8cc5236608d282dc3170499407e090917302c602fc80f4ff58fa616e27e3c09109be42bc8b94de39bc60bd2794d27f0cc23f1a762c2bb06fa066c7fa80a89bc71f343a94b3b82f62cea6b9c0c7032e486a59dc49521452c260ce815a85f7024417d4aff8ab60a942da456b8ad618ac1264ae9881e0bd23d5c1810a4a49fc3d5900895b314a420581fa8c83190456c8177030a378a56cc6411ae635f2569c02121c52abe01d8173155e2b4679c809a955f13640b984f295372a6c0b881891c352a6e70181731d6d2a6654c8189030a362254cce3b0306363a47ece410312397218ac495062a42f247dc17103062f5a43bc4d909a62fe2376d0bd201e42221d2c17f21450bee26f87408293137c0e2814c82730c1c181815c81c738b40b98dda8103020407182b9155e2b5a040c14901c604e4574853701022b64153803b012e1c2438287730f0a0bec2e5854b0872122c27f42fb85f60be43298679074a102457f413981c6020456c82a705f60be401d818901361c243b992a907562bfc3298db081030524071808125122ba209ac5370a050206071814905fe0bf417c803b084e02343768ec515a22b340c6905b018e025c38086e300ae23ec54d80b9026a011409c8877010200ac18c8f2891f7016c571414981c62b4c47d8ad10292071457648fb81c62b4c59d8ad911f62ba43428b090b9523ee0718ad316762b6417c86ed1d8a05fc5688acd032e416c47e88fb06322b5c54c854b0b95416e151929515ad2cee01d8b3a967f088c7f34b098a962a64342803b185e122c21c878b0e164a5459f8fbd23c22c22827c685033e14bc2814ff7818e065c028831901f123f617d82f911f60ee447e4fe78536424414b4fc984aa3f0657b85ca82af00a40ab4b3b854e2cec9818096864b014418c925482930bfc17d803b02ca0c940a445d58baa43ba7dbc62b1ee13e962fe86030ae13e8e31e8113068d3c0e14d928721e53b0e2bb8eb98bce1a4c5494ea78bce1a4c45543e38d560f8a6a3c2b3251d2e6e01e9232971f05a48a04b87807e41fa3bfc4df0efd053e0b5814e96f70ac48d64b77808242525b8c16920d51f9e2f287e696df02347e44b6780663a9a5b0c03f24952d7e017927a938b00c48f149a3938a268a09cc04502712d761fd91d8968b01048634b39884e433a599c03f1f490d461a8931a965b011c94b4b278c224a4258cc2b524ed2c0e05a927c95ef0ee47db480787ce201a408c16f10212b068278436878b0f1498c43cf809e10fa1d3c35d24510bde31383ce82a3007457b40e3874e054415e86850b96152c0718a9916be4a5459982f725122d12071c3a702a20af434285cb0a9600ec213808f05fe0bf403080e28e87114c21b43a78e860e9c5c34aaf8ab22a6601d8ac0874f1d0c01d8427011e0bfc17e80610dc62cb438082cb221e2ce217bc2ff05f6059458c415182a20e9c01d8427011e0bfc17e8aa900b211645574151874e2c9c0a882b915310546581822320ca011c1d38b2702a200ec213808f05fe0bf415380970e021b8c02b82f704a20a049424b03874e2c0a54cca9916bd2d2e82d824e952f114c40042f7a50e088c17b8b33152e0e0c94980cd00552cb604782ff05fa1b9c38880ac96072d7c54c8b26874f2c9c0a8803b084e023c17f82fd00c21b8c37383a70e021c440b08183012e3c4c0558b03055a0b2c0e08f6520ca2cb254cc55900760ab454c8096967341945b04b2796de00ec213808f05fe0bf403084530dce43f438890df16b92c7e0cc9132954f041c0ee41518e8600ec213808f05fe0bec17e8b1f02c205ac0b88b0316e22dcc0e684df02a21cbc39886e70e0e1c4c02c8aa7008a025c884829f05960a5c014912e963f479438087eb011e109c5934b19838647947d181489623064c28141d583aa3f62581cb0316212c5e1f782d696271a142e54b038076109c04782ff05fa0184373871116262c0c86f8b0896272c64155803b084e023c17f82fd012e1c04371806116212c2e2f285d8960700ec5818b190ab60ac498f8b76960700ec5818b0b055a4c7c58f4b038e862c4c01d8685057a172c2a58ac1a21e0a8c54cc7090e963fda28ec4d30a391d0e00e8427011e1d0c2698d4716062e3c231801d0076109c58b808f05fe0bf45bd474396062e3c09d8463008a1bb417b8a991672031c5b38b4b017214f43a1818d1582085c96080f096cf109c047817f164f0e9c0308b88962f015c0308b6696073b1458b8b8f1d8a0074213808f09a62e6c58c8b271606351e8fe852503961c04787879b0e8202bc5d0c5d50a3d2c9e23180b90a7a12042fa8b270a464bd25cdc03b084e168c3d18b958e1649ca5c7c01d0076109c04782ff05fa2e3c02c86e70e22164a5c7caa900c200ec213808f05fe0bf437387111e5600725bfc52323f52dee37387111e552dde1588ff696cf1d0c5a24b3b854e351a58fc03b05fa0be42ac82ad04712b060c681d520860fb41084aaf8dc61bd47f3474381722dea376c17323ce3e8c17f82fb21490e9e17f82fd007646dc8f240e388a61bb200ec3a71582023c17f82fd003a2dfc213803b01c64794761870081c70e9c560801d16fe00ec213808f05fe0bf45c786e70e22038c0e080aa81c7038c58f87431676031c0b081588e87) (ReplayFast.packedGroup 6 0x507e16380a8a83b02fc5c7541b80863c82a0cc1651c21504e0b29412a82f00ec04d87090fa64df2a0ac73903f1504e78682fb0032451a3cbc6531f991d963cb8764a82305ec6645165a7624df400091650f95151e13192b70a8e0942a07c1651c114f9e9f38792a81b122c1e75099a1324cb602d932c8f6f07148b984df0f6d1dd60bc830b055e196c3ba51cb88aa435285ac4550ab215dc13c91cb2169502e3c28b44a687016c9a15409806609e48b3540780b62a5ca02d0990d454e9632c93a4a76f15dc2f0845704f215548e592748eeb4edc3ba85baa807025c38286f925754ace0cf92b2a803134c73d53ff8c4e0c8a9dec03727791f268d985b48e9b16843a687c8a48f00e492353fd8a1e175a9fdc7350f794fe60078800a7c315549f053f7807a05e418580dca7eb0c2c11c53f3807200dc6cc531183060c2c988809a89cb139421947db8fb21f6c3c18791086e4fc600088008f6f1cb43db851ea653156499453ef88d2147a962d2c5003d48d6141855924694fb60b58dfca78705fc9e153d582ca386a9e9d3d3030a4f527becf7d02e206246be5131836244c29f5c16502ee36021a3cb4f16a20d1a9f4c685185e13049f153e78fbe175a9f2c4a5238d4f8e3429388a7c30ac42d185e10f311a0e33e93888ce719cc34153c9a79234840be8d3ea4970c649254af795ee05fc0b28bf694d3268c5348a610b1a269247dc8fb17e205ac5ee524b80a2492a9bdc1a30d0a4dea9c1d3831c0205f46f2539ba31a4b0a92fd25f1b2205f46d64ad3849e2b4c9cd53dfa7be05f40c48e5aa7bf38fc0bf8eb4a49710dc21a854b0916492a9eec13724fd4f6e252923ca56312947bc46eda17a1e1c79b868f092a1bb405f934903824ac406f53d9819a05729ebc1770306346a959c37d25654f560c18eb4a7a736b40c48dc8a7a31e0c9e7c0d708694f362978480a79719142685059a0b23f9a1f4c35700b21fb4055825907d14f260bf81891a352b4601d818915a23c6632e8ff887d303f41f48f18a78f089c14e53c58cba13da9e1c1651c314a0672d81731bc93e5e0e1928095ef3e5c60440f381ea2bdc14d802901e547ee26f81cd23f54f064dc89bf0d6a2652079c02301e54efe0bb817d19e94ef60bb809aa777065c7b252bf88c64afa8efc19f23bd4ee632983aca76f196c20583aca76b041c0a153b386060c1414e53b18b46154c2f08ac0a71f196c9c74f9f9f5a3e7c59953af8ab616d29c5d38b0b754eb632c938ea35746ac2dd4027804e008c041446b88d64eae79b84f4a7530ee414d53a78ca604d29d2c5a30bc616ca9d1c1a526f54e862d185e10b654e7e32d85baa37301648dc539d86324a729cdc3b902b94e66014802301f14e5e299936aa72b060c0c48dcca5eb04dc0d284a525ea4dea94ed29d22014e4e32d81831f854e4601d8fcca71f178c92a538d834a140231cc6370c721b7a8aac55322a94e2e01d91aaa053168c2f08f489a8f06246a34f8f89463e3a465c17f119523360b281c5218d232e32c9028905f2334417847f119518c631886330bad4e260cf85029ae70c646b953238a5e4c8a9abc52526ad4e1e2a58324a70b06c4283538382e2059471f523d836248f29c0c03b0e87154c3a1537f8326056a8fcc49509a647e29bec5a31e754dee29984a50a0d4de60d28506878b04dc29981a50a0e08441e280f4a6ef061432c8fc29e3b115478e40d381a601d29bac27f22cd2e565ca87d4a6e71f5438592dc8dd3114c3745371881e07fa0fec527081e07f22d5c5ab09ba1d02402c1130d33120c25b452b8d3220142954f419e8249ca9b7c13b24fd4db609d84a509a14dae0d585069d0f0a8c743536982ca05ac6c84b8789b22e1a3a7c09109be1d3a3b3c5070916461a08ec11d0ecd48b601a86a304fe48b29b1c5a30e9d4d3e20c85baa693136424a816f09e1104e29f8412a68b0aa4947c09109b24a3a99fc2a90cc216ea98fc6532637122c2835319826e068c18c80f4875f0a7414b82c9075e0eec10b46cd8d9a18ea989c3ef08394c0e31b84cea5eb4c5c07a52c18b464cba957c6530a0d4a76014921aa52f168c3a051758b461d82259c493091a12ca864c035024242f424a817b22e91c7e85e871f21914a46154928f8cc244ca942c3f30c2d49fe25291528d8f17c4294840f0cb21b1a8dbd1b70ded46568ca8230a4fb08942a446778cee13fa93dc40f0d261b0a93bc36d075149562d185b6a49703e4014825481a7034c37152339eba03c2914c11f0dc9479e02b8a96a36f1e0c84b4fa18b4617948db47c78aee154c2f285a3086e2b043e3878905b23e828f1c78923b31f4c2dd50a9812242a28e1c0cb005546de020855b054a2b0285fc00525010c6e11f835b07960c6a258c5530b750a0e02090be82070a0c1408346817b02f4031811b0962040a8d6c107068d4076154901ca2f7088c8bd41318aee2982062c131018a045a8c8d2b714c145ee15a9100a28307148a051558b462b0282dc0470506416a192c2b50649454e18c9240a283059c804513b86160e8a864c169006a048405f90c8a06f0aa481b50e389b2438a899c5a30bca470a3bac7750fa9446e0d982bb223544be09091730e661cbc3a586f9269d444e6f185baa21f005c07250e382d213c286fc4df219f109c8c850c7881e149c0fd50b1818e065c07950afa68a)) (q (ReplayFast.packedGroup 6 0x14f401d8dff25ba025c738829f1d4230ac756803b289a3502750d4551ed537fe3808f0f1a823ab2448cdad23d63ad20d0cd431d5a049c6ff8c2b016a412c0b081a11d6a51947a78e011d4236b20d0cd431d5a37fc61580b5209605840938061034236b48158e3f0396149495a84af230a44fc387871302323fa439f801f1676431c751813d1e9a14ec73a8890a05737fc61580b52096058409391191c023a8605f93271d8106866a18ead1bfe30ac05a904b02c2049c0d092db1c7e38040ec852503961fac42d87390a763a826ffc12720563a8c01a84551bfe38fc13f928ca15b14bc97c4dffa0563a8c22a80611eb636b476090ad1d6a37fc85e50ad816e14f476084810bbe40ac7518fe1009a42d4738502b824e41e46d693331d6a013c030944f1c023af471f812128a53af60c780a29d7701648564eab817e05bc9084ea1a18e04f2737c1611fda4f4c029c053026e12a41944d419e5a3b0265fc08f1e1e1d0400891349617168c5854c2988524a5a5bac2bf0b9515b682c85ca8957168c8c48f1a88f3181c2b64127824e32fc23c80b51a8230a413f84ab1d4200d422c8b75243d12ae0938cbf08f202d46148eab095538f615282348957049c65f8479016a30a46a084ab16eb1bd478794788957049c65f84791a8202d46148059016e38f4890947a88f3049c65f84ab28ea12ac14f84791d4239bc802854b16ea3502759cf1b1f623cb2755c4571d5539be6148127197e3acc815827f024e32fc43685551cdd3ace7558c2904fe12ac81f8ebd256e15dc437447988f212ac14f8eab22ca3af2737cff11cdd36ae24085bf1e9912ae0938cbf09563acc7a592ad1eaa02940538ea118520a24737804b0ab209d422c8dab10da43247d28e3d031e41ca5b9c2b72559049e0938ebc905f103c09e4127824e30a40179470824f049c75e85e9105e3aec155920b0b461f2c7e68f0f00023cac6a0482f9d7a2dcc750882f16e63a8475e84ab1d6638f48fe87011e1e35047968eaaa417168c90552138d3a01242a5843f0b72122ca124127824e3a846a0845f0d3a152c5b98ebb05562dd675e8f1b05aa1f2c9098eaa96e7350435d8e6f1d7a21fe2f482d51e891f7616a90c4824f049c21384ab1d663af44178e3d02fe11e43ee482f88c602e4a2a8d4105aa3aac229887e824f12ac75984ed08c612546d5813b09ce124c246806d16e62dd4a3e8ebb024e11e62298eaa824f194c891854b0a9e049c2fa85c4824f04f42f98655105e1bcc391812703c2103c210847914552ba62f98ae8a8fb12ac75984ed224a3aaaa3dd0791b5551ce81e946d887e15862b090a6a8d3127421f50ab891610f2845c45d079d37fea348780895751b46d584ab1c7a51cc614904d197e00dc75590ab1bfe350475e8f2d21161c3aa3cc5931d7951cea398ebca8ef164c3868078a8eb0afc75d5473a8da36ac0189471a6ea3aaaa37c22320b151b62558e3d26b7069429b935a895751bca368f4f016a30a46a090ab1bfe070c2558ea1006a116413f922a895712aca36546f997e3504a3690ab1bfe12ac750803b28dd51b66a08dab28da32fc01b90ab1bfe51be8968eaaa8db42ac6ff93331d423af47558a4b28d701843888791152d40868108712a66711749995465816a4a92855ceab21563a8422e905f209230a473794091d7942ae29790ab289236ac75594651c7a49a465f8d411d7a01847de870128d31e3454b50ab9d5610a4a328e3d091612946d58d41215651a465f50ab807e3aaca328e3d033a4d846148455024242ac893546982ee114c3ee546583263fb40c994651852350402c8ea10a6e1404a33c48b2159519629b8501026a074c05c8463027e126c240801f096e518e7c584cea8c30124230808289cb154c2d184270f9a1e0c3b084e527411bb601f86ec9d0f0aac743507d804241f280bc2b5202d3b862f785f31dc1517e0c492468ffb4b0c3fe945d8bc215dc2d185d8804b00840128084a8b70fd414d4fa387f63e8aa2cc6a70d5e28f2850c03b214210e2a2bc047050d515605c813f08c6007c12f82d707de0fec80d52d3a5a602b2a29c17b227d514622e940ca89f07348448f0b2309513638887910df21c3c3c18455266a49e40459126a8971294297944983321402a23c3a502fe45843d98001288b1c2c8dd500b8cf2402a88cc18f223147e60c391f881a700c4069544385aa0bc288ac04b222951067878f2aa59f06cc967543f834e4b3aa1ec1ad1eb140de2d185e5206d50ee2f292eca873179480e5073814a008c7f348cb85564b9c38487070fa63cdc8398469119550de017809aa86b066c9644a4b83864612360c1e907c10c461a780d906211af615382a31cd11aee2b390048d5b1ab435d8a3b0d6a2a2235dc6b30d82292a356c6bd0d761ab451f543380a20c6412a4c8b997a31e40b78c8aa863114c8bc43738c960dcaa17c56700aa09428e1c04704a20d6c0819055238506860d09118a85b05cc04a542b82e20a9c04d53718a524dc2a14c531261d110e2458442a20b069409b9104a84f1cb40a5508b82d6422a9b5c68526d5231e0d39282915f0c2c4ba4305857a0c0e18283030535078e45781eb03c62432457c8c703ce22ba8d1d1a32039282e1cc838f1415509623484f4a8473c448f2542186060c1c0af53f5807a4fd28cfd19f0e01242648983931211) (ReplayFast.packedGroup 6 0x32243f08de51bc24d1c5f690051a0a152c7598de68fc334146f387e11bb6438422891791bc11f8616a85e905da322413b803925aa4b4c1778bed001e1d4c802874520e10bb622e8d051bc20bb45f6805b28064f7c9e942eda8064f4c2ef8f4d0a9637849568d050b7e37945b98ddb1bce0b54a2e87d90fc21f343a28759160616ec00382ed073237729e9d3d3280709fc13b8bed16e6376a9e9cf4d1bc24f4c9568d051bce4adc2f4857705aa270c504824327e7097c14393ed865a0b5a9e9cf4d1bc22fb422b93d30bd2379a9efc5df14e6379a9e9c9e5207e26929e1c2bf052d4eae7968de6a707016490f870d1e554c1e2f292d4a60b00e4a0151ad85623f7a422c5e116f5200e401932c906720cc42282e91075421e0f283e086cb0d947c8441f883e4c1c1f6815a9fa70fec843462187f646b21afc04904ba3f4a120c621260908f6104807f24ca08f41208108822b18841af8320821f0454087535381fe04aa8c9c3bf23254cc60d99282a64b00840ac53178d4a179c3498f8714da2a4c2c5858f152a19144e552978a9629a293ac45524e9228e78793588f47168c3d1483182ca070c41845998aee459c45285991145456e29e845d090127168ad929713894be62458ba2a5cb02dc46347e38fc63f7a968c4e318514b1e0179374a55f1a4c293896ea5031e74a2e4a7f805e29fc04b4fa98b06487a645cf091e352c1e0d392d0960302dc9654ac1866e0cd416b93b294ff410478e4a7580c229ce16a92d29267114c560491b834e3d8248cc70914d21f4c24592af0b7523de03480848b2f165c47b891b0b3624ca2cbc91911d6165c47a49198b3a166448c4a6980763ea421c49b1936205940b58b0693632c040bb8b2a93570fbc21149a39ca2506466946478c8e3322496c061152d23e647c8c9d282231ea492cc8d199205bc63d491f9da236dc0c28cca8443011c11048f991f236d40bb8e4691f305fc0c28d8a91db4f0c94043eb93460faa431c8f910c613ac27388ec91f326c44de84e911f123be113829a90c7218c477422185020882323d40f1c8d14ae295817302de321a295cce302d637321f5c92d123e139c49243e58c8e144c1f5852a86eb0f941ba4923a5ca248a4d1c9a309d213ac53a49a394e613b453f489b98b6061c631489999f6060c69f4863935613b44de48599132226c431850f10b1226e2888513113524c60be81711bbd0886110825082eb05d44988f7d030a4fb2498c175191524be74f8cb9114306146d248999142226428c885a91e74b1c53489a30b1616744e14585926224bc479858511e924be2cc892e926323dc499858912614b96972858b0b3a23ca972c8eb0b1a245a963ca6913462a442c789c69f1305740eb4923923623dc2c789309243057c0da41759242248c639817518fd248e0b68f889243060c7be48e7830636d246ec8dd11ce248428c892a91cf144c288892291bb237c46e850f11cd1a3632790650d19475e32791d684c34b9415482ab19710976130825c80ff0d9c932807f258d4a5e228940ca4bb00d48a58b39012a1c1437c87011e1e497292fc1c30fd650523d9d4450f65489e0bd9160a1f719647fc50f9839646e2424cf112269210e01d90f9226920fe2fa81a0907b02dc7ab4837806a43ec7ef4669839645fa21dc23f0cd10c76423831d10821834317431d908e497c423862b08764a5c1ad87c11ee20c74317425d84ba00aa18ec8370c16212418e83cd10760b6c41a443b848a20cc91388470b3a163441e88430a8a20fc21d8f5f0b7a4c94424483f907e211a94bc62b1066211c2ce858d107a210c2a28571087620fe307883ea44f211c42292270b3220ca913d227108d497e9358838a44f161473a8842a40300ec0c49150a32b097c16b46ed82de1bb211dc0330ea61d543a286f9232908ce0198072800f08ec0038232a3e309dc13f8c188ae717f42b951b7a7561f428b7d16f1c621564725516f8aa615547144ea1835a3a828b2c33b065a0a12890c2bf237d446602c9103806a4d4a86ac7cf1e3543260ca8fea80eb0fa403a508d805e423490050b582ca1fac38092509f0707140b28f8324a13c2e87a8f0b24994176024905ca103115c86a504b8f06415a815c0bf02da037a80fc13f22053e8e22c90c89d83023426990809d6b203c8f893489d5b12547024ea38052057a099c01f010a01a40994ea1858e4cc2738d42d02e6498a4f8d1b7243d19a61ad93168ccf097c7d145f98cce17e4334465187fa19424f5c3e51ed91b263648f8693d30e0c14e46b58d621ad44e34951929227a44a5851913e125264f589490a1e25424f5c5110a2627aa737c121224d38fe13f8277182538060bf81771b5137fe35894588d830d4c3604dad88a645921e2c4a5078902f60e380bc9a8700c480f4619818e45ba188c61906210dce1f383729a8300ec9f940c580ce03125aec10716b9330622e90488343350c0d08ead08a245e47604c2b88b22ce2448c70123c906866a181a11982049c6158e3f039636b46ff88910e023c3c6a04891912247947514dffa4be4f7ca259382912341e482488909b5b39c46d6870f0e064b726d6ce3f039635068c28eac9857049c6608c2b1d4635049138ead00c236b43878f2b1d8136b683c8dad006e1c0c396809b21ea39bc7004d4198563a8c83c8dad20923ad46ff91ea9857)))) (q (q (q (ReplayFast.packedGroup 6 0x85c24083f1026a4c84a3146099e1e168c3a080111e5515260bb816b0aba035c0c180d102c2152447d928917f5152629b80b90a92068409f8463042e120420b85f68a9302e429b8501026a1894342866f16622cbc09f84630936007c24080270c12098c2de8548952309dc99440d782ee05ac2ae818302c22a4406b8d090d02344c9a38d0c965b15dc9f3932c8d031a1409a40d782d6060c5488b2d19821a046fc8b4f01ae51dc701468182d600dc0bb855d15222cb4660928900b209fc5a8845926aa01dc5a086f514fe3c3c34080ac96a3381c9a38e0c969f016490c46738a06140424d867296834a2470a4b2d9522058459684a11ef12cb60b0818302d605dc2ae8a91165a2d046fc82a304ea383c96a93070bbe38345a4c2bd25fd2d060b0818302d605dc2ae8a9121b22cb66f48fed1bd6016459691191be52cb63429467272d2cae342867d0bed2ca68318078952305ac0c28e11258e386a545c2a320e12a269398f111e5524e65448a8b0d7228fa494c331065a07721b4c36706d2133a488c1ad2591217e2bb92b71521212e22990fc908f00d48cc4845a2ca3dfa420c27500664e0a41dcb191bcd0a2e19d832d051520e61f881dc87770eec2e547e19fd2471427947198bc61b2e32c934f21f51a0614f87188c83168c7e3456189164d0224fc5a3108911161558f1b0f961f54787870b1e560004939437b8332390c30c81dc86930a9413a9306868f41642e4431d832a4452142c25f05090a56907924c822f097c9f6828a820b019c14f8ca5022e4ab46068d25052a36440188104852b045c83c8e4b255a303401a8d25020b09fc082921e850349340e684df017e0956a13870e822f4ab460684571ca9041602c86f51e1e3cac73240f9852e0a64114837f214d0316408900f1665019e15182ab054e019c0d08e31018a03e4082832526d2364408b90051c95045e8f287011e1a405c1b6880f09be398207cc0670556045a062c2ab00ce0a9c0d082a31c62038c5a78b51018a392c02a856901f2045e6068e55005e4dd473240f988be51a2062c03b0a960aac03382a703420a8c7188223053e045c07c848b08721e2c37f901716323dac1bd855d26d201448bd826f018a416c6068f1d1ca9031612f8b4f16a23f4c1a3828b021e031207cc29f0556019c15381a1054638c407c81059632157207cc11702c2088c0a2936911da014418c915301f204141bd829507de0f4a082d17b06ce04141a3825f1ed5045e01d854b23ca1c0438287850872122c08b8d911fee157473087eb1a49045e2a5803b23ca1c143c284390916404472d852f0a02088c27f8109877e0a6a071c37f202d019e14f80e3054e0a8c03381091ed6159c71b8b191c9215747228d1d03b2393479e81cd0bd215dc42f847712e104267148d191c6638ac16a92c71e263004387905f20f21c0c71691eb1b0d019e14f80e3054e0a8c12a828100ce2c6471c8d1b22f23902033c2230a96448c2ae817302d60424033867b1b61042671d905926463622033c54b224615740b992871ed60fd42af822302c210bc181837f063a01448bd831904be0d249218b490ac24a4c081831301923f4c084810f00ce045a1a4c3d906c226aa18ec1610c824bfc34284730a050a0614f82a3054e09547198e2b22f2346212ac25508a638aa12ac45108a611646038f6b250e0fd41118303008e38e45a3831320aa0b5c0158281165a00941dc93aa845f117487040e3853e172c11782a3053e0a9c3f08b290cf638d434086710ca638b418183491b0e47842ae80e309b2095414d836d063a1364002802d007642947148f0d088a1ea47f742559682008c114860904aa427c01d8e29093e11121a4c67b1c6a194c01b8185012a1c1c79b8ff91c5d0c7684f82558a4638ba117c29f05460a9c3f08b2901263dac1118325250e4a543208de7036e2cac127825504be011c5f6867b0766436c3658f8b05160d24117847f063a20e448889150d5e243241cc83912721adc49448398d621afc495431d9822393c72f8c2b1b2908be420883b108e20e4425822f0d621d743f9831c97db097c93883d896570a7c15182a70fc22ca494a8fc1250d2ca671385cb1686088c82c8b291c6e38ec595825500a2011c6c48c2b18052cae2e392870c9e17d47bd4b299ed64a1c1fa822306060154a17825506b6097c8e1828a8fc30c0c2e58b131c4e2d0c111928720b20e043f08c03008e470c12a47e19c824b1c71c455d85da0a7c2ae8bed1652379415587e096532ca46ed82ed053e379c7c28d0505da0a7c5948ddb1bce377c5958c89054e37747ae870f20ca0b2c7898de09ebb00ec381878323ca10dc0b0854b24962c4c3204b2b85da0a7c2ae92ad17d92ca62ae8bed05da0a7c15187e1a55a32222aec55d1bbe00d422c827f0fc234122b0d28706fe088c832832522020c642a5929304be448c0648f5d02c2486a2aec2ed16562ca42ae8de505560a941548c891bb637747e485608fc31f846f0456188ba3d342b083ce9f930dfc80c455d85da0a7c6f38ddb054632247a5804f1f9215749d5c4770b9115762ae82ed053e379c6ed82a319120a846ee8b2b165219c4853908a9f93110423e85c69bcf4a1c111856700aa3f22176cde71a0a37841769178a0e317a413f92d49d670b5434985dc85db0bb47c247e1a43e1c349d542ed85da) (ReplayFast.packedGroup 6 0x9765208f471485092619d857c847f0f3c7a6848b0a964d3c27a423d8bca0aac53982d500023d02102c461009210fc24e869d22da080e1c18ea313d108064248fbc82670124230813283af0fc4101841a8317088c15a8312825b2a640948c75030e3282094c1291c020da465e41299532326a07ec6d306c903be876851e81d729bc51981d7142603f41ae812913ce03bc1c3918114be062c538839f123a03ac18d812c83170d741c3918114be0f04096c595135103be09489e703ae284c07e835d14de03bc1e083cd10c626a2077c12913ce29bc0eb8a1301de1fcc3da8a3314ba1afc53886db0c1604f41da83cb144624742758664825303f453781d7142603bc3fc86f10fe61ed439b87f10ed228cc52e86bf06aa04a40968a710db604f40c5891d076e288c1ee8f6c831707cc27585f905c60aac2d889a903160fdc52f412d82520d7418082f7123a07cc843841112c60f7c1ee82e3140a288c4d4889708460ee41028b4282530e741cd8a7105ee247207eca3301fa26a409482e313cd04a609480fd135228cc53781d714260d641748a0514da0a3c511838f14e217041c38359140a225c1478a23071a247404f82c904921b62094c0fd1352297451988cf03ea29bc0eb8a1301de1fe437886bf06aa10441ef83dd05c6191450240fd94ba28cc46781f514de075c50980ef0ff21bc43fb86ef06021afc1aa835b025a08fc4f380fd08221b041ef8963140a199c26740fd86aa0e1c1ce838b14e2258c31380fd02520c7a096c1d714260d6c52e8a33119e07d453780ef0ff21bc43fb86ef0d7e0d5409683871ee218b4268412d88220c9c1ef812d140a01b414240ef9466297435f83550c1e2944317860d14be08044d4930d06b6091407480ef045b0974143420186aa18bc3068a5f0b1a299c79e82dd1409075e5378a5d14661afc9358a6f1466297418888cf047a184435f83550fe61fe43ae86f1061a0c3c06881d7123a07cc843841112c60f7c1ee8a051446225c083820524ca26a4116862083af29bc1aa8611047a1fcc3ae830f01a21fe43788311119e1afc0eb81e103da225c4b1926713520b745ae8a0483af0f84208896307b60f7410081071446054c0eb4311847a184435f835524d607d43f987f70ff21d7437786f1061a0c9c115812d00da09d414489a8847b1afc1c38395072e0e641c489e7123a29c4511828f0c9e281493587f30eba0b741708897135229b404f85c1059208ac59380d1047a233c1888a5109fa15ba1c5c39d071629c21fbc0d126190e2e1c5839b144624740a983f723250f061e6843a86b30b6416e89e714660f041ac8863a3021b662ca8a5e8c8b288c310c28f13cd0fb62a98e4e85db0fb4176461f8c3e0d92276c5231b0a035c64b441d9afa035c64842ed869e1df20a3c14703ce0bb2209cf9501ae32740b18c8c87db4c743ad43af94ae26842c48a5486d305ec0c08c78851b00e41568096842f4bcc28f42158a524f12107c5f50b8d04fe2c982d522bd04462298cd48207101c0be92f6816704fc05c853d08c60d8400f8103051a2b0420990550106011c059802728aa0ebc05c813f08c6007c29e8103051a120410a83611582104c82a8083008e0a1c1a09461041e17d4276841d096e0f1c1e486010c0e15c42e5410388c602e409f801f0a7a085c1b4848109da04442fa8ac1004e0d84a2a83ed020504461a094570221040e013801f0206415405983ae842f044c10b8601096d085e231853d0172191431084810db2044c05c813f0a7a085c231802728aa453c23180b9027e009ca2a81df07db0fb414e462188c614f4089813f0c411916089853d08c602e409f801f0c8a188634c84d0882714f419d8335067e0cf420984ed096e180424193ca89db13347d784ce87db0fb41fb901a86c318f498140c98192177c06b8bd706c24d6c5fb818917e213b45fd8bfd17820b547a28bef00a20c641618ffb0aa3045c83240c98c422fcc06b8bd706c24d6c5fb818917e2218c5ff80c917f60aac01d85510a96156c1928bee8193218c5ff816101ae2f5c1b0935b17ee06245f889c901922fbc15182bd17de0a242f983d8819319c45518aa100a20c641619065064a3fec949825f019248ca4e4c0d717ae0d849ad8bf703122fc44e482c30b9127264318bff01ae2f5c1b0935b17de2fdc14485f304ee2724275853d1371218e3108bf302c2035c5eb836126b62fdc0c48bf10a8213b45fd867b15ee2fbc1448559054609dc534848b10c52bde33d831905864a62276c0d717ae0d849ad8bf7055618845f985ef0aa600ec9398a690e1213b48ec462181ae41e45eb4551972a1542211c25f0c410f6613b897e87af156c9b985ba86c700ec939436181ae2f5c0b0855d15ee05f45f88b2f06322cdc5fd868505860f641eb83ed25fe17d4211836106c64a7259bd38720f22fcc01d927305561c243e98f1b17f92cd61618b12965f2f5c5f8907917e62fbc2ac907917e62cbc5fd82b11ef22cc62458a68965f1a14252852f0a0d152625093968a7314e4987441589164a5a06bc0d702ee05ac2ae818501a2024c0b0854902ea2fdc05c8b37166a04fc231853d003e083c10b848104de100420a83f10bbe415404180471bde0a8c81992dc8a93035c0bb816b0aba00dc0b08549165e2fd45e092730fba2ff2597c0b90a6e04fc231901f003e)) (q (ReplayFast.packedGroup 6 0x159c06a867b025a011c61980fd048e170c2388e9f026309fc1538864825b03f4228854b2246152c01680fd08a210dc3c08f0f0b8603ec06a867b00a2011c33180ff9ed60b2c3f6889881ab03f422880fb00a2011c01686530a9603fc09680d5026210dc04087810f0e1e2c3c18f0f0f1a3cdc38586ff041609248f28161040206140bf82db243e449c82b8b0507d108060b0825d00b64cb477a8d631b96080482b8e5c84bb05846df8d5502ee415c728424985d209240c28ff9179e30fc4968c508493312c5e692c31879082e23880fc826303fc09680d501fa03ec06d8051008e013401685670b7a194c2288471256e04c4187830d0416058447c891f20ae3b0c3818ed523d636ea105c2491d863b54269820a826330d461c8ec3186103562de8567025a036c02680d519964adc6678ec3198d035609680fd08a203ec06d804d005a16f4329854b256e097406a813084bb33746708ec319a504c621b87810f0e1e3479b8ff9026103568c68051008e013406a8ba704ba31f206ac12d01fa11440288047009a00b43298495030e0a145db80d5024d0a16269852309dd04b607e845101f60144026802d0ace194c2a5812d19a2321c671849519d2134c08884ef0a56061c2768b19027904b607e80fb00a2011c026802d0ace152c0968451224614ac9ca813d050a2c6420e4285a0222c646c2412d9b7a3b5c61d8185012a1c043c68ecf265a3b8a089c0d71f3236d207fc46d01fb16f412380fd02261b4407f88f2825304b4094817d030205e463f41138226011c2af85bd050a11642298c3f0c4615ec622931718850a1608980470abe159c31185bd0af60a1422b8c3b186a4c5c61c42859d92188c2bd8ecf262e3b3212ed32d190903fe832855f23b903f607f80fb01b6011c123802d0ace170c2de86230a964adc47980fd04ba30cc76a8ec7265a15dc22b8d4b1da21e5453383af0e2e144c3fa425d84ba2f3461e8c4b08a64e6a12ec45904b903fe06d8051008e01342b385bd01fe0a1426982f718f62f7c95b808d1b6636ec2148457265a15dc3c78a6114ce173c3b042f781fe014402382470b86188c2de92b711e603f412e845308b22f82174cbe1177e4b0c5f442db99f24cb4680428580a2011c01685670a9636dc6e08be51ba2114c84c843684933b6c2bb908c8263335467392c318d503fe07f81138c46091c2e185bd256e23cc07e825c822347dc59940ff80a2188c2b380fb022612b424180db0496091c02685c30b7a152c95b88f302620bdc26380fd05d204442c78a93143a290c53d88d3069a1adc28780ff00e207d439441119396270c4d984470a1e3b248088110822703ec1258051048e01342e186230b7a120495b88f3049204c416d82f7050a13a408942f785ee2a042c789b885ef166c2c389b685b70b6c2cd858713590b6e53b858f135d0a161748285135e13a416d42e98b36161c173899685b70a1447a898d01b222fc1b582090c3619ec0df42858b1e0b8c5214249875e0924274811304bb09744f289a505c628ba12ec2850b120b944f14249949a267c2c48a4e8417148c84f4113822603f42688597041606fa089c67b07920d942cb40fb8b7a092412380fb256e23ca07dc113049219bc33c824b00a2011c123804d005a157c2b385c30c4616f42a586370c360cac19790d71f1e15f433c861b065e0d9434280fb0262097409e812705b64c5c2298eae84bb0ba42cd858f143a0e5412e42e985d2161c4cc839513190ba64cb8395131504c6098897f0b0e25f2098c59b0b1e27ca07dc6850cf20d9430d832f065a03ec16d82f702620a9c16b89cc82630a1415382dd13b103ee33c861b06d6133425781612246424c17480fb262e179c0988cd481f731c466d8bbd01f64cd2089c6850046170c82c80210a66170c27d8f6b02ba0fd40ac84f9062607740898488862713ec33785c3027205740ac92931ed60fd41a281dc862318dc26542f7999e334498b8cca85b704f409393171d490a1e153813c849311c42e183030cde0084832824909f212f42448287252509262b380470abe41948ee82cb0042152c2de85c3009a0144181824908a219bc33c80db048e00b414392931f1e435c2448161095e0b6c17b9123061f3b3c7648ea71d990bde16582f70f1e1e543c18717086e0c343f68c3518763b0c61c430d9a9a354c7618d5085ef43fc8f4844b17a50b6e16d82e9990a2eec6738cd918de016422587950dfe1c5c73780b1194e07348e08c9485b70b6c66d8cd50bce1a4c75c89cb0b1a2a5216dc57721fe1e5437f871705b6179c549885f0d5e2a0216dcbbd190e33a463892251cde073465491c1192d0a1e19f834305ad09263378637040f130c94984bf0911036e123855f0b7a036a06ac5f301a9036e3268051009a00843648f8723921a841fc867b0cf2057c12481bd02ea161206ac6710b8616f497f824704fe25fc125804d0456188c4d280d5040e0f244cc82db01b647544c34207870e263447a828713320ecc1b28991138e0d443ad8769040e272c1f9863a840f192c40386af06ea3dcc4dc820712850a1e4bf840105b60f4c4c383f50d3e036e20089cb0d6a1adc26493c081ab16f413f8247134a170c125898d0ace188c06a89af01b623d41df8f0281ab130c26284c1138e22fc4dc80d50d7e23d41e48998850b26944bc82e71325) (ReplayFast.packedGroup 6 0x158e191862d0ac63ee229fc30b01fe0f3429f870488031564200460b857a182a1e0c27705420c2c1e04307860e03924d6c187081219747fc91f50c41162603085889353251c04f8854933f3cbc1c54999858e4bfa1bac1cb06e910562e2841509fd1956294865509e5265e15390d0932709cc16e87210c930e8c1d6876b0c920de24c8c49109321eea4c6c19101f9261e01b8177216e44d22c4c1c30b1125f62298b3892c74104a1b492f85860c64822492586120eb211dc23b0ad503ee29280fa923f09fc13b8bac923b031c015490b80f61d143774909881e219a2b5c5f30ad5241624a845323ee42f247ccbc505422f1a479c035231e10da469cbdd03122f8a467c1730191191e2a594328afb04dc6b94461a18a3ef2122cf5f2731068e18c81a3243503d60b0813b01ea091474f8b1f1bf1091609d936f1ae6191a07ac46109523f2c07a8fb9048a021a133c2670af922c60bf81771b9503d6254813b01e9226e0bf817d1d6d22660b091e4912f088c015427d84fa103417a48638d82172c1fa867f05ae46541978b4a84430ae483292870442447242fd2030f1d1a5616986950bb9212615e928a907731a482f8c648f6b33843da8cce80a736840298df490671294a2486d0905f008c21f425584aa4612403c1ab0ce51fe61c982388fef0c2c0c180e08fe7035c3cc47f1854e02623e4c661284a2dba3dad05f17751e560c48f188f0f102484a44c984fe13223b4c2a50552304a3aecd2d217a33ca39bc2cb1ff91ca697f83468de330542aa8c368ddf00f40c382a106160c1c150830b20e918ae19184a70c56496230ec61d03710eee1df83ba8dc7088c1a3459980c2166236cc65307551b4e7f58d348da30f147d992f48adb0afc791856c8d9b065488b42539a02065468a40ed9fa203b412946c1857a2c4a35ac4210c5e28aa350c30b14191a7e7628d2a8d1b0aec0d04291807a0a841484667802e4fd2332cbc11d8a2f1a326c6611fc518ce31986350891192e1be81268c8b3b146cb463d855e0a460bc82908c77048487c46399e5a0b548d140878042021a10ac181042918be203882e871b44f41c6462185420c2c32e83ac8c370db489d4611812246a2307c54b088918360b6855c8c170dfc14d45f99f9a4b4438045cf82e615722dfc30b1209166e95092c48b33483c866401b8036119c3e482348b2f125427845958cc208fa2c6c3fb1f3a0b5a2c4d0831f75161e13b907a8b0b0104548456f9e464f0a140c16d0501082e019820a8ad7102417a45518312411a17fc18d20850bf617e82ff0dc514fe38e910e8a73417c6a641ed839a05cc89541e980ce48fa0f1c1e303da07a40f288b08a5713643eb44ef835e04348df44ed85763d2a148c30b221e4fd20acc54b26a104fe01a8438821b031c02581590c320774148810c81cf168c2f2813e81c3039c00280e084db01845c780052259099e133826d005513a601b80d70135132e2a590ab09e9132613b8c1e898b059485d8a4a89830df414e415786fa06440ab829c897f0a5c7b590f2897b06cca14432782fe0c9a188c63d062112b62f785e91ded122676281d888db0cc480a444b8336507a21dc2d5084700ec88543d1a30e3d4c57f410987a2042220ec2a90209100601d915087ff097c58b43f784be459416b43cd807a0f321dcc2b307710fce0d5853887e3035c7be43e9858620ea1f0c2b91bcd0f6e1f986cc87a700c489743cd855a4c421e0c04124690ee601b9392876b00dc9bb43af9b563d2a1cdc42922e90e5e152906a871b060456c438b85422e6a1bac1cd0ab90dae2df8243084909462b5825086d302dc7f04113822624921b2c3cd27510d6e1ff863a86b310242078e3686ab0cbc7a843518d7a32e41508caa869b1544144433f8aee333a195c1731bf10c9e0e5912a863f0aa409e431b80c2210a189c02f1f690c3e1b68148861b18b41914307802e08c217bc27f27050ba6788859285b73c447ef40a3834e028a142c6f9110d0976159866101363ce427a424980760a9c8428096848f003c8ac420b84f211644f8420786623eaa098c90907120e6448540ff8306491a07ec37d057a47b207dc061039602ac06dd13d2011033618380cd2525035607e84710b7a170c07d80fd06060354335867b01b60144123804d004203fc098853f025206fc41941318dbe18e410340ff81fe035407e845101f60144023804d005a157c2b385bd0ca6152c369857b02620584096820b199e32146378bbb092a3aea105c20b17621664663420b886e1e043c3878d1e6e082c26984f5092a2e9c9968c7c84172edc0bad32d19a904c62af80fd01aa159c023857b0da616f42e180fb08a203fc33d8051048e013401680210b0a05d40ac81c11ed60b2c096889b02621c3c38887830f22082c9618ccf217a3212105cc7d217a331a098d225016201645d9412d976a334c9ba8ce081ff04b407f80d50cf603f422880fb00a2091c02685670b86082c098892f1a76080613f914a825b03fc06a867b008e159c2e185bd1846082c153887d0bd230e207fc0ff01fa114459c854b01fa1144891854b005a03f422884370f023c3c31180fb01fe035433d8051008e01340108161031205d45ee815d0d1a4d7c67a40ff81aa19ec07e845101f60144023802d0ace170c2a5812d1b6a2f8c21b87811e1e03fc891412d81f6))) (q (q (ReplayFast.packedGroup 6 0x182c1bf80f9044e2c5c1ea4f3d813e172228bcbcf1a8e2f9218ccf0f0a2d093e5e382d5185909161378fe4844b0b0483f81ad06320894122824e9e5f0a247df4a43854a290a78ec9310fdd15b67d2856c9c7b38f45db4b4b84460ae436085cb0cfe2d2a78bcbad05422eba782c27f1e09297652e90f09e0b00c49c14ed7997a0a846574ecf9fd6307a75cc19d264a45f244bc057112d2e5692881c317293ace7628bf69c7b2e9c5d78ba91c7a485a597c409165d3a9e98583249ceb156c3ba4e6fa2ba414a064c1710191397e15793ae9c7b23ec5d4816d174d389e0308c3c866f0a942ad8336829702fc0e6814b27f647ea700c9c51c3537fe01980311b3137a61848fe48623128418891d322d914ae381872d217e46ea10ec37504390e460e1852a846f08dc1c890a49bcf09bc9ce4cbf89a632fa6f2c2bd10920df414d8029044e2e1e16b83fb02bd2cce6628fb122fd253605f803f09b205a43d78b33170e07ac7b4411b82364eea470c553084a2534470809f10b925362128553129937862f2903705aa1f543ac901c9bbf19842ad91871bbe1e242348ff49bbf47dc8c340db8302149406d46398bca18e26eec2770aaa444a06dc1cb01b619a2589cb131aa9376e7a58dbd853e08fa6d5c555071536560d08d479262186229fc0370a7d341615382ab034132462ad939e81bb0c2c0c180dc99130aac5344c2b80520d925f6d0231a7d2c4e77392730e121f7c5898ee697370aac4988096972b3c448bf4b5d9ea64cfa5a8c2a9061609dc2aa8a428d6f1adc8844b4f8a9642825a1c54b15411616229858496830a9c8188098966f064c86b4b2f854e00dc0c18f3e964f0af488f415b8766056a4f5d06509eb4d9c135434f89b202fc844881109ea037c07289eb069e1dac39291da9627160c7744273880a09cc175493192621c221cfc2d50bca0a9c38787150f9a1d5c905839f05e12c1626c84d31c252bfe01c932a95b30184551c5e9054609dc53948e79aa23b6c6dd877f1c1d228645088e71d3d22860c488a086570cac74f81711c110cae0c4832a954323f486e4a99854610ea54ad19f01312a4e8068f168b2316442dc4a918f520e92543c5e11a8d2a0e22b91e89233246491f4a77851225fa471c51311c524c63ef85828c330aac8d343a381320dc40b289311bf10dc664e89311c6d0dbe26f81cd145508765e181c51781048e1ba80aa823718645538d72808302fc0b1855b06164fd49fb83a304360874091811b06e20dbc02086e487a3168c1e84337a3c6461a035c339066e01ac7e24a718a9644324f3c4d113ce133a514c4271452164a537c163242129b62138a290cd129863268419267d279e241810e8a2f145c30449c18bde27023f3c02f13cd145e3f3851722fd297e2aa8bc494bb0cbc16b4a5b9b8a031c70b4a5984ee155471e4a518aaa3c6a527cf05071518063c6844e8887062422144798c0211e24fbc9ed129e144c4fb43d3854a0f4a4e0c55513811eae0e587aa91ef01844c3412f89a605fc292812e89833d1c73a88f6843308642604a4d8e1e01ec3a282908a7f060c29f451da5e614723e4cc290e023eb21f1c02907c5110e99f87c90a96110a522c2ab04ee473a521d33f2366001a51dce850616370251ac66727ed28c629893da8bb319f41e386e08b0717942d182d5088a08f42c185d8945745fc514c7170f45287e01d82ab235528667448eaf061637124b6ca1912da321250cc0d719c205bc64a4a0f81b228d2505c8cd1f024942504c03b240927be210862f14710106020830b017e264407249c9950a4a1451c4833a41a3f7a3cac53310651a9e32e86a68d7f0fe498a8298851b0a3479c87948d6f4bcc8fd46ad950a25a428c8a78873b1ab41ce89c90d7e1adc54a49c9873a1ab452486af148906460c893d892db372c0b98d8292d70ae42e449398aee282247ed065110b4d9c8ca46558c2e1a6c19685fd1f21121e243888501ae36fa26bc4d70ca9234e15189c88b1305a42c447e989b21fa2331c66311a51b8e15c86e29137226c47e43e380420f8a483c55f24f924061d991d68c6b12949c24609811e182207cd3b301f112ce31a84b28777010491b4103854e040a1c9c3bb204d0bb61c982ec86bf02dc97e406980d20d7a44fc5eb1d651e8e04787a2910b121c0b980d71af51a9e0c4909e890f334c63e816f191d0f8e243810e81d703ac1f18dff14610f8e52e8a5b0d4e2962087c10f096d0d2e1a583e28d631ac46a68e490386382a358c3751a3a071468546ab92de25b4353896a8743116441b438f910a22241c7889e826304c44808907071e240a1cac395127237fc54386ab14750e561ca813c8713282c50f838914510e763568f6715061ac451c439593de0e7450c839514790e761d0839d141d27be4e989ef0732276a39dc5590e751c3602c921f0e1a02b2511c12100b2514a4f9c9f31329287602581950151284e22c921e941b060c8614a05a4c650aa4f9c9bd0d5626fa4f8c2a7024d279e02c8326933f09dc57447e982d2070c292873922811cee4cf8b328e731cec39c872d1e1e1fa21abc09f11b504ae1ab812a93cb19d425f49d983964bb23d7cb330f5e165a4e6c2a715a1044624a811093930a9c6cb49c785460a9c69549b785460a9c73649b385460a9c73543078616060c18349af8716049a2a4c6850a91) (ReplayFast.packedGroup 6 0x268e049817f134501de13f8076a173116461e45cf82fe173a85bce8308aa3062855c161091642824bdc86d12f6027c47850a588ae48aa1abc4210c5e0d5a6eec4070cc2377284cc03500da1164911928c9faf109c7eb4a7fa232335a445c2bf1e063cc241bc527081e2562361c45317e918ce0c28200842f149410b4519806a421a17ecc3f0fd62fd216ec03100b24b5a13dc6f91115087e13f8ebb2296122c8e080d68203115401a80590f121e043c587a11e1e1e3437f87f5015a4cd490f85110a320b7c16e86c281a700d493987050df21c043c68f0f055601640478423230a4cd416882cd020200d421382fd0f1a0aac22a90d314fe20dc910863301a609ec10f509583524cda0fec12103964d6489e81fca11b115401a80bf249a07342cc870f27a246e2258c455006a01649348f470916194c21a87890f021e2c3e98f0f0dfe02b490f82d90961421e22c863aa10b061c0b78bf1160e157212ac0bf02c6070c12a491388421a2c489408ba56a44fc04591608d97154c3654e3b9b5638ea841c207107141fe0598c74a0f70764470435786ae251a83ac0bf02c61662835c1cb218d18360bc860c9f87154c8504de78aa625322c5c83d062d090e121858a8de30a2421286f117e62f7c13b921c86b702dc0c780a71d7a008429b835a8aa319841598fab1f861c1c2348f370aa122662f686ca80ef22643c5803500b201dc8a586f702c21c0c8358fde91331c2c44c8de6a0d70a7c9258d049bcf00d438586ff1fbe487c893829f1bce3412811c06721a13e4e01787ef04fe410490f4591805e19842c88b6e916b496c85c48ad9c3644b47744571a0463e4a2a2c6230a8a15c23f3c1e3115a22d446d433998861f9c774433586720cd40ee9420a0c73bb4a238ee8a0b71c7489b505799d6338466187ab19cd4156245905ca0a333848198a951dd1411e823816902fe3252823d3d519c13e261fd8f8906820b5a700ce01189541160bd81631c3540ce77b82ab19c122d608c81f5116940ae0e181cb1c3d408e0bb81631929407e0d692cc9bbb17bc6ee48b5916a25640f788dea0372c0c0dc5019883245da80bc033006231da80ace1f1dda3144017912ca01f3e1472249398bd224e2126d28720ca088c1268a5c9b2b36246ca8c9aa01b362c64e80370fed18760219361016a187254cce11153237ba7fcd45b04d53e9e4db843a9a8336e4222893117360aac11e854b005a350404c826f02fa3f446d24ee79606068228ec1cb0a3a19a218cc79d0631231e0d79360912b3b4ca1c8e9e90e70b5403387e290df4cb4773459d99160262260d00508be0124260905d0b1621a444a88928b17167400f886f098e162c43945698ad240f2450c6110e1e44e2089c093114237940894317816e231c15f8f231e96029c14b829b031e516c2b6902684cb00ec8328aa10596152c7d387ec81d3069402882b9250e4194111911f07ea3fec16b831706820d0c134850101d209927fbc2a7286d28365ef8c31184600dc79682a71419297615c928720ca088c88f83f514b93fd615490709c87390c01b8bde9d6b0db480b4dffa06e19848db4de78232379a1a7c16f069d096616c825880830abc020411b832e046a6eec2a51bb927be0f089ee860f0ab4183410d832a04323e3c4530f8d2d462f78b5084e70a841394b3f89b23ad2310c4090c411f6e2938ff48cef114c3ed45318a6219da4c9c2b9167d1b6e01a8dfe84b309644c943958db60e52183c037060d08169d982048c43061c3104ff58bd649ea7f7c5e90b093fb66a38db29fc73e1c27f4fd381ae02527e5cad91c8904c609481309f9321046024fc19736396a7dfcb9b181915fe2fa801b950215fc50340098bd209dc04782a50aaa12ac004801a9e3b47c42568f1d00723eec15192d49f772e6c6244f1d9d1a3c7460c4fb99fbe3eb45ed476d8b4600cc04785550bc209e42dc801b23110de63b683789f6b2e6c6204e43973630da3fbcb9b1c95199e0e08e4306e9145e93987090e021f7c18c851681bb0ab407f87090e0a1d2c38e87f70ac2199c06e4fb39736367a7d8cb9b1839037601c80dc941b28343874faf8b7a120236fc4c70dbd3eae159809a9f4b101c15082ea8c5b0484313c03300b209d487345058646189c31685049f3b17a42d182a91e913e6601a8f9588b20bda341c5350d051ad60f086b49f0b0b547c0cf2d22ba5172649c1cb19253df62d190511e760004a2087ca84a3088c1284c938386324a7bdc5e117711d4e13b85e9054a1d4c0008a728ea709dc16a85e9054a1d4a51ac07b0e8a28d27bccc051c960d2471443599c9e17ac1ac48a5883a4e3a1acc2d5180a393c71b859306b2107497543d18bca0f421adc15d077a3d1a09ac537026a0d6c1ed82128e4f02fc0b6902b22221c9a2cec45104de16742c7801f098e2292449d00508be4adc4494f738cf236c27b8cc0325c230027afc5531ee11d4e53982ef001e3d7c3a94f718d461e243e993a727413db67ab85e90b0a506c60048fda09a3f840268c1c8ffb0b543fe47db8aa61f6a1dbc8fd22f509361db888504993da674e904f1c0d3d9e1ba855d09be28aa6efc2af092a061c6ef4f5f8e8a29624a6c49512993d761548c629ea30a941548e729e8f06742814f41855231e22d9c5b3263e10e279fcecd00c2354233bc4a30ced32461578c9087ab)) (q (ReplayFast.packedGroup 6 0x17430c82ab0e023c3c3fa81c126fe0fe40ea88dd12a2060c1de8ea501a63aba0eac49b096d064602e8f0b0a7a035c0ea850109fe06ac3298e03054e086438487010ee63c3c3f682cb0322471c8328e250f0e37d20eac05d0916128475d8e0e832304e40e8805d0322385c7858eec832318643808f0f055603440698f130322128447341918596034404988e7198210fc1648023052d04e629e805d027201747118f0b1df504e68e0933d09163aec76f408980ba016401b8a891e560b5438787030f06064409c824f1fbe06ac29e805d006e0a7c15182590112479422a80d7162247040ea848b0872152c7438ad3232a4aca12cc25900ba39f458c8e0d1e163b6212cc05d267a33047488f0b1be5093e09c805d00b23cac38787030a7a00dc9f18fd28273017402c8f2b0e1e1c0c10c8037151214f40e881a104b20bf409c91e516d62db49439065024e0fd444282d71e160cbc6fc8b37169504e629e805d02c2035c09c8b11238219bc2458ebb16da3e3c127906485b7016416d8f2a85fb01740e880591e561c3c381825905aa3f7c10c82a30d7a022422a8e6a84b314f499e84a101ae10fca1b8023053e416427f419180ba064402c8f2b0e1e1c0c06b8eb0832300dc02e80591512074412c82fd06263b4c5c88b9300da0df40c885691e390c4e01b805d05fa0b54044845516250bf66f2825980ba0164795870f0e06086416a80371512068412c8e9f045e26dc838425988b202220e8c25903a2114402e8f931e0a117476f425983a2114402e82590a6e087e10f805c84b3114459c825926aa3bda12cc4511e0907460e884511e0a017210cc1831fed074622e845100ba074412c8b3921b2086474742598c663b520e8c45d0a7a114402e806d006e0744766827f110e48ac37a8f0f0f1a3c4c5418edb21261444144847110d50746228805d00b209647ed821903a2265c739425988a24fa49b580d725f10866849808883a33abc13f81832295022601b87ed06261c3c3818783279e479202ec0b305fa017461682190112060c01b822f08ba00745588c1f054e0c2c07f8c5118861c243808705116a1d2c3b98f0f0e3a3c4c8c282d1039e096402fc3070ac2001a02ec08905fa086401b80d100ba30941178f2d18261c3c15181270e061cb487a809b17e24cf4331405d811208640f0803703060a9c16a809b0e121c043ab8f0f1e5a45fc056845d15562aa402f805d21c2305c61f80dd04e60744883408985fa02240688a0d18710bf61ea82cb01120bf410c8de501ae2fcc05f832087ab086404482fd1872212406b8bf3017e0b54190d21118690bf610c8549045e0c8417e8c4b23e2306416a82a30bd2389c96942fd88ba06148f587011e1e37943bf82cb1e260bf2190cab310fe2a92182c305057a12743bf8321214e45b488682291ff10c8615e84a70ce2182c1ea822727da0c820a5c52302951dfe15e829701f220ba10cca45011224940598c39006e0aac10c885f267a1dfc5fe4219811202cc61c845d0431291649280b318a924965228089006e02cc61b845d124a217c5b091ea948b022401b80d10166390c22e8925148a217a2b4c0e30ad11dfe3bf8c50924b022401b80d1188a390c99e904901ae2492622c089186e4cf406b8bfb017e4cf45fd82d52422313a5b0c7011e1e3cb46204a4581a2022472182ab0bc2168c0c280370f32152c81e8925924a3ec210cc03724e61c1c79b87090fa61c040448c39030a17bc62887eb17fa2d8460f8f4516a22914165821918592d8658c84431859217e7dd8c4a8a2f40f402a80e328d913d654b845310bd093e27a8906811302cc127803701a2145c85f8b61049e02cc06890c5087648fc3848701250e0ae486187731e1e0db452e8c2522fe00840c181c1011230f480892a90a96083c622408981120bf2862c2a7053e42fc5b080b3049e034411190650606447c9b382d706860cbc8618c250a7a165c0b0866321ae2d2a861c0b3049e4a5406b859723ca0bf438050bf96c2093c0598c410b2e10ec06b8b191a092d8612780b316c221fc60e4b618166093c5b0843b10fe305a5b0c2a70546304c60b8de501ae165a5a7c5530889165ea118f2c849f42fc2cb80b30a7a312c1278c2d27c64dac36080d709162d3a127c5970166312c62882a716c21c047878c43049e108a85fc0b318aa41de9aa84531885093e62191850382018429e90cd17fa064c0448fd926fe0f8c12783f9030623722cbd1eb0e0e3cdc83b90110a9602cc6288185092a134c99d85970ca6148c2e285f518b141de80880b30aa631527f2cefb0bd63bf27dccc8b1bc7117481e4c8b9c6e02cc611492585621554645809a8c9b40dc20c864c8ac7158c2df45d184ea00cc37c8747232d12ce81b8661080e11343e8826f0ee224947f2444d8bca40dc2038de2869f0d3c871444989160c1a031c44d0892018c25942eb85d6174417a42178396085c9ac496392c64aea265cfb90e121c1c3e98f37099616ea78acf15045241da7dcd1d11f7142260e190be9ba738844e28dd298a72f946298bf90e5714a420781c30e56422285fd1850e1e1cb4896816525f50e361c6918482e705cc100c459040101de22c8076a0271be480950bd9c92232c76e502da05a04f285dc0050b3101de87e8bfb00ee37ca3f2c46302760114252852f26da42b43f283e301ed) (ReplayFast.packedGroup 6 0x17401b905d20be03740728fc11cb903960308037030a47ac89587090e021c1438381c10fa63c3c7868f371e260b2c796818520ba118c030842900ba00dc0478b5516b239940339213032619842ae8e4104060df480190a681bb122c030854b00ba08bc06e91eb0e023c3c78982cb1e5a2d64719853f0efe390206ece5d154638b206cc54b0156017406c8e4500ba02ac8088e511cae0b54222806703d2395453487011ca6122c78690f5238e157472c904f0bd62cbc71c40d980ba02ac729805d0156417c72891eb0e0a1c743808f0f030a41742458e57006e1fac2ae84451e563954006822f1bca0394715830b1c71034e3cd8f0f01a502ae06c8037015603740e481d11d8e46ec3808f0f0cd23b220e4c1c903a3076c06e41c981ba00dc0e891bb03921c0478785930cd230fa0e8c0ab01ba05dc01b8ee5162619a4117870f1d061c0c99541c9a0ba122c802854b049e037422e814502ee00dc06891bb288e1c243808b89171a3c3c16a844522fe3cac77581c9045e0c1474289f103a1037605580d901ba3b34776906320aa0ce206ec03704ae46ec3808f0f049e03640308f13230a0c9c16581c1043e16b476d845d045e2e7c74981f7040a03740908c50843f00dc12b8061064e093c06c8edb006e46ec3808f0f230a070478982cb00c20c9c3838f370e121f4c0bb8efb173a2e7c155820304b2087c628425988ba417490990a70cc2192c8014257849e02ac06c817701263b54774806104ae41440e58ef484af08bc6f289b7130e3bd2127c0ab006e093c456824f006e46ec1c887011c2e3c3c8159184849f00dc12791bb07221c047878f2d0cd2384a127c0ab01b205dc01b824f1c2238245cd8f2d08ba386438790e10e064cac6f7424f815605dc01b912d017e0b549088ee4815703640bb803701a202ac0ed824f04ae330482f8e871f6a0ba404d42579fda3b2a127c0d90156076c0bb805d006e024c10c8ec90cd21c3c381872d013645cc1538f68843314bc250845d20be10f405d8faf09fd076e16a8460815702ac0ed80d9006e3b3479f8edb1dc644b44c38e0f054e1a0c75241db8a5e02ac02e809309421174660905f087a02ec27f84810b7a040474d8eff1de20a8c47b40ab81b202ac766905f1dda07f462140ab8d4a05dc02e803701260184896810b04321c0478780ad01560b2c0e08edb1c3e128422e852f20be3f6410184ff087a02ec0ed8480843300dc04d82a31db63304749410ba0d644f489a41018a6a417c250845d198202ec21e84ff09021b3c23c810a81b305dc7de87011e1e1c1c39f821901b2095c245849504b2093c16587090ee600dc776912d230a070477d81770202387c20381f6820341947498e1f054607dc30d810084b3072c86391851de23bbc8e38ee884af036410c8fbd0e0e1cfc3808f0f02ee42842a5825704b2072c86391851de23bbc139c5f5218109667de87050f0a00dc21a821908a63bb212bcfbd0e0a1e1401b84350432114c83141f79df6212409340d982ee449415585ad04323ef43838f370e7e1c243b98177006e3bb40e590b51676431c70b8b131de21a0c29a8eaf080e07dc7e1848b01b24ee427f424f84323ef43808f0f1e26468477642199f7a1c047878b950cd23cb42c9887f0432351c77542199d0a0344709929514ba011c61f41d184561dcc3ab8b8b024e09cc2038a3b261219220e7c5e320c1034e29284d3039632fc5d091a0811309ec388405f8e0a1c7437c87090e9609e4156830b1e660c1c00384510ac1017602e80d30112017c0e791eb0e023c3c3f6805d0112017c84981d11d260a8c9828eec83a3074429e805d01a6022402f81cf23d61c1437c8059006e424c13f807302320d840c2914b05961c0478787090ee61d2c0688f0b0fea070410c85f5110e11647668e891c2e1dfc15181011d5e28641b683ab0716194c2a585c48433221c22c8ef11d9a3a244d6877f1d5d073e01b8ef51e16386c6f28eb704321c1437c88871dd10406751829c80bf0224069805d006e017c77b91eb0e0a1be44438eee80bf01741278f0b0112007402c87ef05561c2438087050e0e1f8c3e98f0f0df23cdc16582d1059a1fd40e081cf00be04040c28ec11c1e2e0c0ab8ea50cc24cec24b848f0bde40d42c8840504ad040602f805d0112034c02c80370272040202fc05d049e1fbc3808f0f0fea070415587e305963c2c04480d303a209645cc8b971c36055c75b805f1d1e064411189e880bf1fbc382871d0e121d2c15582750616017a12cc24f00ba1fbc3808f0f0fea073c0e082ab0fc60b3416882cb0e0e3cdc785818509a643ec0c2805d0fde1c1437c82ab011200740e8805903c200dc068827f0bde40d4039812504b210443bd872116f2055c59e42598fde1c1c79b87090fa60aac03686610886132a127c08900ba3bec10fd3471dd9075621387a2832702fc40890070dcd064602a94728113017404492a70b2504e68818ef682032e6c76a40d381a60174080933d1982035c09c8eed1d260a8c4b1413989c20222080c10101a613840448eda820314f402e8459043d034e08084e10112034a080c4e101120642069c53d00ba00dc588819323824cf432981d30916034c09c93e30cf219bc34d8101030608643808f0f0fea07040ea88dc82033a9409e8eaf020241b2069c53d2382064c0e9933d1622))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1be4387878301e603fc83c88871d8d03fe09b80531fbe03fc14f93190346122c0148647027d03fe029801d005e4b7485b82f681e703a4029802f285a051400e809301760764079907901fe49440b2943717363b4c15183b71cf103fe0f48e4681e7051402e80931b1e06dc41840e98a5e03a407980ff08ba128421f85010046042427f40ff80a6007402e80ff258e36ca07fd25103d103a6029802f003a01740d580e919824f7407f8681031b3e546dc40ff80a600bc02c8a89003903a60d58053003a4ac402c802f1512017417b8a8b1b3e152422c8d9880eb134c5bf405380a630fc02980e9188203fc03a803b031a305c43f801c831b0144832928704460fd444282d722f609a4612891d03a22fd207fc05300ba2f82074c01d169e01d6029805d17c2014c83c8c3080a70174029807501d230dc83c8be681d301d40749079186a00742d18061085203fc619944b23362fca07fc5a30852023c0c640e9803a168c03a8061085201740478be517be03a45ec80ff17c6063626987610fb2160a07fc05d267a466c5eb40e980c2017404791350e1e1c0c1cd91d109a62f6c6608be280eb50c400e405380c2007403a87110f222a5c0298c3500ea1c443c887150fbe007407485770a76227c61d40e985aa01842bb85e9089e227c2ee8c3b0a1e15fa03acf2d0039014e00e805d20f208bc56c8bda803b014c07f801d00ea03a476a8ef5034a076c75b81ed054e06347ef41ed9c362a6c0e687fa83b7024c0ed8e1b039a20cc81982a3076e3a3a0edc1a501260df46f282ff206607da0d2c0591cba072c85a88430ff6386c14f81611136031c945837d1f12410a074c0ff00a6007403a84a50a5e4e3407f8053003a01d40ed944b01d2405473140e981d203ce0d892b081d303a407981cd1a0a20ca079c0e90a5e512c7018e2303da0acc0e086670fc60f1409b81a527460b2c111821112020a72074c52f289603cc70181ed0382199c07483c483db016412440f3894a073485a88330ff60a7c0b081710a0e03cc09b8e4083b7512c0178edb1c1e49340e6870f0e06076ca158ea483b7512c7078b81170a14bc0d886350ce608a41b291050ff6059472641738d0a18d203ac05d1ba2372c6dd805d0a5e2c94590807505560a8c1538dd51b4236bc8278b351b06435c0e681610ff501d602e852f005e01647ef883310861c140e68d930f0a360c8e0848b02e610d200ec05301fe017403a8dd11b76007488c8dd4803b01740178e711b0601641938b23003a37946d7818924ba05ce22a8dc480eb014c07f817300ea076c10081ed2232388a0f6c0ff00a605cc03a81db040200bc0f6820524e64b7474b42058e0a1e143518e9721a63bba0f6c0ff00a605cc03a81db04020164017832703da39948a481e883db15f40c68d051fbd06360c681ec84030164017832709a6393476f8e0f026e080473f80510afa0ca4752848b03120972100c18d235a07b63808f0f0fea07047b241db81fe016403a802f064e05cc029805d03b63b3470b8a5b1cae07b48748e8883ef070441941ed826e01440d183291d5e122c0c48b432141076e07f805900ea00bc193817300a6076c0f6845500a209920f6ce4d1c1e15f48498ea5054e1f8a0edc05903b639fc22b8fda83b701640ed90e91be9076e22a8059005e0c9c00e90d91c662da40c6925d031203f4739407580a603fc02c8edb00ea05cc70f80c703b605fc0c48e63024e04dc0d141db81fe014c1008eda82e703fc017805903da014c0b98eda80eb43a4749405381fe00bc02c805d00a601d40f681c9a0f2374203ac0ff20f2014c02e8dd11b96493466087111b421be495d8dc480a7017403a805320f237446e5933d0a5e33042508d931b4214049ac819f0e1e36bc38182ad16bd01d683c8d8280a7017402c802f20f237441938d93164600746e280530dee1c3c22b80751e49014e02e802f0e0602540c48daf16324b7402940ff80ba2fa483c8c3918a2072460790b501fe2ff4a258c4a8393072462a81db03ee379461641f780ba2fa4a258c4b20f230e401d8189054e025438287851886108c1659065168a307a0edc05d17d241e461c803b18a2072462a8bfd1ce2312c9bd8c2d03a3032450241c980ba2fa483c9077187103fe02e8be920f230e401d832700c2310a02fc05f01fd0396155941681b317a495540ab8cd23a2a02ec05d0156039472b902301b1060e8328e2881cb0174055887301b1037622e819081b302ac06c805d180e0174607803701263efc0c98f2d180a1c3c10c870323d6302206cc0ab00ba036406e8e5700ba401472681e90e0a1e149c08b451cca088471940dd81b24014055805d006e034404980dd201a064c5cd8e5481bb036480280ab00ba03740c1822101c9060e03080ab00ba2ddc7e540e5832638a206ec87f044238aa06cc0d90a9602ac02e80dd01ca393403386e881cb152c06e81c901ca01740c9805d006e03440498e470a5e3cb4033870f0e06026c209818327c6322a0e4c05d202247ac3ee8e4c81cb03742a5805d006e039480887f71c99039602e854b01ba03940688093201a064e033843a81cb01747268b5716a63974732806703d214bc64484230e121c04245849109320b443e987731e1e398c8c28375039a070427f8fd90a02194c7208161271616e417085a50b4e0de41d440dd88c6) (ReplayFast.packedGroup 6 0x1dc08491e1007603dc89680f30b2e173c54c40f3909603ca07bc193109638ca079c03b1bea44b471940f181e242ac07b40d381a602542318025808e04fc11182b914ba2c9c0128ffb06ca11dc4b540d3808e025409d846301f9025607980b301a6025409d807705460aac6828067172a47846f9927f11da165c70a40f388c602cc069809500ee10ec91f87011e1e3cac02b8f6f04de08f472a86691dd5034e059807701a6019c01d82a30556341474b8b191c4644b477740d380ee034c73283630e0a1e149c08e5681a701dc04a804501a6048c91f87050f0a03ca091c05d216a0c6c4218a5b112e3a22079ceed27023bea069c07704563f7404a813b008a01dc13b80d3247e29a478387090e02122c00782470e96210c003830901ee031c70f40d384ee01dc04a813b008a399496e8c891e0e1c24380848b001e1d2c7878007061203dc06381231cc50256059807700760174069809500760174030843b0b2e064c54482a31a0a4fac58c8d9e81a701746ea8d931b8a0aac067c31b1ba102565cd8dc280ef03cc802854b20f2025403b805d088a373c05980f320f20254802854b088a034c82e905f0092118c03b805d01261aec067812911a605c4796870f0e064b9c57f8d9c82e341e46e040cfa0f24adc24e8093060a37941a283330c6e26c40db80cf045a248a079c07700ba36dc23181711ede015c05980951e561c3c381813b010e011403b8e490306063415591ff25ce03ca0c1d2dd027e39ea0b8c0b3012a01dc13781830a5e05c20c1c26f0166025403b8183031a069458f84a502e6471c76e86b1024e0b542f582a723490696059809500ee3b447248ec902fe09b47968e0b0e1e478438187f1024d063603b8ed8830709bc11e809482e314ec7688e491d923b7485e826d0bd63b640818e0b0227379409340f5a57e118c29784a526da12047c584fe812b01dc76d807700ba072203bc0b300ee025406990791c9602cc83c813b008a118c0898e2901ea060a089c0b320f23f2c72640d380ba362c6c88d930d7621fc6c34095816601dc02e809501a60a7c15182a70226417c2978b0d161e36e46cc8047049a435c550411380ba044c82e848b288e372435d8d9c8227072c02e8dbb1b7236d46cc8da50cd24a54387852b1af1034e00e8077012a01740898171288e4b9c245870120ba034c6dd41719b9236d46e586bb1b3a36fc2f4827714e9044e04a805d0126417c6dd8db905aa044c8278d79082648c2089c05d20be36ec16a81cb1b4a101c074c5e925d902560e59079012a3b7c0748ea5054e05f40898ed5163e129470791c709be1ce44668ee281d341e40848ed502260a8c074411382fe072c54a8ecc812b19a404a870e821314bc0b940958e0641e40e592dd012a0a9c0848e7d034247849b78e0d0a563b4a084c2a70e064b7483c813b008a118c0748e6901fb419407ac13f110a021a074d079076e478473b8deb09be422204ac09301324b9c0b0816502fa03d473e8e6901fa37aa03bc01d055601dc0e591ef0fbe02542c1907903963b342628a951c1e05f48f08ea4812b16b402e80951a8236ea04ac1cb0b5a0074049900520ba417c2a5848b088a511c458905080ef017403b8d8b1b26183c8024077855616b4036804520f23934498823d088a1fdc8e8809904de152c0008e291fa23cac1cf8c8a80a743cc1a3401d81d2014c017801d0b261c3c3818077021206340899079018e3f7c04a92dd054e058407e81711cd1044e00e805301d201dc084818d0b261c3c381802f00ba0694089852f27c649246d24113822602520d2c01d00a603a403b8109031a08bc02e90711bca234a0d1d33d0431063602e818d1af208bc5458d74831b164c387870320f2063429781731bf20a9c838418d805e025496e832b076e37aa084c059005e2a2402e81091c1a41e46c041098b261c3c3818093021241e47ef91e104c104262c9870f0e0601640178a8900ba36e458e8b1b08ba3f7c96e8d050a2e3eca03bc053003a164c387870300b200bc54480e91fbe0a9c0848077031a47840d0418d803a014c074810900ee164c38787031fbe47940b092c7031a03f44d9418d818e05c6028813fa0ca088c9b38137805609a416b407780a600742c9870f0e063f7c15380e900ee4b1c6fd4077803a014c074810900b200bc5448077003a014c07481090b261c3c38192dd258e0edc6f6410980ba04dc08492c71af504de2c9870f0e063f7c153805d258e369a084c5930e1e1c0c8f28161085e01640178a8900ba03f40c640f3a0f2382ca258ed081d3014c017801d01d203cc09385931e2250aa079c01d00a603a4079924d0e1e1c0c0178e71028a0174084942b026e33046d282db053e51bc991413780a649343878703005e0174074801d01e639c4084942b028a024c09b83511b4a50dc368816506e104de02e907911a641c2084c02f285603fe74f90791b5103ce926870f0e061fbc3c1802f1ce205149288fdf23ca0a8c0b081710342019c07983f11cda01441328455217103ce29e82a3053e017407980ff0b9619bc4c987951b2d03fe2a585bd263610e2079c5c70a964d7421c40e9803a014c1748053005e50b40a2801d00ba024c07485930e221be407980ff1b6a4794443848681ff017402c802f151237241178a8b1b3903ce00e8053005e50b407485930e22)) (q (ReplayFast.packedGroup 6 0xb542458f0f0f3a3cdc05885db0a2613c20afc00526c20584956829f02be055c2148e530e3239620afd36102c24ab414f8e631132399a0abc5a3000a4ab414f808f1e361f2c3ce932f1ca60b54a2e4005800a07b40ab80b3003a327c66c87531bc2057c6568b19197500160f68f85003a339c100801d000a333c22981ed0aa6055c0598ca709c218a4642905703ba1e048f08437208e42ec64a420180c2055c059801d20f241742458201194e32149138ce684033e140f6c005003a07b467241f799ae50c467541ed803a00140ab80b3194a33ac33487110f22335c0308a97199a41e482e8c830916489a0eec1cb003a3c3c12341bb83923d4c351415f803a323c0c18c9e82af057c0ab8005003a06ec0ee8a7f198d0776002815702be06ec00e81dd22320cfa0eec01d03ba039c66741dda80a49d20ddc01d17762ecc5d88f7b0b4619dc16a906682eb1e34787801d006a164c66c84551f5249d20afc157000a00746758bb91f3233320abc005003a055c5dc801d000a33ac83c8c8300624dd466b415782be00745dd801d20f232146738a23194e3364a278c95003a41e46428031158a2b0c22e827f08ae221c852870d0dee070416587450406055c0c88cc31b5632d20afc15f09a600740ba8bb315762af41a48609195a1f2c06e80e3206e32ea0bac01d245e057c269808f07361c3c795415f803a04de7c28cd48263458c2c940058422001400e82d5026e04c45db8cd5003a2afc8bc8f2d08a61c3c665874520f208bc802905d190232c42a58305135d04de23181f68263007400282110b261c443c88174818715dc64f4005826204dc11780050166030c10883b7252a0074917815f176208045d9415f85aa00747cc8cd103da32320a6c01d19a22ec43498094826f030c06380050a7a02cc108801d026e00745de8cb72812336a09bc6930a460a2448f89bf0caa3e1c94289bb137a1ae44ca4131818e030e002821101860074059922f1e561c443c88f99125a2eca061c0050166084400e80c3198e2ec4065c8030b25030e00e80b3245e08bc79587110f22247c2f480c11e2e29ca060c01d20e24cb465d82a1195900161088131039604dc10880c10262001406d80cb0279030609881cb000a134c108801d070e031c0af8ac715920b54334851d1bca1c3c38a8713192e1cb43dc816922e63e5c0a692a324be147c6438017001a0304061837307ce10341db876b196e1c943d3872126a612d4138857904b5057e09881cb042204de03a87bd0e2e19a2098c0050422007416a81311bca157406386b71951031e2fa80c6826300740028211026232a4065c5f5019504c600e8c9b09a6138435285eb0d26102421092e9101a202c7f48f0f0f361e742c980750a36227c5d581c106ea118c78c8c9f02c204a4223904307f228ca065c53b003a0b5400d8c9f01b632ea00dc5e90aee006a002c211003a14942918ab9195217d464f8061019a32640638c9b054200148388b771756401464e40058a4a00742918ca90bea031c10882d5000a327c95b8938818f0af498040058a9600742928ab90a4632a40668c99193e084416a84e119360a8406381d906ea157481781bb244a4bc446b870f002e00142e1828f0e8a23943fc88d8818f00742928ab90a4632a40668c9919360a842fa8521042213840658db1051e057c16b8137065e031c20d8fb7037e04c20afc3ef07fa1b7209bc2d7068207740af40cb8b86194406581370046516c16b834103ba17a44fb40cb80520f8c065945b03ba254209bc13711de2e1a09bc381052604da066c5f520ca4a1c15c896b26ce083c33d866b204e0354066813e84230074673801d0422329c0e5823d048f461466c423d803a084465381cb0a4a134c270870f0e261cfc94f8cc3057a379482387e120d617d46764211803a02cc5dd821108ae3362108c01d01662eec1088ccf045e32d413a9079202e321467380591e6648ac38686f7039a0b2c3a2876f192a2124661890b030e0c2c15086210046001c676829d0a9617d41b686d90b89084600e80b31776084465a8ebb04fe1254642805108b2016410fcb4311e5084600e80b304162eea102c429011e1d8c496420189ea2e9a0fbc01d245e2edc66a92b9265907b629186b683d3193c1be8688839f168c0e741db88324eb20c9c4d3084e168c0c941d18cee51720e4c5532741060e0e480110306072626c85a311421e8c00687351f2d069688b82bf24c24ffc87b85ca832745ac8fc418d892a0f420c1c019171d05c622a843681ef3a84079c2c501b3445c026824c81a701647ad91030416375441e8da0819f39bc058409580b20b5495e405d8cc20abc3b6401d80ba007203bc0991e12482a02ec09500ee017405980d301b203cc07b8d931b420a8c06740f780ba064c21d8b950546234c6f28d7481e703cc06c805d1b8903ce06c80d300ba21fc6cd40d9812a048c07980d3016605c406c817f02fa268c8f08ea881b301dc05980d301e605c48f280d923c2060c74482a301ed060e5ca887f1bd905c6715887f1cad036603b91e50e023c3c079846301a626cc07b8f2b00ae3dbc13780d881ef1c0478787090e963a2478f800f226a3bb2079c09501a602cc03b803b00c203cc09180f702e247942cb912b0e0a072c3c28b451d2505c60bf8fa71135048e25291c70fc903ce04a80d30166) (ReplayFast.packedGroup 6 0x4d64946871300661cfc73f929f12223a92069c08b04fe0024058808b03da0484018805900e61bd47879185205602c404580090dea3c3c78982cb230a070437b874503da45c40698005173e2e740c98203009e11742208ec501ba152c093838b1d2507b66e880d381a602c4045800909a614940e58a23042e4d64389873f253e07b46c186970b1107b6004808b144614940e593590e261cfc94f8daf03873b1400240d38162022c02c8009000a034c0e58a2302160e340b48daf1d8a360a069cdd1001202c4045817b024200c49b882850e7902c606980b0832700246dd8a231db5052e8818eda8263440c75240d3811600240028eed14461eac6e2901f1d5d02c60458009000a3bb477785250396288c9ac8dc50e263a8439f929f1d5d022e00480050116034c09880b126ca3bbc77d8f0103960e32058c009016204c6069808b0012001407d8c55185a31647508ec517d22ff40bd872a81a7022c00280d301f631540638c2c81f74d9477340d381160024002818101a64d9477780fb1df5034e00480b18302310c07d8c50811700140588ec501a6002400280b5255a118c9b08161026214ec0a58eaf024e0184045414b801200143d58ddd01f104c62d681e109c21a2c210862f111a40b2069c00501623b140048c2d0f563142058c00903c2001427080b101962fa45fe84d904aa310a065d01b26c102c60048005203e02c470187ab1c3d02c6002901f20f216b400481e102d2070c0588c2d1d4a4ab45b9829f20f502c600481c302d241e42d681e1000a1fa41548edb18a20764035cb7311c1017613a8fa4801302c40358009043e034c02e813101963e647654131800a02dc7a5829f20e101760698009000a02dc02e804f08ba11047a5854b053e04c202ec5a3000a02dc047820100ba109c0dd86a30cc21e04997812680bb00147f8808f02963b2474e8e7709a601720a5d3b728024d0a069c005160e00240028f5b01a607b40c981271d4a052c0278ebc83db002410f827f01a6001405b81ed1dde3b7c14484572699064e004827f01a6001405b8f5b0cc217bc154820503263d2a102c0051b762d447f88e7e832702dc027845d08823d8475e903f02c221a411f84571609034e0028ebb092a034a004c0050b1608f42698005016e3d6c0048be9188631545838c2d030e19844828c3908ba456c7a585df1b79002611e84d3000a02dc7ad8193001201841028be7034213d448d8c36840b15dc21484d3011e178416a9362801300146208c251602002460b4193847a134c00280b71eb6023c1028c4117c217843308187032630c422e8dda840b134c00280b71eb6023c030824917ce168c123820502c23d845ef424980c2001404784f5030e091c61b804f1d7a2fec05f9326848f15dc26985a30bc21984614839b0f521e3c3ec84f327fa113a11ec005016e3d6c29e8c3f17ca314403084f5186a013c48d845d22b63d2c7b08ebd024e0ebc2ef829f02c221dc2ca8c4e843f162c0024201960e00120f6c0051eb6013441e8ebd1baa3bbc77d944f1c45052e7578daf289e380a082cdc520de36ea07cc2b71d2501ae0358105016207b460391191c8901ae07c8105000a013c0a580b100d610fc24e81ed180e2d1c1a48ff51c5615a471c41ed81f23e14082414b820a03e4058845108ba052c3fe8e448297023c272878f125a4464603410581f202c40a58105181a08bc60281ed0e221e444968c0683db02c40028c0b222e013407c917f06ea50d40ca8a5c820b03e42c987110f22052c7cc9071265a04141178e44829703e4058814b1802164c3888791265a38aa0a5c0f90162052c22888410401052e07c80b1051207b40a58275006600147cc85e920e24dd414f82a1020a087c0638e38843f1afc1088b5b027a393c750804f060a10fa108c6930a46272c43a847f137d052e26980f90162001460685e904ee0afc10882a118063a840638ec517b230442ae9085029508464bf85f518221afc349898283db02c40f68c0a840317a4228845d1f92161460341ed81f2001401982f708a239845a68f9920e23924150804f20f210fc182812683bb023c7bc90cf145230020abce350692304207cc0b1181e03e47268157223239920abc00502ae38cc0588c0f009a03e4726805904fe116410f415781f23934058820b181d03e672b80b1181e09fc83c8d9300621174002804f087e2d6444386f70dea3c3c78982cb1ffa38cc4858e41057603e2058c005255a02cc05881ed016202cc1008e5500c208440ab8b7703b908460028b73016208040599079200a001416a8e311b2239542bb8277256e2c0c0d090f70616262c9f989fc84034d9400241ed857e39920eec005016a01b47b68b731c61055e0588005255a02cc15f8e4a816302cc23180050162152c7a6815702bf109c2148e4482af001423180b10a963d34059808f02ae057c724855b16e638ba0afc5a308c6152c7a685ad255a0a7c05980b500da4cbc3e5815f24de45bc2ef92cb0b6e19847dc8dad1c71057e956829f0b464cbc3e593ad07d9055e00284630162152c7a680b31c9a156c5b98e32816300149b08161255a0a7c0598463016a057c93785df0162055c72b8e6309a60adc5818e331c82198499f823f0f9e502c72640b1800a4d840b092ad053e109c23384290022119472285b51ca6395c82e87cb0fa2))) (q (q (ReplayFast.packedGroup 6 0x3d600e8ca719ce072c41b819320c90356117801d01aa333c22c803504fe0ae47b582cb0e1903ae15c8f6b250e088c43140d58a5e001415c8f6b250e0c0c1fc83f513d6221416b890706820d0c19780cd1696159486b8f91015611bc2de932309fe0934245849b1f1e00b412584b701c60e0c2679313072a06d40ef811903c203542bb845714ce257c07583e514c9035600e8cd5197631f43938c8e81570ae41818f6b250e0fd416b83430a5e22141978b4b21ae088c394896b28960354126408b803a022c6598cb1003a02ac64c8cb5000a32bc10c866919561c443c8892d195902ae002801d195e02ac0848794815700740598bad202e007465a827f22ce32b2045c00501163a349998e97015638c47ad80b703da23f2055c08b1d2e3a440028e8d0cd21c3c39680ab183a02d4a3280f51be645cc6cf40ab81163a440028e8d2666426473e408b81164ccc045800520f23a3c6ce9129016e02d47168c1923e202ac090805900624392045c005011639e40c193651831060e0028f991d1d022e0458e931cfe060c05b80b51c66307c9ac80350e221be42648a128307060c9b28c1e83073a247a78da100ea0c5c719408b8116060c0fc80b71c523e6460041f983063d3c0f68317180107b636d8f9926ea39da0c1c06d209a02d47158f6d1c51022e9b2808b18363e6473d408b8116060c8908f9917b5060e8908d98811714bc0458c150cd207f43878e810e5a19e48b98f471bd5022e297803f0116421c60b408b839601d48c2870f0e2a1cb43d0917317de3d1c32986790fb6308203ac03f08aa18ea004c96912de174c4b340058306022c16a800900ea00140f68f2d0e2a1c443ab879103f217d410085e9265a2ab406380cd024e4b8c60d41f9811600240f68f2d0e221e4438a87570e1e3fa40c182d500ea00142f4932d22f224b422881f9009e41e41e7822f091608142258127042a4b8c74a4205830601d400481e1000a138430e8be502f6314a0fcd365186907b60c18075000a07b42fa81f9187e080605a846324dd07e60c18075011600247cc8ec920f208bc6e0862d1d0907b604585e903060b540048075000a07b42c98f9904fe1c543ab82f3081e18bc76e8ea1009e112c6e941ed830601d40029365187d070e13b8976830707b40c1808b05aa002403a80050386313c05a92ad08c649bc14f8eeb0bbe485420380fa8387060c04582d5001201d400285930e2a1d5c0e18e1d1f3217a4838827f1db20a7c179804f0152101c0cd81a0821b012c0ca810d0151070e02c8183001201d4045941d1b9e41e47cc8ed88307002403a808b000a37840c181f900b2164c1a487110df2049c0e18df112224b646bf41c3811600246f080750386049a0fcc0090116060c6f08075000a049c7628201000907b60048075011600140f68de10306049c0fc8ec504032c0c5fc41f980ea022c0048de1024e060c002834903f23884a1a8e9483f3022c2c987150f421c3c3e680e700124e942c086c683db022c16a800900ea001477e8fe50a52103c9518e1d03da313c2c987150e261d5c39f944305e60a7c13a8e91009a02a40b0819526e204846e741ed81160b5403a8005255a0a7c90a8eea81bf048406f40db9d42049a069c5a30bc22cb203ac00501a602d400481cb0a4a022c0f082d522fe036c389873f0f7201d40f6813d03f2064c80f8ec50402085c6c281830409085e0048a231d562ffa102c2bb203e02d46eb8beb01ee0fdc6d18275127e24ec23f82e71285080600481fb254605ec6c241f98116002406d81cb01a645fc38987b900ea07b409e873f0e2e0b5400280b50a4a134c0f081f908fe08140fd92a302f6085c3d182011d423b146c242179032420c41042058116002406d81cb22fe1c4c3dc8075027a0b540f08005042e081441285e505ce0804163881e842f50d416081d9128a0b9c4aa4205811600240e5917f0e2e134c3d180db0e261ee403a813d0e1e0b5400282011d4208145f58eab1d8a2ffa102c08b0012036c09e8005058e3a8429284d31446368c31381ef0fc10806045800901b604f40028c571446407c6eb41f98116002406d81cb01a645fc38987b900ea07b409e871705aa001405a852509a607844a9882303b224a47c687a3033650d450188ff03de23149da8aa71d42459462b8e9904ea26120f6c53b01a6022c00481cb22fe1c4c39f871705aa001405a852509a607840f6901f018e0aec76281d912a6206c4a587a303f207ec951817b1b0107e61718117127d07b629d808b0012072c8bf871701b60b5429284d303c200140f68953104640943d18a03034220fc15f8a0705ce273a0f6c53b09a60024292808b039645fc38987b90a3e1a4428e84af0e2e036c0f080050326206c3d181a1107e0afc356894b05ce0b944ac83ff127d064e1fd918305ad034e00481cb0a4a022c0f0800505aa45fc06d87130e7e1ee403a80d3032614ec440885b022e07647f8886b1d8a38fa0c9c1e1027a4b2c0c983f705763b1405381d902c2213c42682e303f5064e0f0848910a1034e004808b039645fc389873f01b6149400292ad08c64d84021829f02c207e408c8083003e015c1378a730bca03ea058c5550ee9022e045827f01a602c40458009000a115c0c980352232082c852928d1df63a4c366902a8327034c83c808b0012001476d85250396) (ReplayFast.packedGroup 6 0x3fc0f0815d016a048c23b899902da19e4317842102124ffc03a82d503a619a40c18715027a1d5c150805d03462faa0e9c075011608ac0ae847701b603040578999024605b408493ff266603fc0f08679084218bc05a81270542068c5f28dc11b6e115442041a382f20c2c481809f13a101d6045822b02ba11dc06d80c1015e2664091816d02124ffc99980ff03c219e4210862f08e202d403a8edb1dda049c6288dd108aa1a8203ac0af01b6042499980c102ba048c23b816d0cf202d407f81a31bb2316477180751de1068e07f81cb02ba11dc06d80c1015e2664091816d03c219e4210862f1f0e19fc1ce81a312523e420d1c95d12b21acc4ad416d9e7a140a091c52f01b503fe05780db0116048c99980ff02ba02dc0b68c0500664dd4722416d815e057405b808b024603fc7cc8fef180d057606d808b045602bc999815d0181048e06d80c1015e022c11593330246057699882bf1e46029c9e1829b033a15b4848412381b614bc05780c1011602dc23b82bf237e364c11589990b9239040fb86791f0e0a8418589d313ae399c35989d481b7030405793650246036c06080af011608ac00283171811048e06d80c10116001407f8c4b05aa311c33481830e2a31343ab80c7184e09dc7d240ff81824d9405740db8246036c9ac87150eae057406080af0116001416a86271082060c02e812101fe3a840b640ff81fe115475440db82ba048c06080af0116001416a86270b26048438a875700ba036c6e3416d818e37320aec123011600cc02c800504ea057476a90791b9604840398ef511461bd20aec20b0115048e06080af011608ac0918317025b001472e4123811608ac05780c1062e001401993751ca1030600280c11dee048c62485930e221e444374123800a030477b82d5015e022c0598ef31cb6060c3348ef90e2a08043ab85df25c603ea060c0c10a5e02bc045822b024604b40598f5b016e0da40d4924518aa2f9c627802105aa05b45fd835b23823ae40e9815d21d60684282849b239212dc147830b13f2280428789fa82db02bc05f92f102da1a32096c0af025a315473280b5254a3d3c77d8e2320ea3752096c0af05aa04b460680b526c24a947a781611cc215744048d90825b02bc0d180b5266604b20d1cf2d0e2a1d5c16a852f015e4ccc045812d26c2118c0d984810342177c971412da86230da091c0c1015e3bbc62082d5016a4d849528f4f02c23bac70a92171b850306057933301823b2c7cc8eee821306bc95840c18182502404540c1811609d401980af26663b7c77d8455251a48ac73281c1039a02dc75c8e22815f00740578ceb000a337c04585e919ae1614666907920be320c5dc803d26e902be05780c1251202bc059808b000a00745da80330259030605780b3011608ac002801d0182338476b907117690306084808b045602bc3ca80b3003a03046618bbb190a32541408ce68183022c11582d5018202bc059808b0456007408487951c790426045822b015e1e54059853d003a068c588867927fe247c144810902462ebc5d88ba70542156418589750b862622091c08b045603062c987110f220302084c01d19862eec6428ccf19da0a841858459047502be08480af011608ac002801d0246328464d81df195219e42fa90c1238e327c25285c918ea43dc18585e901160a8416a89ff051e0e2490a41df81160a8416a801d081217ac90a8c9e824704240578005003a048c65e8219197250c465d41838cd20b540c1412382120b54045801d0542101c09181df19d217ac90a8cd483bf0074091800519ba042404585f52182471c66a854b091612947968a4d1901048e203808b05420424074c2d5039603a2084c01d000a338410c8ccf194e02bc661808b19b2018467391350e1e1c443a286f91e4e2eec091855907163212057c005003a02bc6708ca70212413c6428c950ae202fc66c859919cd02be002801d015e328410c8c9f000a0074650904f193a0b54651837528d64892057c2d50116001400e80af19a63cb438a8757018e338c20785eb04ee0bca057c2d5003a0864084904f192602bc38787110e5a1e440638b490bbe07e40ef8c9722e6321a0fcc01d19aa24b466541f7a1ee4ffc5ba40d58a66201a045c08b01aa01340fb82c503f24b848df8a5c840b3e3c27f41f9845e3d5c05a8005040a30cc0fc9431187908160fc822f000a164c38887911f324cb476341f99eae02d40028c4b045e3b5401a883d1cba09fc22c928d1de907de0fb80d5009a07e415b820519824b7c08bc223042e094408b8296842f180c7f3420581aa07e40d08ff1016e07dc0028c491dee396c2c982d5080e1c543ab84ad200107e60fb80d5000a2c049708911286a396c6248dc91c32455c4e2871120263b4a0fbcb7301a9060e2f581de81ab007406a800519be33040c18ccc83bf1c4c3dc87150fbe1a4c29381cb27de41820c1c01d03ed0356002801d045e03546649093000a00746708f99176a02cc6508cdd23421c443c8892d19a503d623181230049035605585f501aa118c3f2802481ab03d406a822f003a02ac2fa8bbd03062eca0dac55f1669060e00e8bb10aee24b43c987df113e2eda07ac01d158a033400e80d5177602cc653852f19da060c67380f50a4e072c103928510721aac30f84fe8307007467680d5177602cc29786850842)) (q (ReplayFast.packedGroup 6 0x73e9ac87150eae017400285e505aa0d2480e8e6c834701c40c9808980b200c4090808926b1064e0ba806100e2001416a814d1d6505d6581806082bb101c03a40e980ba101c0e940cf8aba183485440c380ba495418c87ca815b0174157812126b228d4387406180e201742d6801d01fe14bc05680e9018605d416a85e502ba327c65480610d26073c06787d903821f347ec88a51b29057619a805d003a060c5658cdb0c7204f40cf815c82eb0dd402e801d05aa17940ba814d193e32a40308693019d05d600e855d0306325a061c05d00e202b407480ff0b5a0074080817505aa030c7c08c8e8187007426f80c3193a095466340c389be01742f282d50b4600742138a6d01861d3a0bac0ff0d0605d2051c03f014505d603880ad02be03a20b6c03f0f8d057e16a805d003a057c7c08c9e82bf01742f282d5003a19a438a87570fbe40745858577197503a602e8005003a33646538061226a1c3c3c180e90f6a00fc3a1415d9fb20df43398193200503a600e8ca700c244d438886f90062221a056c0ff0a5e01c400e80b3245e03a466c8bbb006202b46678cc1267a32d464a8275039a4292056c031003a017466c845520de423465a8c9523822c4458c848b0ca6330c21a82a90f121e043c587d31e1e1bfc0568175243e0b7c2dd40e9816603fc0748f8500b903a602e85ad003a2ecc53f8cc7069203a20a6c0bf14dd04ce02e801d199e168c0a6410580ba00745d88ff5197103fe002801d19a60174002801d1f0a3382060c5a3018103a66608cac81b722ec45c85d3116d03062bb86770bad028e54b855308a64632038c01d00ba028c64280db00e2030463d4071803a0174051807120fe44645d34071803a01740518c8501b601c4203840f14da08f463c40a381b604140518d93212a03fc6d040a3820a03a406d805d2666028c84a91191b15041607480db00e24d64203840f0e1e1e0c08284072666028c9708f991b49028e02e83491f32028a082c05d1b5e3764999852f25c206cc33e8dbb0ece3682074c0db00e203a45f480b326c2364c0d984071b5d03a606d80e903c2413484a80ff17b503a606d805d01d22f64999946502be3d9a074c07101b6060c074805d0cd21c543ef82d51616072c2f2810508c64ab405a9465053e07648d2858f10ad0416038840701b612f45ee40e98c5e084c5f540db80ba00146e58f851b7d022e22e851680e300140458dcb003a31fc03880db17c602cc9568d8f053e03a206dc00500ba372c2f2801d18fe07e42c983490e2a36743ab94431fd60aa41e18da88117017400e808b190a036c63d8427048a41fc1058ba681b7007402e8c850183330482f80db18ed02be02692de81170174045909525c2330406080af22322dcc5f440af811642540ae408ba6660174057808b1b4204145ed8a2909be05b46ba82a90c8904166d092ad053e05b2045c0af00ba16b408282a501fe07840e5808b17d24d84a32816120f5041602e82a502d902be02e80a31b760a9416a85e513b203fa038c071042e01c4057823b014642549708cc1018301746dd8da51b160aa407440a3a6663662038c0af047603041808005162a36d422e83cf093a01c411581050ad236a2038c0c1000a08ec0578db526a24c3422e83cf009e2c54180862b1eea0e9c051832d1252363c0e5893d1166255c0388be3016a04ca0aec04d25c2068c0b640af815e08ec060805d03be087c10b815d0a0a36845ed8d7509be28a20aec23b03be087c026909502ba068e02e829f05524b7c6d78d891aee137c536415d847642540d181cb02b9087e0ef823b25c202bc10f805c83bf02bc11d805d000a372c5f18349145204146ce84df1b5250d46be40af8476030400292ad26c20a7c1e581df1b52041405980af1b1d077e11d80b5209a51940ef423b8182001400e8c7f022a31ec213823b174e41fc122c1cb003a0174642800518fe28ac0b6818309be0aa46438c730d0631e211dc05d003a03040028c7f022a31ec2138c85041708ec7a0816c822b14bc66084a108ba045421e84d106ba3dd2060c01d00ba082c642800518fe030410b8c77198231ec213823b174e41fc0c18a6d047b321c26f868318e508ee00e805d190a17942d1800518fe016404a919b0d2631cc3418c868417030402e820b25c2084c10fc2171b422f6c2d185e5012a1a4c25e8da2842f017415280af01fd084e0d99360841700140fc8b0317c507e602e80051b96179416a83490b26367438a8757048a0bca0efc1d906ea2152060c0c1003a31e40028da9266636946d7816d053e4ab47cc8bdc8183017400e80c1190a074e154816d80ba1794a2183190ea10306060805d055204140b681a3016e425429b81a91b42084c0e08074834701746c985e505aa48546c6416d80ba0aa408281e1039601d46d0815d9fd6048e0ce81d91351041602e80051b963674154926d01d2363a060c05d000a030407f8d8f1b9602cc5f193b71b7d03fe07f805d0246364c0599333020a2fa2091c0ff00ba0d24999852f02462f645ef81a926ba0f42091c0ff26660174047904d28ca362c86f855c81ff017400e907f190a036e1a48ba68183017415780af8396007403a8c85039601d40028dcb03c24ccc6dd808b17d202d495281d910a9022e02e81cb00ea41bc6e2407580ba0b54a1d405d811608ac05780c101b6) (ReplayFast.packedGroup 6 0x51940ce805d223217bc19b8ece805b009c030805d0b5a4ccc01680b3255a4d840ec8375053e05840358061005a4d840b08071004e4ccc05981d906ea01f492787310e26137c0448e4d04aa3b32044c66905aa04b203ec05d00fa383c7c28e0680fb4d840b092ad16e60a7c02e85ad11c100b60308027266601f404480b71fc2491484a802d053e0a24047805d0b5a109413f930710da383c2ad8df4811f01745f98bfd0d864ec2044c07d00c2009c999805d06ea15740448bf317fa2ccc0748bef25c22fc2044c08900e101f60388061004e01d426f807d011e0734999805d0b5a02c42d182d5029a30140ee842725c2033c60140b180e20184013807509be01f404781d9039a4ccc02e85ad181e30e40b1814d05963ff488d8f5111c1023e999805d0b5a02dc922909503520fcc14f80b1011e307c6168c4308a60f02058cc150de2308a047c05d011e109c04ac553095501f60388031017e137c0e68061004e4ccc03a805d0b5a1fd414a82810e221c5c0b081630df201f404a80b7016238dc9708f788163075402e409582c2029c050829f259e017471f930680fb4ccc03e80b7212a016402e813109923ffc8f9407da666017488c8e4c80eb01d402e80cb0b4602c4213807d004e01842d6808f0bca0b54085869320c202543ec87cd0ec2331445284df0aba51947b8410b80ea017406585a30162109c03e802700c201c4085813d02460dd40674123819601742f2802700ea14bc058807d00c2519460884b11cb1042e02e92e103664d840ab407580ba032c2d180b1084e009c030807103963f1c0c1807516664b847628df6819704d40e5810b016201f4013806100e201740aa84210c5e3d44065812303fa17c49b08c1f1cea30b20aac1350216009c03081b31d8a01849b080b100fa009c03881d902ea14bc0aa417580ba3a6c62c8e250ab609d41e94155839607f42938bfd02c6237a09ac10b016201f4013806100e201747338e33054a14bc09a89a716063b1415d8023181e07641ba911f04ea24ea09ac05d0be20a94720840919220c2c32d87d1066e1dc424583ad24d21832085c07d004e018402e85ad009a4b84210810b0a5e04d40e08375161249a47a392df09461a1a09ac07d00ba399c013806125c2390420482a91fd6009c030807d0245042e03e802700c24b84210862f0396009c03092e1019614bc293883711120d7c7f540cb839601f4013806100e2017409e82a902f2048c03d936118b102c6058807d004e018402e85ad2666042c06592e100ea0d6471b936128ca0aa40b08134828328fc7c38a3c80eb072c02e807503060c7a065ce81030638a2058c02700c24ccc03e802700c201c402e85ad1dc20504065821301610506115807d00c201742d68140816301747268ee301623a920a0c14126c20d247bc8183187505060308027266601740b081b3033a0a9409ac07d06ea01c416a812d00eb18bc03a412d8aba2024722410b80fa0184065936102c204b47268f3f02163b8a096c02726660182065c07d004e018403893331c9a30e40fe8ee280fb009c03080cb00fa02dc7b19095035201740a0805d1cfe3b8c29b85ad090214042128135098615542f68a8d151e1abc53e407d819601f402c8061016e009c7f0802d035242547b1853700ba16b40968e9b1d1211540aa8501084a154c09a848b0bda29f4547850f2135055602e81418b5a17da096c05d0b5a17dc03e802700c202dc7f0802d035214dc02e848108a2412c79a40ad80ba156c0568500819701f40308027035201747af805d0b4601f40308027212a02dc7b185e5069202543498e80815b122c2da8f53230d01f603080b7004e14dc7b1904d212a3f840169245053e01742d685ef0bee0a2421284811382114460a9155183d009e013806100e2017400280ad00fa00f4065812d0282302472882d5016a1f1ca2e8e470fb213b43a28e3a8283017401e8005016e02cc61e82d50f8e517461987d909da1d146d58c26825b0d2402e40cb80ba001409680b70166132462582891dd2446422b934d1da902b60138061015a49b409640ad804e0184056805d000a49b43fe8e50815b018401380ad24da0014030802716e63022056c45700ba00147288ff516023aa203ec0051d1e38b40598c191d06115c782402780fa01c402e85e50cd20b5438a87110eae1be480e80ad004e0b740c9402780fa009c0e58071000a3a7c28c81d2815b01f4334870f0f9a01742d1802700c200149568175053e3cec74f407d83c20184038800500fa3b1470d9045017e0a540658c4a80fb00140138ed5039601840388eb702f2101c03d8c4b1dd24614387878316e62d14747407b839604848109358804f072c030805d000a01ec03e8ec51d6e101c15480270bde1cdc9764027800a01ec038806100fa3b1475b840726a2152c0e58e8f0c560c2c0568c4b26c202d40138853110605040eb407d83c2018403880050196380203dc061009e078422e83cf034601ec9b080b50372073c0138141098e1304034c07d0f4a08b43e08155278d009e030936102c202d422e804f0396518400f802720fa01a402b90cb226a279c38985210a761cfc31781fa839f01845b9807b8346018422e83cf0916072c03881d300b200c40909359039e1c3c388807b0df201cc1378feb02c237a407041d3800a017461382a902b9)))) (q (q (q (ReplayFast.packedGroup 6 0x417c51b8a410862353203dc005090202d4635807b1ace018429c407b800a140c0b08d57090202d463582ab01321c243e98f1b0a961a748928d4c8087001424080b500e201ec03e84ff091602b40218c6d011212942d1882b1076316c01f80b12471010e00284ff091601c424080b500f60584046808f0b460aac04c87090e021f4c3ef8f1b0c62152c309869d016202e426d84df09ba010c4f680c314f214548298a850bae0b4c1fc8543088e289c57183788187120c25b84b906620cf437085d90835010e2848042817300142d18c290e82109c6a440438b4618c427f8481016a01c426d84df09ba143428590530bae0b4c2a180b9129e25944b983e307f2010c25c85d9124102e60ec8153033e066481286e1048212e450a8a2505f20de2058c82d14ae1d04286850912c22014529408f800a05840478ba30161023e002808e8163417c6a740af800a114c6ac40ad800a01c424080b500f601f40b08a6b011201dc047cd5920be114c6a74077855601da044c00518ce114c41d407d800a120405a865309fa19f482e807d18da319c7ae8dad18c901f60028071090202d40b0807d0112101c68280771ab2353c8f28b410e123fbc16587731a6a49dc7ea4089800a318c0d08d3b1a0a168c9c8407d800a349468f8c5f224a347203dc0050a061404329867d0cda01ec044807d1a4a347c62f806727ae36b46788ff31a3902260028927015a101c63181a11a7a449482f8d3a80f7194c04480ad011e01ec48740ad800a349468f8c5f00ce168c9058fcd085215dc04691330f9600042848600811f02240f381f1011e40948e486df1191023e4ad88b907b612ec4b9850f12c9022651c83db204a11b434c86ac80fb001420381f303ca07bc631896911a24efc0ec810706f501ee1ed902511c624da03ac67900c101c629b80b9090101862e4829f0829010e29a84a524ae1b248a1402d9256067c210862f147d009e00e802d004e00140218b7318d201c405c8d2100c24f240b28b191a1d0186002859d282e0182038c005008635546d685771a96224c82e845f200a4adc121887a80c3152c8028d4a808717942d18043255a01c2021c0050bca168c2d68061059601c402182bb016a4d846aa8dad0aee352c82e845f200a3c542b984790bfe4adc14e8d5f021e229c1c283f917da14ec42c4071800a34c45bd8c6880c300142f28d3104ee0bbc6aa92810ea100b600e802700590176024845f0f49016613b8102805b00145758d61005a352c82e845f200a1aec69893651aaa4adc2bb908f01660c1467d8129037e43dc2df8d3e805b00149b28c69007648fc38287851aaa3fbc2298d31086e152c1104027800a0a7c00e92ad18d20a9c15582a31a7e3584698929507d20edc1108d0f1aaa352c67d854b02d62df200ecbcd000b0074013805d000a3bd47c28ee4803b01740168027003a04dc673402d804e0174016805918a24ccc29780b3016a4ab49b0846328ca3b6c7318f4f1dda06cc2408e1f1ba2049c2ef8a4b04aa03e438784690f9a397a02cc02d004e01742d185e5266614bc02c812703664b849b08c1b186a0a940564059a66600b4013805d00b230d40598e490c723b2202cc05d0552017416a85a31e761f2c3ce8b0b0faa1d642f28f7d0b1e0bba016c02700ba00b40938ff500ba009c02c9333029500b6013805d25c200b474993331db641bc776402da5c206cc013805d0b4617942c980e706921c3c2ba8b6516c61f343c193330a5e39ec339803514e216ca013c027005a016402e85ad000a41e4038806102723b52030c02d00b20174881802d0b261c543ab805d06920b54038802720f201847ad85ad000a391c73c8911112901c6013810900c300b402e8059220600b4036802700ba01842f2907901fe04cc518810480c3007483c8cce805b009c83c802700ba007401680ff289601845d88bbb1752109c1b74061804e03fc252852f000a007409d80610f6a01c46619131248230ac31a4071803a018402e80ff004e02cca258c95194e0aa40b387eb0f9617bc2a985bb00d7194c991406181fe009c09d8463215a02cc1f1913102bd00b60138f5b005a0dd402e800500c201ac0388f851d8d01c6013806b05aa01742f28f5b0b5a06bc8df9361053e30148d2815d0ea609bc6118225182901ae0028ed5118e30e2030c0271eb600b41ba81d900ba0014030806b0bde312c2a992ad016a4afc430836b10b901ae016806100ba009c7ad837503b216b40d793610aa63fac264842505122502030c02702120b540138f5b00ba001403081d11ca1018602e80271eb60dd40028a6d01d22ccc26f8bf71bde37f405a92ca805b009c7ad810c804f01742d6807100c2009c03a8535005a51949348f470d061894035807b266601f46118c310c72301484a8323084a0a2460a830b0aaa09dc4c4407d80c2009c999807b0b261c4437c807100620164035802700c201f496b900f00b901f602e8349212a07b203dc06b00ea009c016868300c25194038933318723a94766803100f6393405b90951d7213240e090a480d7009c030802d00ea14d47a386530d06519402e806b0bca01f425880c3053e02bc3b4407d804e01d429a8061005a49a4245805d07a217947a386530d06030c14f82a925be0134735407b880e05e403d406b80c2009c03a8535005a3d1c32992690916) (ReplayFast.packedGroup 6 0x21c0ee85e502660ba406082c9027e0bbc0bd824f037e19842038913102a205c36a8812827f0014125907908a6079a002c0050496080c2bb813305d2030416482ef02f603d40fe8463010e077400c80cf03f205b40f3903d01ba4adc07181bf122d0016101824b0852021c0ee85a301820b2483c81e7000a0974308878f27e21f1a002c0f503fa006483c81e70276092c04381dd040635cc0028dac81eb04cc174824b040603d40f3907922d20bba099c0b303fa04cc1258203010e077422e940703cd04ce06082c903ae134c12580b303fa016c101808703ba15dc22b91b104fe20a4131881c8007016c22b91b100064dd207ac24b010e48b40ee40eb82de0442043c2030496006411781e7010e07f401a80c10592016c99684f50f1e0bbc3c1805102e2152c5508018810f0064023846320ca009409f88850276021a060c019018203d407580c18032080c66081e7084e14bc0ee85a30bc2092c2bb8453280e36b406081fd053e011c23185471052295409987410a16075a099c019040633040f381dd0496501c0fe84530bc2154c29787810f8610dc219859f007e122c31f925705dd03ae0fe824b040617a413f80191982079c22c932d0aee1e4c37591cd01d50066099801903fa092ca0482028033080c00c81e720f20bbc18f80b305d205ec22e869d0a9641742458133068607741528f1b0fa23cdc85181d68687080c00c81e720f20bbc18f80b305d205ec22e869d20ba417c125813303f24adc2bb8305049e06fc2b1433f8bd226e200cc13304963fbc10140138032004c9604015802a12aa19cc5530d4617bc5ae433782be43ec10943358f660e92199d019275908ce2698dfe83d700fc26c91e50fae481c38281eb20b508c622c871e81c30c2c0bc803d054209d4090823301c208c4347800f0df601ca119c1210e921d2c34786fd27ee0034119432d8a4a45cc0e28a9285e3424c1784005800a3d72195c00514bd0ca600293be864f001447c4321800a271a18fc00510750c6e002875c863300143694313800a1992184c0050d3d094e0028252860f00149e44301800a298a17fc00515f50bf60028af485f3001457942f7800a2b82179c00515b50bbe0028c5a85d3001462f42e7800a2bb2172c0051a2d0b8e0028bd085c300145e942df800a358216ec0051a1d0b6e0028aee85ab00146ac42d1800a353a166c0051a490b260028c688583001456f42b3800a340a157c00519fd0a560028cfa851f001467e4287800a33ba142c00519e10a060028cf484f700145664271800a2b3a136c0051ab509a60028d4484cb00146844261800a342a12ec00518b9096e0028d1484b300145e04257800a343212ac0051a0d09460028d10849f0014631424d800a34fa125c00518cd09260028cf8848f00145724245800a2f2a121c0051aa909060028ae6847b00145e3423b800a2a7a116c0051a5908960028d2a844300145e2421f800a33ca10bc0051785084e0028d288417001468e4203800a31ba0fec005174907e60028ab683df001468941ed800a35920f3c00518c907960028cf683bf001468041dd800a31b20ebc00518d507560028d6883a700146b841d1800a349a0e7c0051ac507360028d3c8397001469d41a3800a346a0c9c0051a41062e0028d52830700146a84175800a2f220b5c0051aad057e0028d2282bb00145e7415b800a35320abc0051abd05560028d6682a700146b5414d800a35220a5c0051a3d04e60028d5c826f00146b64135800a2efa099c00518c104c60028d36825b001469a4129800a3462091c0051a71046e0028d2e821f0014698410d800a35ba085c00517a904260028d4a820f00146994105800a2a7207fc00515f903e60028af081d3001456a40e7800a2b7206fc00515ad033e0028ab48197001457c40c384ee17a417a40b184061a6a056c6bf13c101662f4805881131a4c29387b680fb123424986f280f70ddc43c40718062037a021c07b008601c40444043800a120403d8043218213842f480b500e2319c41d857708a64642038c00500f617a4038905f00fa02b403a8679218236c48e393e52016030c2988d4919ee0a7c0b080370aee026c95b87090e022a0453d87df1e1a144428785dd22e625c41658d0b02a6400c91d40ad800a02340478d53084e01847c38685084218bc4f7813d050e29240be8b41247e142c2ea408f881e1a4c29389c880fb417c03d85e900e2010c03e84ff0a06126c0b0808f015a103c2938a38815b00146b780e51aa5023e0028421040e4a141e384b710721ab44a48527055635ba044c0050bd2023c0448c71081e1a4c293852f1391023e002807118be022605a93cc80fb0014021865300e217a403e8d291a4a1a4c2d1920b0f961e742eb85771a3d01f600280431f0e194c03885e90112023c03b920b02ee1f443cf87db00fa3fcc681408f800a353c6b7905d0d26149c27c8a8481130014329808905560a8c6828d6f1a6a062c2078693141629246898f8d0792056a021c4e10bd214d40214089800a48fc38487d30f4249543ed8d6e80fb00146a78d1d0b460aac03b8fcd02ee05940be803919ee342c69d811b1a5901ee0028481016a01c42f48c6b1a4601ec329807d1ace168c15580771f9a05dc01d8cfd1fe6353203ec0051a461a1433c84210c5e049c517817d054e243c4ef84fd0b86)) (q (ReplayFast.packedGroup 6 0x4c180842520d205d413a897a8027000401e805d002a05ec115802b054a01a41e78f4d0916152c78d87cb0f9e1f4478686f90e3a1d1c79b829100060d3c1894003807a09d4090918b00e1000600080030026013c00c80830459006600a805d0032072c7f581951f460a02027c003002a0174034804e8027000c00a805d00d2013c0018001002603d4041cf9d0449006600a801900b9004e0018001002a017411680190395000e0008ec50006244400a805d00d2004c0ba82591bce04d2009c911002a017400981e504c20cb40ad40139222005402e80131f460a1a009c01500ba379c48894070491000e7628001002a01742d6822d04aa000c180894c8007407c10f400180060e1c0008309002a01a402e8003000200ac1e7848b203e09540b48013020d000602e801500d250d4964891102c20004a288013a1461ea43d68f0d00261c748a3825900e20a1a000c06902ba05ac22b80008007005402e80690006013e11e822100330aa40c084b28007017400c812709a6000c0e6401980ba0054154827f0899005602e8069010a00540278ebd042e00640949435034640dc3e5878d265a052a00cc0851d8a021400a804f1d7a068c034821700ba09d481b87cf0e3a1d1c377907905090056042805d00d2005410b820b00320a142f280910252020c1e882750ab6068c245871b1485024600a8019050a43240424019802a082c0348217010a006409494351f3a068a00cc0150416063402e4015816e02140c780a7053e3af40268f5b00ba01a40488135003207941478275072e156c21384d30029024675e804d00ba02441168b0716a2072a048cebd009a0174048805d092a3af402683d10611024624a81871bbe08cc083408580ba01a404282590aba02dc04882611236099481b87cb0f1a4cb412b409180d209647ce8b0704c9021602e80690122136404280c1042e4d0c0a540c180ba05bc03485ad016e0304084823d16a23fc41104109a596042413b8220818302dc02e816f09b2024403485ad04fe4d0c0608109039a37fc245908b0299042696581a712360c04144842511e1030605b805d1f3a40a422c81bb053e0a9437686591eaa089420b8122810b021402e84d9012201a409a9343049102160348f5b042e41e41058f9d203e068a041c5e500ba168c09482a50ab6407c834828480bb020c02e810f010a49b40c9408580ba009c042810920f20a5401893750485021602e80270106043c04294351f3a0932042c05d0182021414a40c180ba10bc041810f122203d2042c05d004e048459486a280bb03040d781a9010a4ccc02e820b03ca45a40a6405d81064ccc04280c1033a06cc0d4805d01eb01a42d6804d019f0adc08b40c1a666020c0608feb045903060419333010a030414f9028818302a499c804d045a0176094845900b9028e09181070a4e1a4c0a0408580d24ccc0ba808304424b8411e82a91b5a0912015c4510055020e2f085a301064ccc04293b7029a0a947a4408580d205d47f782448107009c9db824280d32dcc041806d00d2417c0134069810601a4581845f079e122c9b081610166068c6ff84d302bd020e5818083014602cc956829f26c2168c0428195050a0a3c14085e51e5102160428427014602cc956829f019e134c06081a30aba024494840cf824e4a3c12840c18146134c292864d010a4ab414f8dad0399021604180a326c207940d681950109020e05180b326c24ab414f85a3019e134c060814d041610a47e385250c9a020a060d2ad053e028c2d185ad01ea08042ef80c120d103d605180b326c20584956829f01ea0cdc0ed821281eb028c24a8427255a0a7c9b08161019e134c2d18fc70a4a0ccc3d782e50ab60adc6ff8308819f056c6d6816a814716b405180c196e60c02051c06d004e4d840ce81af255a0a7c0518249051e0a1c21484df012212aa051d36100da009c0ce85e901664ab414f85a30182033c051820b1b5a052a067c15b02d600fc49940c184c236b412b40a38bd24ab414f85a322e646d43994085829a072c13084292689020e130819b039501a622f8f4d0a960f3c245806d20be41e4013936102c24ab414f8f1b0f9e1f4438e87471e6e428c083828f05222c0c093405d8002046c000802b0bca3e8413b82a50aaa0174041806902e9020e9b08161029a05ac1e7848b113a4ccc01340698bca00ac7a6854b04ee0a9402e8001048901760368f2f051221a42e8847f12f2027c3aa89a111d607cc17a402b800200ac22f824502360a942aa85d121a900ae000811b00023e840a6401982523d6c10f400b80b623ca000c5e50b4615dc00087ff0e6e17942bb800110021e4c37585870b461ffc2d6800b060208b42d082d91b59002e2f28577000220043c986eb0b0e002c0ac85a0801709fc11080b5112500062bb85e50b5a015c000805b0f8e002c00c822d0442013c9b08b03016a401422f8085010601742b983670676097c9e38069204d0066000800f04ee15543a68a58801701347e282b70446151c015800b255a11740ba400b856e01344f182a9014a02d40ba823d04760f3c2428568800b04cc17480c10592080c125808703ba168c0058005049e42bc0eb4005800a092c00c80cf03f2114c04581e6801704fc17780f503fa118c00c824b0406021c0ee80cf03f2002c0b680e30322028c0f3416d8406) (ReplayFast.packedGroup 6 0x8e11583168007445c18b8007222e04c4009936505c207440118269058e000a011d117002a004c068838703ed0056009800701a2005405b81d1004609a40bc802b222e0694098402b800e008c134936505c2004c00a80b703a20484068809f04fe00ac098830b0542230c03f89748057005404e80230026034452e4023800e005401181310032445a011c2c7000e005405b81d126ca0b84009801900073afc0c181d50006073c342852f209e141c12d848b1a85000e0bd849516761eb437c871d00050066003936505c2004c05b81d1033606cc12d81cf065a075200ac00726ca0b84009801504d20b1c972933125063d2c0e881cf0336060c118825a802b001c7ab813100260c2c9b282e104ea0a842b7936507ee0afc4ba40138026001c0ea40138026001c0e781df237e3d3c7508f5b09de06bc16280b504d207440ec825b02620b842038167038a09d446d884511a9004e00381df1d423d6c13481d1030214940038013057e077c88a831d002a076413482530262101c0e282a106ae251c4a586d71b61004e0038f210096077a004c28b1efd001e15f8009063a0364009801900120c74762858b057e4ab4003842f04fe0a2401185f50c5e108423b886680470a242e385c90c46151478184bf07020fe416b8341065e050c011812100530924a04821e8047230445e85d3117d00662c580e900123b1400982bf255a17a413f80230bea033400c8a768047001c00984590bd200242c5815f1d8a068c15f84210d7e084c2048693149228cc056847d1eaa0062004c58b00260afc956802b001217d4011801508420a2413f89770c5e068c20482128047002400980f704fe0afc9568289005611dc4324009804600ac2c58007057e3cc42e4854b0ca600a475080c7006601a400485eb08ea21f2019c55d09b20212014c2bf0b923cc43118007085e005402940238056162c00982bf255a01c400a802303260934087840704ea0b740c9815703b2071449d8845128d008e15f80150056162c00992ad000246fc7b981f703b2108435f80330cde41648398029004608a405484fb08ee099c041862f015a277c2e989dc8107057c10985eb13ed00ce144827f130225d44bb89830c2a0e64317834a8057162c00982bf255a00cc038808f002a02447b9842101061afc317802b051209fc29789f3133a1aa44cd402b802a3dcc04185eb0ca619bc82c9073004602a427d80a308ee0a840154091849a0a8408740159eae088c00a408f8b16064c15f9339237e036400c4071a5ca01c40c9899908ee4cc2038c071011e11dc5a4408f818e3a8416e829503da02240ab40718026031c07b82bf2662029c791810f03da447c14d8275081e0ec443340338026001c15f84e100663d5405280a71e460c5c025911f052e0a6ca2d81b906da0dfc1d88393018e152c038827f121201a2019c4750065021614280eb0ab900ce01980b708ee0022034c2b3129a0b92004c0c71d42001c15f92ad1e6217242a58069052e0a6ca2d858d06da0efc7bb83b304d60b5c1a0832f028601c40f187e701b607c40044071850a03142ae4069857e17243298f310a96031c07b8ea10026001c9568023015205841df83c905320fdc03482850aba1364088406980d20acc172832d02a500ce05b8007002610bc15f92ad002a089c111801900660a4c58b83f700e2020c2fa8db10cea222a041c13d0542048a038c47500d3103c294827f132900ce05b82bf002a088c00c8007085e00cc150840700d21084091865d08ea028a019c2bf000e10bc019813d00d3083c4f28db080671a942f5847708ea00ae04781268033068c150812880270afc956801300963a8450e80a5002a088c19382bf255a004c7508a1d237e009c02580a5047a3d6c10b840700320a6423b85c908ea0574480852513b5006615f92ad00263a8450e804b014a00541118227047a3d6c10b8407162e006200ac477068d004e15f92ad0026162c10b4013802a009c15f92ad002608f409a80070e7603641104015857e4ab4009823d080e078400a85f50842006423b8f5680330a241108327038500562f480ab0512088419383d880270afc956813501b20afc9568387000e0a2411082770ab2004c01393390366413c10b825902ba07640b1821d11a9004e15f92ad000e0c4c18b894d042d001e15f92ad000e05d47a580b7042e41e409a822f00260e1c18980c7021602240ae4013a55a0c9c956823d026a0a24110862b04ee22ba003c01320f2004c7ad820b01a2001c20382f7057e012c0528a1d1d420534a0484570aee08b437189eb019a11f42108a2c802703cc13f80130db6459c0a64013862e004ca04908b0296092418b80132812122c0708241039a11741824013843e04a48b4811a801b00cc2ac845904f2425c42388f30f121e04007800d0e963c3411b40078396407c0f24001802a000402e80690026001c09a901f1bba08f2003c5ad000208ac00a802b009e0064003404f8a963d34180401984ea00cc15285e5233a3c6a003c01500020a9402e8275089a00cc009806904560a2401585e50b4616b400c83cf1e9a122c2a58f1b0f961f3c3e887d50f3a1be43a38f370eb22d9c003823505ea003c10d840d080601cc0fa811f09ee1df43ad86310ebd0066180842512f5004e034800104560a2415285e5002a01742d185ad02f6))) (q (q (ReplayFast.packedGroup 6 0x109c0378005011a0aac04a40c189a6168c046842700763f5c960846b0e161e0404d85b1087102e683c8174810712840ba402380de00140468259043a137c077400f8106003c011821704760574832928707ea033416b810b013a02e4197840f0a4e26ac0604083801e0fe4943400f801e0882011c00f044208ec01180cd0215008e1708023047a0574007822101061a9434982b920ca4a1c35f83f505ae0a9c204835513c1008e0ae9289001e088406a802302ea0074041810b0a464a5494383b704b2233c1b68b3f026903560118175001e17d433d808304420b0c57b85cd026a4a242a59011003902160da80d4801f08ac007828901060a8c13b80c7057a1afc04e8982801f08f417080d1001e016410b400f801e03441568387004615040ba855901b6007433c8085162223ec06c840081b71564156920101b3114c12240858a8219e45989378801f0344156810b05c209140ae828d003a021410b802302ea15645bb8453001e10041e68161256204d2042c0d102160574146801d013a0e1c0f0817d0816021406c837b229a066419883f9083e245206cc10b02ba149c20580d1051a007417082450aee179c04e8387045604d418580d901b60c3487b93ff09fe11cc2e240db943611cc51040d98d364a142fe8603064615ec508408583c20574170810b04b2076410e8085264614bc7c392ae81a301bc00240c58bd215642bb84530b421f143e187450f1a4fe478f40c1947e11fc44740b980de0b8404e80bb0bd222aa056c55302e902ae05981748153434415382a304d20fa409840a7a6ea0b52052c2a72165028e05982e2813f00ec0178174813b042c0ae869305c1024600181a105be06040c382cd1eb60aba047d1e5208201e2037c06f00020b82043c1650556505c170408582160b840ae8089026901be00182e2804705740378023267a0072011c08300de08bc1108023051a263411e406f810e007429b8083010a08f4153810508ba41e411784a1022a01bc09a82210512181430382e104ee0c2c8d7869b0af613fc4ba810b048a1704761408785c213840418085047a032400183e104420a3408585f5051217a413b88f520f206f2042c25909be000c043823b08ba41e4117813504420a8c0a7836d057a0a6c182882e8107000c0fe406f89420c4421e405f8e121f4c79d405b926a291c97789f480a34b9c79c93568057024c015853d0a7602ec005c45321fa4d5401d800b0aee4dd4171822102ba042c34989eb05721afc454402b88a643f49aa803b158200ac005857726ea0b8c11085f520ca27ac15c810b26ce0b5c028823d06aa0a9c20489dc80a3114c87e803b00164dd4110935505c627ac483823b01c60edc09a897d003a2cac102400b88a643f49aa809305c204dc098827f2076434400586f7054e152c381826923ca4a5436083b712d900ae229802b09c22ce4028845326aa0b8409b827f21a2002c14f854b0b8d014622990fd26aa00ec9ba82e30476088409a80511542088c1db928712d6033415c83470aca07a2015c45321fa4d5401d802b26ea0b8c11080ab003900ae22990fd26aa04c40e780ab026d0056046817f23ca1c2c7eb4013802a00ac0098023804617d400180050166016c120826d048a031c06681cd02360624a2f82750e0a1e1414485e9212e23d4438814d041211c483c88bf134a0924037805e80b7020c042805b01fe000c00284571fb6033409840838166020c11d808f026a41e40ba8fef019a0882047c23b000600140c280cd0bd215dc2fa8003000a0a2411082771fde2bfc4e181750e121c1406392b708ba1d2c38e823d089210f2041c003009f4b1c0024023800600140e9813901664b1c08540138056008c269804f000a0234041808f0026021403f8c290e0202cc0ba907905563eb409a407f81660912009c08d0046134c048807f05561fbc859849f0e020b2c94d801281234d1c136408f811a00ac01d808f04da48b4042408f8aa610bc01184d301721f2c3c081c909ce10e2042c0b305c1020e09b82d501664b1c171404f816e3d6c042813705aa0abc05982e300b64cb413f85e908ae15dc27a879301061bac7f8846f009e1682042c0b7000202cc17085ef010a060c22e891b1ec23d2c1348161053e1652042c339287e09a2041d15b05a101fe046802f26862a1c0e6402383aa0064002801502a600ac01181550bea01fc14f82a70b9219ec093407f803200140b580b321a20572011c1d5003200140b5802b004602cc0ae4023855617942d1808d005e008a015c0150056054c0b581d502be10a400c8005011a05fc03881550b460aac03b92e709c643ba038c15f00d3075400c800501f2031c066812700b2041a015c0150a4a052c109802b00a6085c001800500ce03a40e884e1018e03340d18307025202647f782770e121c14105874b0e3a41e402486ef0509014e0019023000900cea04812880571494166852503a2052c2148001000a023496087010f96168c2f282ab24161fbc2da84eb042e152c8f284630d3a082a011c5f90fdd005629181d5002a001400cc0030002055200ac5230a52057c059815d02d64b1c0ea4013826230a408d400784da294408d4003800e000c09882c50026034406c40038006001c9b282e10026008c0e88015058e06cc0e780191f463d2c0c14015802608ac00a80d103ed) (ReplayFast.packedGroup 6 0x60c9f0822d006e060c29784630086011c2f085a3055601dc037859d0ca609842a584ff2712072c081826f01da11dc00f4073801e42040a6406fa8264272003c05f02fe0c0401391e522461c2422987d305aa3a1c003405f829604a41058fef03a1012e09c81d31fde048a013c20b045a060c025817f004d013629a85f500e900be0b2817d04c9009e13b8aff0e121d5c574818b093e030c1688407018e072a011c18b11960b42008c027039d003600e8023001a001424f8023003a179400680050556168c00787ef0e121f4c2da801105b6153400680050046003c3f78701003a168c017842b011a13543a0402f803a00340088005001e008c15585a30bca0b9c0178fcd0cae197c37987770f7e1dac0068005004600742f285a316de00440938107004600742f2800d000a0aac2d1800f0fde1c243e985b50a961c1c79b802f1f9a196432b8b6f00220ad40718325060601340f0852d01f20a3c06e8b1902b64d24128404d800a138405d804d036e173c41a404d828a0df403d4011803a008c2d1800d000a003c017808d0fde0aac2f28b6f1f9a1c2438087050e16197c32b86590fa61f7c99786f91fae16d4318842d002210ac2a5849f009a039c6f180de809b00bc37987bb0ef209fc859903500e60b4c167835324521042018c1a3025203a404540238046017c063800f003a003400280230062017c1a682bd0d7e0134963813880bf003c0068005005e0074037805f044a09e48b381cc80bf0034002800f003a01bc009805f01061c043c6932d023601640a5405f801e0074011805f00de17d42a0828904fe0cfa041d1bd28be04a2037c05f0046003c0068005003a020c17980cc80bf008c0068005003a003c02f813d00de048c041c2b91ed60b2c052406fa8be1c043c6932d0271017e007800d000a00c400e805f258e073202fc52309a600bc353404d8bce09fc108404b854608b2018c16b001e003400292c70039008e0068005001e00bc053801c801b00740018001001a0c6400e80030002003ca0482d4801b000c00e800100620abc006907905a1003600e8161000600040078023034200c4157819503de10bc025800d019e04b2018c01d001e00c40018001014d008e0008003035a069c0cd82af03de008c245849521160b42011c00300020b346a18018803b008400e8005001e008c0b081cf009a09a40d681a70336077c0e8825b017e08c40c1845d079e122c5b881d4809b000c09b86610bde0aa419c818308ba08fc26981d4804700840e7801d000a000c09b800f04fe17bc02682690cc20aa40118339016e060c0e89351080e152c889404d803a001401081cf001e09fc0018137259204c414482a5203e0aec58381df11d205ec0e84023800604dc0508f591ec204c40ef8ddf0305008601081df001e007400280230262000c970804d26663fac15b819d022d008e00181370a5e03fc0658275054a008c13481b30ce60aec5838ec5045207540ec911f03a2096c0e2893a8047000c09b93330306156c1528275061611641dd4021803a0014007826d000604dc9998183035e41bc7f58130803b008400e81828043003c13680a9268e04da00ec02b04d9003e037800f01060b8c0028021003a14d40118135012a512483c823d0192027c7d587090fa6017c9bc865324160b8202fc023026a41e40ba8021003a14d4041944904b201bc002800f05c6021c10b4023804200740378005001e0b8c1558023042e4ef438482e102021f4c0568f1a8047008400e853501064704170806f000a003c17182ab09d21c040ae825909be02346148244803b003c17185ef003a05740378005001e0b8c155808d0046233c02f8175013e109c04d870125820b8202fd07900bd008e00e805f004608f405c806f000a062400782e30076004c2a8405f80de001400782e30556057409a80d51f5a1c1c79b809d02ea12547cf933b0b5e017a04ec06f000a003c17182ab1f5a1c243e9808308ba0382011cb19032e02e4110800f05c6020c217855b0046194c04e842507d5027629d80208047003c171855b00de287c002402180de001400782e30556057408585f101b608f401081750046007432c8523155e096458c83d70441008e010817501b608f40ae808305c2008c28081610362067c0d580d104b1008e0ae82e1001e0b8c2d1809d004205d4213806f000a027c06d823d021617c415580830a4214dc0118797185d008600782e305c2168c06d823d021617c403780050556020c83c845d026a10fc21e83b50042152c00e91df0fe5036e00782e30216036c2d182e081b7003c17185f100de00141dc813520f201bc002800f05c6196c15585f10b6e1f5438580da81c310f49a582e081b748fc0ba405f80de001400782e30556017c7d64017838a45140a48f8303f6005c1ee82ed04710366203900905d607fc0e3812a81a3085c213800f00de03445dc8641174d034626f8217038a003c06885a30fae2f9a068c42705f6224204ac5352479020e068848b01b605d404a82ab2442020c06d845302e9025600782e28107025404180d1001e036462040db8942025206cc48b0aa6322204ac06f000a007406c809502ea12a406a40d9801e0b8c170809502ea168c2f282ab0952117409a87990a9640f4195409585c2003c171809502b903560378005030a04d204ac01d09a6)) (q (ReplayFast.packedGroup 6 0x26d200bc023041500560148015002300440e7802b000a4b1c1214015801a006400e8017004a07940ef82af016600042d18285002a0012012c00d00da134c0598463004a0b04073818304160b44292817b000200140468023055601449de853b025e197c32b8701091e4b04614842d104e1d9422d4025801a02cc2698025000a4d840098161062a1ebc0188001015d00c600681370ab62dcc0984025892a061401280c11d5a0742012cead0599005e00c801d006a00c40018005011a003403684d304f609c40f281df084e00ec0598463050a14940bf8a0923ca0cd438487010e0e00943ab874b1e1a1d042d5873f043e16a4151807d002e1c8c14380d91bca0a0201ac003000a003400c801d0062079401d80b308c60a140bf91e5066a1c1421880250f0a0a0c18d4031801a02cc2318031000600140068025004d00c600680b30006001401b8495007d006600e802902ae0a3c0ad81d5001a125400c80b3000a057c0c281eb23ca404412887071e6e154c0aa803102a6085408940318052055c00680b300e10076014801d02ae0a3c22e800d0166057c0ea8019000a0034802854b23d61c243e98757005a0554870810700d209dc1518ae902a500b61558f1a803b00a400e8243005a00741368031000a000c00082d48063052c124800d20ba122c702402d803a00b4006806d00fd00b600e8029048500760168ac1091600a400e80050056003495682b7006100ce0e8813714c209a2018c029005600349b08161016a02cc9a8854b000600c40ef81d1026204dc01e90a30f621eb43a5871d0c7a13b41344031805200ac0069361016a02cc9a8800308ba000415782cd025a149427680fb0b360c2c20392b70aee285c508853b041900ae00181cf00ba0b7a00ec029006214f4059800f001a0074015808d08ba08bc81e82df256e15dc22b934301a6142c52a4031891600a40198035045600c401c8295002245a40e740398852134c2928039240e077a01cc3a50f521494269808d2582481c15740318052064c14281d1059a00dc5438030806b02342148029008200d40c9828503a20b3426982b10f9100d60148035005210a4020803906690106046810f026204b409492c1152100ce22e80330882122c0148567006a010410f8e05025101062458039007f134c19a82850026481a01ac0110056073a019c02900920154007800d00560072016c02920ba003c00681cf08ba10fc02a802ba812043a014c035005a00ac01f800f0052052c6608032805300fc0078035005a00ac6609333000a00a48b4817702364f8410c82d4807f417c01540358056417c00e402d805a09b4016802b1982046c015845d094210f42a59333000a4cf424f824905aa035c2a48aff149e0732016c02b005a417c999804f001d00b6059801c805700ac016820b007e00ac0078035000a060c963814c807f01b40554035800601bc168402b805a00ac01a803f0082010c0e885e50aa6505c0b0852f1231010e021806d20520082021c0b3001d010601a82cd055e055409b82fd05f2028c2f4808d084e3f7c1d08459206a3d0c38087050aae153c91083df059e16ac37c849100f217ec092811c807f00b40158035000a00fc166904d212a003c0968275026e031416a403f805a000401f904d003900fe00081d0806b0a7c01a800526720b3420e82a503464b840944035855634141518155055e04b458c81ef01ae137c8f287011e1a3ad4407402b806a00fc001802b000900fe0018005006a00b401f804105460a9c1208247023602140e64041806a00b401f800f000600147ef87090eae14dc22c827f074248842a5848b04e64dac09c856b039900fe0078053029500d6059802d08c6009402f402d808e00b401f800f006a00849ba8248807f0924231852f051e00fc1578003000a077c021804d056601d45058329209e0a1a01fc4e103be0174002803b0f8d00b601680470082003c010803f000a05dc8e580e505a900fe01f84e100ba029a020c02d008e1384030800528ca4d8405a81b30082017400c81ef034245cc399874b1fe20c041c5812c808304dc17f815103aa096c1349173080e1ccc397874b0ee61c747f88041026101860bb91e50e0a1e1403082ab282e4e04136406182ee47943808f0d08c614bc0aa82f905fa0b5409b9173008617a40f7817723ca1c1405e808d084e1c042d5878d0e121f7c3ab8577152e114c2fb869500ca448c5d186830a9e2644682827d0dc900b6023807308c60784001800502ee14bc8f2804d0e121c1c3b9873f005a010c03081d503a6194c3428527081e09a421081ff054e24341d684fd141d00b6001800502ee01cc016846300ee07547f78025020d01de001800502ee47943808f0d00e6118c026802d0a5e45cc03a81d304b6114c293904f0d6901d62ef8003000a4794383873f0e121e842318075004a012a03ac1e10a4e103c34981ff0d8a046431f84cf09a2120c25b833d040e185c51f402d88c6078400180050a5e05ac136804323ca17d438381390e7e149c5058693218e095c01681c1262a02c2039c003000a05dc0078121011d011e02381e500e605340079169030501ce1688003000a05dc0ad81e10a5e118c0c180430bea062c29380890d260984016904f1eee3e1c94281cb08ee0e3a023c047000a01be0008182808f07940ad807302ee) (q (ReplayFast.packedGroup 5 0x741098019034627340af401d801200540bf809b0e121d5c00e83b70c5d007600e81d30bd20bc200ec5f305e1006e004800d0166002c00a90790316082c01385f3081e4b9c8499030802700240068463002a04ec05990790546019c009801d00360edc013401d802a011407e8320803700248fe87050f0a00ec0408015001a04ec022800b0036114c21b92790a96153c245892f216204c412a8577009647f4382878524f21c1c79b87010f1a05fc26b8a0b00c5006e08d8019876e0052009c009001a005483c82d1000e3412008c0091a0a06845688154801f17b42a980090cb2287a005c01520f2003c00582d1029a000c00285f50a76002400681830166009c00990930035003e005853b0012138400a800f0022003405980450276118c05a800500760c1c8f287010e0e1e3479b80190bea004c03884d3213e13c4329848b0b8a172492b84cd0a96190c1f1918101e10066004800d08c602cc00a813703420b342f482d502062a5c13780571edd0046007800b001214ec00a800d016604ec231801f1f36120413780570bbe17d441f82cd026e0b540818b77000a2dcc096400f8022003c00580c7000f2c0c00280b30012005483c82cd02fe0b5400384531d4d0046004806d0019002e00580050022000400a90790305004600580050012004405a800c8023002c0028001002a3d6c2d6800925b650f412d84d90aa617bc00980328017002c00a80b3001241e4008820b02fe0aac04c87090fa6009c0c1802d206e152c19281ca80230aac23d84530076025c38487d326fa09b2005c00d0013004400a935b0022007400c8009002a1294297800b059a019c2f48173238e068c01082132072003a005c01900120054a2584a520f2002c51891c7005e0b440f781a102aa47942f484071682016438082cb025a3c34111830f0539002e0048093002a41e401080bb00460b4400582d480470024049802101760054252852f1fc6512c0ec907902e610843178889111e215428986b1001605aa010c7e5002900660048015289641e40e88183026e013400c81d4803b00440048015289641e400e81d10306096c0b2912504d900760088009002a14bc83c85a3003a18d42f086530042027c7e74021802a129404a87e4803b00440048015055601ac0048093002a512c83c801d0faa1c2c91f83a2803b168c904401983a6060c505825a80130054a2584a50a5e41e400280031e9e06bc8df80b50a0e076400e8155059a07bc0e2800303de0b34007801904fe06840b3840711b6002446a401d800a00547a780b50002008200cc00f053e00540018911077a1094180828904fe263c4a088f1028e) (ReplayFast.packedGroup 3 0x2c0018001000a16b4004800d01660aac0038011001e505c0bf82128023002400a9079002d001e0008005002a41e40e9800f03050006004800d002a41e40009361255a074c0c181d502c20a7c2f986ca8007002400680b300161384003800500062c0c9568137021a17dc34581a10122494c14f85e90cba016a003c009001a002c00a90790026006408682d1000e004200cc009001a118c0058015003600ec00c801d02fe026c38487010eae1e3400f804b081e2ba4061826f0236479c7b7401f83a6267c098401d80120034059801520f2017a00cc01b0076002400680b30016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30928 : (runProg 6 (evenMask 217) (s30928,get4 s30928 0) p30928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4145 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6287 := (m.poolC false [12, 54] [58] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h38 h52 h85 h88 h102 h103 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30928 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z804,Z5520,Z804,Z804⟩,⟨Z1606,Z6779,Z1606,Z1606⟩,⟨(R u121 Z2933 121),Z7350,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z188,(R Z4819 u8 8),Z188,Z188⟩,⟨Z1018,Z5843,Z1018,Z1018⟩,⟨(R u104 (R Z2063 u102 102) 104),(R Z6912 u111 111),(R u104 (R Z2063 u102 102) 104),(R u104 (R Z2063 u102 102) 104)⟩,⟨Z3202,Z7530,Z3202,Z3202⟩⟩,⟨⟨(R u27 Z531 27),Z5115,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6172,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2377 u102 102) u109 109),(R (R Z7051 u71 71) u119 119),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨Z3372,(R Z7852 u119 119),Z3372,Z3372⟩⟩,⟨⟨Z687,Z5325,Z687,Z687⟩,⟨(R u85 Z1487 85),(R Z6562 u119 119),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u52 Z2649 52),Z7185,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z21 65),Z4379,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z859 65),Z5649,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1656 u88 88),Z6805,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u121 Z2976 121),(R Z7391 u111 111),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4888 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u24 Z1106 24),Z5966,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u108 Z2154 108),Z6940,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R (R Z3262 u111 111) u119 119),(R Z7692 u111 111),(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩,⟨⟨Z576,Z5165,Z576,Z576⟩,⟨Z1357,(R Z6226 u119 119),Z1357,Z1357⟩,⟨Z2435,(R Z7076 u71 71),Z2435,Z2435⟩,Z3425⟩,⟨⟨Z708,Z5375,Z708,Z708⟩,⟨Z1518,(R Z6701 u119 119),Z1518,Z1518⟩,⟨(R u52 Z2670 52),(R Z7213 u119 119),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4762 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z921,Z5739,Z921,Z921⟩,⟨(R (R Z1761 u97 97) u102 102),(R Z6853 u99 99),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R Z3075 u44 44),(R Z7442 u119 119),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u1 Z417 1),Z4951,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1138,(R Z6093 u119 119),Z1138,Z1138⟩,⟨(R u108 Z2260 108),Z6989,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3284,(R Z7730 u119 119),Z3284,Z3284⟩⟩,⟨⟨(R u108 Z611 108),Z5202,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1390 91),Z6296,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u104 Z2481 104),(R (R Z7123 u71 71) u111 111),(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3483⟩,⟨⟨Z724,Z5404,Z724,Z724⟩,⟨Z1537,(R Z6732 u71 71),Z1537,Z1537⟩,⟨Z2794,(R (R Z7260 u99 99) u111 111),Z2794,Z2794⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4780 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z970 91),Z5779,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u108 Z1859 108),(R Z6887 u71 71),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z3178,(R Z7480 u111 111),Z3178,Z3178⟩⟩,⟨⟨Z482,Z5067,Z482,Z482⟩,⟨(R u24 Z1210 24),(R Z6132 u71 71),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2329,(R Z7025 u119 119),Z2329,Z2329⟩,⟨Z3316,Z7767,Z3316,Z3316⟩⟩,⟨⟨Z671,Z5273,Z671,Z671⟩,⟨(R u91 Z1425 91),Z6377,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2577,(R Z7160 u71 71),Z2577,Z2577⟩,Z3574⟩,⟨⟨Z777,Z5463,Z777,Z777⟩,⟨(R u27 Z1559 27),(R Z6755 u99 99),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2860 52),(R Z7298 u99 99),(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3886,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z814,Z5577,Z814,Z814⟩,⟨(R u24 Z1621 24),Z6787,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u121 Z2945 121),Z7356,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z192,(R Z4852 u8 8),Z192,Z192⟩,⟨(R (R Z1038 u88 88) u116 116),Z5851,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R (R Z2112 u97 97) u109 109),Z6917,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨Z3207,(R (R Z7537 u99 99) u119 119),Z3207,Z3207⟩⟩,⟨⟨(R u91 Z546 91),Z5127,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1307,Z6177,Z1307,Z1307⟩,⟨Z2383,(R Z7057 u71 71),Z2383,Z2383⟩,Z3378⟩,⟨⟨Z691,Z5346,Z691,Z691⟩,⟨Z1501,(R (R Z6581 u99 99) u111 111),Z1501,Z1501⟩,⟨(R u52 Z2654 52),Z7191,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4569,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5703,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6834 u111 111),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2980 121),Z7401,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z4897 u8 8),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u24 Z1110 24),(R Z5993 u99 99),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u108 Z2158 108),Z6945,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z3267,(R Z7699 u99 99),Z3267,Z3267⟩⟩,⟨⟨(R Z588 u44 44),Z5175,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1377 27),Z6234,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2451,(R Z7081 u71 71),Z2451,Z2451⟩,Z3439⟩,⟨⟨Z712,Z5381,Z712,Z712⟩,⟨Z1524,Z6715,Z1524,Z1524⟩,⟨(R u37 Z2712 37),Z7242,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4766 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z927,Z5749,Z927,Z927⟩,⟨(R Z1786 u39 39),Z6871,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u57 Z3112 57),(R Z7448 u111 111),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u65 Z441 65),Z5008,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1147 u88 88),Z6099,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u108 Z2266 108),Z6995,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3291,(R (R Z7736 u99 99) u111 111),Z3291,Z3291⟩⟩,⟨⟨Z639,Z5214,Z639,Z639⟩,⟨Z1394,Z6328,Z1394,Z1394⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z7128 u71 71) u99 99),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3493⟩,⟨⟨Z732,Z5413,Z732,Z732⟩,⟨Z1542,(R Z6738 u71 71),Z1542,Z1542⟩,⟨(R (R Z2803 u102 102) u117 117),Z7280,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4789 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z979 91),Z5783,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1885 37),(R Z6895 u71 71),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z3184,Z7512,Z3184,Z3184⟩⟩,⟨⟨Z495,Z5073,Z495,Z495⟩,⟨(R u24 Z1219 24),(R Z6145 u71 71),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2342,(R Z7030 u111 111),Z2342,Z2342⟩,⟨Z3322,(R (R Z7785 u99 99) u119 119),Z3322,Z3322⟩⟩,⟨⟨Z675,Z5294,Z675,Z675⟩,⟨(R u91 Z1429 91),(R Z6395 u119 119),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2587,(R (R (R Z7165 u71 71) u111 111) u119 119),Z2587,Z2587⟩,Z3589⟩,⟨⟨Z783,Z5481,Z783,Z783⟩,⟨(R u27 Z1570 27),(R Z6762 u119 119),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 (R u24 Z2866 24) 52),Z7309,(R u52 (R u24 Z2866 24) 52),(R u52 (R u24 Z2866 24) 52)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3891,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z826,Z5603,Z826,Z826⟩,⟨Z1629,Z6792,Z1629,Z1629⟩,⟨(R u57 Z2950 57),(R Z7364 u99 99),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4861 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1073 85),Z5863,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z2126,Z6926,Z2126,Z2126⟩,⟨Z3211,(R Z7558 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u91 Z555 91),Z5145,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1331,(R Z6197 u99 99),Z1331,Z1331⟩,⟨Z2389,(R (R Z7063 u71 71) u111 111),Z2389,Z2389⟩,Z3385⟩,⟨⟨Z700,Z5359,Z700,Z700⟩,⟨Z1505,Z6662,Z1505,Z1505⟩,⟨(R u52 Z2659 52),Z7199,(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4751 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z904,Z5714,Z904,Z904⟩,⟨Z1726,(R Z6839 u99 99),Z1726,Z1726⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7408,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z326 u39 39),Z4914,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1114,(R Z6023 u119 119),Z1114,Z1114⟩,⟨Z2188,(R Z6954 u111 111),Z2188,Z2188⟩,⟨Z3271,(R Z7704 u99 99),Z3271,Z3271⟩⟩,⟨⟨Z593,Z5184,Z593,Z593⟩,⟨(R u91 Z1381 91),Z6252,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2473 108),(R Z7089 u71 71),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3446⟩,⟨⟨Z716,Z5388,Z716,Z716⟩,⟨Z1529,Z6721,Z1529,Z1529⟩,⟨Z2771,Z7247,Z2771,Z2771⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4770 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z932,Z5760,Z932,Z932⟩,⟨Z1818,(R (R Z6876 u111 111) u119 119),Z1818,Z1818⟩,⟨(R u121 Z3144 121),(R Z7455 u99 99),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z459,Z5038,Z459,Z459⟩,⟨(R u24 Z1156 24),(R Z6105 u71 71),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u108 Z2275 108),Z7000,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3302,(R Z7754 u111 111),Z3302,Z3302⟩⟩,⟨⟨Z644,Z5221,Z644,Z644⟩,⟨(R u27 Z1398 27),Z6340,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2547,(R (R Z7135 u71 71) u119 119),Z2547,Z2547⟩,Z3545⟩,⟨⟨Z744,Z5432,Z744,Z744⟩,⟨Z1546,(R Z6745 u71 71),Z1546,Z1546⟩,⟨Z2810,(R (R Z7285 u111 111) u119 119),Z2810,Z2810⟩,Z3814⟩⟩,⟨⟨⟨Z161,(R Z4795 u8 8),Z161,Z161⟩,⟨Z992,Z5788,Z992,Z992⟩,⟨(R u104 (R u103 Z2044 103) 104),(R Z6900 u71 71),(R u104 (R u103 Z2044 103) 104),(R u104 (R u103 Z2044 103) 104)⟩,⟨Z3193,Z7519,Z3193,Z3193⟩⟩,⟨⟨Z506,Z5082,Z506,Z506⟩,⟨(R u24 (R Z1225 u8 8) 24),(R (R Z6152 u71 71) u111 111),(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R Z2351 u38 38),(R Z7038 u71 71),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3339,(R (R Z7796 u99 99) u119 119),Z3339,Z3339⟩⟩,⟨⟨Z679,Z5303,Z679,Z679⟩,⟨Z1457,Z6509,Z1457,Z1457⟩,⟨(R Z2591 u116 116),(R (R Z7172 u71 71) u119 119),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3602⟩,⟨⟨Z790,Z5493,Z790,Z790⟩,⟨(R u91 Z1585 91),Z6768,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u24 Z2874 24),(R Z7315 u111 111),(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4199,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z830,Z5636,Z830,Z830⟩,⟨Z1651,Z6800,Z1651,Z1651⟩,⟨(R u57 Z2956 57),Z7385,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4876 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R Z5934 u111 111),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨Z2137,Z6932,Z2137,Z2137⟩,⟨Z3234,Z7565,Z3234,Z3234⟩⟩,⟨⟨Z565,Z5153,Z565,Z565⟩,⟨Z1350,Z6221,Z1350,Z1350⟩,⟨Z2401,(R Z7068 u71 71),Z2401,Z2401⟩,Z3412⟩,⟨⟨Z704,Z5369,Z704,Z704⟩,⟨Z1513,(R Z6668 u119 119),Z1513,Z1513⟩,⟨(R u52 Z2665 52),Z7205,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4755 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z908,Z5734,Z908,Z908⟩,⟨(R Z1737 u38 38),(R Z6846 u119 119),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7435 u99 99),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u104 Z397 104),Z4933,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u85 Z1128 85),Z6044,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u108 Z2252 108),Z6982,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3277,Z7722,Z3277,Z3277⟩⟩,⟨⟨Z605,Z5191,Z605,Z605⟩,⟨(R u91 Z1385 91),(R Z6273 u111 111),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2477,(R Z7094 u71 71),Z2477,Z2477⟩,Z3469⟩,⟨⟨Z720,Z5399,Z720,Z720⟩,⟨Z1533,Z6728,Z1533,Z1533⟩,⟨(R Z2778 u38 38),Z7254,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4776 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z941 27),Z5771,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u52 Z1834 52),(R Z6883 u119 119),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z3172,(R Z7460 u99 99),Z3172,Z3172⟩⟩,⟨⟨Z475,Z5061,Z475,Z475⟩,⟨(R u24 Z1202 24),(R Z6125 u71 71),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u37 Z2285 37),(R (R Z7007 u99 99) u119 119),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3308,(R Z7760 u111 111),Z3308,Z3308⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5261,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1421 91),(R Z6344 u119 119),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u52 Z2557 52),(R (R Z7142 u71 71) u99 99),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3551⟩,⟨⟨(R (R Z772 u71 71) u111 111),Z5454,(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,⟨Z1552,Z6749,Z1552,Z1552⟩,⟨(R Z2829 u39 39),(R Z7292 u119 119),(R Z2829 u39 39),(R Z2829 u39 39)⟩,Z3820⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4801 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u52 Z1005 52),Z5819,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u104 Z2054 104),Z6906,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨Z3198,Z7525,Z3198,Z3198⟩⟩,⟨⟨Z510,Z5086,Z510,Z510⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6162 u71 71) u119 119),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2367,(R (R Z7044 u71 71) u99 99),Z2367,Z2367⟩,⟨Z3353,Z7841,Z3353,Z3353⟩⟩,⟨⟨Z683,Z5317,Z683,Z683⟩,⟨(R Z1473 u21 21),(R Z6527 u119 119),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2613,Z7178,Z2613,Z2613⟩,Z3614⟩,⟨⟨(R Z799 u8 8),Z5513,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1592 91),(R Z6774 u111 111),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2915 57),Z7343,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z806,Z5535,Z806,Z806⟩,⟨(R u24 Z1614 24),Z6782,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R u121 Z2939 121),(R Z7351 u119 119),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z189,(R Z4827 u8 8),Z189,Z189⟩,⟨Z1029,Z5847,Z1029,Z1029⟩,⟨(R u121 Z2093 121),Z6914,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3203,(R Z7533 u99 99),Z3203,Z3203⟩⟩,⟨⟨Z534,Z5116,Z534,Z534⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6173,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2379 u102 102) u109 109),(R Z7052 u71 71),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,Z3373⟩,⟨⟨Z688,Z5326,Z688,Z688⟩,⟨(R u85 Z1493 85),(R Z6563 u119 119),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u52 Z2651 52),(R Z7186 u119 119),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4395,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z5671,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1657 u88 88),Z6829,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u121 Z2977 121),(R Z7395 u119 119),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R Z4894 u8 8),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u24 Z1107 24),Z5968,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u108 Z2155 108),(R Z6941 u111 111),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R (R Z3263 u111 111) u119 119),Z7694,(R (R Z3263 u111 111) u119 119),(R (R Z3263 u111 111) u119 119)⟩⟩,⟨⟨Z577,Z5171,Z577,Z577⟩,⟨Z1358,(R Z6227 u119 119),Z1358,Z1358⟩,⟨Z2438,(R (R Z7077 u71 71) u111 111),Z2438,Z2438⟩,Z3432⟩,⟨⟨Z709,Z5377,Z709,Z709⟩,⟨Z1521,(R Z6709 u119 119),Z1521,Z1521⟩,⟨(R u37 Z2703 37),Z7214,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4763 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z922,Z5743,Z922,Z922⟩,⟨(R Z1762 u97 97),(R (R Z6854 u99 99) u119 119),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u108 Z3097 108),Z7443,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u1 Z424 1),Z4953,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1139,(R Z6094 u119 119),Z1139,Z1139⟩,⟨(R u108 Z2263 108),(R Z6990 u119 119),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3288,Z7731,Z3288,Z3288⟩⟩,⟨⟨Z612,Z5204,Z612,Z612⟩,⟨(R u91 Z1391 91),Z6308,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u57 Z2490 57),(R Z7125 u71 71),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3488⟩,⟨⟨Z726,Z5408,Z726,Z726⟩,⟨Z1538,(R Z6733 u71 71),Z1538,Z1538⟩,⟨Z2797,(R Z7262 u99 99),Z2797,Z2797⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4783 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z971 91),Z5780,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z6890 u71 71),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z3180,(R (R Z7481 u111 111) u119 119),Z3180,Z3180⟩⟩,⟨⟨Z483,Z5069,Z483,Z483⟩,⟨(R u24 Z1212 24),(R (R Z6133 u71 71) u99 99),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2332,Z7026,Z2332,Z2332⟩,⟨Z3317,(R Z7768 u119 119),Z3317,Z3317⟩⟩,⟨⟨Z672,Z5276,Z672,Z672⟩,⟨(R u91 Z1426 91),(R Z6382 u111 111),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2584,(R (R Z7161 u71 71) u119 119),Z2584,Z2584⟩,Z3575⟩,⟨⟨Z778,Z5468,Z778,Z778⟩,⟨(R u27 Z1560 27),Z6758,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2861,Z7301,Z2861,Z2861⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3887,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z815,Z5594,Z815,Z815⟩,⟨Z1622,(R Z6788 u111 111),Z1622,Z1622⟩,⟨(R u57 Z2947 57),(R Z7357 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z193,(R Z4855 u8 8),Z193,Z193⟩,⟨(R (R Z1040 u88 88) u116 116),Z5852,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z2117,Z6921,Z2117,Z2117⟩,⟨Z3208,(R Z7552 u111 111),Z3208,Z3208⟩⟩,⟨⟨(R u91 Z548 91),Z5136,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1324,Z6189,Z1324,Z1324⟩,⟨Z2385,(R Z7058 u71 71),Z2385,Z2385⟩,Z3380⟩,⟨⟨Z697,Z5347,Z697,Z697⟩,⟨Z1502,(R (R Z6583 u99 99) u111 111),Z1502,Z1502⟩,⟨(R u52 Z2655 52),Z7192,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3641⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4573,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z883,Z5710,Z883,Z883⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6836,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u121 Z2981 121),(R Z7402 u99 99),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4900 u8 8),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u24 Z1111 24),(R Z5995 u99 99),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2161,Z6949,Z2161,Z2161⟩,⟨Z3268,(R (R Z7700 u99 99) u111 111),Z3268,Z3268⟩⟩,⟨⟨(R Z589 u44 44),Z5177,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1378 91),Z6236,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2458 u44 44),(R Z7084 u71 71),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3441⟩,⟨⟨Z713,Z5383,Z713,Z713⟩,⟨Z1525,Z6716,Z1525,Z1525⟩,⟨(R u37 Z2714 37),(R Z7243 u111 111),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4767 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z929,Z5751,Z929,Z929⟩,⟨(R Z1787 u39 39),(R Z6872 u119 119),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u57 Z3118 57),Z7450,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u65 Z443 65),Z5014,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1148,Z6100,Z1148,Z1148⟩,⟨(R u108 Z2270 108),(R Z6996 u111 111),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3292,(R Z7738 u99 99),Z3292,Z3292⟩⟩,⟨⟨Z640,Z5215,Z640,Z640⟩,⟨(R u27 Z1395 27),(R Z6329 u111 111),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2541,(R Z7131 u71 71),Z2541,Z2541⟩,Z3495⟩,⟨⟨Z733,Z5414,Z733,Z733⟩,⟨Z1543,(R (R Z6739 u71 71) u99 99),Z1543,Z1543⟩,⟨(R (R Z2804 u102 102) u117 117),(R Z7281 u119 119),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),(R Z4792 u8 8),(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,⟨(R u91 Z980 91),Z5784,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R Z6896 u71 71) u111 111),(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,⟨Z3186,(R Z7513 u99 99),Z3186,Z3186⟩⟩,⟨⟨Z497,Z5078,Z497,Z497⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z6148 u71 71),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2345,(R Z7034 u119 119),Z2345,Z2345⟩,⟨Z3326,(R (R Z7788 u99 99) u111 111),Z3326,Z3326⟩⟩,⟨⟨Z676,Z5295,Z676,Z676⟩,⟨(R u91 Z1430 91),Z6494,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2588 u116 116),(R (R Z7166 u71 71) u111 111),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3593⟩,⟨⟨Z784,Z5487,Z784,Z784⟩,⟨(R u27 Z1572 27),Z6763,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u24 Z2868 24),Z7310,(R u24 Z2868 24),(R u24 Z2868 24)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4145,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z827,Z5616,Z827,Z827⟩,⟨Z1642,Z6795,Z1642,Z1642⟩,⟨(R u57 Z2951 57),(R (R Z7365 u99 99) u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z247,(R Z4863 u8 8),Z247,Z247⟩,⟨(R u85 Z1079 85),Z5865,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z2134,(R Z6927 u111 111),Z2134,Z2134⟩,⟨Z3219,(R (R Z7559 u111 111) u119 119),Z3219,Z3219⟩⟩,⟨⟨(R u91 Z557 91),Z5146,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1344,Z6209,Z1344,Z1344⟩,⟨Z2392,(R Z7065 u71 71),Z2392,Z2392⟩,Z3386⟩,⟨⟨Z701,Z5363,Z701,Z701⟩,⟨Z1507,Z6664,Z1507,Z1507⟩,⟨(R u52 Z2660 52),(R Z7200 u119 119),(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4752 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z905,Z5716,Z905,Z905⟩,⟨(R Z1733 u38 38),Z6842,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7409 u119 119),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z390,Z4926,Z390,Z390⟩,⟨Z1115,(R Z6024 u119 119),Z1115,Z1115⟩,⟨(R Z2193 u44 44),Z6956,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3272,(R Z7718 u111 111),Z3272,Z3272⟩⟩,⟨⟨(R u108 Z600 108),Z5187,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1382 91),(R Z6257 u99 99),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2474 108),(R (R Z7090 u71 71) u111 111),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3447⟩,⟨⟨Z717,Z5393,Z717,Z717⟩,⟨Z1530,(R Z6722 u99 99),Z1530,Z1530⟩,⟨(R Z2774 u38 38),(R Z7248 u99 99),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4771 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z933,Z5764,Z933,Z933⟩,⟨(R u52 Z1821 52),(R Z6877 u111 111),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z3158,(R (R Z7456 u99 99) u111 111),Z3158,Z3158⟩⟩,⟨⟨Z463,Z5047,Z463,Z463⟩,⟨(R u24 Z1157 24),(R Z6109 u71 71),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u37 Z2278 37),(R Z7003 u99 99),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3303,Z7756,Z3303,Z3303⟩⟩,⟨⟨Z647,Z5228,Z647,Z647⟩,⟨(R u27 Z1400 27),(R Z6341 u119 119),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u52 Z2553 52),(R Z7136 u71 71),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3546⟩,⟨⟨Z751,Z5436,Z751,Z751⟩,⟨Z1547,(R (R Z6746 u71 71) u119 119),Z1547,Z1547⟩,⟨Z2811,(R Z7286 u111 111),Z2811,Z2811⟩,Z3816⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4796 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u24 Z1000 24),Z5796,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u104 (R u103 Z2045 103) 104),Z6901,(R u104 (R u103 Z2045 103) 104),(R u104 (R u103 Z2045 103) 104)⟩,⟨Z3194,(R Z7520 u119 119),Z3194,Z3194⟩⟩,⟨⟨Z507,Z5083,Z507,Z507⟩,⟨(R u24 (R Z1226 u8 8) 24),(R Z6157 u71 71),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R Z2353 u38 38),(R Z7039 u71 71),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3341,(R Z7834 u111 111),Z3341,Z3341⟩⟩,⟨⟨Z680,Z5309,Z680,Z680⟩,⟨(R Z1469 u21 21),(R Z6513 u111 111),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2593 u116 116),Z7173,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3603⟩,⟨⟨Z793,Z5499,Z793,Z793⟩,⟨(R u91 Z1586 91),Z6769,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 (R u24 Z2877 24) 52),Z7317,(R u52 (R u24 Z2877 24) 52),(R u52 (R u24 Z2877 24) 52)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4227,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z833 1),Z5637,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R Z1653 u88 88),(R Z6801 u111 111),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u121 Z2973 121),(R Z7386 u119 119),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4882 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R Z5957 u71 71),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u108 Z2144 108),Z6935,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R (R Z3258 u111 111) u119 119),(R Z7566 u119 119),(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨Z566,Z5154,Z566,Z566⟩,⟨Z1354,Z6222,Z1354,Z1354⟩,⟨(R Z2403 u39 39),(R Z7071 u71 71),(R Z2403 u39 39),(R Z2403 u39 39)⟩,Z3413⟩,⟨⟨Z705,Z5371,Z705,Z705⟩,⟨Z1514,(R (R Z6681 u111 111) u119 119),Z1514,Z1514⟩,⟨(R u52 Z2666 52),(R Z7206 u99 99),(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4757 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z909,Z5735,Z909,Z909⟩,⟨Z1752,Z6847,Z1752,Z1752⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7438,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z400 u71 71) u88 88),Z4936,(R (R Z400 u71 71) u88 88),(R (R Z400 u71 71) u88 88)⟩,⟨(R u85 Z1129 85),(R Z6066 u99 99),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u108 Z2253 108),(R Z6983 u99 99),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3281,(R Z7724 u111 111),Z3281,Z3281⟩⟩,⟨⟨(R u108 Z606 108),Z5193,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1387 91),(R Z6285 u119 119),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 (R u104 Z2478 104) 108),(R Z7118 u71 71),(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,Z3470⟩,⟨⟨Z721,Z5400,Z721,Z721⟩,⟨Z1534,(R Z6729 u119 119),Z1534,Z1534⟩,⟨(R Z2779 u38 38),(R Z7255 u119 119),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4777 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z959,Z5772,Z959,Z959⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z6884 u71 71),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z3173,Z7476,Z3173,Z3173⟩⟩,⟨⟨Z478,Z5062,Z478,Z478⟩,⟨(R u24 Z1203 24),(R Z6128 u71 71),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u37 Z2287 37),(R Z7008 u99 99),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3313,(R (R Z7761 u111 111) u119 119),Z3313,Z3313⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5264,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1422 91),Z6348,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2560,(R (R (R Z7143 u71 71) u99 99) u119 119),Z2560,Z2560⟩,Z3563⟩,⟨⟨(R (R Z774 u71 71) u111 111),Z5457,(R (R Z774 u71 71) u111 111),(R (R Z774 u71 71) u111 111)⟩,⟨Z1553,Z6750,Z1553,Z1553⟩,⟨(R Z2830 u39 39),Z7293,(R Z2830 u39 39),(R Z2830 u39 39)⟩,Z3821⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4808 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u24 Z1006 24),Z5828,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u104 Z2055 104),Z6907,(R u104 Z2055 104),(R u104 Z2055 104)⟩,⟨Z3199,(R Z7526 u111 111),Z3199,Z3199⟩⟩,⟨⟨Z511,Z5089,Z511,Z511⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6163 u71 71) u119 119),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2371,(R Z7047 u71 71),Z2371,Z2371⟩,⟨Z3355,(R (R Z7846 u111 111) u119 119),Z3355,Z3355⟩⟩,⟨⟨Z684,Z5321,Z684,Z684⟩,⟨(R u85 Z1475 85),Z6530,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R (R (R Z2641 u99 99) u116 116) u119 119),(R Z7179 u99 99),(R (R (R Z2641 u99 99) u116 116) u119 119),(R (R (R Z2641 u99 99) u116 116) u119 119)⟩,Z3616⟩,⟨⟨(R Z801 u8 8),Z5514,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1596 91),Z6776,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 Z2929 57),(R Z7344 u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z808,Z5550,Z808,Z808⟩,⟨(R u24 Z1617 24),Z6783,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u121 Z2940 121),Z7352,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z190,(R Z4842 u8 8),Z190,Z190⟩,⟨(R Z1036 u88 88),Z5849,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u121 Z2100 121),(R Z6915 u119 119),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3204,(R (R Z7534 u99 99) u111 111),Z3204,Z3204⟩⟩,⟨⟨(R u91 Z541 91),Z5122,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6175,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2380 u102 102) u109 109),(R Z7053 u71 71),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,Z3375⟩,⟨⟨Z689,Z5333,Z689,Z689⟩,⟨Z1496,(R Z6564 u119 119),Z1496,Z1496⟩,⟨(R u52 Z2652 52),Z7187,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4407,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z866 65),Z5683,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1658 u88 88),(R Z6830 u99 99),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R u121 Z2978 121),(R Z7397 u119 119),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z4895 u8 8),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u24 Z1108 24),Z5976,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u108 Z2156 108),Z6943,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z3264,(R Z7695 u119 119),Z3264,Z3264⟩⟩,⟨⟨Z579,Z5172,Z579,Z579⟩,⟨(R u27 Z1365 27),(R Z6228 u119 119),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2439,(R Z7079 u71 71),Z2439,Z2439⟩,Z3434⟩,⟨⟨Z710,Z5378,Z710,Z710⟩,⟨Z1522,(R Z6713 u71 71),Z1522,Z1522⟩,⟨(R u37 Z2706 37),Z7238,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4764 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z924,Z5747,Z924,Z924⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z6855 u99 99),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R Z3100 u116 116),(R Z7444 u99 99),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z4972,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1140,(R Z6096 u119 119),Z1140,Z1140⟩,⟨(R u108 Z2264 108),Z6991,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3289,(R Z7732 u119 119),Z3289,Z3289⟩⟩,⟨⟨Z618,Z5208,Z618,Z618⟩,⟨(R u91 Z1392 91),(R Z6313 u99 99),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u121 Z2516 121),(R (R Z7126 u71 71) u119 119),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3489⟩,⟨⟨Z728,Z5409,Z728,Z728⟩,⟨Z1539,(R Z6734 u71 71),Z1539,Z1539⟩,⟨(R (R Z2800 u102 102) u117 117),(R (R Z7263 u99 99) u119 119),(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4784 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z973 91),Z5781,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1882 37),(R Z6891 u71 71),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z3181,(R Z7486 u119 119),Z3181,Z3181⟩⟩,⟨⟨Z484,Z5071,Z484,Z484⟩,⟨(R u24 Z1214 24),(R (R Z6134 u71 71) u99 99),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2335,(R Z7028 u111 111),Z2335,Z2335⟩,⟨Z3319,(R (R Z7782 u99 99) u111 111),Z3319,Z3319⟩⟩,⟨⟨Z673,Z5288,Z673,Z673⟩,⟨(R u91 Z1427 91),(R Z6384 u111 111),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2585,(R Z7162 u71 71),Z2585,Z2585⟩,Z3577⟩,⟨⟨Z780,Z5469,Z780,Z780⟩,⟨(R u27 Z1565 27),(R Z6759 u111 111),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u24 Z2863 24),Z7304,(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3888,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z819,Z5598,Z819,Z819⟩,⟨(R u24 Z1623 24),Z6790,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u57 Z2948 57),Z7359,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4857 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1041 u88 88) u116 116),Z5857,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z2122,Z6922,Z2122,Z2122⟩,⟨Z3209,Z7554,Z3209,Z3209⟩⟩,⟨⟨(R u91 Z550 91),Z5141,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1329,Z6194,Z1329,Z1329⟩,⟨Z2386,(R (R Z7059 u71 71) u99 99),Z2386,Z2386⟩,Z3382⟩,⟨⟨Z698,Z5348,Z698,Z698⟩,⟨Z1503,(R (R Z6584 u99 99) u111 111),Z1503,Z1503⟩,⟨(R u52 Z2656 52),(R Z7193 u99 99),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3642⟩⟩,⟨⟨⟨Z35,Z4575,Z35,Z35⟩,⟨Z894,Z5712,Z894,Z894⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6837 u119 119),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u121 Z2982 121),Z7405,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4904,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1112,(R Z6012 u111 111),Z1112,Z1112⟩,⟨Z2168,(R Z6950 u99 99),Z2168,Z2168⟩,⟨Z3269,(R Z7702 u99 99),Z3269,Z3269⟩⟩,⟨⟨(R Z590 u44 44),Z5181,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1379 91),Z6237,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2460 u40 40) u44 44),(R Z7085 u71 71),(R (R Z2460 u40 40) u44 44),(R (R Z2460 u40 40) u44 44)⟩,Z3443⟩,⟨⟨Z714,Z5385,Z714,Z714⟩,⟨Z1526,Z6717,Z1526,Z1526⟩,⟨Z2753,Z7245,Z2753,Z2753⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4768 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z930,Z5756,Z930,Z930⟩,⟨(R Z1788 u39 39),Z6873,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u121 Z3132 121),(R Z7451 u119 119),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u65 Z450 65),Z5017,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u24 Z1154 24),(R Z6101 u71 71),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u108 Z2271 108),Z6998,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3294,(R (R Z7739 u99 99) u119 119),Z3294,Z3294⟩⟩,⟨⟨Z642,Z5216,Z642,Z642⟩,⟨(R u27 Z1396 27),(R Z6332 u111 111),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u52 Z2542 52),(R (R Z7132 u71 71) u111 111),(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3496⟩,⟨⟨Z739,Z5421,Z739,Z739⟩,⟨Z1544,(R Z6742 u71 71),Z1544,Z1544⟩,⟨(R Z2805 u102 102),Z7282,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3811⟩⟩,⟨⟨⟨Z141,(R Z4793 u8 8),Z141,Z141⟩,⟨(R u91 Z982 91),Z5785,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u104 (R u103 Z2042 103) 104),(R Z6898 u71 71),(R u104 (R u103 Z2042 103) 104),(R u104 (R u103 Z2042 103) 104)⟩,⟨Z3187,Z7516,Z3187,Z3187⟩⟩,⟨⟨Z501,Z5079,Z501,Z501⟩,⟨(R u24 Z1223 24),(R (R Z6149 u71 71) u111 111),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2348,(R Z7036 u119 119),Z2348,Z2348⟩,⟨Z3327,(R (R (R Z7789 u99 99) u111 111) u119 119),Z3327,Z3327⟩⟩,⟨⟨Z677,Z5296,Z677,Z677⟩,⟨Z1447,Z6496,Z1447,Z1447⟩,⟨(R Z2589 u116 116),(R (R Z7170 u71 71) u119 119),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3596⟩,⟨⟨Z787,Z5490,Z787,Z787⟩,⟨(R u91 Z1580 91),Z6764,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2870 52),(R Z7311 u99 99),(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4173,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z828,Z5628,Z828,Z828⟩,⟨Z1644,Z6796,Z1644,Z1644⟩,⟨(R u57 Z2953 57),(R Z7367 u99 99),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4865 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5870,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z2135,(R Z6930 u119 119),Z2135,Z2135⟩,⟨Z3231,(R Z7560 u111 111),Z3231,Z3231⟩⟩,⟨⟨(R u91 Z558 91),Z5147,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1345,Z6212,Z1345,Z1345⟩,⟨Z2394,(R (R Z7066 u71 71) u119 119),Z2394,Z2394⟩,Z3388⟩,⟨⟨Z702,Z5366,Z702,Z702⟩,⟨Z1511,(R Z6665 u119 119),Z1511,Z1511⟩,⟨(R u52 Z2662 52),Z7201,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4753 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z906,Z5718,Z906,Z906⟩,⟨(R Z1734 u38 38),(R Z6843 u111 111),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7410,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u104 Z392 104),Z4930,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u85 Z1126 85),(R Z6030 u71 71),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z2194 u44 44),(R Z6957 u119 119),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3273,Z7720,Z3273,Z3273⟩⟩,⟨⟨Z602,Z5188,Z602,Z602⟩,⟨(R u91 Z1383 91),Z6270,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u104 Z2475 104),(R Z7092 u71 71),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3449⟩,⟨⟨Z718,Z5397,Z718,Z718⟩,⟨Z1531,Z6725,Z1531,Z1531⟩,⟨(R Z2776 u38 38),Z7251,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4773 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z934,Z5769,Z934,Z934⟩,⟨Z1822,(R Z6881 u119 119),Z1822,Z1822⟩,⟨Z3161,(R Z7458 u99 99),Z3161,Z3161⟩⟩,⟨⟨Z471,Z5057,Z471,Z471⟩,⟨(R u24 Z1158 24),(R Z6112 u71 71),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u37 Z2281 37),(R (R Z7004 u99 99) u111 111),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3305,(R Z7757 u119 119),Z3305,Z3305⟩⟩,⟨⟨Z650,Z5231,Z650,Z650⟩,⟨(R u27 Z1401 27),(R Z6342 u119 119),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u52 Z2554 52),(R (R Z7139 u71 71) u99 99),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3547⟩,⟨⟨Z753,Z5439,Z753,Z753⟩,⟨Z1548,(R Z6747 u71 71),Z1548,Z1548⟩,⟨Z2821,(R Z7290 u119 119),Z2821,Z2821⟩,Z3817⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4798 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u24 Z1001 24),Z5805,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u104 (R u103 Z2046 103) 104),Z6902,(R u104 (R u103 Z2046 103) 104),(R u104 (R u103 Z2046 103) 104)⟩,⟨Z3195,Z7521,Z3195,Z3195⟩⟩,⟨⟨Z508,Z5084,Z508,Z508⟩,⟨(R u24 (R Z1227 u8 8) 24),(R Z6159 u71 71),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R Z2354 u38 38),(R Z7042 u71 71),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3351,(R (R Z7835 u111 111) u119 119),Z3351,Z3351⟩⟩,⟨⟨Z681,Z5314,Z681,Z681⟩,⟨Z1470,(R Z6515 u111 111),Z1470,Z1470⟩,⟨Z2594,Z7174,Z2594,Z2594⟩,Z3604⟩,⟨⟨Z796,Z5504,Z796,Z796⟩,⟨(R u91 Z1590 91),(R Z6770 u99 99),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u104 Z2899 104),(R Z7318 u119 119),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4273,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z840 1),Z5643,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R Z1654 u88 88),Z6803,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u121 Z2974 121),(R Z7389 u111 111),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z284,(R Z4884 u8 8),Z284,Z284⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R Z5958 u71 71),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u108 Z2145 108),Z6936,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R Z3259 u119 119),(R Z7688 u99 99),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z567,Z5156,Z567,Z567⟩,⟨Z1355,Z6224,Z1355,Z1355⟩,⟨(R Z2404 u39 39),(R Z7072 u71 71),(R Z2404 u39 39),(R Z2404 u39 39)⟩,Z3415⟩,⟨⟨Z706,Z5372,Z706,Z706⟩,⟨Z1515,(R (R Z6682 u111 111) u119 119),Z1515,Z1515⟩,⟨(R u52 Z2667 52),Z7209,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4758 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z910,Z5736,Z910,Z910⟩,⟨(R (R Z1759 u97 97) u102 102),(R Z6850 u99 99),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7439 u111 111),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u1 Z408 1),Z4947,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u85 Z1130 85),(R Z6068 u99 99),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u108 Z2254 108),Z6986,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3282,(R (R Z7725 u111 111) u119 119),Z3282,Z3282⟩⟩,⟨⟨Z608,Z5197,Z608,Z608⟩,⟨(R u91 Z1388 91),(R Z6287 u119 119),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 (R u104 Z2479 104) 108),(R (R Z7119 u71 71) u99 99),(R u108 (R u104 Z2479 104) 108),(R u108 (R u104 Z2479 104) 108)⟩,Z3471⟩,⟨⟨Z722,Z5401,Z722,Z722⟩,⟨Z1535,Z6730,Z1535,Z1535⟩,⟨Z2790,Z7256,Z2790,Z2790⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4778 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z964 91),Z5773,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z6885 u71 71),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z3174,(R Z7477 u119 119),Z3174,Z3174⟩⟩,⟨⟨Z480,Z5065,Z480,Z480⟩,⟨(R u24 Z1206 24),(R Z6129 u71 71),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u37 Z2290 37),(R Z7022 u111 111),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3314,(R Z7762 u111 111),Z3314,Z3314⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5267,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1423 91),Z6357,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2573,(R (R Z7144 u71 71) u99 99),Z2573,Z2573⟩,Z3564⟩,⟨⟨(R (R Z775 u71 71) u111 111),Z5459,(R (R Z775 u71 71) u111 111),(R (R Z775 u71 71) u111 111)⟩,⟨(R u27 Z1554 27),Z6753,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2831 u39 39),Z7296,(R Z2831 u39 39),(R Z2831 u39 39)⟩,Z3823⟩⟩,⟨⟨⟨Z175,(R Z4809 u8 8),Z175,Z175⟩,⟨(R u52 (R u24 Z1007 24) 52),Z5839,(R u52 (R u24 Z1007 24) 52),(R u52 (R u24 Z1007 24) 52)⟩,⟨(R u104 Z2056 104),(R Z6908 u99 99),(R u104 Z2056 104),(R u104 Z2056 104)⟩,⟨Z3200,Z7528,Z3200,Z3200⟩⟩,⟨⟨(R u27 Z518 27),Z5090,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6164 u71 71) u119 119),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2374,(R (R Z7048 u71 71) u111 111),Z2374,Z2374⟩,⟨Z3357,(R Z7847 u111 111),Z3357,Z3357⟩⟩,⟨⟨Z685,Z5322,Z685,Z685⟩,⟨(R u85 Z1481 85),Z6532,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R (R Z2642 u116 116) u119 119),Z7182,(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩,Z3619⟩,⟨⟨(R Z802 u8 8),Z5516,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1597 91),(R Z6777 u119 119),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2931 121),Z7347,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z813,Z5568,Z813,Z813⟩,⟨(R u24 Z1620 24),(R Z6784 u99 99),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u121 Z2942 121),(R Z7353 u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z191,(R Z4849 u8 8),Z191,Z191⟩,⟨(R (R Z1037 u88 88) u116 116),Z5850,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u121 Z2106 121),Z6916,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3206,(R Z7536 u99 99),Z3206,Z3206⟩⟩,⟨⟨(R u91 Z544 91),Z5125,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6176,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2381 u102 102),(R Z7054 u71 71),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3376⟩,⟨⟨Z690,Z5336,Z690,Z690⟩,⟨Z1500,(R Z6577 u99 99),Z1500,Z1500⟩,⟨(R u52 Z2653 52),Z7188,(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4563,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5689,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6833,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2979 121),Z7400,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R Z4896 u8 8),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R u24 Z1109 24),Z5985,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u108 Z2157 108),(R Z6944 u119 119),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z3265,Z7696,Z3265,Z3265⟩⟩,⟨⟨(R Z587 u44 44),Z5174,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u27 Z1372 27),Z6229,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2445,(R (R Z7080 u71 71) u119 119),Z2445,Z2445⟩,Z3437⟩,⟨⟨Z711,Z5379,Z711,Z711⟩,⟨Z1523,Z6714,Z1523,Z1523⟩,⟨(R u37 Z2708 37),(R Z7239 u99 99),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4765 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z925,Z5748,Z925,Z925⟩,⟨Z1773,(R Z6869 u111 111),Z1773,Z1773⟩,⟨(R u57 Z3106 57),Z7447,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u65 Z437 65),Z5005,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1141,Z6097,Z1141,Z1141⟩,⟨(R u108 Z2265 108),(R Z6992 u99 99),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3290,(R Z7735 u99 99),Z3290,Z3290⟩⟩,⟨⟨Z621,Z5211,Z621,Z621⟩,⟨(R u91 Z1393 91),(R Z6316 u99 99),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2529 121),(R Z7127 u71 71),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3491⟩,⟨⟨Z731,Z5412,Z731,Z731⟩,⟨Z1540,(R Z6737 u71 71),Z1540,Z1540⟩,⟨(R (R Z2802 u102 102) u117 117),(R Z7278 u111 111),(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4788 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z977 91),Z5782,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1883 37),(R (R Z6892 u71 71) u99 99),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z3182,(R Z7488 u119 119),Z3182,Z3182⟩⟩,⟨⟨Z485,Z5072,Z485,Z485⟩,⟨(R u24 Z1216 24),(R (R Z6136 u71 71) u99 99),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2341,(R (R Z7029 u111 111) u119 119),Z2341,Z2341⟩,⟨Z3321,(R Z7784 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z674,Z5293,Z674,Z674⟩,⟨(R u91 Z1428 91),(R Z6393 u119 119),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2586,(R (R Z7164 u71 71) u111 111),Z2586,Z2586⟩,Z3579⟩,⟨⟨Z781,Z5472,Z781,Z781⟩,⟨(R u27 Z1566 27),Z6761,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2864 52),(R Z7305 u119 119),(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3890,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z825,Z5601,Z825,Z825⟩,⟨(R u24 Z1626 24),(R Z6791 u119 119),(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨(R u57 Z2949 57),(R Z7360 u119 119),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4858 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1070 85),Z5859,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2124,(R Z6923 u99 99),Z2124,Z2124⟩,⟨Z3210,(R Z7555 u119 119),Z3210,Z3210⟩⟩,⟨⟨(R u91 Z554 91),Z5144,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1330,Z6196,Z1330,Z1330⟩,⟨Z2388,(R Z7062 u71 71),Z2388,Z2388⟩,Z3384⟩,⟨⟨Z699,Z5357,Z699,Z699⟩,⟨Z1504,(R (R Z6593 u99 99) u119 119),Z1504,Z1504⟩,⟨(R u52 Z2657 52),Z7196,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4741 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z901,Z5713,Z901,Z901⟩,⟨Z1712,Z6838,Z1712,Z1712⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7406 u111 111),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4910,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1113,(R Z6021 u119 119),Z1113,Z1113⟩,⟨Z2170,Z6953,Z2170,Z2170⟩,⟨Z3270,(R (R Z7703 u99 99) u119 119),Z3270,Z3270⟩⟩,⟨⟨(R Z591 u44 44),Z5183,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u91 Z1380 91),Z6250,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 (R u104 Z2472 104) 108),(R (R Z7086 u71 71) u99 99),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,Z3445⟩,⟨⟨Z715,Z5386,Z715,Z715⟩,⟨Z1528,Z6720,Z1528,Z1528⟩,⟨Z2758,(R Z7246 u119 119),Z2758,Z2758⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4769 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z931,Z5757,Z931,Z931⟩,⟨(R Z1791 u39 39),(R Z6875 u111 111),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u121 Z3138 121),Z7452,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z455,Z5020,Z455,Z455⟩,⟨(R u24 Z1155 24),(R Z6103 u71 71),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u108 Z2274 108),(R Z6999 u119 119),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3301,(R Z7740 u99 99),Z3301,Z3301⟩⟩,⟨⟨Z643,Z5218,Z643,Z643⟩,⟨(R u27 Z1397 27),Z6338,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u52 Z2544 52),(R Z7134 u71 71),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3505⟩,⟨⟨Z742,Z5424,Z742,Z742⟩,⟨Z1545,(R (R Z6743 u71 71) u111 111),Z1545,Z1545⟩,⟨Z2808,(R Z7284 u111 111),Z2808,Z2808⟩,Z3813⟩⟩,⟨⟨⟨Z150,(R Z4794 u8 8),Z150,Z150⟩,⟨Z989,Z5787,Z989,Z989⟩,⟨(R u104 (R u103 Z2043 103) 104),(R (R Z6899 u71 71) u119 119),(R u104 (R u103 Z2043 103) 104),(R u104 (R u103 Z2043 103) 104)⟩,⟨Z3192,(R Z7517 u111 111),Z3192,Z3192⟩⟩,⟨⟨Z505,Z5081,Z505,Z505⟩,⟨(R u24 (R Z1224 u8 8) 24),(R (R Z6151 u71 71) u111 111),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R Z2350 u38 38),(R Z7037 u71 71),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3337,(R (R Z7794 u99 99) u119 119),Z3337,Z3337⟩⟩,⟨⟨Z678,Z5297,Z678,Z678⟩,⟨Z1450,(R Z6497 u99 99),Z1450,Z1450⟩,⟨(R Z2590 u116 116),(R Z7171 u71 71),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3599⟩,⟨⟨Z789,Z5492,Z789,Z789⟩,⟨(R u91 Z1584 91),Z6765,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 (R u24 Z2872 24) 52),Z7314,(R u52 (R u24 Z2872 24) 52),(R u52 (R u24 Z2872 24) 52)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4181,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z829,Z5633,Z829,Z829⟩,⟨Z1648,(R Z6797 u99 99),Z1648,Z1648⟩,⟨(R u57 Z2955 57),(R (R Z7368 u99 99) u119 119),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4867 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R Z5918 u99 99),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨Z2136,Z6931,Z2136,Z2136⟩,⟨Z3233,(R Z7564 u119 119),Z3233,Z3233⟩⟩,⟨⟨Z560,Z5152,Z560,Z560⟩,⟨Z1347,(R Z6213 u111 111),Z1347,Z1347⟩,⟨Z2398,(R Z7067 u71 71),Z2398,Z2398⟩,Z3390⟩,⟨⟨Z703,Z5368,Z703,Z703⟩,⟨Z1512,(R Z6666 u119 119),Z1512,Z1512⟩,⟨(R u52 Z2664 52),Z7204,(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4754 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z907,Z5721,Z907,Z907⟩,⟨(R Z1735 u38 38),Z6845,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7434,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u104 Z394 104),Z4932,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u85 Z1127 85),(R Z6032 u71 71),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z2222 u99 99) u111 111),Z6958,(R (R Z2222 u99 99) u111 111),(R (R Z2222 u99 99) u111 111)⟩,⟨Z3274,(R Z7721 u119 119),Z3274,Z3274⟩⟩,⟨⟨(R u108 Z604 108),Z5189,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1384 91),Z6272,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u104 Z2476 104),(R (R Z7093 u71 71) u119 119),(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3452⟩,⟨⟨Z719,Z5398,Z719,Z719⟩,⟨Z1532,(R Z6726 u111 111),Z1532,Z1532⟩,⟨(R Z2777 u38 38),(R Z7252 u111 111),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3752⟩⟩,⟨⟨⟨Z88,(R Z4774 u8 8),Z88,Z88⟩,⟨Z935,Z5770,Z935,Z935⟩,⟨(R u52 Z1828 52),Z6882,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z3166,(R (R Z7459 u99 99) u119 119),Z3166,Z3166⟩⟩,⟨⟨Z472,Z5058,Z472,Z472⟩,⟨(R (R (R Z1199 u71 71) u88 88) u119 119),(R Z6113 u71 71),(R (R (R Z1199 u71 71) u88 88) u119 119),(R (R (R Z1199 u71 71) u88 88) u119 119)⟩,⟨(R u37 Z2284 37),(R Z7006 u99 99),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3306,Z7758,Z3306,Z3306⟩⟩,⟨⟨(R Z665 u69 69),Z5258,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1402 27),(R Z6343 u119 119),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u52 Z2555 52),(R (R (R Z7140 u71 71) u99 99) u111 111),(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3550⟩,⟨⟨(R Z771 u71 71),Z5442,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1551,Z6748,Z1551,Z1551⟩,⟨(R Z2827 u39 39),Z7291,(R Z2827 u39 39),(R Z2827 u39 39)⟩,Z3818⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4800 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u52 (R u24 Z1002 24) 52),Z5807,(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,⟨(R u104 (R u103 Z2047 103) 104),Z6903,(R u104 (R u103 Z2047 103) 104),(R u104 (R u103 Z2047 103) 104)⟩,⟨Z3196,(R Z7522 u99 99),Z3196,Z3196⟩⟩,⟨⟨Z509,Z5085,Z509,Z509⟩,⟨Z1254,(R (R Z6161 u71 71) u119 119),Z1254,Z1254⟩,⟨(R Z2355 u38 38),(R Z7043 u71 71),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3352,(R Z7840 u119 119),Z3352,Z3352⟩⟩,⟨⟨Z682,Z5316,Z682,Z682⟩,⟨(R Z1472 u21 21),(R Z6525 u119 119),(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R u52 Z2600 52),Z7177,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3613⟩,⟨⟨(R Z798 u8 8),Z5505,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1591 91),Z6773,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u119 119),Z7319,(R (R (R Z2907 u88 88) u116 116) u119 119),(R (R (R Z2907 u88 88) u116 116) u119 119)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4315,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z852 u21 21),Z5648,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1655,(R Z6804 u119 119),Z1655,Z1655⟩,⟨(R u121 Z2975 121),(R (R Z7390 u111 111) u119 119),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z287,(R Z4887 u8 8),Z287,Z287⟩,⟨Z1095,(R Z5960 u71 71),Z1095,Z1095⟩,⟨Z2152,(R Z6937 u99 99),Z2152,Z2152⟩,⟨(R Z3260 u111 111),Z7691,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z570,Z5159,Z570,Z570⟩,⟨Z1356,(R Z6225 u119 119),Z1356,Z1356⟩,⟨(R Z2406 u39 39),(R (R Z7073 u71 71) u99 99),(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3417⟩,⟨⟨Z707,Z5373,Z707,Z707⟩,⟨Z1516,(R (R Z6684 u111 111) u119 119),Z1516,Z1516⟩,⟨(R u52 Z2668 52),Z7212,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4759 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z920,Z5737,Z920,Z920⟩,⟨(R (R Z1760 u97 97) u102 102),(R (R Z6851 u99 99) u111 111),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨Z3052,Z7441,Z3052,Z3052⟩⟩,⟨⟨(R u1 Z411 1),Z4948,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1131 85),(R Z6084 u111 111),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u108 Z2257 108),(R Z6987 u111 111),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3283,(R Z7726 u111 111),Z3283,Z3283⟩⟩,⟨⟨(R u108 Z609 108),Z5201,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1389 91),Z6293,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2480 108),(R Z7122 u71 71),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3472⟩,⟨⟨Z723,Z5402,Z723,Z723⟩,⟨Z1536,(R Z6731 u71 71),Z1536,Z1536⟩,⟨Z2792,(R Z7259 u99 99),Z2792,Z2792⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4779 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z967 91),Z5778,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u104 Z1857 104),(R Z6886 u71 71),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z3175,Z7478,Z3175,Z3175⟩⟩,⟨⟨Z481,Z5066,Z481,Z481⟩,⟨(R u24 Z1208 24),(R Z6131 u71 71),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u37 Z2291 37),Z7024,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3315,(R Z7766 u119 119),Z3315,Z3315⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5272,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1424 91),(R Z6365 u99 99),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2574,(R (R Z7158 u71 71) u111 111),Z2574,Z2574⟩,Z3572⟩,⟨⟨(R (R Z776 u71 71) u111 111),Z5460,(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,⟨(R u27 Z1558 27),Z6754,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2859,Z7297,Z2859,Z2859⟩,Z3824⟩⟩,⟨⟨⟨Z184,(R Z4816 u8 8),Z184,Z184⟩,⟨(R u52 (R u24 Z1008 24) 52),Z5841,(R u52 (R u24 Z1008 24) 52),(R u52 (R u24 Z1008 24) 52)⟩,⟨(R u104 Z2057 104),Z6911,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3201,(R Z7529 u119 119),Z3201,Z3201⟩⟩,⟨⟨(R u27 Z522 27),Z5108,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6165 u71 71),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2376 u102 102) u109 109),(R Z7050 u71 71),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨Z3359,(R (R Z7848 u111 111) u119 119),Z3359,Z3359⟩⟩,⟨⟨Z686,Z5323,Z686,Z686⟩,⟨(R u85 Z1482 85),(R Z6561 u119 119),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R (R (R Z2645 u99 99) u116 116) u119 119),(R Z7183 u111 111),(R (R (R Z2645 u99 99) u116 116) u119 119),(R (R (R Z2645 u99 99) u116 116) u119 119)⟩,Z3620⟩,⟨⟨(R Z803 u8 8),Z5517,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1598 91),Z6778,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2932 121),(R Z7348 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30928 ok30928)
