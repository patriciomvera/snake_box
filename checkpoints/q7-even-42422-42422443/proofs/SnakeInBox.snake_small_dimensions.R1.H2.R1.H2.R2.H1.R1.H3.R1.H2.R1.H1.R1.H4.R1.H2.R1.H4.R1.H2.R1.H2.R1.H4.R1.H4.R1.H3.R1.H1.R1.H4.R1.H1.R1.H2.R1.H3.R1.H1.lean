import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s28632 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 900827140743299136) (lf 1417261) (lf 1417261)) (node (lf 1695887) (lf 9371909854331165917228) (lf 1695887) (lf 1695887)) (node (lf 1958125) (lf 127554087092256) (lf 1958125) (lf 1958125))) (node (node (lf 1220629) (lf 954846693215076376) (lf 1220629) (lf 1220629)) (node (lf 4362543145) (lf 1117015862219309152) (lf 4362543145) (lf 4362543145)) (node (lf 1008923978503880856) (lf 103363488743436) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 17114816747)) (node (node (lf 51131384569883) (lf 954870333990141982) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362592315) (lf 1026915279751708700) (lf 4362592315) (lf 4362592315)) (node (lf 15101321437) (lf 127556503011396) (lf 15101321437) (lf 15101321437)) (lf 17249067261)) (node (node (lf 123708011454623) (lf 1144008872681259052) (lf 123708011454623) (lf 123708011454623)) (node (lf 127007083520135) (lf 7895981169550786134046) (lf 127007083520135) (lf 127007083520135)) (node (lf 1908841) (lf 90169483231246) (lf 1908841) (lf 1908841)) (lf 3375413))) (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (node (lf 129753983254668) (lf 1144021520621748288) (lf 129753983254668) (lf 129753983254668)) (node (lf 12544308438262509879364) (lf 7822284277342989189172) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056419) (lf 8117414159328276348964) (lf 2056419) (lf 2056419))) (node (node (lf 954862087250813060) (lf 86870746972188) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4094124059) (lf 1117019160754192486) (lf 4094124059) (lf 4094124059)) (node (lf 14698569883) (lf 84672327663636) (lf 14698569883) (lf 14698569883)) (lf 141304224768237)) (node (node (lf 52229017165847) (lf 878296496611885096) (lf 52229017165847) (lf 52229017165847)) (node (lf 17114325179) (lf 864793387331960860) (lf 17114325179) (lf 17114325179)) (node (lf 1859683) (lf 130857453863016) (lf 1859683) (lf 1859683)) (lf 17248821441)) (node (node (lf 55528894341157) (lf 1026927929101942830) (lf 55528894341157) (lf 55528894341157)) (node (lf 876621) (lf 9298275992726942973982) (lf 876621) (lf 876621)) (node (lf 15638241481) (lf 6051252713483388846100) (lf 15638241481) (lf 15638241481)) (lf 3522875))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (node (lf 11363464596172608667668) (lf 1144024264971190339) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1761367) (lf 8486403099391829803072) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 127558113624156) (lf 16712114405) (lf 16712114405))) (node (node (lf 1261038683667218452) (lf 109964249595932) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 33539064504365) (lf 9371954879332323426328) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298167940976811344076) (lf 120956614574106) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9445872513900345131228)) (node (node (lf 105014032031887) (lf 1026913083346157608) (lf 105014032031887) (lf 105014032031887)) (node (lf 869299194305118368) (lf 1035937872303685660) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 107598678058756990325784612) (lf 6936669403027247153164) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3326221)) (node (node (lf 3154452519) (lf 963869285632622644) (lf 3154452519) (lf 3154452519)) (node (lf 1794243) (lf 9298113868637915480104) (lf 1794243) (lf 1794243)) (node (lf 1941613) (lf 127553281785876) (lf 1941613) (lf 1941613)) (lf 3293511))) (node (node (node (lf 918828891447050372) (lf 711652313336627224) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 516135) (lf 1008923973604081750) (lf 516135) (lf 516135)) (node (lf 16711950551) (lf 9298167936022699835476) (lf 16711950551) (lf 16711950551)) (lf 17249018101)) (node (node (lf 10404369013426501156891) (lf 139651063988252) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115557187765) (lf 864783491727163420) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202699579551) (lf 127554355527716) (lf 140202699579551) (lf 140202699579551)) (lf 1153061709118554302)) (node (node (lf 53328528793625) (lf 864785695783780396) (lf 53328528793625) (lf 53328528793625)) (node (lf 97926090784102505085681668) (lf 1135030259721961500) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041038983332) (lf 130851279847436) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490077)) (node (node (lf 10920940896786378440740) (lf 900827140340645946) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 14832738501) (lf 7822320301741961707564) (lf 14832738501) (lf 14832738501)) (node (lf 9298226494919463764140) (lf 8117288053041151606810) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3473751)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 4094009357) (lf 963877535526600768) (lf 4094009357) (lf 4094009357)) (node (lf 16040845519) (lf 9371954890327439704108) (lf 16040845519) (lf 16040845519)) (node (lf 1941737) (lf 8117450185926272122912) (lf 1941737) (lf 1941737))) (node (node (lf 46732801187861) (lf 1008889888743620632) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639529) (lf 1135030264486920288) (lf 8120639529) (lf 8120639529)) (node (lf 1117015867118911640) (lf 127552744914956) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 16846119099)) (node (node (lf 33537319477261) (lf 1008893184392585246) (lf 33537319477261) (lf 33537319477261)) (node (lf 4228341807) (lf 1144008871808172060) (lf 4228341807) (lf 4228341807)) (node (lf 17248821471) (lf 127556637229126) (lf 17248821471) (lf 17248821471)) (lf 141304358969569)) (node (node (lf 1008911880453079192) (lf 837765197531136046) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8486430125394151096454) (lf 9371720695450234617886) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755017) (lf 8560172033800502018062) (lf 66527500755017) (lf 66527500755017)) (lf 3506485))) (node (node (node (lf 1089541) (lf 3391859) (lf 1089541) (lf 1089541)) (node (lf 7449468943) (lf 963880284506996808) (lf 7449468943) (lf 7449468943)) (node (lf 14832804051) (lf 8265096210403906191418) (lf 14832804051) (lf 14832804051)) (node (lf 2007157) (lf 8560280132286187012132) (lf 2007157) (lf 2007157))) (node (node (lf 5838725143) (lf 94567328481308) (lf 5838725143) (lf 5838725143)) (node (lf 138001394393243) (lf 1144040758518464614) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718605853) (lf 103364025614356) (lf 68725718605853) (lf 68725718605853)) (lf 139105067180221)) (node (node (lf 86440483642843358226989070) (lf 878300894658461736) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1581121) (lf 1026922976333217820) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 140753461313646) (lf 15369789603) (lf 15369789603)) (lf 3293443)) (node (node (lf 99517413531813) (lf 1135002772938129454) (lf 99517413531813) (lf 99517413531813)) (node (lf 876611) (lf 7822194198753371848744) (lf 876611) (lf 876611)) (node (lf 16712016041) (lf 8117288049742616723476) (lf 16712016041) (lf 16712016041)) (lf 3440961))) (node (node (node (lf 11208351879) (lf 3506557) (lf 11208351879) (lf 11208351879)) (node (lf 103916265447589) (lf 1008922874092453972) (lf 103916265447589) (lf 103916265447589)) (node (lf 1540282755446259734) (lf 9371900862525073948744) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 16980549845) (lf 127558247841886) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268893333) (lf 117660831105052) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860077) (lf 864777994168942620) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135028616763703500) (lf 1310752) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 9335178535360133824700)) (node (node (lf 8191075032088930599054) (lf 1116985075893731368) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1153027620231119008) (lf 1008922871206674460) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 125909316706469) (lf 6936696424625011425292) (lf 125909316706469) (lf 125909316706469)) (lf 3375385)) (node (node (lf 11745435815) (lf 1026927929504596020) (lf 11745435815) (lf 11745435815)) (node (lf 1925259) (lf 9150620980841263448104) (lf 1925259) (lf 1925259)) (node (lf 13429788191944845590604) (lf 8560181044298291658772) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3195211))) (node (node (node (lf 9961593105864873598982) (lf 774702708119928856) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1564857) (lf 1035945571368353878) (lf 1564857) (lf 1564857)) (node (lf 16711868569) (lf 9298185951520720978006) (lf 16711868569) (lf 16711868569)) (lf 17249018041)) (node (node (lf 981886983952621706) (lf 878296495940796446) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 139100906021045) (lf 1026913080728420380) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161129118) (lf 1605700) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 2105473)) (node (node (lf 2214830105) (lf 954870334929666092) (lf 2214830105) (lf 2214830105)) (node (lf 125907571875973) (lf 1135032458745249820) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616135) (lf 8560172032700990390284) (lf 61029942616135) (lf 61029942616135)) (lf 3227941)) (node (node (lf 128104447402149) (lf 1008908580441292858) (lf 128104447402149) (lf 128104447402149)) (node (lf 14832738445) (lf 9150485875051465343020) (lf 14832738445) (lf 14832738445)) (node (lf 13503516619794991923246) (lf 120956614574106) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3244381)))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 1335429) (lf 1335429)) (node (lf 59926403915789) (lf 1026927930309902400) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679561) (lf 9298276000423524368428) (lf 1679561) (lf 1679561)) (node (lf 958563) (lf 8191345248612301635616) (lf 958563) (lf 958563))) (node (node (lf 99516071190675) (lf 1035911486507892760) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622745) (lf 1035953267949748324) (lf 12416622745) (lf 12416622745)) (node (lf 6376087579) (lf 84671925010446) (lf 6376087579) (lf 6376087579)) (lf 70926889558109)) (node (node (lf 51129237020685) (lf 1035914785042776094) (lf 51129237020685) (lf 51129237020685)) (node (lf 8523341871) (lf 963865983540641820) (lf 8523341871) (lf 8523341871)) (node (lf 1843421) (lf 127558113624156) (lf 1843421) (lf 1843421)) (lf 141304358772929)) (node (node (lf 303139) (lf 900815592314437678) (lf 303139) (lf 303139)) (node (lf 180326886875206) (lf 9298059819944828796958) (lf 180326886875206) (lf 180326886875206)) (node (lf 66527500738601) (lf 6051225691885624573972) (lf 66527500738601) (lf 66527500738601)) (lf 3424567))) (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (node (lf 104465350049934) (lf 1026930679290298440) (lf 104465350049934) (lf 104465350049934)) (node (lf 16443482325) (lf 9298113878533520130106) (lf 16443482325) (lf 16443482325)) (node (lf 8121131061) (lf 122058944790596) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671546515) (lf 107214061027356) (lf 10671546515) (lf 10671546515)) (node (lf 1126004373065261210) (lf 1144050654123114616) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 68725718556749) (lf 122055723565076) (lf 68725718556749) (lf 68725718556749)) (lf 141304224719037)) (node (node (lf 105014166282395) (lf 878307491728326696) (lf 105014166282395) (lf 105014166282395)) (node (lf 96718788228421268288241696) (lf 1144016568389681180) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 57731139264581) (lf 5903624713299868942348) (lf 57731139264581) (lf 57731139264581)) (lf 3482023)) (node (node (lf 125906229502117) (lf 837768496066019380) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679555) (lf 9371720700947792756776) (lf 1679555) (lf 1679555)) (node (lf 7449976939) (lf 90169885884436) (lf 7449976939) (lf 7449976939)) (lf 3195205))) (node (node (node (lf 891803995751956615) (lf 3441023) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 134702322458773) (lf 1035944471856726100) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967038103) (lf 9371954905720602493000) (lf 14967038103) (lf 14967038103)) (node (lf 16443416757) (lf 140753058660456) (lf 16443416757) (lf 16443416757))) (node (node (lf 12416393365) (lf 125357412614172) (lf 12416393365) (lf 12416393365)) (node (lf 68723839311925) (lf 1008893184392282140) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690001951) (lf 122056528871456) (lf 53332690001951) (lf 53332690001951)) (lf 70927023726655)) (node (node (lf 8191210140077751713934) (lf 1144006673658003496) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 1144030862041055260) (lf 1614019) (lf 1614019)) (node (lf 134706081079461) (lf 8560009903114404757516) (lf 134706081079461) (lf 134706081079461)) (lf 3490073)) (node (node (lf 15503515811) (lf 1116999922052169780) (lf 15503515811) (lf 15503515811)) (node (lf 5167947789) (lf 7084387488397454164012) (lf 5167947789) (lf 5167947789)) (node (lf 110016824868412175078228012) (lf 8707854076080038838292) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3342667))) (node (node (node (lf 927837191354310794) (lf 810731505138958360) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1564823) (lf 1135024763170685014) (lf 1564823) (lf 1564823)) (node (lf 16711852233) (lf 9298276029010826690656) (lf 16711852233) (lf 16711852233)) (lf 8523849851)) (node (node (lf 18143888236557) (lf 878300893987373086) (lf 18143888236557) (lf 18143888236557)) (node (lf 139101174472877) (lf 1144006672784883740) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010329693) (lf 1900648) (lf 70925010329693) (lf 70925010329693)) (lf 70927023808609)) (node (node (lf 6509830173) (lf 1026915282369413164) (lf 6509830173) (lf 6509830173)) (node (lf 8412670170696942895236) (lf 1135043453861691420) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407277777095) (lf 8560280119092047478796) (lf 131407277777095) (lf 131407277777095)) (lf 3457321)) (node (node (lf 127554691580068) (lf 1035935129162006586) (lf 127554691580068) (lf 127554691580068)) (node (lf 7449731143) (lf 8265096202707324796972) (lf 7449731143) (lf 7449731143)) (node (lf 16040943791) (lf 8191201130125690634266) (lf 16040943791) (lf 16040943791)) (lf 3211615)))) (node (node (node (node (lf 1597575) (lf 3342701) (lf 1597575) (lf 1597575)) (node (lf 130303739076749) (lf 1116999922857476160) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 9371846805035894243374) (lf 14430150867) (lf 14430150867)) (node (lf 1666398940121808978) (lf 120957285662756) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 954846693886673028) (lf 1134990678310223896) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16711688377) (lf 1135032459752079460) (lf 16711688377) (lf 16711688377)) (node (lf 14832853147) (lf 107761669537806) (lf 14832853147) (lf 14832853147)) (lf 114852675792889672658419804)) (node (node (lf 85837127663781805736280076) (lf 1135014319085289502) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953575583) (lf 1135002771930857500) (lf 12953575583) (lf 12953575583)) (node (lf 15101304993) (lf 127558247841886) (lf 15101304993) (lf 15101304993)) (lf 17249050817)) (node (node (lf 29140078370853) (lf 963865987097739310) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638012103) (lf 9298122870339612098590) (lf 15638012103) (lf 15638012103)) (node (lf 16712016103) (lf 8117261028144852451348) (lf 16712016103) (lf 16712016103)) (lf 3359035))) (node (node (node (lf 11074117765) (lf 3506553) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664227982) (lf 1117002671837872200) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007206597) (lf 9298185936127558189114) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852564565) (lf 127556637229126) (lf 7852564565) (lf 7852564565))) (node (node (lf 1253401) (lf 107214866432028) (lf 1253401) (lf 1253401)) (node (lf 35738222026805) (lf 864774695634042904) (lf 35738222026805) (lf 35738222026805)) (node (lf 105181121531399715726917660) (lf 87971265249306) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 139104664527069)) (node (node (lf 105014166282383) (lf 954870334661230632) (lf 105014166282383) (lf 105014166282383)) (node (lf 141300197744801) (lf 1135012667535654940) (lf 141300197744801) (lf 141300197744801)) (node (lf 59930430971941) (lf 8117234002149041668108) (lf 59930430971941) (lf 59930430971941)) (lf 3178765)) (node (node (lf 8412490009117514285188) (lf 900818890849321012) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695939) (lf 8486403086197690269736) (lf 1695939) (lf 1695939)) (node (lf 15906726115) (lf 8560027921910960783380) (lf 15906726115) (lf 15906726115)) (lf 3342661))) (node (node (node (lf 1155085) (lf 94567328669740) (lf 1155085) (lf 1155085)) (node (lf 1098979476296204436) (lf 1135023663659057236) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14430150857) (lf 9150620998433449492552) (lf 14430150857) (lf 14430150857)) (node (lf 13872528070710125199416) (lf 8707908145663846449220) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 32437673631771) (lf 136352529055772) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538661785629) (lf 1144001175226662940) (lf 33538661785629) (lf 33538661785629)) (node (lf 105785658228184424664121374) (lf 140748226822176) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 14093889002893577273406)) (node (node (lf 35736342749213) (lf 810742500255236140) (lf 35736342749213) (lf 35736342749213)) (node (lf 1613893) (lf 1144031961552699420) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 120955675049996) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244315)) (node (node (lf 8486285992611741450374) (lf 1144021519816441908) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679557) (lf 8412553061706957799468) (lf 1679557) (lf 1679557)) (node (lf 16980484325) (lf 87971265249306) (lf 16980484325) (lf 16980484325)) (lf 3539285))) (node (node (node (lf 10134659219) (lf 864774700667502616) (lf 10134659219) (lf 10134659219)) (node (lf 4362543157) (lf 1026943869671735392) (lf 4362543157) (lf 4362543157)) (node (lf 15101141145) (lf 84671790792716) (lf 15101141145) (lf 15101141145)) (lf 17114833147)) (node (node (lf 33537051025429) (lf 878307491057238046) (lf 33537051025429) (lf 33537051025429)) (node (lf 1135012671898730676) (lf 864785690750451740) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1585320401457348640) (lf 120958896275516) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 70926889590849)) (node (node (lf 53330676293657) (lf 1116987274916986924) (lf 53330676293657) (lf 53330676293657)) (node (lf 98531217785703672605851654) (lf 7822176178857304195102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071984270166999206) (lf 8117234003248553295886) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3244331)) (node (node (lf 1342104577880981538) (lf 1135014320964337722) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 7449731087) (lf 9371900847131911159852) (lf 7449731087) (lf 7449731087)) (node (lf 17114718383) (lf 8560280126788628873242) (lf 17114718383) (lf 17114718383)) (lf 3375457))))) (node (node (node (node (node (lf 286739) (lf 3539297) (lf 286739) (lf 286739)) (node (lf 4094009381) (lf 954868683447631936) (lf 4094009381) (lf 4094009381)) (node (lf 14966972615) (lf 8412724198492798189612) (lf 14966972615) (lf 14966972615)) (node (lf 1958121) (lf 8117414157129253093408) (lf 1958121) (lf 1958121))) (node (node (lf 29139004497941) (lf 954870333587488792) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543129) (lf 1117015865977405536) (lf 4362543129) (lf 4362543129)) (node (lf 1117015867253227672) (lf 107761535320076) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 17114816731)) (node (node (lf 18143888187405) (lf 963857191004717086) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592303) (lf 1035922479140667420) (lf 4362592303) (lf 4362592303)) (node (lf 15101321437) (lf 129755526299716) (lf 15101321437) (lf 15101321437)) (lf 141304359002337)) (node (node (lf 123708011454617) (lf 1144021519279570988) (lf 123708011454617) (lf 123708011454617)) (node (lf 127008023044231) (lf 8264916051025648255006) (lf 127008023044231) (lf 127008023044231)) (node (lf 66527500755045) (lf 103363622961166) (lf 66527500755045) (lf 66527500755045)) (lf 3391797))) (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (node (lf 129754989961356) (lf 954873081494143048) (lf 129754989961356) (lf 129754989961356)) (node (lf 12544308438262509879316) (lf 9371846808334429126708) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056403) (lf 8560136017098110894116) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 107212987154460) (lf 1237015) (lf 1237015)) (node (lf 4228341787) (lf 1117019164512288870) (lf 4228341787) (lf 4228341787)) (node (lf 16846119067) (lf 87970862596116) (lf 16846119067) (lf 16846119067)) (lf 141304224768221)) (node (node (lf 52229017165839) (lf 783718703467708456) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819226783) (lf 900822184887795740) (lf 12819226783) (lf 12819226783)) (node (lf 6913040483) (lf 140753058660456) (lf 6913040483) (lf 6913040483)) (lf 9482770506747171569856)) (node (node (lf 88255274414894044026257412) (lf 1035923581135798318) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 745551) (lf 9372080983420424912926) (lf 745551) (lf 745551)) (node (lf 15638241449) (lf 87970862596116) (lf 15638241449) (lf 15638241449)) (lf 3350935))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 11363716799950966136868) (lf 1144024269602144328) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1540282755446358086) (lf 9371846814931498893376) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 16712114389) (lf 129757136912476) (lf 16712114389) (lf 16712114389))) (node (node (lf 1261038684137005078) (lf 116557561364508) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 33539064504349) (lf 756691601501437980) (lf 33539064504349) (lf 33539064504349)) (node (lf 1008927827197329612) (lf 127553684439066) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 9445872513900345131196)) (node (node (lf 122606218076303) (lf 1026927928699289640) (lf 122606218076303) (lf 122606218076303)) (node (lf 1153027620231151800) (lf 1117002666804314140) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108474425509) (lf 8117261023746805940236) (lf 128108474425509) (lf 128108474425509)) (lf 3162383)) (node (node (lf 6912548903) (lf 1008905281906409524) (lf 6912548903) (lf 6912548903)) (node (lf 1925315) (lf 9298167911833444024360) (lf 1925315) (lf 1925315)) (node (lf 59930565189677) (lf 8117414150532183326740) (lf 59930565189677) (lf 59930565189677)) (lf 3342663))) (node (node (node (lf 112161729912970) (lf 878288798956634136) (lf 112161729912970) (lf 112161729912970)) (node (lf 516119) (lf 1008923977362178134) (lf 516119) (lf 516119)) (node (lf 15101255833) (lf 9298185950421209350228) (lf 15101255833) (lf 15101255833)) (lf 16712114409)) (node (node (lf 10404369013426366930962) (lf 756691608145297438) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 106115557187757) (lf 900812289282998300) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371954918371161194702) (lf 129753378816036) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 1153061709118423230)) (node (node (lf 4362346527) (lf 878307491996762156) (lf 4362346527) (lf 4362346527)) (node (lf 97926681079912863791333380) (lf 1144037459110920220) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 140746884644876) (lf 1892455) (lf 1892455)) (lf 3408159)) (node (node (lf 10920940896786378440740) (lf 954865384912748602) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 15906480325) (lf 7896107278036934131756) (lf 15906480325) (lf 15906480325)) (node (lf 1957999) (lf 8560009910810986151962) (lf 1957999) (lf 1957999)) (lf 3490135)))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (node (lf 7315365933) (lf 1008911878976176192) (lf 7315365933) (lf 7315365933)) (node (lf 14966972559) (lf 9150611975841031946284) (lf 14966972559) (lf 14966972559)) (node (lf 2105581) (lf 8560172043696106668064) (lf 2105581) (lf 2105581))) (node (node (lf 83418980732527781374738436) (lf 1008913529116033048) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8120639513) (lf 1144037459983581280) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 129751768203276) (lf 1794139) (lf 1794139)) (lf 9372081034554964132026)) (node (node (lf 51129505521677) (lf 1008913529518686238) (lf 51129505521677) (lf 51129505521677)) (node (lf 4228341791) (lf 837765192095219740) (lf 4228341791) (lf 4228341791)) (node (lf 15101321377) (lf 129755660517446) (lf 15101321377) (lf 15101321377)) (lf 141304358969537)) (node (node (lf 123158188531870) (lf 878304193596047406) (lf 123158188531870) (lf 123158188531870)) (node (lf 8486466157489704943750) (lf 9297942726354516951070) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500754985) (lf 8191345238716696985614) (lf 66527500754985) (lf 66527500754985)) (lf 3522869))) (node (node (node (lf 1409392645) (lf 3539315) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567594819598) (lf 1008916277022687304) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510330785989) (lf 8412670162993851039802) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389599349) (lf 129754989428796) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893331) (lf 94562496643100) (lf 10268893331) (lf 10268893331)) (node (lf 138001528610971) (lf 1144040762276560998) (lf 138001528610971) (lf 138001528610971)) (node (lf 68725987057749) (lf 107762072190996) (lf 68725987057749) (lf 68725987057749)) (lf 139105067049149)) (node (node (lf 86441664369572614550798358) (lf 837761898996252712) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 70922862567457) (lf 1035930175722176540) (lf 70922862567457) (lf 70922862567457)) (node (lf 15772475619) (lf 5682236762817187397644) (lf 15772475619) (lf 15772475619)) (lf 3318163)) (node (node (lf 125905692598437) (lf 1135014320159031342) (lf 125905692598437) (lf 125905692598437)) (node (lf 876635) (lf 8264916056523206393896) (lf 876635) (lf 876635)) (node (lf 15638012073) (lf 8191075026037589147668) (lf 15638012073) (lf 15638012073)) (lf 3522881))) (node (node (node (lf 13355835527) (lf 3539325) (lf 13355835527) (lf 13355835527)) (node (lf 101716973625493) (lf 1008922877850550356) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038163) (lf 9298122893429356281928) (lf 14967038163) (lf 14967038163)) (node (lf 16980549813) (lf 129757271130206) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805780631) (lf 123154631229468) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860061) (lf 900806791724777500) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232471756) (lf 107762877497376) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 9445872510601273245884)) (node (node (lf 8191210140627843104918) (lf 1116999921246863400) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1153027620096901280) (lf 1026937269984591900) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 130307766132901) (lf 7231844329804901122060) (lf 130307766132901) (lf 130307766132901)) (lf 3408153)) (node (node (lf 11342766215) (lf 1035926879670681652) (lf 11342766215) (lf 11342766215)) (node (lf 8634058124478226382986) (lf 8264925065921484406828) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 13429788191944845590572) (lf 8781541973183208931348) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3244363))) (node (node (node (lf 783713206178758790) (lf 878296495538143256) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1515687) (lf 1035945575126450262) (lf 1515687) (lf 1515687)) (node (lf 15101239497) (lf 9298276023513268551766) (lf 15101239497) (lf 15101239497)) (lf 16712016057)) (node (node (lf 981886983751221386) (lf 783713205909569566) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139100906021037) (lf 1035920280117379100) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371954918370892693662) (lf 1622086) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70927023841401)) (node (node (lf 35736342732825) (lf 963877534184423468) (lf 35736342732825) (lf 35736342732825)) (node (lf 8412670172896167502018) (lf 1144039658134208540) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13208364209916567371814) (lf 8117459182130410602508) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3375401)) (node (node (lf 128105521160357) (lf 1008913531397734458) (lf 128105521160357) (lf 128105521160357)) (node (lf 15906480269) (lf 9298059827641410191404) (lf 15906480269) (lf 15906480269)) (node (lf 13503584176538449985582) (lf 122056126218266) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3277149)))) (node (node (node (node (lf 1597573) (lf 3195245) (lf 1597573) (lf 1597573)) (node (lf 59927477723149) (lf 1035933476740448320) (lf 59927477723149) (lf 59927477723149)) (node (lf 1843401) (lf 9372062976718496792620) (lf 1843401) (lf 1843401)) (node (lf 958547) (lf 8781641058972081029152) (lf 958547) (lf 958547))) (node (node (lf 99516071190661) (lf 1035935126880305176) (lf 99516071190661) (lf 99516071190661)) (node (lf 16711622837) (lf 1035953271707844708) (lf 16711622837) (lf 16711622837)) (node (lf 14967087323) (lf 87970459942926) (lf 14967087323) (lf 14967087323)) (lf 70926889492573)) (node (node (lf 51131384569877) (lf 1116979578335592478) (lf 51131384569877) (lf 51131384569877)) (node (lf 8523341855) (lf 1008901980485435420) (lf 8523341855) (lf 8523341855)) (node (lf 17248821469) (lf 129757136912476) (lf 17248821469) (lf 17248821469)) (lf 17249050873)) (node (node (lf 11208532131) (lf 900827139535339566) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 9371846796239801221150) (lf 13490512069) (lf 13490512069)) (node (lf 57731139051561) (lf 84672327663636) (lf 57731139051561) (lf 57731139051561)) (lf 3473719))) (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (node (lf 130854635823270) (lf 1035937874786959432) (lf 130854635823270) (lf 130854635823270)) (node (lf 14832803989) (lf 9371900854828492554298) (lf 14832803989) (lf 14832803989)) (node (lf 8389566565) (lf 127556503011396) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671546503) (lf 98965375057948) (lf 10671546503) (lf 10671546503)) (node (lf 137451571470490) (lf 1144050657881211000) (lf 137451571470490) (lf 137451571470490)) (node (lf 68725718556701) (lf 127553281785876) (lf 68725718556701) (lf 68725718556701)) (lf 141304224653533)) (node (node (lf 122606352326811) (lf 900812293779554344) (lf 122606352326811) (lf 122606352326811)) (node (lf 11806492703664705601568) (lf 900825483422728220) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 59930162520133) (lf 6051198665889813790732) (lf 59930162520133) (lf 59930162520133)) (lf 3514795)) (node (node (lf 125905692565637) (lf 878304193998700596) (lf 125905692565637) (lf 125905692565637)) (node (lf 1794253) (lf 7822257249148155150376) (lf 1794253) (lf 1794253)) (node (lf 893035) (lf 6936714443421567451156) (lf 893035) (lf 893035)) (lf 3227973))) (node (node (node (lf 1155211) (lf 3506559) (lf 1155211) (lf 1155211)) (node (lf 846777897163456660) (lf 1035944475614822484) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14430036119) (lf 8486529204579442917448) (lf 14430036119) (lf 14430036119)) (node (lf 2039929) (lf 8707908141265799938108) (lf 2039929) (lf 2039929))) (node (node (lf 12416458905) (lf 126453166161948) (lf 12416458905) (lf 12416458905)) (node (lf 35738221912093) (lf 1026907583170199580) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825498701855) (lf 127554087092256) (lf 69825498701855) (lf 69825498701855)) (lf 70927023595583)) (node (node (lf 1318945) (lf 1144021519011135528) (lf 1318945) (lf 1318945)) (node (lf 1630403) (lf 1008923970718318620) (lf 1630403) (lf 1630403)) (node (lf 130307497435301) (lf 6936714439023520940044) (lf 130307497435301) (lf 130307497435301)) (lf 3522841)) (node (node (lf 11745419399) (lf 1135006071473012788) (lf 11745419399) (lf 11745419399)) (node (lf 7315628109) (lf 7379535393577343860780) (lf 7315628109) (lf 7315628109)) (node (lf 13429788191944442740780) (lf 9445732846229017837588) (lf 13429788191944442740780) (lf 13429788191944442740780)) (lf 3375445))) (node (node (node (lf 7600842271574514024582) (lf 878300893584719896) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1368215) (lf 1135024766928781398) (lf 1368215) (lf 1368215)) (node (lf 14295834777) (lf 9150621013826612281444) (lf 14295834777) (lf 14295834777)) (lf 8389615723)) (node (node (lf 33537319477275) (lf 837756401438113822) (lf 33537319477275) (lf 33537319477275)) (node (lf 139100905971885) (lf 783720896249823260) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690051105) (lf 1933420) (lf 53332690051105) (lf 53332690051105)) (lf 70927023808577)) (node (node (lf 53330676293661) (lf 1026927928967725100) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670172895966150788) (lf 1144050653250650140) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526599) (lf 9445732841830971326476) (lf 131407143526599) (lf 131407143526599)) (lf 3506473)) (node (node (lf 127555698237606) (lf 1116994971498381370) (lf 127555698237606) (lf 127555698237606)) (node (lf 5302181903) (lf 8412670155297269645356) (lf 5302181903) (lf 5302181903)) (node (lf 17114718439) (lf 8560172040397571784730) (lf 17114718439) (lf 17114718439)) (lf 3293535)))) (node (node (node (node (lf 1204363) (lf 3162479) (lf 1204363) (lf 1204363)) (node (lf 130304812884109) (lf 1135012668542779456) (lf 130304812884109) (lf 130304812884109)) (node (lf 8043744303020015894674) (lf 9298122879135705120814) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056437) (lf 122056797306916) (lf 2056437) (lf 2056437))) (node (node (lf 954862087250813074) (lf 1135014318682636312) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12416524441) (lf 1135032463510175844) (lf 12416524441) (lf 12416524441)) (node (lf 14967070931) (lf 127552879132686) (lf 14967070931) (lf 14967070931)) (lf 114852675792889672658419772)) (node (node (lf 1302559) (lf 1144001176099864606) (lf 1302559) (lf 1302559)) (node (lf 17114341567) (lf 1144009971319816220) (lf 17114341567) (lf 17114341567)) (node (lf 2105569) (lf 129757271130206) (lf 2105569) (lf 2105569)) (lf 141304224555201)) (node (node (lf 55528357437477) (lf 1008901983371526190) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646789) (lf 9371954882630858309662) (lf 1646789) (lf 1646789)) (node (lf 15638257865) (lf 8191048004439824875540) (lf 15638257865) (lf 15638257865)) (lf 3391803))) (node (node (node (lf 13221601413) (lf 3539321) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664227982) (lf 1135017066589290568) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330671253) (lf 9298194943326812946490) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852564533) (lf 130855172161606) (lf 7852564533) (lf 7852564533))) (node (node (lf 10330428900450345598996) (lf 105562444922908) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738222026797) (lf 7084360455804573614104) (lf 35738222026797) (lf 35738222026797)) (node (lf 105181121517887267174711324) (lf 1261594) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 139104664527037)) (node (node (lf 122606352326799) (lf 963862688562855976) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557171361) (lf 954873077803057180) (lf 106115557171361) (lf 106115557171361)) (node (lf 57731139018789) (lf 8707529812508821061644) (lf 57731139018789) (lf 57731139018789)) (lf 3244301)) (node (node (lf 8412526037914533249156) (lf 900827139937992756) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794255) (lf 9150485872852442087464) (lf 1794255) (lf 1794255)) (node (lf 16846266603) (lf 103364025614356) (lf 16846266603) (lf 16846266603)) (lf 3162439))) (node (node (node (lf 3020136461) (lf 136348770959427) (lf 3020136461) (lf 3020136461)) (node (lf 1098981675319459988) (lf 1135023667417153620) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16711868629) (lf 9371981927318366765128) (lf 16711868629) (lf 16711868629)) (lf 1693423836756607032)) (node (node (lf 50031738724379) (lf 138547794247708) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570810925) (lf 774711497837576220) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862871) (lf 1343524) (lf 140202833862871) (lf 140202833862871)) (lf 141304358756543)) (node (node (lf 53328528793629) (lf 878300894926897196) (lf 53328528793629) (lf 53328528793629)) (node (lf 55531042054213) (lf 1026943867054456860) (lf 55531042054213) (lf 55531042054213)) (node (lf 8707908163813707907236) (lf 122055186694156) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3277083)) (node (node (lf 1384489) (lf 864793392365174842) (lf 1384489) (lf 1384489)) (node (lf 1810637) (lf 9150422824656682041388) (lf 1810637) (lf 1810637)) (node (lf 15906676909) (lf 6936696432321592819738) (lf 15906676909) (lf 15906676909)) (lf 3359063))) (node (node (node (lf 10403094675) (lf 878307490654584856) (lf 10403094675) (lf 10403094675)) (node (lf 3825639465) (lf 1026943873429831776) (lf 3825639465) (lf 3825639465)) (node (lf 16711950489) (lf 87970325725196) (lf 16711950489) (lf 16711950489)) (lf 16980599019)) (node (node (lf 51129237069845) (lf 900806796221415454) (lf 51129237069845) (lf 51129237069845)) (node (lf 1135012671898730668) (lf 900814488306286620) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 12987084341976450695200) (lf 122058407919676) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 70926889394241)) (node (node (lf 6510092321) (lf 1116999921515298860) (lf 6510092321) (lf 6510092321)) (node (lf 98531217821735768159698950) (lf 9297915704756752678942) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1044962122311188646) (lf 84671925010446) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3309867)) (node (node (lf 1342130966160048162) (lf 1144016569262653498) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1695943) (lf 8265105209906579554348) (lf 1695943) (lf 1695943)) (node (lf 9372022478413690945710) (lf 8117306070738196004896) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3408225))))) (node (node (node (node (node (lf 548883) (lf 3391845) (lf 548883) (lf 548883)) (node (lf 3020201997) (lf 954870336271843392) (lf 3020201997) (lf 3020201997)) (node (lf 16040714439) (lf 9150593961442522431532) (lf 16040714439) (lf 16040714439)) (node (lf 2105583) (lf 8191201133424225517600) (lf 2105583) (lf 2105583))) (node (node (lf 46731190542357) (lf 963853892469833752) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120705081) (lf 1135030260728823904) (lf 8120705081) (lf 8120705081)) (node (lf 1117010369560772760) (lf 108861046964236) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 17114816699)) (node (node (lf 33537319477269) (lf 963877533244899358) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362592287) (lf 1116987273641295900) (lf 4362592287) (lf 4362592287)) (node (lf 123710025212065) (lf 120959567364166) (lf 123710025212065) (lf 123710025212065)) (lf 141304359002305)) (node (node (lf 105563922088088) (lf 810743599766863918) (lf 105563922088088) (lf 105563922088088)) (node (lf 8486466157489772093634) (lf 9150359766565317345310) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 57731273498697) (lf 120955809267726) (lf 57731273498697) (lf 57731273498697)) (lf 3424565))) (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 1062952877763625100) (lf 954873085252239432) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12544308434414017740820) (lf 9298059835337991585850) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1859795) (lf 8117450188125295378468) (lf 1859795) (lf 1859795))) (node (node (lf 2080579607) (lf 92368305192988) (lf 2080579607) (lf 2080579607)) (node (lf 11585104751533025091610) (lf 1135033559263707238) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1810525) (lf 90169885884436) (lf 1810525) (lf 1810525)) (lf 141304224768189)) (node (node (lf 52228882915351) (lf 878297596123529256) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325167) (lf 954865381221548060) (lf 17114325167) (lf 17114325167)) (node (lf 7181475939) (lf 130857722298476) (lf 7181475939) (lf 7181475939)) (lf 3227907)) (node (node (lf 99517413499043) (lf 1116988374428614702) (lf 99517413499043) (lf 99517413499043)) (node (lf 876623) (lf 6862963506918730334248) (lf 876623) (lf 876623)) (node (lf 136904835899561) (lf 6936696429023057936404) (lf 136904835899561) (lf 136904835899561)) (lf 3375425))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (node (lf 11363716799950966136852) (lf 963886877818667092) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1540282755446358038) (lf 9371954901322555981888) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 16712114357) (lf 130856648556636) (lf 16712114357) (lf 16712114357))) (node (node (lf 1261038684137005076) (lf 116561319460892) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 68723570860085) (lf 783713199668314140) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266232520916) (lf 129752707727386) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 9445872513900345000124)) (node (node (lf 122608365592731) (lf 1035920282600914984) (lf 122608365592731) (lf 122608365592731)) (node (lf 9445602264933595545760) (lf 1135017065582231580) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 130307497681093) (lf 8191048000041778364428) (lf 130307497681093) (lf 130307497681093)) (lf 3227925)) (node (node (lf 6912598055) (lf 1008913530995081268) (lf 6912598055) (lf 6912598055)) (node (lf 1925339) (lf 8486529186987256873000) (lf 1925339) (lf 1925339)) (node (lf 68726792478765) (lf 8560136008302017871892) (lf 68726792478765) (lf 68726792478765)) (lf 3490121))) (node (node (node (lf 1171471) (lf 756688309610414104) (lf 1171471) (lf 1171471)) (node (lf 319511) (lf 1026938372113596502) (lf 319511) (lf 319511)) (node (lf 16711868617) (lf 9298276022413756923988) (lf 16711868617) (lf 16711868617)) (lf 16712114361)) (node (node (lf 837756402512576650) (lf 878294296917508126) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139101174472891) (lf 954855485616750620) (lf 139101174472891) (lf 139101174472891)) (node (lf 8265145767599913156766) (lf 130852890460196) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 1153061708313116862)) (node (node (lf 6509830175) (lf 900827139401121836) (lf 6509830175) (lf 6509830175)) (node (lf 97926681115943859833552900) (lf 1035953265466703900) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 57731273482311) (lf 8117414146134136815628) (lf 57731273482311) (lf 57731273482311)) (lf 3440927)) (node (node (lf 1333122668064743462) (lf 954870335869190202) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 13758931085) (lf 8265042159511796252716) (lf 13758931085) (lf 13758931085)) (node (lf 69826438291503) (lf 6936714446720102334490) (lf 69826438291503) (lf 69826438291503)) (lf 3539287)))) (node (node (node (node (lf 1138821) (lf 3457383) (lf 1138821) (lf 1138821)) (node (lf 7315234829) (lf 1008913531800387648) (lf 7315234829) (lf 7315234829)) (node (lf 16040714383) (lf 9298185928430976794668) (lf 16040714383) (lf 16040714383)) (node (lf 2105577) (lf 8117459193125526880288) (lf 2105577) (lf 2105577))) (node (node (lf 83418980840616371454885892) (lf 1026904287253135384) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953526453) (lf 1144037459110920259) (lf 12953526453) (lf 12953526453)) (node (lf 6376104027) (lf 130851279847436) (lf 6376104027) (lf 6376104027)) (lf 2072701)) (node (node (lf 51131384602653) (lf 1026907585788018718) (lf 51131384602653) (lf 51131384602653)) (node (lf 8523341883) (lf 900815587817930780) (lf 8523341883) (lf 8523341883)) (node (lf 15101321377) (lf 140750776959046) (lf 15101321377) (lf 15101321377)) (lf 17249067233)) (node (node (lf 1008911880453079192) (lf 864786795295408174) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1646665) (lf 7822257243650597011486) (lf 1646665) (lf 1646665)) (node (lf 57731273269289) (lf 9445723835731228196878) (lf 57731273269289) (lf 57731273269289)) (lf 3359031))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 131403384938639) (lf 1008916280780783688) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330785941) (lf 8486457139288823463994) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121131109) (lf 130854501072956) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671562903) (lf 107213926793244) (lf 10671562903) (lf 10671562903)) (node (lf 104466222637210) (lf 1135043454868357240) (lf 104466222637210) (lf 104466222637210)) (node (lf 53332555767837) (lf 108861583835156) (lf 53332555767837) (lf 53332555767837)) (lf 141304224719085)) (node (node (lf 86441664369572614550765582) (lf 878304193193394216) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 11806208975238779568160) (lf 1116994970222805020) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8634112179769926238370) (lf 78074720927756) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3416479)) (node (node (lf 99517145063557) (lf 1144009972192886830) (lf 99517145063557) (lf 99517145063557)) (node (lf 12175328519692063703106) (lf 9150359772062875484200) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 9150634525732254580904) (lf 8560009907512451268628) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3547567))) (node (node (node (lf 13355901063) (lf 3359103) (lf 13355901063) (lf 13355901063)) (node (lf 103915996881045) (lf 1026937272601968724) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134471) (lf 9371909869724328706120) (lf 14430134471) (lf 14430134471)) (node (lf 16443547861) (lf 129757942218856) (lf 16443547861) (lf 16443547861))) (node (node (lf 101715631349909) (lf 123158389325852) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738221977645) (lf 954849988058529820) (lf 35738221977645) (lf 35738221977645)) (node (lf 1826911) (lf 108862389141536) (lf 1826911) (lf 1826911)) (lf 2089087)) (node (node (lf 8191210140627843104910) (lf 1134999474403246120) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 565315) (lf 1117009263874179100) (lf 565315) (lf 565315)) (node (lf 128108474179749) (lf 7305631306099873546252) (lf 128108474179749) (lf 128108474179749)) (lf 3424537)) (node (node (lf 15503532199) (lf 1035935128759353396) (lf 15503532199) (lf 15503532199)) (node (lf 6241755205) (lf 6862999537914772619308) (lf 6241755205) (lf 6241755205)) (node (lf 13429720636300764741676) (lf 8191345242015231868948) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3260747))) (node (node (node (lf 927828394254614662) (lf 783709907374686232) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1515671) (lf 1117010364661170262) (lf 1515671) (lf 1515671)) (node (lf 16711950549) (lf 9372081014206750490710) (lf 16711950549) (lf 16711950549)) (lf 1153058410180968632)) (node (node (lf 8043618172539877081226) (lf 878297595452440606) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557138605) (lf 1116985074618007580) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371950412022486253726) (lf 1802332) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023841377)) (node (node (lf 53328528777241) (lf 1008900883859898412) (lf 53328528777241) (lf 53328528777241)) (node (lf 7822338331541218279556) (lf 1117019159478976540) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13208337187768711561254) (lf 8560181039900245147660) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3408169)) (node (node (lf 101166412513444) (lf 1026922978950807610) (lf 101166412513444) (lf 101166412513444)) (node (lf 1695823) (lf 9371846803936382615596) (lf 1695823) (lf 1695823)) (node (lf 16040943847) (lf 130852219371546) (lf 16040943847) (lf 16040943847)) (lf 3293533)))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 1138823) (lf 1138823)) (node (lf 103915460010125) (lf 1035935129564659776) (lf 103915460010125) (lf 103915460010125)) (node (lf 123159128408264) (lf 9372080991117006307372) (lf 123159128408264) (lf 123159128408264)) (node (lf 1007699) (lf 8560289137286418513952) (lf 1007699) (lf 1007699))) (node (node (lf 117110136316053) (lf 1116976279800709144) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526441) (lf 1117018061242564708) (lf 12953526441) (lf 12953526441)) (node (lf 14832853203) (lf 90169483231246) (lf 14832853203) (lf 14832853203)) (lf 70926889361469)) (node (node (lf 51131384569869) (lf 1116999920575774750) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953575611) (lf 1026916379263352860) (lf 12953575611) (lf 12953575611)) (node (lf 15101304993) (lf 130856648556636) (lf 15101304993) (lf 15101304993)) (lf 141304224751809)) (node (node (lf 15235063971) (lf 954858787842981934) (lf 15235063971) (lf 15235063971)) (node (lf 13490512069) (lf 9150539910550412492830) (lf 13490512069) (lf 13490512069)) (node (lf 66527500509225) (lf 6936669407425293664276) (lf 66527500509225) (lf 66527500509225)) (lf 3506487))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 130853629116558) (lf 1035937878545055816) (lf 130853629116558) (lf 130853629116558)) (node (lf 14295802005) (lf 9298122885732774887482) (lf 14295802005) (lf 14295802005)) (node (lf 8389566549) (lf 140750642741316) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429708439) (lf 107214463729692) (lf 14429708439) (lf 14429708439)) (node (lf 137451705688218) (lf 1144052853146370172) (lf 137451705688218) (lf 137451705688218)) (node (lf 105181121531399715726983244) (lf 129752305074196) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 141304224653501)) (node (node (lf 88521357582479) (lf 900827139132686376) (lf 88521357582479) (lf 88521357582479)) (node (lf 11806492703664705568800) (lf 954868679756480540) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 55531981545509) (lf 81373255860236) (lf 55531981545509) (lf 55531981545509)) (lf 3547567)) (node (node (lf 125906229436549) (lf 864790093830291508) (lf 125906229436549) (lf 125906229436549)) (node (lf 1925325) (lf 9297996775047603634216) (lf 1925325) (lf 1925325)) (node (lf 909419) (lf 7231862348601457147924) (lf 909419) (lf 909419)) (lf 3260741))) (node (node (node (lf 1171595) (lf 3539327) (lf 1171595) (lf 1171595)) (node (lf 1098981675520925860) (lf 1117009265149542484) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 999917328870719638) (lf 9150611991234194735176) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 70926621024313) (lf 8560280149878373056580) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 828750302635278484) (lf 126456924258332) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723839311917) (lf 1116979577059786780) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825364418591) (lf 129753110380576) (lf 69825364418591) (lf 69825364418591)) (lf 14093889002893577404510)) (node (node (lf 18144022470681) (lf 783720902490964012) (lf 18144022470681) (lf 18144022470681)) (node (lf 1728707) (lf 1117010363385823260) (lf 1728707) (lf 1728707)) (node (lf 134705543946405) (lf 103363488743436) (lf 134705543946405) (lf 134705543946405)) (lf 3162395)) (node (node (lf 15503581351) (lf 1135014320561684532) (lf 15503581351) (lf 15503581351)) (node (lf 6241755149) (lf 7822257251347178405932) (lf 6241755149) (lf 6241755149)) (node (lf 16980484331) (lf 8707908119275567382548) (lf 16980484331) (lf 16980484331)) (lf 3391829))) (node (node (node (lf 2214715405) (lf 837753102903230488) (lf 2214715405) (lf 2214715405)) (node (lf 104465954029718) (lf 1144031962425442390) (lf 104465954029718) (lf 104465954029718)) (node (lf 16711852185) (lf 78074720927756) (lf 16711852185) (lf 16711852185)) (lf 8389615675)) (node (node (lf 51129505521691) (lf 878304192522305566) (lf 51129505521691) (lf 51129505521691)) (node (lf 864795044787683500) (lf 810742494416699420) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 70925010329633) (lf 1949806) (lf 70925010329633) (lf 70925010329633)) (lf 70927023611969)) (node (node (lf 4362346521) (lf 1035922481624170540) (lf 4362346521) (lf 4362346521)) (node (lf 1630279) (lf 1144052852273938460) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 5682263785514463297550) (lf 131407143297191) (lf 131407143297191)) (lf 3522857)) (node (node (lf 127555698237604) (lf 1116999922454822970) (lf 127555698237604) (lf 127555698237604)) (node (lf 7449862223) (lf 9150539918246993887276) (lf 7449862223) (lf 7449862223)) (node (lf 16040911023) (lf 8117459189826991996954) (lf 16040911023) (lf 16040911023)) (lf 3318163)))) (node (node (node (node (lf 1335435) (lf 3211631) (lf 1335435) (lf 1335435)) (node (lf 103365704188044) (lf 1135014321366990912) (lf 103365704188044) (lf 103365704188044)) (node (lf 1744981) (lf 8486511175887282241582) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 127554355527716) (lf 2007267) (lf 2007267))) (node (node (lf 7822230218758660702340) (lf 1143997877564981272) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711622825) (lf 1144039659006836836) (lf 16711622825) (lf 16711622825)) (node (lf 16846151899) (lf 129751902421006) (lf 16846151899) (lf 16846151899)) (lf 114852675792889672658288700)) (node (node (lf 18144022454287) (lf 1144021518340046878) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819325103) (lf 837768490630152220) (lf 12819325103) (lf 12819325103)) (node (lf 1843361) (lf 130856782774366) (lf 1843361) (lf 1843361)) (lf 17249018081)) (node (node (lf 29139809902597) (lf 1008913530592428078) (lf 29139809902597) (lf 29139809902597)) (node (lf 15638012101) (lf 9298185920734395400222) (lf 15638012101) (lf 15638012101)) (node (lf 15638257833) (lf 8559982885914686996500) (lf 15638257833) (lf 15638257833)) (lf 3440955))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 1482805) (lf 1135017070347386952) (lf 1482805) (lf 1482805)) (node (lf 134705007206549) (lf 9298276008120105762874) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852433461) (lf 140750776959046) (lf 7852433461) (lf 7852433461))) (node (node (lf 1261025489527685140) (lf 107215269134364) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 35738222026781) (lf 7822284261949826400280) (lf 35738222026781) (lf 35738222026781)) (node (lf 105181121531399715324264476) (lf 103364428267546) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 139104664395965)) (node (node (lf 122608365609119) (lf 1008898684836642856) (lf 122608365609119) (lf 122608365609119)) (node (lf 141300197728417) (lf 1008916274136809500) (lf 141300197728417) (lf 141300197728417)) (node (lf 59930162274341) (lf 5903651734897633214476) (lf 59930162274341) (lf 59930162274341)) (lf 3260685)) (node (node (lf 8412526040113556504708) (lf 954862086377865268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925327) (lf 9371846801737359360040) (lf 1925327) (lf 1925327)) (node (lf 16040943843) (lf 120956211920916) (lf 16040943843) (lf 16040943843)) (lf 3211591))) (node (node (node (lf 9887797121271134789636) (lf 83572212072472) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 516153) (lf 1144030862913814612) (lf 516153) (lf 516153)) (node (lf 14430150809) (lf 9372081006510169096264) (lf 14430150809) (lf 14430150809)) (lf 1693419988130267192)) (node (node (lf 10404224882845128286226) (lf 138551552344092) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723570810909) (lf 783718697226534940) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025162911) (lf 107763145932836) (lf 123710025162911) (lf 123710025162911)) (lf 140203773386943)) (node (node (lf 2214846489) (lf 837764098019508268) (lf 2214846489) (lf 2214846489)) (node (lf 55531042086981) (lf 1035951066443415580) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003056068993060733092) (lf 127552744914956) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3293467)) (node (node (lf 57727112241189) (lf 878307492936286266) (lf 57727112241189) (lf 57727112241189)) (node (lf 1941709) (lf 9297996777246626889772) (lf 1941709) (lf 1941709)) (node (lf 16980484269) (lf 7231844337501482516506) (lf 16980484269) (lf 16980484269)) (lf 3408215))) (node (node (node (lf 14161240211) (lf 900803497686532120) (lf 14161240211) (lf 14161240211)) (node (lf 3825639449) (lf 1035951068926492768) (lf 3825639449) (lf 3825639449)) (node (lf 16711753881) (lf 90169349013516) (lf 16711753881) (lf 16711753881)) (lf 16980599003)) (node (node (lf 33537051025421) (lf 900827138461597726) (lf 33537051025421) (lf 33537051025421)) (node (lf 1135011022429913260) (lf 954857684640038940) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1585337444088922144) (lf 120959433146436) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 70926620958785)) (node (node (lf 106113677910169) (lf 1135001673426501676) (lf 106113677910169) (lf 106113677910169)) (node (lf 127008023060679) (lf 7379472335485979164702) (lf 127008023060679) (lf 127008023060679)) (node (lf 1071984270166769830) (lf 8117288046444081840142) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3326251)) (node (node (lf 1342130966965370924) (lf 1144021520219095098) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1827023) (lf 9150548925446248644652) (lf 1827023) (lf 1827023)) (node (lf 16040960233) (lf 8191093047033168429088) (lf 16040960233) (lf 16040960233)) (lf 3440993))))) (node (node (node (node (node (lf 548899) (lf 3457381) (lf 548899) (lf 548899)) (node (lf 7315234853) (lf 963875882702389312) (lf 7315234853) (lf 7315234853)) (node (lf 13893165199) (lf 9298167914032467279916) (lf 13893165199) (lf 13893165199)) (node (lf 17248919785) (lf 7305793446681575456800) (lf 17248919785) (lf 17248919785))) (node (node (lf 46732801155093) (lf 963877532842246168) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825541145) (lf 1135030259721961539) (lf 3825541145) (lf 3825541145)) (node (lf 1117015867253129368) (lf 120955675049996) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 16846250171)) (node (node (lf 51129505521685) (lf 1008893187278503966) (lf 51129505521685) (lf 51129505521685)) (node (lf 8523358271) (lf 1135001672419213340) (lf 8523358271) (lf 8523358271)) (node (lf 1843423) (lf 122059079008326) (lf 1843423) (lf 1843423)) (lf 17249067257)) (node (node (lf 123156108132504) (lf 878300895061114926) (lf 123156108132504) (lf 123156108132504)) (node (lf 7896134315035445444742) (lf 9297933719155262193694) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273498665) (lf 7305793436785970806798) (lf 57731273498665) (lf 57731273498665)) (lf 3473717))) (node (node (node (lf 7158066364012550996100) (lf 3359091) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 963880280748900424) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509764628) (lf 9371846811632964010042) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 137455329886418) (lf 8560172045895129923620) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 5838675991) (lf 107213658325020) (lf 5838675991) (lf 5838675991)) (node (lf 105016045559963) (lf 1135033563021803622) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718605909) (lf 1212436) (lf 68725718605909) (lf 68725718605909)) (lf 139105067180253)) (node (node (lf 52228882915343) (lf 810740301231980584) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325151) (lf 1008908577555300380) (lf 17114325151) (lf 17114325151)) (node (lf 15504023779) (lf 140753327095916) (lf 15504023779) (lf 15504023779)) (lf 3252619)) (node (node (lf 125906229436579) (lf 1116999921649516590) (lf 125906229436579) (lf 125906229436579)) (node (lf 745539) (lf 7379472340983537303592) (lf 745539) (lf 745539)) (node (lf 16712016073) (lf 7231844334202947633172) (lf 16712016073) (lf 16712016073)) (lf 3408193))) (node (node (node (lf 10134610055) (lf 3441021) (lf 10134610055) (lf 10134610055)) (node (lf 11363716797751741415444) (lf 963886881576763476) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1540278906820018198) (lf 9298113886230101524552) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16980549861) (lf 140752253354076) (lf 16980549861) (lf 16980549861))) (node (node (lf 88520954929301) (lf 117657073008668) (lf 88520954929301) (lf 88520954929301)) (node (lf 33539064438813) (lf 837756396002066460) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135030266232520908) (lf 90170691190816) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 9445872513899808129212)) (node (node (lf 7010483411371519295630) (lf 1035935127954047016) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1153027620231151776) (lf 1144024264971190300) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 130307497681061) (lf 87970325725196) (lf 130307497681061) (lf 130307497681061)) (lf 3277077)) (node (node (lf 11342766243) (lf 1026919680415924276) (lf 11342766243) (lf 11342766243)) (node (lf 1794187) (lf 9150611973642008690728) (lf 1794187) (lf 1794187)) (node (lf 68726792429613) (lf 8117459186528457113620) (lf 68726792429613) (lf 68726792429613)) (lf 3162443))) (node (node (node (lf 3154370575) (lf 878294296514854936) (lf 3154370575) (lf 3154370575)) (node (lf 1396149973103722518) (lf 1026938375871692886) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 14430052505) (lf 9372081013107238862932) (lf 14430052505) (lf 14430052505)) (lf 17249018089)) (node (node (lf 981871590588432522) (lf 774706006654812190) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 103916399665325) (lf 1008898681950502940) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918371161194654) (lf 1540156) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 1148555359906676926)) (node (node (lf 53330676293663) (lf 954857688331354156) (lf 53330676293663) (lf 53330676293663)) (node (lf 125908377215173) (lf 1117018059967332380) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273482279) (lf 7305793435686459179020) (lf 57731273482279) (lf 57731273482279)) (lf 3490079)) (node (node (lf 1333122668064743460) (lf 963872584167505978) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 15906611405) (lf 8486403088396713525292) (lf 15906611405) (lf 15906611405)) (node (lf 13503584176538450182222) (lf 103364428267546) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3178845)))) (node (node (node (node (lf 1204357) (lf 3539303) (lf 1204357) (lf 1204357)) (node (lf 59927477723173) (lf 1026926277485690944) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695945) (lf 9150620983040286703660) (lf 1695945) (lf 1695945)) (node (lf 140753462198504) (lf 8560181050895361425440) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 83418980840616371656237060) (lf 1026927927625547800) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12416622761) (lf 1144037463741677664) (lf 12416622761) (lf 12416622761)) (node (lf 6241869851) (lf 81373390077966) (lf 6241869851) (lf 6241869851)) (lf 70926889607261)) (node (node (lf 33537050976269) (lf 1026927928028200990) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228243487) (lf 954858784151683100) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490593) (lf 122060555403356) (lf 141302345490593) (lf 141302345490593)) (lf 17249067201)) (node (node (lf 123158188531864) (lf 878307492130979886) (lf 123158188531864) (lf 123158188531864)) (node (lf 57729259987013) (lf 9297996769550045495326) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738633) (lf 5903651739295679725588) (lf 66527500738633) (lf 66527500738633)) (lf 3408183))) (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (node (lf 131404458745999) (lf 1026930675532202056) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832804037) (lf 9150539925943575281722) (lf 14832804037) (lf 14832804037)) (node (lf 8121131093) (lf 120959433146436) (lf 8121131093) (lf 8121131093))) (node (node (lf 14429659287) (lf 95666840125468) (lf 14429659287) (lf 14429659287)) (node (lf 137451705696443) (lf 1135043458626453624) (lf 137451705696443) (lf 137451705696443)) (node (lf 68725987057693) (lf 120956211920916) (lf 68725987057693) (lf 68725987057693)) (lf 141304224719069)) (node (node (lf 88521357615247) (lf 864783496760524840) (lf 88521357615247) (lf 88521357615247)) (node (lf 11806492703664705601592) (lf 1135009369000722460) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876069) (lf 5682263784414951669772) (lf 1876069) (lf 1876069)) (lf 3449251)) (node (node (lf 125906229469349) (lf 1144021519413788718) (lf 125906229469349) (lf 125906229469349)) (node (lf 1695949) (lf 9297933724652820332584) (lf 1695949) (lf 1695949)) (node (lf 1925227) (lf 8707583860102396117012) (lf 1925227) (lf 1925227)) (lf 3178821))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 134702859460757) (lf 1026937276360065108) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967038151) (lf 9298167929425630068808) (lf 14967038151) (lf 14967038151)) (node (lf 16443547829) (lf 130857453863016) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805780629) (lf 125353654517788) (lf 10805780629) (lf 10805780629)) (node (lf 35738221977629) (lf 963857187447488540) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701911) (lf 120957017227296) (lf 69825498701911) (lf 69825498701911)) (lf 70927023726687)) (node (node (lf 8191210140627843072142) (lf 1135014319756378152) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 581699) (lf 1135023662652096540) (lf 581699) (lf 581699)) (node (lf 134706081079493) (lf 8117288045344570212364) (lf 134706081079493) (lf 134706081079493)) (lf 3473689)) (node (node (lf 11745419427) (lf 1116991672963498036) (lf 11745419427) (lf 11745419427)) (node (lf 7315497029) (lf 7084360466799689891884) (lf 7315497029) (lf 7315497029)) (node (lf 13429788191944845393964) (lf 8560280123490093989908) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3293515))) (node (node (node (lf 927837190347636870) (lf 878297595049787416) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1564839) (lf 1117010368419266646) (lf 1564839) (lf 1564839)) (node (lf 15101239449) (lf 9298185957018279116896) (lf 15101239449) (lf 15101239449)) (lf 2056315)) (node (node (lf 18143888236565) (lf 810734803673841694) (lf 18143888236565) (lf 18143888236565)) (node (lf 139101174472885) (lf 1134999473395925020) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843297) (lf 1818718) (lf 1843297) (lf 1843297)) (lf 70927023841345)) (node (node (lf 4362346525) (lf 1008913530458210348) (lf 4362346525) (lf 4362346525)) (node (lf 8412634141899923931268) (lf 1135033558256893980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13208364209916567142438) (lf 8191345237617185357836) (lf 13208364209916567142438) (lf 13208364209916567142438)) (lf 3424553)) (node (node (lf 1044936279962468516) (lf 1035930178205564986) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6375989319) (lf 7896161321232462676012) (lf 6375989319) (lf 6375989319)) (node (lf 17114718443) (lf 8117414153830718210074) (lf 17114718443) (lf 17114718443)) (lf 3162463)))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (node (lf 130304812884133) (lf 1116998270033264704) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839167571) (lf 9297996778346138517550) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 103365099356196) (lf 811091) (lf 811091))) (node (node (lf 810731505810817156) (lf 1116999920173121560) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953526425) (lf 1117018065000661092) (lf 12953526425) (lf 12953526425)) (node (lf 16846135515) (lf 1163278) (lf 16846135515) (lf 16846135515)) (lf 68726792364093)) (node (node (lf 85837127663781805736280084) (lf 1134993976845107230) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953575599) (lf 1116988373152940060) (lf 12953575599) (lf 12953575599)) (node (lf 17248821469) (lf 140752253354076) (lf 17248821469) (lf 17248821469)) (lf 17249050849)) (node (node (lf 1351717) (lf 954870335063883822) (lf 1351717) (lf 1351717)) (node (lf 1646791) (lf 9298113863140357341214) (lf 1646791) (lf 1646791)) (node (lf 15638257893) (lf 7305604288900155785236) (lf 15638257893) (lf 15638257893)) (lf 3522871))) (node (node (node (lf 10000375941) (lf 3473785) (lf 10000375941) (lf 10000375941)) (node (lf 130854635823246) (lf 1117002668079775816) (lf 130854635823246) (lf 130854635823246)) (node (lf 16443416725) (lf 9298167921729048674362) (lf 16443416725) (lf 16443416725)) (node (lf 8389566517) (lf 120959567364166) (lf 8389566517) (lf 8389566517))) (node (node (lf 7895918115861830975622) (lf 102263909990428) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548349) (lf 1144052856904466556) (lf 1548349) (lf 1548349)) (node (lf 105180088500219139439820828) (lf 130851816718356) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 141304224522429)) (node (node (lf 122606352326807) (lf 954855489308098600) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115691421857) (lf 1026926274868150300) (lf 106115691421857) (lf 106115691421857)) (node (lf 59930430971973) (lf 6936642381429482881036) (lf 59930430971973) (lf 59930430971973)) (lf 3383707)) (node (node (lf 6641602578041397330052) (lf 878307492533633076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1679499) (lf 8412616109902717845544) (lf 1679499) (lf 1679499)) (node (lf 16040960235) (lf 8117306064141126238228) (lf 16040960235) (lf 16040960235)) (lf 3293509))) (node (node (node (lf 1269899) (lf 3211649) (lf 1269899) (lf 1269899)) (node (lf 1098981675520925844) (lf 1117009268907638868) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 15101255893) (lf 9371972920119112007752) (lf 15101255893) (lf 15101255893)) (node (lf 1693423836756607080) (lf 9445732872617296904260) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 1269787) (lf 136348770959388) (lf 1269787) (lf 1269787)) (node (lf 68723839311901) (lf 1134993975837704220) (lf 68723839311901) (lf 68723839311901)) (node (lf 105784551419033653416149022) (lf 130852622024736) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 14093889002893577404478)) (node (node (lf 2214846493) (lf 878297596391964716) (lf 2214846493) (lf 2214846493)) (node (lf 1859779) (lf 1135024762163740700) (lf 1859779) (lf 1859779)) (node (lf 9003074085041039229124) (lf 107761535320076) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195163)) (node (node (lf 15503515783) (lf 1144013270727770164) (lf 15503515783) (lf 15503515783)) (node (lf 7315496973) (lf 8264979109117012951084) (lf 7315496973) (lf 7315496973)) (node (lf 139104127639781) (lf 6051252716781923729434) (lf 139104127639781) (lf 139104127639781)) (lf 3490133))) (node (node (node (lf 1812111379) (lf 878304192119652376) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 1144031966183538774) (lf 1515577) (lf 1515577)) (node (lf 16711950537) (lf 81373255860236) (lf 16711950537) (lf 16711950537)) (lf 8523833403)) (node (node (lf 15944730714125) (lf 864777999202385950) (lf 15944730714125) (lf 15944730714125)) (node (lf 9298023808194401697964) (lf 837764092583575580) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010313249) (lf 2097280) (lf 70925010313249) (lf 70925010313249)) (lf 70926889590881)) (node (node (lf 6509830169) (lf 1035935128222482476) (lf 6509830169) (lf 6509830169)) (node (lf 56630687899719) (lf 6346436652957855711262) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071984270166999238) (lf 5903624714399380570126) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3162411)) (node (node (lf 3959808045) (lf 1135009370007896122) (lf 3959808045) (lf 3959808045)) (node (lf 6375989263) (lf 9298113870836938735660) (lf 6375989263) (lf 6375989263)) (node (lf 17114718415) (lf 8191345245313766752282) (lf 17114718415) (lf 17114718415)) (lf 3342687)))) (node (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 129754989961380) (lf 1144019867797536832) (lf 129754989961380) (lf 129754989961380)) (node (lf 51132995510293) (lf 7084387492795500675124) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007251) (lf 130852890460196) (lf 2007251) (lf 2007251))) (node (node (lf 954862087049461892) (lf 1144021517937393688) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16711622809) (lf 1144039662764933220) (lf 16711622809) (lf 16711622809)) (node (lf 14967070875) (lf 140747018862606) (lf 14967070875) (lf 14967070875)) (lf 114852565098911132447113276)) (node (node (lf 52229017165851) (lf 774711504212951080) (lf 52229017165851) (lf 52229017165851)) (node (lf 12819325087) (lf 864790088797028380) (lf 12819325087) (lf 12819325087)) (node (lf 17248821409) (lf 129757942218856) (lf 17248821409) (lf 17248821409)) (lf 17249018049)) (node (node (lf 55528894308389) (lf 1026916381881040942) (lf 55528894308389) (lf 55528894308389)) (node (lf 1908937) (lf 9298194927933650157598) (lf 1908937) (lf 1908937)) (node (lf 16712016101) (lf 8707556838504631844884) (lf 16712016101) (lf 16712016101)) (lf 3506491))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 33538661720085) (lf 1144024265844047944) (lf 33538661720085) (lf 33538661720085)) (node (lf 9003002017000365523092) (lf 9372080998813587701818) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980582645) (lf 122060555403356) (lf 16980582645) (lf 16980582645))) (node (node (lf 10330428900450345598996) (lf 109960491499548) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723839311931) (lf 9371846792941266337816) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218709) (lf 108861986488346) (lf 139103322218709) (lf 139103322218709)) (lf 139104127525053)) (node (node (lf 87421577519247) (lf 1008913530189774888) (lf 87421577519247) (lf 87421577519247)) (node (lf 141300197695649) (lf 1026930672914726940) (lf 141300197695649) (lf 141300197695649)) (node (lf 107598678076773038304280612) (lf 84671790792716) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293453)) (node (node (lf 1368103) (lf 954870335466537012) (lf 1368103) (lf 1368103)) (node (lf 1695883) (lf 8265096200508301541416) (lf 1695883) (lf 1695883)) (node (lf 16846282987) (lf 122055723565076) (lf 16846282987) (lf 16846282987)) (lf 3227975))) (node (node (node (lf 112159649513604) (lf 107212584484888) (lf 112159649513604) (lf 112159649513604)) (node (lf 466967) (lf 1144030866671910996) (lf 466967) (lf 466967)) (node (lf 15101255881) (lf 8412724220483030745172) (lf 15101255881) (lf 15101255881)) (lf 1693423836756508728)) (node (node (lf 10404368998033204142098) (lf 139647305891868) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723570745373) (lf 837761893560287260) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202833862815) (lf 108862657576996) (lf 140202833862815) (lf 140202833862815)) (lf 1153061709118554334)) (node (node (lf 35736342749209) (lf 878304193461829676) (lf 35736342749209) (lf 35736342749209)) (node (lf 97926681115943860034904130) (lf 1117015860944044060) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9003074083391570215076) (lf 129751768203276) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326235)) (node (node (lf 1333096278779019300) (lf 900822189384204346) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1679501) (lf 9371783753541599313964) (lf 1679501) (lf 1679501)) (node (lf 139104127590573) (lf 7305631313796454940698) (lf 139104127590573) (lf 139104127590573)) (lf 3424599))) (node (node (node (lf 945840594210685075) (lf 900827138058944536) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 8120639541) (lf 1035951072684589152) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867253227720) (lf 1146892) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 16980598971)) (node (node (lf 51129237069837) (lf 954849991749959710) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564735) (lf 1008900880973791260) (lf 1564735) (lf 1564735)) (node (lf 1585337444088905760) (lf 122058944790596) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 14167680482238152835136)) (node (node (lf 123705863954585) (lf 1135014320024813612) (lf 123705863954585) (lf 123705863954585)) (node (lf 118210990497927) (lf 7822194193255813709854) (lf 118210990497927) (lf 118210990497927)) (node (lf 1071983720075411622) (lf 8191075022739054264334) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3440943)) (node (node (lf 1342130966965354530) (lf 900825487919087680) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1958095) (lf 9298122878036193493036) (lf 1958095) (lf 1958095)) (node (lf 17248936173) (lf 120957017227296) (lf 17248936173) (lf 17248936173)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p28632 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18f413b826b00aa3c5479389e90ac207044cd8f298bea08ea793c6f502f227ec05f82b90ea2091439987889e2b09a478a4f25853e0a641348879112222142308f239112338c37a889d0cf23c562f986e09cfb006c0068293053e027414c826900ae070c73e85611e2a3c86134805713ce0ad4342867f14ea1bbc5384f1f9122244478ec0871ded13b600d800d05260a7c04e83b7003e13b44488a69010e1194227836d14663c6e6598cab1e2f0e3c65644ed80360034149829f013a0a641348057038639f42b084ed1e2b118478a887519c619fc15a4f15810e3c52276c26d04d20f1c1df805700aa279c15a868509c613b428581469e2b09a402b846508c2360451589df0dea0ad43428a3e9cfb0a7c14c8a0710f2119404389ff1b03163465945618c7a0a7c332829904ee0edc00f800d06020ae4133878d0e6e1e041228243010e065c0cc819f110a21a4446846508c20db467185df0ac1252617d805712923c5449e8e7d125e360437a863f12a219b433c826904ee0a7c14986e30dc20ad44328927099a17e42f9892b02f2248c4a28301038a3c5c49d845b09c224dc4718087014a3c6605f8e7784ce39dc3a44f17814e099c3ca87330fc639a4224893706ee11c44994e7d9e2a24f402b801d002a0a64336861b0c52190431f86431282253449b86ed12a20c6c37186e1056a13342fc85f3125625140ec86750a4609d405184511276105c73e8e689e2b0edc00f801b001a11ec236847710ca24dc1b689331e2a24bc14c866d0c8219144a08927013a0d6c0438caa9e2b11ec432847712660034236893708c224ec0538417076e007c1b6828302ea030c3a487370fb6111c28e8cd3071e332a789c1d50bea15f2788c63f0cd93c3e18d86791e1b3bfc3714f0b8216363a784c9ad130207dc4fd4f07850e07940618771104a1d3a782ce5b0e6a203a781c01b002a114409b80b69e03298453e837714553bfe1e383bf00ae015400f801d002a003427280ab02fa051a77ec64f04b13bee02b8055112a244c0ae8cd11df3324c0938cb89def015c02a8c8f1962049c6504cdd876e003400f836f149229e44e18a2b06b6067c66e4ef5810636ca779c1d904e93bc66c7810b1a5d3bbe7768d3101ea34e2776c0ff01e236a2773c05700a632847738ca29dd703bc0818c789b970ddc6e54ee986ee15ba773c0f118ed3b9639987509dc72ab475e89f29dc313840a84edf88ce11e476eca81078e0efc50b8e9d0df62ab433c86df0dc20c9c2724edb8d0a189a76cced9033606644e34ed992e2067c4ac4ec9941e066c4b042378a4608da709c0551afa08a470942fb9d920bea765c01d001a0bcc17781b9072225826c0c94d125e1bec49e4ce39112226437d887885f7180c304839f00a6007400682fb0b3e338c111822103760bb4179824d1b02015464b822919e9387e6768ce9083e329a6c0c98d135222bc37d899b08f611b44368995010a329a671c00d003a06e46718923133e3b2c4aa4ce3801a00740dc83b7003e0dbc02a839112e2338c6c082291c3d338e674853d19e50e460298ce285f73b64304839f0b02014c4a48aa1146e16b44d281c1072225e417d8ce399c6399610282071abd0bee4d2897900ae007400681b705f607dc4f982ad1d7a398c18a8aad15621bbc50b42fb92f2269476d82fb142e0b843e242fb955a015c19486ef05f62ac43428e649db7269417487c583ee27ca1c8c0530446088415b81970362273c13d81e30eda1dcc39687330f061f141218241072218f41bb8a5514da117446b808311293b663048053003a00342cc85971dae088c1108ed503762a04176851d142e235c0b78cc89daf2a544a4801d001a06e476589789dab014c00e800d044608840dd82ed05e6285c37d8aac9d93180c7644ed383360782768c1e51012213c3b54ecf87ae3b3610685b30b9d3b2e0cd8ce29d93015411a4ec7909e1f6a762c6790dc1338e0298c7d98fa0834671423786ee15b211ac23504de08da761c5151d83033c0c7408b81161ed43a3c81f0e8d3afe24c80e68d971b2c30d86c69d7b19fc1594ebb8c42156275cc303066a099c2adce770f490d2e2ad861d0ac10d1e1a58269068d3ade01d805e9d6b19342ab47118e223ace18d86e29d630a6c0f94eaf807239ba730c0531cc13ab622783868433014c10c83eb00720182755c8151d5320b43d94ea7852a07cc752c26f06853a8e1f48e61806e017a3bfc03b1cc108ae11582670efe3a8641a879087130d4c1c44e9f80a600ec1f280609d3b2ac454086f5142d3a6e0e6857c83e307c413581f4815702b405584e5078e009a74cc05500dd3a5e2c4859512893a56499858b146525d64ba858b123d3a4e1ef8e9180a6017a737c0531cdd3a3e41e87769d1b0f3c29b85cc9d170a341a24e898e7a3a1e40f87ea9d0b0d3429e83628ef70d341e7853d006a0d8a395c72b0ef53a0e2db83ca9d03127c1e54e7f852e0d2273ec6190fba39ee42288288f7720f43dd4e7984ce1e0473bc84f0f1939d63bb883d0e711c0e19386790e051d0e41e87429ce720f43aa4e71902e1fd439f4e6f87be01823b4c82d0ed139b6200806e9cd712ac31a869c8fff20043ff4e69882e1112381c4df0e061b8a733c1cd04e9399619082b49cc70c8434282b09cc30f941b74e5f860a059c19a4e5d83aa15fa72dc5230ad5) (q (ReplayFast.packedGroup 6 0x27467180871b6d209e39b88270c3128ce3ed8e68944f0f1c1db84c28ab7098c220801f00360f1c2ad8471083611dc14f86650532252413d82fb07920efc1db801d002a289c1c58a3319ba338c44486f5113a19e4313852d0bb2130c3604cdd84d209ec02b80a71e46292466e8d811e521bd40618a5d0e9219e439b82b50f1a278c18082669e47029c02b84170c7a021c06087490e961cdc39687db0f061f54734824508460adc15c84f1055a27a2519ca03141621e420b863d010e029c06087490e961cdc39687db0faa39a42788422944f156c2388477053e199414c826b129208f413182fb1466289a78ecf330e9528ce00e800d1e72149c1ca8f1e944f110400d800d047a02741368269003a06ec5138f23146617cc64dc26b04d21b84310857894670f1c1df805700aa138c0a88a330dea292478e89069467297478e891a944f006c006823d013a280c43c8a0f010e067c652455b853e0a641358269047a098c220894905f60efc00f801d002a00341c38a2708da3cdc053855b1e6228cc5098f3903763cbc5074a33877e005400f838704da09ac13483c700ae015451984e302a2326c79c8a7d0dea2aa279cc5270af5326e11e801d001a06ec64d8593153a1bd453c4c9b80ae015464d8cc31a323384093819f121928ce135826904f6015c4ef8a7d02f21bec0618aa50e9219e439b82b50dc21e344f785f9060215844d149df8be615f22adc27b00ae27fc51586fb0dea05e451d8a3f0cf20ad437089df0be60c0415c8a330386099c2ad832c9e6f11041df8015003e0e1c43c8ce3111221f437a889d0cf21b842f988911e631634684c3771a11289e1318441001a0a7c14c8949047a0bec00d809d0902289c4408f2b1e622182799c8450f053cc67988ef701122172798c50b10ba02247734f2b84da09a402b8055028e142c0a84a27801a0edc00f836d08820efc00a838704d209ec0538a27140633746c080c30e921cdc3c68267060e0c041828a5d13c623fc26f8f218d0a1b8a6c0c26d04d2015c02a815302be051c47f4cdd838607045288f131329289e22083bf002a007c1c3827b010e3c6c5134a458e6e1e341334a27814e09b4134805700aa03046478ca10e921cdc3ed8e69099a049c0a888fa84c70bec1df83b7003e006c00a800d19ba19b414f829304c611b42308477013a0db452289c1110a0e1c51384ed810e3c6a131c2fb19ba19b4276826305260a7c14c82771b0211c42328a451382281c4428a610c7a021c790817905720914792c7830e5a1e9c1964d8185f6337433684ed04ca098c149829f053209dc13489491b02116c4e08a07110a29845138f210df61bd40bc82b914e229d433c86e10be629a42c6832d03ca1ea441a876e9b0319b4149829f04da09a41db805700aa007c00d800d013a12041b68d81138629244448a2b010e02946598cab1e4a241a6c0c66d053e1204149829904da09a402b80551e5636044da88710dea02944eb8ee111dd360600683b7003e0db400d866d05260a7c04e829904da09a402b80551b02280c43c89ff010e029479988f69e4b3cc40a84d81801a0edc00f836d003619b4149829f013a0994131826d04d2015c02a86f51e4a02946c088ff1dc22972792c6f5053e09dc13480571e4a21f444e858d0cf20ad437086e310ea178c22584e10c4e218415c852102ce0cb42b587a51e6b213c4044d8180ae015405280871b0228fc48d8f3382a232cc6558f31889e3c5a6c0c6790dc21b8c27088fb1b0217cc4884f2b8036003404e83c7076e015c02a8ce30982029473e8f29010e3cac50d89170dea05442708ab49e53296437d8a029cfb274c37d89b499bb252417d83c7076e190431f86430c8a33744de89c1138e274c23284611372270c26085930956344266ec01d0c8a003432081bb0c8618fc4a482fb078e0edc00d8e7d08ca118423484c1013a33747948a23949a288c797c19f1e5b164c6704f299e52067c4468a99010e3cae2558cae9e532664446889910fa12ac2c98e289e4f227437688989e2b007400a86e10dc617e42f984511de539f600e8645001a19040dd86430c7e186c4a482fb078e0edc5228a6514e2067c73e8a6109821bec37684ab140e29d4714831b0b0e1b842f98a689cfb1904532819f0c86291400e8645001a06ec00d847b013a22144ccc087194913b64a4827705320a7c4cc84ed08b611b450388851e42298418082b902f2030c3a6872f0f520cb2276c94913320a7c14c827704d2015c2768881148a280c2308a490df61bd40bc8a5914ba030c33c874d056a1cbc4f187a906020ae4196499985260a7c14c827704d2015c43889b5138211844e186fb0dea05e44e989d7018619e43a482b50dc21cdc4d885f90f1a0c044c285618382099a276c29904d609a44a482fb00aa13b473e8a071e4215840e08f29133139f617d894909da39f4792808700360034149829f013a199414c83b7003e0074232836d1e2a27fc6598593141e149c78fc55d0aae176c0db4f15801a005414f846508c20bec4a484ed1cfa3c94043863d00360a4c04e827704da09ac13483bf00ae015400f8f150c4215ec2bc8ead02a23c9c2f98f1e9e4f3bdc4834f1f8df61bd4793867f156913b673e801b001a0a4c14f809d04da09a402b805509da054478f4f1584d2015c15a846105f6252473e8f25010e) (ReplayFast.packedGroup 6 0x13b451b841914aa015c0298edf1e0d3c8e08180ef1a853c1602b80531e093c3602b80531e193b7e131841914aa3b7c256851d15013b7e13184ed146e106452a801d002a3c8c44a84790522119c0658f2702fa3b7c74e83271de717cc2fc8ef29e4f29b454083c7077e015c029891309ca13446e68df701ee35ba791c085195d3c1e7838f0d895a2a0423c8895010a3bc67778ef09e0f015c0298cdd02e22a0423c8895010a3c167778d9899bb015c0298d4f1b5203dc6f044ed84c60bec4a4841909da337444a4eff878e0edc6fcc511098535c602b80531b9e37e407b8d7099bb00341db801f071a0db452a868f152a193c66e800d076e007c1c6836d14aa1a3c54a805700a6235c73e8efb1986322407b8cb29df7163455085d91dc3149c2ab4e7d91ae29541e383b700ae014c55684c90966330464380f7195d337600683b7003e0e341b68a550d1e2a5432783c7019e235c66e858d1542149c2ae8557036209342ec8979155a132416f84b319f1337602b8053198632240788cd289db0e3405c8485091213b466e8db511ad337605c838d090a1224276800d076e007c1b68a550d1e2a54327858d1542149c2ab85d9155a337446b80851c5312cc657474d906a1d32276c05700aa14542764cdd8172277e00d800d013113b62808efb016a052220cc26312920bec1df8057003e0054328841908de11ac22b8895146e0e1c53680a71e622a84276828d19ba095c21988d71b6a277c4f98e25862a0ab26dac05700a6330c64480ff1a213376328805700a60b8446b89f313be330c64480f701fe32cc2198d1093bf164c54a8f131e7226941378cdc89db098c17d89490832115c536846b146e0efc00a801f070e003423788951e622a840538651003a285c2768ab10dde0c1c5568f13097e26940e089df0d8a1b0417985d912f22a540dc819b1e59277e14386210af609ac133878d0e6e1d243b580c103be02040cb825889db098c17d894908ae29b42358a37077e005400f83871e622a8427685f30dc218842bb44ed84de277a20cc65104c6252454084ed14da116422e8419146e22546da8a171d3a1bec0bc8aad0cf2189c7128325064e269448981c1014a3c1c2c685931542149c54a4e25904e1b8448985f3014a2a840e1858d1e0d36d64a4826309da29b422e8895050e2a04328828d0f8a2ab43768ab106363c5434289f3104e244c052816101861d2439b878d1b6a1b942fc8cdd134936d634289f3104e244c185845104ea06fc133482780ae015405a8ee08f8b0a34328801d001a209a276c263150219444a4801d001a13b414687c515621bb4556882785de095412b84330d9617642ee81b88f8b194402a831b104e225405387c50dc21a144f98cdd046a269266ec287051a070418482670f1a1cdc3a48cdd068a095c0a98081017d1f1618d85f9134a340417682e10f893406146834299bb0bb40fb8978904f0c6c14684410ca2025477f82570dca0bb417085f912f227cc3f0c1f7134913b62208a810ca2285c74e8edd0df617cc2fc8aad154226940e183030fc213b444a809504ae0bcc17487c58f8a25e2276c5f9134a0c0c2f98aa103860a042768a808fc30a045408291112a13b60538179053f099c3c687370e92030a131c94905f60efc00f801504c61104276855b053e11c4321846d070e26e433689c304d60a6479889b513961bd42be85f313ad0a7e17d855b09da098c4a4882713860a7c320866d053226d473e86f513ae176433c8a270d810a7e2ad89c3137a110400f801b078e106c1e4801d138e0a7c23e8871014e1f843368269053226d473e86f513ae19e431386e10be614b23f0c61b0c7e39f44e986ed13ae0c6c37086e30bc617cc26689cb1cd2070c2c38e5b0fc2288e412880c853f156c4e3801f076e00341b989c3137a0f1c24089b9053e164c1ad866d0c7e274c26084ab1ca9209e2ad89bd08820efc1db801f002a003423b838706da26e479889cb104e1a3c4e348278c823ce4135866c8d1f164c1ad8d008ab71914149866c89db098c220894905f60efc1db801f003a006c00a800d047a156c33686410c860dcc0dd868f08f611dc04e83871446209c44684ed145d209e0cf8e27133221f2347c01d047a003417d855b0cda19040dd86430c7e18a430d894904f6098c02b8cdd0d1e209c52c8a4d0dda067c52e831b056a1b844f185e30be60b1452882430386161c671cf050f15209e17d894904c6156c33686290c8218fc321801d047a00340dd868f19ba0edc00f83730c36110400a882715321bb454e831b0dc21b8c2f985f91dfe076413a8f030691209e1db83c7098211040cf8e27104e11f451d86ed147e0c6c7864827833e09ec11e801b001a027441388991e4e12ac18d86e11c52161c519c5f31121209e0538087048e36dc3c084f10e6e28ca347c3b7078e130400f800d06e609ec11e801b149229e45428417033e389c515847d013a222404382471b6e36e46da87810d1e14c44134cdd803e0edc006837304f633747128a4914f22a140cf82d104861e0c396874b1c4e28ac23e8ce3014e021c0604e2599ba007c1db800d06e609ec37d8f291532067c7128ce308fa28ec713c59306b6389a712c0a7010e05e41238d819e3a02fa66ec3b7078e130400f800d06e608f400d8a031416283c50d819f095638941ad89ff08fa))) (q (q (ReplayFast.packedGroup 6 0x3bd632e8ef18ee2209441b4d95878e0edc37b86f105f639f46ca84c700ae3af400e800d1d9a19e43618ef1123e21a44ae8959036e020c16185d91db236ca778c053003a003410e85df03753b360298da1130139f6146825685f73b3417d4d9580a636544548da18bba088a6cac053003a00344be876f843a088c2ed81ba833b0f1c1db8057033a131c75e8da11cfa1dbc1a38ecc8edf015c02989c31112232c4f4808305861dbc69b80f11b2939f602b8ebd00aa095c134826d051a051c7668889119627a4505890702d60af473e4ecd8de21bf450f89610cf217743614da180ae0edc1e384c71d7a015400e800d0402368412d8257037209a4136828d028e3b3437886fd143e3b5e33c85d90d853b3602b8889119627a4505890705a605ac73ec0d91bb536861008057076e0f1c2638ebd003a00340db8da11bc724f44e188891196066442c8ef49b431bf41a389b510f222ec0b680830edd216616c82c1116d1dbe02b80531a62363c07e8da4833b1074029801d001a389c35586bf033a219449e88a50dfa05b449782ef05e2249c48f81b7010636841028d30833b0adc144876f1aa206744e1888912da232c318808305e20914505878302d63ca20cec2890d1a014c00e800d0de21bf46d682f1115221a442c8959036e05b40418da11a62369c6d7819d033e0f442d985cf1d560d926d6c2b700ae01544da8961143e21e445d863105d6020c0b689db048a363c3c180d90e5a23dc3a58327028e028c05f4d5185de0bcc4b086fd12d91dbe14482b7040239f417782e91aa222244f48a0b119605ac180832d0f52189c397876f07220a2400e800d032e06e42938a7d0b16070c0f04d518402015c029801d001a1bc437e8a1f10f2276c45d816d0c4e3b3412c81b90a86149c509858b1b5a378c07b8d509d9b09a437085f903ee263273ec201056e007400681b71dae1bf473e89b505ca3b3276bc9c31a9a16042c8834b14f13b363788e7d1362275c18d86e11d7717e40fb89849cfb06646a685810b220d2c467888d02da020c6d04e27878e0edc2634dfd927a1bdc4a642a39bbe0a8c6a64ddf93861bdc4e94d4d851218c40cc8aa18cba090c4a4cf331061106617d8a850df2282a17dc6f70dfa286a151c5810b16164415186f714f2377c53e42a39532377c5524263864e051a0eec4670f6505366fe894904c610644e7827b05f60f1c1db88d70e4e05340a985150986131c21784311a9a22540418f07139e020c13d80571d7a27cc1618dc51b2a2a841518a3708b229b405380bf0e921d2c39b872d0f1a1e0c13381dd048135366fe83b7078e1064393814d0a2a216e26184730f670efc1db84148e4f006c0068433013d053613188d71bfa10644e782fb00ae0154393814d085e1ecc540816d02b605cc44a8913142e02b440ac319028d1ece1df801f002a11bc2358457112a28dc1c380831e35053646b83c7076e015c02a84c30a0205240ab891282930524138814c8e4f098c6fe841912920bec77f89cf11ae353402b8d8f00a634c407e8da51b5a216c1e383b7083a10bc2188da707a200bc5508a3706c211ac3d984c70e4e1a3435f88151d9a36ba550c58d0b262a8454a8ddf8a4e3aea6a6c3bf00ae014c00f80150112020c52a8895085e11742398387146e377c07b8d4d1aa20e3c6a54ddf9bc637741c78dde9bfb098c20c89cf00ae014c73e8e271bfa235c7028083112a11bc5408ed71ddf33740888edd81f634f276bc05700a613dc7914e0580ae014c7788f049bfb252413184191cfa389c76b8eef139e0bec1e383bf00ae015400f801b002a003446b809708de11740648a8114da0e1c76e8f0f1bfa138c5588ebd0292133c4f989130586056c7024edd88ba29b42378edd1d3a17cc79b8aa09bfb29b454089cf078e0efc02b8055003a00341788979036e066478784e315620524267891302b637f2777c01b001a2ab404b846f01a22a0437686fb1562285c771c31b06913b5e71384190036003423980969c4f39f413184191c4e273c52a8ed70036003404f4ed791ae02247868f049c4f098c20c8e7d1c4e2ab452a89cf0036003446b809f011212cc7824ebb803a003478f4e2785f62524131841914aa28dc00683b7003e0db47138e7d139e006c3238efb013e015c02988d701123bbc6ce4e7d8832098c4a482fb076e007c0068ee3019e3aec22e846714aa28dc1b68e271cfa3b5632385d90aae18843604e27939e00740068a950376067c7134ebb9dc6098c17d894908323aec5408f27142e3a7476e86fb155a19e430086c10c8e3b5476b4f3788e63cc451b4f27819e2a041df83b702fa235c79384ad14aa3cb623984149dc7098c17d894908323aec46b889502a6273c13d80831dc63c1e78387831e531cb43a580c4904f0c9c4134f07856e09ec1208245033218dc4bc8aad05e2063a75dc153139e09ec46b8f29112a020c77182b7018a1d2c3968783048209140cb8199033e18a431b8979152a2ab42ef8ebb0d813b8e46b89cf00ae3c1c16e82c31dc53ca6285846f02fe033c52a891301123bda783c8d7139e015c029801b001a225404b80831a6e3b7e6ca80ff1b851066131841911ad13b639a87aa8833098c2768a37083229541e383b700ae014c00d800d1dbe026406784791502130c2568cc1190e03c46674edf88320f1c1db8df904c6) (ReplayFast.packedGroup 6 0x5746644f2395163c8c0ce4f27810a3812791c51d06363c7c7938f229e53015c02a84df02913c9e029816900b631ea791c1f7116d3c7e02b8f078d0a0ad2545ca2b063606740a688991c4221b428e886910ca07045458871051a0d1417081f710e92a2e3158865051221a40cc82db04861e0c396876d03bd28ae18d819d00ae28ac1718a8b10ea217428e83491e562184779c0d919752a2e515819d029a003400d82ed012e0b8c15b831b00ae014c7108a8b0a3a0d247958ef3136223bc459815501b2381466e81111a793bce14586311a0222bc45b88a103820c2405282670f1a1cdc3c0882f048a19740438ddf8b2a230c23588be9a03020c7024a8b801a006c04b8927114a020c28e8e0494570c6c68082a292eb029c05289028547014c15182228d8f054c06142a380a6007400685db037608720cec14d00a60074006819d054625d449e888912da0a245158a610d8e106418d8e21133607045428223043a0d0c2ed828d03752a16542862b08320adc17682e31bbe232c4f48083061239e412246c792da28ac444893d003a006c00686790bba1b1c3608d510c8e270c4658097037629e4041819f1a6528ae7818a8b1e0e385a4bac2a3033a053437b86f11456247c4ba8ef313020bc4766491f929a247c783c2f11b731774365497594560c6c0a686f70546015c144897512fa226471089a90382209c6dc87490e6e1e34133830913ee3c1617182ac9b73030c0b688da904f029c0528a71104e245a4baca2b063619e437082a3033a0534329801d003600342f98f05090619243e286c50d820bc42ec85fd012e22a44348975036e256476c80831b713c16515831b0cf21b842f982a3033a05344138f071e0a1924786c6010d813c1e18d828d1e293c1600e801b001a027478286cb0bba17642fe8967115225d40db89591db202246dc4f0580ae0b9417889671152257447389591b5b022425680d91b3128ae0a686fd0de20a8c0ce86530036003420c8961125e287c2ee82890cf21b1c3608d510c92025c2418dad104e0622151c14d0546385c5158ec9943e1bf45454a2b829a0a8c20c819d0ca619e4290893d1112282c76485810b2a16447828a2b14f2120c1b38ed49d930a246dd89c30c961b1436082b705d217644f488cb14f20c040b5862d065a19746fec7a91bcb20d44194dbb859a3532290c14d083219e410080570dfa24bc29089b51aa6353415b82c11d7a276a6a9c5810b1616445098a0f146717cc293857904de1b82290c2890cf20f1c1df864b0d8217042ec8ec9141e1644316865d10621cb4402853f0a42148c3138a130be61b8436f832708961392151c19d029a354c6dd8f0305461bdc6f28a3311b50a8e0a68dbb1e0637f40ce8d53056e194c7838ddf1a9a16542c88f05145629e4241864d06ce0a8a783cf031bcb0b846f24f058b0216542c58591145629f453c85f30a4e0df42bb4a61814e02945308827120d3c0e7798a8b0dd62a12779c6f70de22ad26f2cde50dee27dc7108ebb83ee26a2710c0551bc5379602a89e903ee378c4cd41d9803a00542f985f903b128ce6fe8d53056e080400e801b001a06dc04b8ddf05fa388451983150d0a1b826ddc14d033a354c15b8201003a006c00682ef05ca06dc04b8dbb1c420c6c33c8de50dc222dc51989b09c43003400d80971c3a3aec37888891c42270a75dc89d13ae388604181991a65387646586f111bd3796006801b012e0c6c33c86e11d763534519858b0be6234a6c8c65d0c2215aa519c1991a9a162c6998083146534ce02b80531b6e364407f8d329b77003400d814d033a354c177809710ca24f445289270de2020c4a88e05063619e419d8dba9aa7080400e800d1c4a3bcc37b86f11bca253449589510d9619e42ec86c50372250432588a5124e0b1c0d08d529bcb3bcc37b86f11c4a37944fb89fb063638726f2c2011de61bdc378801d001a379418d8e1d11b60b1c1a1828d036e377c0cc8d5380ae014c6a94e1d8402007400686cb0cf2176436286e10372192c2f985fd1db238742c5859115213796100805700a6007400688df156a0b1c36585d903722a740cd8d539c42379407f8d529de738944f488cb058e3bcc1468343062e3bfe0fb899a9de7232c49e8201003a006c00681b71386025c0cc8db2833b0f1c1db819d09853b5e0ae8c9380ce324a711c16111ed379e77288388edf0b046a6419d829a10a4219842f086206743b78e270d561afc6f3818e9c2f1bc43798a0a9bcf0adc0a6801d001a0bbc1788337036e0e44454895910d225b4041827f0c621bc412289810f061cb437088310be625d432e4de38bf208d26ddc01d002a254437186e11e063bca3b7c01d001a1dbc1008dbb1cfa06dc7128de30dee1bc46f3894d124e25447118679114a1b0c6d985d9034225026f3c201003a00340db8ed71bce388c70b4ed79dae0a8a712c0571c49388e02b8ebd10b2388c4594ed780ae274c55a82c106360ab44fb4e23858e26c26f3c20103323b6476b89d69b67015c0298db31bca03dc6a94de38402007400681b71bc536ee02b84191d7a06246dd80571d7a080400e800d0de21bf450f892f13b622ec33c8327058e1b0c37085d90bfa06e47648a0f0b22388a6ddc05700a6282c46589e9057636566dd8de701ee35523b7cd9512da063c029801d001a39f43b74efb83ca)) (q (ReplayFast.packedGroup 6 0x21446f486994ba2ad41e383b700ae015426488df096638146cc8d790a1606046e6812712351c460a680b7025a15940ce801b001a02043888951156a18ac04c8865851611ac22b8a3f14ea1654053865d104f379c06047c59a9a2602388c14d016e04b42b2819d0dd6006c0068099129a0204145846b08ae10cc51d8a7111b616540538db501821d243a887370e661f6c41c865d0c2618b42238a9906ee165c552456591321bac44e412d833a053400d800d025a159438880970f8a0262388c85d00ae015444288710a3a1c4428084bf029222044308089102b055c36e4711910a1474438885d10ca3814044888108d621f42ca8347056e0bc46a688688acb0534145812d033a006c00685650e222054040809701320304177828d08ae0d1418c8974902b0674096814d05161594388805700aa221441380c10146029477388151141209e0ce812d029a0a2c2b2871100ae0154029886d1e56052418c8501028e0d1405182b705e2209c061889111df040c07781071a85224645988a9010e377c6a6486d851621b445080a502ba030a436c08311de02940aa80c28e23054c0c080c50186020405288851142020c4774565829a04b40ce874b0e5a1e0c388851d0c5e1074145801b001a0264442841d0036003404c805700aa15942808149112222cc43688ee8acb10742b28891810e091415b83468e2304b444887110036003404c88c3110a26f40418ee6910b0bbc146880d8c96095a388c891101a053409680b7033a12fc145888511be1c443e28d0113ad22163e2846b0ea21ccc41c828b110a22cc45f863111cf165432e488588ae11ac25f87510e6620e43a487370fb60a2c02b8055003600343e280971a0227044dc80a70b2a19743098885088a13340a4480d825a067400d800d126e12fc3e2880c912314740ce488588ae1f144ba88ef13821354222412d833a14740964711810211ac22b8435112104b605b819d029a04b4388808113be11ac22b8435110a1bcc1428951113a224651f8a750b2a029c06087490ea21cdc39987db10721974309862d088e2a741bb8ed50b2e2aa2442ca1f10f224bc145805700aa11ac22b89ff140e165405380c10e921d4439b87330fb620e432e8613088a133426a814911ed1c46096805700aa15ac43c871111ee21d628381488ad7014c02b86f3113a237c0b5856a825b015c02a801b001a140425f8149013204b4379889d11be297443a891a825b006c006809900ae01540a488bb140621e443688f6816f06740a6812d016d21b60aa886c90eb057c436c0850db9209e432801b001a0bbc406c8a5124e025c680471180ae014c45d81550ad73bbc7024565937a3c9c459412d8a3a19e402b8f290aca04b4314862d0c5e18c42b586c50d821764507890d111a271c0af82e9119e27b406c8cb88ad719e400d800d0a0212fc3718099149a26f41348321064a09644f1899503622032096c5651e5219e402b801b001a04b428084bf0dc61b7c04c82ff06420c942f9856b0e2221e4430887510ba03640ac8dd88e231c4447b88ff114205ac0428da28e231c440af815511751c4605286dd10da209c3888085140521b645b808513c5209e05280570e220af406c80850106376c4ca89bd05e620360fb89668e230a2445788d30382162c40646dd80ae01546bb8dab024e363a2b5c01b001a026402b8865125e24ac47188a5126e057c06c80851b1d04b633c8653025a158428386de8ac309c433c83bf002a1b742f984130c020e24360861f0c921154242412d8aca3ca433c8f1f0dc21b8c2f185f30bf2133426d8561051625d42b5892f1256248c47189450602057c0e282670f221cbc3b280670259159679486790d1a0c6c3888e211e3e14042b28827123e24ac0fb8922904f1c4426d8e2106363c7c26686e10be615844ba828b0bc615ae2b589a313de29a40e0830904ce1e343ca87370e6620bc3f1865d1cd21654528846b1d2915ae2c581c30cba20bc39b878d0fb62024133856b0c2e11144f3830b12052036133865d0f1a1f4e427882e8acb18a431686310d8a1b0417785d9138d1586432886110da224443a888505120704184858b0152099c3c687950e6e1ccc41787e30cba184c22240b7833a05342b0831b11ce3c7c25285150a023ca438886e50c4619bc2f18e210be60764406862b016e2194430886d112221d414481c10612162c32e882f0e6e1e3440482670ade028c054837508aa221205bc56511c623ac48888f3016e0704184858b0e6e1f4c40480a312ea15bc1ba84548acb02942b2892b13120c3c3e94565814a0a2c18587d3124625140e282670f1a1e3c3ca87370e5a1ccc41788290fc6197474b893308d6117c49b893b082e18642b284468fa70a2c05b87370f1a099c0e181c1134502de145801b002a1f4c417865d0b2a162c74a846b08be294405b8a69082e108c13a8087051a272a406c94d1132209c76b89f7122e2a94144830b0b16099c3c687930e6e1cc4417880d1b213b5e02a81bf0386070455289a9145717cc192823a931b0a2477d4561833a053471085610df218ac497898d051207045158efa951720943b84a2b8b2a104c4ff4561929a22644138a1b13520a240ba80c30e921cdc3c683030ac1239e0ce8a2b15163c8c710895500aa14747948ed711cd3c8e0ce8f231516388428e8f2911d6) (ReplayFast.packedGroup 6 0x16042c5859114fa29e429386470bb215640db82f105451cc60ec81dd0ea21842397c93d13861cbc71282a313d21dbc4b6472f856e0bc46a6896c8c230534096893d0512076405b8735141619e442d88710c22197441988370e5e1cc43d4877103c21e344e18dbb033e25b453c8e210bba191c4cd86c3056e232c0b7886586060cb23c6c197078e0edc325829110d2095404a8d510986066c36085d914f1184614486110c5218b4317863114f229244e185d908ba11cc148809510d21b040cb842903c2189c3b585270e6e29f478088090ad907760ec812d029a077439a878d127a219433c886d10e316042c5859114fa28cc53c486d90b62632434c64b04b121963c6812d029a02dc1df83b70c5e3cb4524485b80aa06fc0e181c114fa28ac4cd478d83b2053409681dd0e6a02dc37e878c902b04ac1338ea10ec91e3633c892f1aa6033c1df83b7082a11cc1cf8a0311760f1c1db84ad098635c239ace171d91077605b80cf03b204b40a683c7077e0edc00e800d110a05f439a82e505e206dc3c681dd1e1e1054239839f0736130c4328ed51db234cc40a86f113860224524481593ae022452e478d83b204b405b814d077e0edc70e87d51e1d1cd605b817d01a60764096814d078e0edc3c68e1d1e1e0c6c33c845d0e6a130c362478d816e07640678885025a05341e383b7102a3c3c42d86cb10d21e344a848698de21e3449e48159c4a02dc0be81d9019e221409683c7076e1174261881510cb015c49e8937124e238c6d6892a902b07641db80b7025a0f1c22e84c30d96033c442878d80ae014c00e800d0bb217740dd8ed91b6634cc07c810f0e23044c6a141d9825a02dc0a684191e060a5c18d87110f161e3413a812d029a3c0c05b8419063620540be83c7077e0edc0ec4815816e053409684190aca3c0a0ecc1d90dca13943eac46708291e3606580c903391e2e46586f711b506760ce8e048e6b0f1c1df861b0dc63c542724711825a389a347c3211e3d109639a878a825b02dc231847908de053421288a5118622fc46382890c5e165432e882f0e6e1f6c09684cd0a1639a443680a9114104b63c6812d016e11bc21288c308c6231c20b814d0c5e22941448479117e165432e882f0e6e1f6c34780cf10e2219446d871106ee1bac46988df0be61b7618d86e48d1f118c463846f11861b74347478d829a10944528289016e11bc461862f08f222fc2ca865d105e1cdc3ed8463118e034c14b88710e211b7605180cb015a39a445088910db91a3e06a8ef702fe2282212c12d016e10940678868884b04b405b846308f211bc0a6801b001a10943c687d5013e192c40a85070a221a3c479487d8cf21b7a347c64b001a0edc00f836d00aa055c477887d0d1e182430186cb0d8208d412682e905e618842af8ecb0de63c22347ced50d1e1bcc26a892f13fe165470a468f92a228fc3478a9c91e7281c3798a7511df19e478686de902b02dc0a6846f08f2118c283881490fb29743798a02902b015c02a814911c623fc47d890311ee0a2431785950de6197448d882f0cf21cdc37186df10120c942f185f311d624440e08ee88fab015c02a87d48f1b04b405b846308f211bc0a6805700aa1e343eace05094a14040a4887d0512205447f88fb0c5e165432e8831108a240c20b87d50845224602b80550246047c6ba487d80ae0154702850102922054471478d884a006c00680b708de027c3a8c2ef068d109609680b708de05341e383b709923814068842514b21be43758a031dc62972212c14d016e11bc70280c901a21d44144846308f218bc212878d0df212cc4ff8891140d1e363178289147629c450d85950de61974477882f1e523b5c39b89170f1a02a41828266884b053431780b708de381406480d10ea20a24231847910fa23bc3758a3b14e2165420b865d105e20c439b872d0fb620243ea842506b62a646da8597154a070c1bb856f0d9e110a477c62f05122ad451f8a75096622462ca84170cba108c4188881908a1f5243ec0b701a23b8a3a8c937129a1be437584b3125e254418d8e211e5209d449188e303b2055c709412d825a1d44452412d816e118c23c846f029a0a240968751118622fc463862f0b2a197441787370fb61474438c41710ca0ddc469886d114202a473484cd09aa237c33c85f30dbd21b602b8055029202b426f814711be0c6437988ba90cb015c02a8447088602a4266814911411d463a8851103391d4628a805700a61d4464380fb18f11d4608880f7198104b605b847908de05341e383b7099204b40c187110ea2296451d8a1b0c5e16543798ab51dae26323a8c05700a61be450184b3198203dc643471191b61be445d412d876e0f1c264800d003e0db409686f90dd6067446f88bb0acb0a5c77141e7838226320cec08100ae014c777805700a623ba096c3b7078e132402b805314b2236c477808100ae337420f80fb1bb902de0a6819d016e04b42b2828b0e221d4437986eb1436253446d886508d6115c51d8a710b2a029c434808310da274c061828d0ca21d3c12c8731032e1dc40f3486980ae014c7738ca118ee145407f8cae90cb236c1e383b714b213240428e050a16060477b89168ea315941458951156a1be43158a1f10d211ac22b8865147e29d42ca80a70cba20e439987510186237c436c05700a63baa434ca5d10d2)))) (q (q (q (ReplayFast.packedGroup 6 0x27c28e819c8f6719e4006801f0792007400d85d90a5a180443e850b033a189c325809e8f0716742f98e9a83db04b428e81ec8e4f16242c78a9083db04b422b84bf08de192405b8783001a23bc02b8055029217f400d87b303da3af436583470f8a182447987fb033a1c9c04b81bf051e07ca3d9c05700aa05245588913112a1ecc53647fb943e246c44e82f382be33220f6c8ef001a015c02a814900361f140ce8097051e0bbc179824d05d223cc0f681f1037e1824393839113011c9e379887911ee276c0b484d50e4d1f1602b80550292217446388df11421ece26a815d19a11e0e283812c8e6b07342bd47318036003406780988e5f016c06c8d2e8e5b0c5c3e245a5868a09c406a44f98152105c22342f5853a3c42151c08303eb3604122414d8b4a19b2096c12d016e0074006873505460a5417882ef029a07d4307414d825a0a8c17782f1016e0a5439a801d001a05340fac5d9037a07d20a6c12d05460bbc17882e5016e0a540a68735056e0f241e383bf076e007400682f502a60cdc0f881f3032e06f40e481cd0c8e17ec33c86e30d82133425284c30f6611cc39688b709f226c2396c72f09f226140fb895889f309fc31882430f061cb43a587fb09f222245308083017d1cbe46588b309f209fc31882431e661fea393c30b01b20a2c052881485eb02dc1518735052a0bd41a442fb84d20bd613781f285470a8c13782690e5d0a8e05b85fd0e4e19e40a68735025a0f241e383b7003e007437085f305ea192c39882a31e190bd62fe87270d1e0adc02982f50bba08840cb81ab10b60bec3168631138d216e42d86fd141e160c509485b94f2160c53e47318cf2192c39886270bb214b2398c6790c96189c360852d098610bc0d7834a8e5f02dc39a81f2829b02dc2fe87310e4e1a3c0a6872e8fc309b43b8c27303e5053605b85fd0e621dc402a87270476269433c8735025a0f24029801f003a07dc4bc85dd05e60884307814d035617cc324852d0d821e3621486268ee302dc2fe80550e621c9c11d89a5025a1dc417982e912f207dc397477182a602dc2fe8731142e0154393823b134a0c0c09682b700a6273c13c818b064e3c7c17a85dd0442065c0d58a950c763c941214731816e17f4096829505ca0bc417789f312f2235c4e7877110b61f84398817d0f1a1ecc044847314a91f861a483170fc1216e4e788d70036003444a80970106216a434c3190691216e029885980b634d23e2c1c904611e365588a81078e0efc02b84e91226134c06c8d9a8ee317f402a823b0fc10bee17d876f84fe2a8239ac0b70b561eca398c01b001a033c04b42a3878e0edc21484c284770c942fc81c9047504b605b812d05461b162d4855a854702dc096828f0c96095c1e383b7054619e4362843309851cbe4f989db0dfa27a2151c12d016e0a3c32582550352015c75e872706860c6418b83bf078e13a4784872f05461bc42a1472f93e61bc44f442a380ae25e4540891311ae0b1c151412d816e04b42fec29d0c7e1cba096c0b7003a0034096826f0aca09a40f981ed0b4606f22b2c0531b4105361e383b700360034261809f0ac904b605b812d0cf205341e383b7003a003437084c30d8a1b2c32385dd0bfa06f40f84565833a232c45d86fd11ad04b60a680b70e4e015c75e83c7076e006c00684c3013e159409686ca8e4f1cd474e41d9868609bc0f6414d8c92015c75e80b7003a00340ec87310cf21b1436187270ea227cc4e788d7058617642ee8a95029a25e2398c0b70e623a743a8c29d0e5d1cc605b82950aca1cbe2d4866c8acb0a541e383bf00ae2a044f989cf11ae2ac416183430632244c27482a389a603646f841d98c92006c00681d90546025c290c0cf068d0a8e32482a30d8a1b2c33c812c854702dc32481d9052a015c75e8053054619e4353852113d20d0c11183170a873bfc4b64521852a014c378834304460c5c78442a38c9207643618521025b387409689c30de2275a096c0571d7a007400682a30de227ec2ec85dd05863b340de812d15390a8e02b8ebd003a00344f482c30545148605b8395852a0c6c1a141d98e6a19e4362872703b20bee4e186fd1369076639a86790d86015c75e801d001a07644f488cb14160ae4151c5d90bba06f453c812d12d9076602b8ebd003a003437e82fb1176080442c85d9141e05360de812d834236ca05bc057029a02dc09681d905461bf41ca85650e6a24bc33c85211d7a276c2a189b511761cbc16186491a9a0bea397ca03136a0f1c1db801b001a22ec261809f058612b40448dc28a870f1c1db864b0522095c3628095098514860ec814d025a159439a867905461bf4497839503ba02dc1e383bf076e014c00f801d002a003439789b50c960a446a882f311761484261842908661174239862704b2281c1c389ff0372150c2938a1306ee372470781031ad91cbe15b828900a618c46a6865d12c220c42ee872d0f06090c0cb82208acb0e540a682a303ba076405b85650ea21bc44a8834713ae0adc17887c48c2318bc73485598cba1f4c3ed4395829a0a8c37e86f103ba076409680b7078e0efc02b80550b0215642b289510b2a162c2c88a3f15522a7423385270c8e17642718a750aae05241ca891b1e2613444d6816500ce35fa2acc735125e19e46a942a383b204b40a6801d001a24f430887310e5e) (ReplayFast.packedGroup 6 0x20543f6485d86720cfc13a485b9ce2173a427c03f07c210ec1b64135826a04e413a48338386396a40bc3d70056017473885cc902b1fd440b44eb80820dc2273c4eb0776139a2fbc3bd078a13922f7c5f70bde0f2a409c3211e410b9e175867f0d850696173825704aa0ab401e81a500f6009a0eec05703b920266a380ff1bfd1f46136826902a11e2e28284c68f071f441d641dd863e0ab20d5c81319ee20241db83bf03561e0c20a81dd02fa11f43c5881500ae015437b8f03120e1a3c71089e91336150e06c80671af507761db83bf0f0610540d5881319ee202400e800d03ba0e7c14a81f103e63a9c0df81c90a862054238866d0ab6289c32081bd042e33cc3498cec8a871bdc781888913361a3c530828b13d22a142a14815902633dc1db878303560f1c54084c70f1612bc676478b8f16235a3c1c51d101106ae4098cf710120f1c1db805700a600341df801b102a06ac69f8783082a20cc0be88db098e356407d8d3503ba0e7c04b884d849a07c2419c05300aa34b402b8d3f078e0efc48b812700ce356c4d48e2109d11e0e02980551a5a015c69f88090a1a06046ad8127122d06ae40a880900ae003400d81ab0306060446d8899122e016c4be82e305da27dc4e9809701b2020c6c941ab90260edc1df8415101233dc4198aad1e061a3c71081dd072e0e7c4fb89a903e21e0c67881f7154a25f42c181ab153120ce006801b0b4e156c23e84710736289c52c809d1c3d20566738e2513ee0a8402b8cba9027202419e8813102a014c426883312f92136404833d1c4a204c40a89f700aa181411a8eba9027014c02a8d551b06182c30282231c5608d4716820d10252056404833d1c4a014c40a88338c16088a40ac815116e0b24454481585960b7c4ae481384522552404c7c519911f4e3e9884c8ad720fc409416782ce282c2b5888882cf20240b38878901305e471147fb8c861d423edc31b0e1e0d223e2c05300aa31fc03a8c968f67036415247b184da09a40a347ab8f4a1e66427884c8f0b0a74336456184e20d22221c83f0f61106606f8e730e710cb63a087a30f7108ee0538eb8833b067405b8cf6833b0ca4221819d0476106467b419d88861a3c2d4829d0ab619b43218785065a158413c819c865b0edc1e384c113a6270c19689bc8f0b0edc1e384c113ee278c4f4832d89561bec723423b955a2a0437d8cf6833b1e64221868f00aa08ec0ce85a9053a156c33686290c8619043d589d30f0a0cb23d5c01f076e00341b9868f033a19d419687ab0f5a212c3d98a4d14921bec7288e350a6e1a6a3d9c7ab0f5a212c3c289c30df639aa3c2c7a9106a1e14121819703e1110e02a823b0f321a3c0ce851d1e52141c3e284430f6616a414e866d03e6186c13786e288871be422147c580aa26a464989168f6701544d28c9312251e6600f8015077e054c0558f290f3211e4231847b070e1e0c0b18917120623ec488891306ee1be471e40ab82a6015c00f801d001a00541df80550f6605242708327028e02ac0ba817b11111ece0b1817b120d1e660b1817510c11cde41a87848ac30afc2b04727810e091232ac84f0f31059e0b388608ad7057c0bc89068ac3014c15b82b90576274c0f6897c88870a14029862b0cb620cc41a87a906620adc15f82d105aa26c44ae81ed835208720cec30106062622096c12d0a3a110c0f6812d016e144428384130ac227fc0ce88be8ac3015c02a814911f617f451b86f302c628fc11d8c931321110e096851103da00341db801f071a0db405b85fd025a015c02985610886295454a835b0ad6285c28e88d702de38246a580ff1bb915ae2fe88d70a3a067600d800d068e0674177809e888702dc0f6800d076e007c1c6836d0ac204b400d844305161954142827f0a3a15ac1a382ef013e0674459456b801a0edc00f838d06da0efc02a8053002a21e45018463070e281c507835b0ad6167450983771c0e359c03a8d868ad701540298e0b1ad201d46c445618b463b52221c1ed025a02dc00d800d0886118c2b08295013214741a48347033a0c5c18a82f10e4d1586096844308c607b405b85fd0e6e277c0ce88bb0ac215aa39bc51d02591cce2ce87348ac319e426d86e30ac221f2174c05705d23af2221c0b703da17f41c68485053604b400d800d0886060c1a48347062e0c5417782f1013e0674393c8af116e07dc4544443871a0efc00a801f070e07b405b85fd090a00341db836d025a1cdc50388bb140618bc3d98727142619741bb88390e661f8c20b805700aa13e422188f7099a05fc0a447b380ae014c2ce81cd1e721fec5074737871a0efc00a801f070e07b405b85fd090a04b402b80550de62054417873710121f143d9891b02fe21d23d9c38d077e005400f838700360f1c20d800d076e0db402a867904761c0c3c188eb1142240c39387b312221b041bb81c50c8e15b4291890c8f8b1f6c1c683bf002a007c1c387c51186231c46f84f90f060ddc4694815801a0edc00f838d06da205433c87830e4e1974314862d0c5e1b042ec8a4c8e4f160476a8726902b00341db801f071a0db452e862f0cba16042c78ed515391f1600683b7003e0e341b6805700a61f6c3e28a5d14ea13e41bb8aa90b3a3b5454e87fb8b1e0d6c72a8df301fe35a23e2c38d077e005400f838700360f1c20d800d0cf21e0c3d986c10c96)) (q (ReplayFast.packedGroup 6 0x29a633c86e290f3123443c4a61892610241e54a5d8986132c245868d14b31e4c40885ce8bef17dc27183270dc1282e5458786907b282c41e4a4983c2292429f4a55863e2252528c499098529263e7876c947f034c065827494770eb474384b4946704cc41e49a5893e269221cc40b027601b2215c5bb0b7210e4215862692fb01dc4be4777806a1ddc5194933869a24ca51bc49f029d28ce1e78e8493cf279c1e5486d828621b20d8c64f036117a62f4879492070fc448147c9806a14f41b247bf8f7e1f22229c453070d06c60d8825483f716cc0fd4a2b879a107c4ca87eb12f112f634984f7097924ce29b8932943f14ac1c54a1b898e130c324867b0c4d285e1a983990f59284e03b89da86431a1419086e094170c7c075499580662652503c04f0af20e12501c501098127fe3a0805c93f716c42e64927891e276c2798e73124d27de1fa879293e70a4412b49b193620172216c42d135925e6279897893df089c74c49e980f603aa4f3c0eb0d0e0aba4efc1a7004d276e08f849101bd275e206806c93a7011c0248274939f01041d984a3094215241b9483f87e220fa48dc1411235272e20b8445084622043ee49c3948a1dac0f240d181a2032413a49c1809e09d24aac5b700ae25524dec1c9046520a620288288e8b1d143ac49b9812e194404c48ef8cfe23ba4dac433013526c61968362935b16ec2dc86269353193c12d49a58266039a4d1c20511b716d40c888da92db245c31385bb0795240e2da87c68baf163c57645538f8e1fc22a7c3f112d902861f180a08a8b00840dc40a18aa623fa04dc0a1001e026a1b3c3e30a8a153c1b389170992175c1e546a78d721a9c48b89030c4d26561e689949337101c74c4995883e0d824c8c0410aa60dca373c3210d0a1b9a4c4c5270af12616036804704e926063ad83ac92fb12443c1875f01bd25e624684b692db14ec1c7896c92eb1eec3d7496d86c615a43d787bb06f1259e03b80fb01bd02c605880b3004d258603b80de8b8b0fa403145c3883e00cc1e985c50b8612ec3f588ae92bb06440fd45718ae20e124acc7af091e1e4a4aac4091d0125461e986930b9d253622783848efb1df40fd49278fce12da3bec77d0f050f961f2892691b708a40fd48c7891a1e0a0c9c193004d21563d088548aab0444015805c8a9315242aa8626915f107c1b2424b807a092a2f4c7f50bd12116247884380ee038a41fc56906f11f061bc85e90fea1f0241ec07b01cd20d61f0803f08760dca20cc491083120b620688a0905701ec04c48298ae20e22412c407009601b240dc40d11b51dbe20588ae883300ac20c4071881a01c2335c6310edd19a63358668900303dc77647ad88063ab21b0c34d06c10d961a6836486bf0d341af4363869a0d8a1bdc34f06f50de61a783788f47102c46347a18f5a1e823bac7ad0ee91d4e3d687528f1f20d43c7477d8f461df23afc7a30ebd1f1e41f87c68fc720043f147d790021f5a3b0c8010ec1201e4128806900b211441447ef908a210a3e7c84510091e6e422879a8e4b20b439247bf905a1efa3c9c83d0f251f3641e881a8f9720f43f74619905618621d6c7cd07591f263e583ac8f8f1f241d647958f9e0eb23c9c7c70759099e3ca82668f231e4c133478f8f22099a394c78f04cd002639480088e4b1c94004494580ae01540a44933879e24ca14ece910766039a0a6c29d029913ae1a884ea872b1c3c1ca493d80ae3afa074c05701d1039602b80e481d7015c07540ed80ae03b21c5c35307150e161a9838480d70154035407380aa01ca073c05701cd106e1aa841a80c7014c031436d86a20db21c3c353070d14b61ab852c86d70d441b5437386a20dca1b8c35106e10dbe1a8836e80db0154036493b80aa39b2030c05300c101be206806e909f0d4442745fd8e2617f2096c6e9025902de37480b68eff0d443bf441981ee01dc20c805c849709d4066824b012d21d628a8874922f125c48b487587c221d2410c3af0776130a3fac7f5104124de36785ea80bf014c1f4805e92670d8c497ceab0b9924ae1f0892780a63ada491c35107c210bc020836c845b099c30c8e7b0f1d07ae0f5827480df0154024822d00dd247e1468297012d246e09f8274922f125431349138e561d723cbc2670f5a1e5a3abc83f0ead24461a883d906d9231e02a849f0286231a483c9071a92350407a8d64920f241c078810b1bdd241e70180ff1bb5240e1aa83ca91ff0d44020836e90db015c436481f941a28843788a188fd71fac40f87b491f7124c26148c7918e039a47bc8f71ade04046a248f781fa04546fb48f38d061b8a459cdd5083e39623bbc8b30eed23be18f82b091d723ac08480f3021a350a475c8eb022a040469e48eb9a9e03f46f048e38c4216fc2bd85fa8be313dc25c407180aa01b403880190be1237e34a8b3891b713a42fc80709197062c0c38297068520a64148618918f005c036476790021d9a461c0531d4522ee1c684148e8b20b43a248b79bca1ff23aac755116720f43d747df906a1f7a457c45909c91e2e249878a91430154038489d87b6146420a489980460f2a2f8c5f10795225633f82ae91230d5c3134889873e183a43cc4f109711d063d1874090eb10bc261487180ae01ec75f486d80f6127c07346698cd2326a3adc81f0eb51a9635286b10c4d218633484868fdb) (ReplayFast.packedGroup 6 0x233a05bc30d1c5902ae00d80b701561c3c50740ab816e006c38380aa8187029c06140ab833a02dc34789ed06020afc54a80ab14d9067605b868f13da0afc00d86e90e1207740b38a950f5218ac096cde50cb502de05b8a0f025a267c0ce82b7057e388a0ceca9d016e283c183801b0dd206740d587c506650676096899f153a02dc50783070ce2006c374805502ce1e943cc86d70bc608d20b3c01b0a12147c4a2890d03ba1ba40b18a80825b2a7405b8a0f003604b40ce81670a3e14244a2890d03ba07b40b18aa083db006c37487a91bca1c7454a862b0cb507761428283152a11ec446419d85aa06744b84167803602dc346872314f2283c54e86710dd2059c12f8283111a11d42348a4d14ca39ac6c18ec7108106ae00d80b70d1a1c8c53c8a9d141e0c1c3d281ab0f322934728845b099e29920cec2b705a207b44e34167803602dc346872314f22a7450783070ce21ba40b38a4d03560cbc72f819c83572a7405b8a0f060e19c400d86e90f4a1e9c3cc87ef1ca239ac269819d856e0afc48681dd13d9059e53c8a9d141e0c1c00d86e9078e0efc22d847514ca138c0b384cf066a1eac36c412d816e283c00d86e9078e0efc4a081c1050204b43158635152a293422d847508da2994271888d02ce08ea096c941119e02dc5078281025a2a5454e83070ce2006c37482d7065e1e9c3f7869d095e1c7453c412d953a02dc507830700361ba432d883b09da0cbc16b88ce816f1a340d5401b8792003400a83bf0036015467b80b7025a2a640ce8a9d0dde1bac3768a0f152a29e439682950d8a16a423d847708da11844cf89c70cda22345178a4d013a29941c3861d010e1ccc54885fb0bca372a0ceccf7025a06ac67b812d033a283a711ce2313d93a5623a80969d0b029c05f4e818382078273dc637048939b61468e598c9609526d6c6311b59388e02b8e229cab19d41524e53864a1b92728c6ef1c8f19c436c42eb80ae0bac75e41fd9d1e39cc0fe81f90756000c0714e3d8fde20c2469c58b11a529b63158a6c9c6b19dc36c428f851e193c0d782589c5b19dc26986d88bff17fc11a416782a625140b34e278526095a712c2930c8a09520f6c05303d9388e18e82ac9c4308341eb805c853b04bc14e8e91002e0ebc0364e1f8d9a1104271413d8db604f42744e1d8d7a189a70bc49307fa140c2744e1587be3982707c0391c1d384e1e185fa9c1f08540304d7786a635da705c11b1141135e203804b104a0e1c08d844109ad382628e84149c0f143420a4e058e32063a129c29104a52536201894c9bff113c6104df7808a20fa6d9c5a106951d761e180268753149c2bb43a787f636ca002c3a7000a0ea46f882a10eba37ce39581fe9be30a8408080e29bcf09340db4829809620a22a3c5510a8e189a6efc27f048d34ce34b85b110b5077e14381de91ff0c2c3cb4899838615b6291856c8ae71034025857307111e5602b84a3055222623adc3d911fd0fae2d9820b05420eb43ca875b0e56038c0018d3284370fac10d8062979f141c5e74ddd87a200bc1b045d587ce0f142ea84c89bb70fec2888db28fd7140c20a44b586c21fac25a4dd580da0634023804910b936ee3db88150b91189673c8aa886df189430e836f07b210fa1b7c6250c3a149c1b7843e9b6b0ecc20a4db3872e105253ec27d14f9109e0548e68818b12ac31a8426817b031412f80bc9b5b09fc32d49c1809a27026c7c83b0cb93086249840309c511fe1cb847e983f3bd40f0447f889e11fa59ac58f0cb92af620b84229577282c1234ab9966a2ae4042808318412ae655c8abb01122af2116c52304592f460258407070d15c62028570913322640754bcf87fa10522d2c2970b4925264a48246966b2ae458f808716692bd6200806c8a9318bc32d437389be0c9c37242d9851602943c740418a9201041b942d385a60b641638c1e9397272c15e8af505722be215ec9cb057a0b0c5e74bcd841a082472949cb95ee2f341678bd08ba713444e545cb812a363a1d0c5cb0742174a6d5c5f50711366e35b84c49b1f194412c4311862229126c4c431122d361e21286189b07133c73443698f321fe20d9c1b306d20d2a034c04507e601a26bfc655108135ee0228cea9af300f404b407980f2025a6bbc04b0f59132e221899486f301141bc44c5898a0ecc2654d7189323a44263800f1adf03ac52a80e69adb100420a4d698d9e136242dc3d710b60172422c845011a0b1425d4d678d2e12ea4b3c48f12cd354e3f584ba9aa3147c19e818e9a9b04f40c64d4b8e7201726a2c3610fd612da69ec401025e01b2699c5b303fd22560058017093203ac49e8061098e0c7c17588949a03070c2c381e299bb06dc0dc859f0ab5326e316865698b317d40ea857898ab16544c64803818613f43a9880298a7029c13e80bf0e921d2c7638f33088a184c122467d893e03a20e7c027039e09d233dc67b0cfa0f2a5ddc3110dad08be2c18e5a827308bc09c88a087c30d441f083ca977318c432e4bb78cee0a92158c31505612ad631a84b30d39266e025899a956302a42688448955b19c436b4aa98c6a0a0c1688726954b1c0419285f91d892a86377830706612a162f986e495030c141984a7d810e02fa53aca7517762ee42c18bb694eb29d42c8858b18a529d662c858718a929c61828a6d8df20a1432d8dfd0661))) (q (q (ReplayFast.packedGroup 6 0x32f23abc11f0a3e12443ab49ff8a5e205a40cc9ff1031173e1e985ce83c30a240f04da580563bba3fbc75f0fed244e4ad819f12e5068e11f81a2894f129c1af40dd9226037201ac0351b491d5e3ab87f109b13c2675483649e0703dc6f74a4d8216293276fc49508a9387676f80fd022a366265ec6bf11211ade35b88908d571aac70e4a81950232f407b8ca883ff01740fe82a10e7e1ce4033872b1ce6038606e80e100060eac0ff4a37946e03aa6fcc4290835366e2498ed8874b10cc6cd43a3886637e20e9c1cf03a609d2071c3a3074a038c00181fe9dff0f440178115152a3bfa780c753017d3bfe34a88789df70f142644ef78a0e3b6247dc50311f535a61fc8491024e35a22eac6bf0ba93bbe081805c9533107476b4a558216040c657487190e22a6452a87789ddb02b406a49338b6224ca6a5c9f7022a352a775c3970711307e1448c1e865b0f442aa832d07e51e4e1fb879294770fd451d45cf8d26173a047c7b50e8e023a1d6c3ad09773a1c25d4a3b8d2616c41e8834d09e212341978a3b10220d6c2e446c18c461b024acc95913293ba628e8ec09dcf14641ed84c69d3714f429b8ce08b9316c42e447ab849a1eaa72fc5150989377e06784331d363b2a125c07b04951eae72f87aa8ef714f46ef877a8ba327043d644a98f6e1ebc3dc88150f261d042e884a900b9225608a88949db3113c20184e483fb0a8407e81fd1a951e36218878c8be31a4c2f84ed787b61e92766c5b11d19267e1e8802f0a6e267a6b3c41f091a359a765c5151d9310cc2624ebf819e1454262818911d6026a4edc1110d26216a0cac357032a009a384c0f113b50da61b484fa8d370a3413a421580720852203c04b080e0e244cd81d50e110a7634d829c9d7b1fb41d0421f843e171234dc00b001e04bc34d4e4580da005c04b828d030938de7208e370ad2391210ac2151cdd3aee3e3881c9b07033c6c14eb7900e14fa756c7051d893a8e0b382570c961312750c1c903dd3a7618b83429d37396404d418d831a3a5e18b82329cdb3aac2e84e6b8b620cba72fc0211af1394639083469c6b144c2634e2d8866360a711c22712b9381e34382b29c0723fc3f245cf8b62173a6fdc1bb0042027a6f8c52f06bd379e0218e989017201440588328eef1ddc4ae4ddf8f6e20541d04da58a7a36926edcef103c5375e23c84730981372e3dd883e92bb16cc103895c9b4b16c448343eb891e04041f54d89863a08ca6c1c24d013528ae2058143145603b24b0c0ef12c135562808d3387d223ea0f5c1e903d5328640a85d0930312444c0851e97731e6c3944bb7820e107c4bc4b35893203a2384c8250e12266a550c22713351f363e688108d7b2a7426186bd122d2a762638d8909892a6624c89e89003200454c81030222378254cc8011e1636624efc1b513bd1516007854489730f4401780ff09722a56744805c8973123c07f84b88bab0f9c2ea85e095232a4408a81111b492a46701810f1b512a0607e810f19410d8602e832d06c11d564ca875512cd29e64ca832d0aa925b61f3896c94e3042c4bc4a6589221e4a4fbc48d0b6a27da526cdfb01fe375a519c38d0f5128be205814300d924f6097893d1457005c0364a13871a1962507c07b007a093404f4a0387660f142f049ed881604ec45049e7802600940db4985875e0ef42f042558c9e095209ac1351309271e05a82748f170f9c35f878a926f0fd449b499f871e0d8a44ac2131a65206e02a881a833b18f40ce42d387d2225215ec2d3057926463158a708a9f00d42a7492781ea249a2e1c3ab0b8504f62478df0800f143c09e4005800e0012457c62d166911fe283847e87e700cc457437987e60de24b8c30d1c6922662c38898928b18c46ef494187be018a3e4c3cf0f9124be13f8bb8921b0c345db4139881a04e22aac3d50aa920ce2c38832920f0f3c497836291d70bbc73645cb8522172a0a6c6410299233e1c7883e91231264263488d862e08e243ac4f11ad104c609882e9062a06223e2c64f0aad1eb61a987ac8f5700f46f347a987b614446b647a58926280a3bcc49909911da60838a2a854f0a9c09880e48e270f6c6ed4709864608ca36bcde50f391ad620183ca8d37039c1dd806c8cef1da43bc46598a3a35b22ffc091004d15c622783990ae115961aa88908a9b12641ef805308023a4c0078013127a05044f3451f81de284a1cec39d0a9a1d6a284c34f091a0fbc3c9445189be1b8a1dfc49f14650e4624c887486670f8c4c8433187d22942197c48d13ed0bae1fe8e0685d301ec072419386a6013c0c942d588a2139211dc6750d3907b631d8244803718cc00d41dd91d6241a0d5c4d1084d067604484ad1579059e328809513e502ae3168591003b0a2432c401b8b8e19d4164869a801b015c0558a99001a0adc75e89ed003625c415d8167141d006e0558a99001a0adc2b2400d81562a6400d81ab0d6e059c50786e900a6015400689ed060200743d286550f32067454e8677176e1b5c2f18235133e08a46968d8501fe233a0d5c0ab153215944b880571d7a27b400d805300aa355410681f71c5617fc4cf419d81562a64380801a82e710cc12b4167803602ac38c8a98803b0c040b38a7901562a6400d86e902e60cc41428713152900360558a990036015c00e800d05d60ba475e8971037a1ad41c8417382e6) (ReplayFast.packedGroup 6 0x31cc56c8f87068e060c0a9816700722c945668b49169e2d4437684d3016e078642987ff09f900e61a381830522033c1298257032e00e4322864f1cde06a40f08b191f1a2c4a0f0cf8f1f1a2dc45778b690b2207827c7cf8515ce07845af4f8d8956345c7c5c6f70dda2dca7c3cf8701263a4a7bbcb6115ae134c5ba4b43964e3ddc5b04ae395c62d0a7c4cad500ce2c5a2ebcf890b26175a7c4cb670b2a2ba27c3c29110ba03526b9c253078b00e474840418d360c6456c8041078a03a2020c69b06322b6402083b301d12f365e68d5c978b107c6304a758b0215ec53a4b3f89321302020c69b06322b6407483bb0082394420a47d38cae1f4c4b84545978a2cfa020cad90d360c6407480e505220ba412b864f0c8a059c03e84a304a6010424c88850cfa112c639838d08ce151410c85e10402035418c818306723dc45678e3f1ae61a545b88f0316c13e165af8b5b0b222b9a2a2cad90d360c64072829105d2095c327800f1d22088c1cf81f30a89112e2258e51830639426fcc3af1bf1112e34d831915b2059c22583471f0a0ba47c381dd0e32131262fcc5f095a12bc6314c5f98be12cc6374f879c2a3e167ad844b819e094c7aa844a9953339c6de80f91bd1112e2258c8199da320408a81111951320663b811319013e0e6738dbd021e3562660ccc1190e03f467c4bbf977e12cc5e14f81875e0ecc27448f791ee33ea7bfc3170d35275e11889d7046507f610481fc9efb05f418c814a9ef72b3c68c407f8522024403f4f798c3e095a51bc17d146d3dde1648afe9e071bc45ba4e5796be2d846e9c6eb16c535ce6b98dd314f2395a77ac44b0201151617480e50a8a094a70ec3b10782130a6a0c0cf020304046a08e1d02223c0a6a0c1011a8107860e081e1051218bc77a4efb876a3bea0f3cb0515e6079c56d4b4595fa2c941648b4e884f13542134b3b96762d142558b3c87070e0c7b64f758e3e156a7b9cb4516460b2457d4a37863228da7b8c4e7159e33ea7b7c58b15cd2b8e57185890b2a2baa571cae30b162d021c2c8a1070a01427b6c41b0d16189a7b5c3511ed317642ab4c7386361a6a5b6cb29160207dc58a482d87020144416857c83ab0c5c0ea869a946f28dc0a34b4396862bb42c68b6c97931c643654711819e095a080cbc90e2234bc0808d388e2303e43884bc9821e38725e3cbc715be2bbc1648ada978f139c47b8b8105be0b1c5da4bc595c616445a14a75978a29d203fc2570c3e01fa5e2cbc50b0a164c2c78bc8978b2f142c4858d178d2f165e2859518e53d9e5b6858715d92d665938b2d0de22cc251bca3701c907460e88b589ecb12cc2578a4a96b3075c2ff4ad9862a0a441a080cf1ec92b3e5678ad916a613545b14ad989a613445ac4acf95a22b3c2678ad895eb012457a42b18cfe0ac27b2c291062a095c30d82ae9ec701240354f61883e2d3a109cd5b0426392a7afcaff160e12ac57e4f5d88ce0e2422a4f5b852203527acc9df04a917fe04985fe838f072c0e34f5787f63c527aac0391d2512f61e984bc9b5736ac2034ed98bf208ca43cc69310f136ae02583fb1b56266a766c29b0b5607ca0e3c1c7004d07b6161808303d91a0634086de9d070d341e689f6984300bc08a89b0903300bc1eb88191d99098e02a840d1d0501362808493089e1eb476c8c21009a098a7a9c51b074d3d4620088a09e9f0a2c7424f4d8c3618842af4f4b815a137c0a54f49833e33824bac9751bb93d1e18c83429e8b127c76c4f4387362f3a045c077006603dc0458ddc9e8314741d347a587be0baa218c4310f493cfe27284e7093a3c3279ecd7f05493b4e0e08ed29e7707040f249c78392271a0b9c29302e531f63838f0c98132e1460984d517f930067328c7c97032e045fd8b8309aa30225c0cc011702133c5c44c0189a2134c6004ebf8216040c6e14e2b841238aa71ac3d11c6900061c780009a6710cc75f4a7187aa29c2481c34f12052c762828d32907b0a6458e480b80f620f23f5c63d101512861ed87ea8877128421d43f3879a0fca50dc3c514353cde34083ca9e5717cc2714f2989a233ea793c3b309c93c8e206806f027204d2790c3971aed38ae1068e2a9c1310047044f1f8bb61dfa21ac7af0f76233a01fc03f08693c561ec8e089e1f0e7c3d4493d880224f2253c5370b620f3c1a6856b08861f1c25385c889731a4c25c4f0d8bf20c943704323841a340a11cc3230471271e19189c69e130a5474e4e35805e3c2402e4435873610d44884bb7879a2eda704c39b1c1128be219851114a123ae19d818e8553128c15446b38d6638d235acec3136a23ac765442b893e015c1a986b487c310ac1f04143945e050c5158f0b8092362445047eb87fa1faa590c0a511fe363a58ec71f0b3e19b24e5c2431416078a405c27d010e091a160c52310150af64e582bd05822c7415d8b1e85830b341608b209d4700f412681bc9a83359469b80fb1a8137d674c832300d926d606789b49b971afc2624d4b8b6e0f9c53041a3832200c40d14a2b893e28aa427c0990522027a41ac2091a9517de0788df4855301ec15480ea8af31074507452b8a5615e2226ca0b048510ee22685f6800324cc76680011b9620421b3c3e306a21afc427843b106a0d9c6fcc3bb099117de03e8df888970a4475143bd877a140422585f69e133c2439d4eef87ce)) (q (ReplayFast.packedGroup 6 0x954148803904de0d040628291007209bc1a0818302ce131402883430dd2054c56c801d0156003c61b8c3d176a12b4092400f80a212cc148803904de0d040be8ad9001e035c0678ca881570074148803904de0d040c18167098a014405584b3059633e205bc30b0f6502ae148803904de0d0c3748341030606fc05b8c711786033c144829104a6095c0cb864f18de16446ed80aa816f014400e84ad052200e413783430dd20d040be8153016e2e845bd812586fa2f2205bc051003a0a4401c826f0682033c56c8291007209bc1a0817d0306059c262834304a602dc7aa8ef4816f12b4074867d07760ecc71f84d309a21054233870f18d9003e6f482e901ca03a47c1800f07663a4200ec051052200e413783430dd20d040be818315b2059c00e8c6118ca30c45cb8bc101b204941638bf70362318c055882f0f3202dc3878c66824b1ba43878c67016e2154486401d852200e413783410306059c262805115b2007461482cb19cd00760288291007209bc1a186e9068205f456c8167095e00745ca8c2f061603641658675054a37bc3d082e91096095c3148194803b01442578291007209bc1a186e9068205f456c81670c560494144801d0b22162c0e88195025a211a0e8c167052227944f18c2b185a193c0e88256803b18ac25786e902fa007441788310f321fbc0ca8b8d0e1e30cc11dc4d30626391a0cac2cb047504965bc8bb30616036416586751e7a08ea028c291007209bc1a186e9068205f40c18ad902ce01440ca836d024a2c945668b49169a2b94315801d105e1e6405b870f16a10496148803904de0d040c1836d032a01441a1817d15b21c3c3468ef10dd20da45638b31164e2cb4189812486d31a3477881530cea0da45688b5f16c62b9c1858289003a20bc41b879915161b6455685e306fe209411a8f3b16250dfe56784cd052211540678f7886d312ac1bf8ad516e6134c1b480b686ff12ac3468ef10cae0df641c87ff09fd0db60ca8051052200e4137834102fa060c1a18ad902ce1c645978b4f1de21c3c5884195852200e413780c506810146148803904de0d0402880c58c8a1c42028c0c5052200e4137834102fa060c1a1816700a207547b1819504ab033c44241958bae15147c284c5032a095456e8aef15862b9425580670e1e119c57884e71b150316148803904de0d043278710808322dc27e4039818a16047ba80c5008201fc225869b06323dfc6398167052204842108039075e0edc1d8836d1eb201cc72884c51f0a3e040ca825515ba2bbc5618ae515e212ac0338d8a86db0a440b38ad918e61a6c225804100fe0314090842100720edc1d883b3076a0db42c083191efe0df4028882d0a890df6148816715b231cc225804100fe0314090842100720edc1d883b3076a0db40d884111ee6339a1b6c581071a175c571864f1eb23ce42938382801b2344006802680d722fc460802680730484062858108961a6c18c8f7f02ce394426280390bae3e142a28051105a01ac0ca825515ba2bbc5618ae50dee12ac03381651b1a21746be42558b222da458a8ad3169612ac0338d84832b2d345b88f8909563612028c0511ece2d9a028c05115d2160c57540518b1616445b24039808200e409081671ca21314062858100fe112c34d83191efe31cc56c829103620db41be84fb032a103c450805106fe3dc47c68bc70b162cac5b782c916050656148864f04aa06d40b38f59032a0f041e184671ed913ee46b88d311490e061dc8e1286fb193c79c852713120d4c1c0837d0bda3d641e38f6c86db0a443278255036a03142c0844b02ce0db45718ee10c022622210c5811d61048644287190a4103160628719018a148444240c588961a6c18c8c7315b2059c1488af70362394458580c502410496269812482432ca45698b6b16962d9c5ad84d31de21f4a062cb0b1ca2112c34d831918e62b640b38121018a2d645888f8b1ba62d7a17fcb490dee2d32062c16708962c2c06281218c5a18e45a640c582ce2b64639869b05fe0c64225804100722bdc7288f7f052206c45628b0b0b3a37641a380c5035207bc3038224818b059c06281210842049456a442182ce10845838b4e884304945968b71016e12ac42987ff02ca13ea092c6570fa620bc59787991c8d04865b98b5116622dd432b84ab0cea20c43f786990b82088a062c167098a3ddc567846715e2070406284d316e62d4432b8289095620bc5228121024a3782062c167159a2b5456584ab0cae0d6c41b8831100e220406284210102185c12981970a812bc657884d31585376634d833919ed16761488b4916be2d845b186390cae20bc41b879915162ab42f28b5d0b3a2b9c1448f3a8b3b06a42ce81ee960f2d345838ae496232dd47bb8b610fa62dc2585ce510522112c34d831918e6191412b8f7b0a412b165878ac516162c6c58c8b15162618e426986ed1c8e1f4c4288b170fbe06ac2348b10960f0704144801d105e1e645228e47024204946ec4af7808200e42258f7f15b2339c7288167168a3e1c2628b43160e12ac6ac8de904120a8457b4b07965e07dc58347d38de21f4a7bdc66708d2139c7bd4f8d965a2dc41648b049f0f2c2c58c82c915e53bc6317863516e139667788d7385123a0201cc03907d2230c6b94bc98512152201cc2910072396410c8bc88073112c34d83191efe) (ReplayFast.packedGroup 6 0xdc600782ed08f22fb21b6c28911cd0dae390846f001e0bb417782b705220dc41b5836c86e31c840c182911dc50db60c1886917110dae33a86eb06470dac55a42a98e42060c237801d001e0bb417082ef056e0a445d48bf517aa0a2433a82a917f21bac19180b710d22dfa191c3230f390aa6237800f05c20bb45ea8721056e0a446398463055206fc5f78b7f061602dc0548bb886d7211c191cde506450d065d2834116ed0aa618d818309be1b8c7be82a901a90c8e14484790cb6197c317862b0b2a311a130c90d12e2035c2668f7c84af35641028e1884ab081452641c79c1a17dc6b540ef86361c2c1a4408f80660fcc20f808e815720040558d431a7203bc6a7401d8036193c41e401b803611d400d85cb012a049400e800f05da0b8417782b70522095406a846f08e611740be8337067a071c12b825c84bf10e411a425d99de2f3c1fe8f2684af19442668acf0dc6188c3ad843e838f054c75781c7095e1a6c0df825717062f5c5fd8c0501b20c2c33a80a9016e1e743cf878f0ece0a240948bab00ce07245e5425780b608de6b186931abd071e75781c7180e31bc6278c7100b618b42c7869b032e06fc6ae8c1f03d62f0a0e3c237038e095a11bc25d046e0c2c189830f184a30f461a8c39187e305c4578c7303aa20bc0e48c3b1e6a2ed41bb8898846f098412e8b9d17422e445c78b99115e163c184882f17163cd40ea8237173d095e12b8b9d17422e1c5c88b8f1732097c3ce890d054a2e8c33781f70dc217e45c5425f8b1e37943ef88af1936097c14484f116f611247338377173d095e12b8c25187a30d461c80a909a204ac3b28de50fbe22bc558828906ee2ed47338c3a84af095c5ff8c6b18d2312c2c783230f3a1e7c6f28767115e326c12f84f102550c8e05b890d0cde31b40fb86e10bf2306a12bc0a909a204ac3b287630fbe1e6c2228615016d031617489e9146e246c1dd83c1018902ae0558edd1a6102ae08380f51a5d006e00d800f05da250463f401b8036060c14880d504aa006c055809306e2003c126818309de007417082910a360d2418c831705d23d441918075192a326464e8c9f04ae3242191ccc71996335466c8cb904af084425c4255824a33b201cc1831eb5006e00782ed05de006c0f4825705c200e46068bf317b2302c6018b010dee18d40b8819509fe1ffc4244039801e0bb4177801b03d2095c05582e1056e0a4401c8be515f62f4c5f08beb17d219d431c86f70d3a211c4208de50caa195c5e480b70b062e9c5be8be70632399a01cc00f05da0bbc00d81e904ae0b8401c832306b6049412a8cfc864707a45f88bf717aa2fd437b86331936379457e88470329095605581cd87b20daa01cc5810b0a163c2c98c0f175a0734758401b84ae02ac00e800f05c20bbc12a803900b62cec1b6805b00360d6c1b8832280372d3c5928b4d05fe163c00d8e3d19350db6049800f05de0954055801d00b60164600803909d633cc6538ce90b8e3d8212ac125003a09521a0c675016e35fc0ca42579eea11a423d8059024a007400782ed05de199c12b824d019e0d0418c831b1802139c0f48b811c7d0d06148834884af003c17680ab0c8a11ec092801d05de0a4412c84eb19da07a401c805b167633cc67485c706b62d3a055c47d08f2049400e800f05da095c0558e6f19da0d041b4c29101aa093466d4341801e0bb41778e6503d102ae14880aa858f14e4719425788f2049400e800f019e0cf467b82ed05de0e7c1cd825719da00e4679833d19ee0bbc34982c71c66370474d841f042a2d3c02d8d5c858f14dc674425783d2390c7208e2f0a6e303460586f7180509561068e428073317c01c41e99ebe09540f48c0684ab12cc2578bf084a7095412984af09562b9212acbc1178612b45774253977e2b9a0f4c4ad17ed07461e4875c804f0f1c1e0802683970edc1e384c8824b144409241b1922e3db2092c00f05de0a44262809501aa11cc09241ad8a5a2a72092c2ef1dce0eec44e401d803a003c09283370d350496007829101aa0bbc1768a03012a093c048898507ba17844d6841b08c61f52055c09301a9007600782ef05da0b8414881ad01560072062c049024902ae137860b019e0d2200ec26f00fe261406a817d02420f740be8a0301d20cf42ea821b130a178406285b70b76119c11a86e109ca02ac00e81b1038f03fc07d8c76836331e40888d92803b00747af40ab9c7e02ac56741ad801e0bbc176829104de01fc23983dd0189059e37b8cf6824b09bc092412d87620f0c2f0412580aa073c74c4121809201b2062c985082902ae71f8b8100b6321a03fc1830e420d2201ccb69169612ac5ad401d803a00e42558051964e07dc5894039964a07dc587401d963207dc597400f8522059c56c803904de0d041a18183001e07240e68121019e094c12b828f03d206a40d686451cde00745b680510c163d7c5e68ce716862d147c684ab0b062dba028c291007209bc1a08183001e0484067828f04a606a40d68e6f003a059c262805100fe0314092812d0bc202aa096c3b70762071a092c3c90786071a062c8a9115a071a055ce2b1ab1014656c8291007209bc1a0818302fa003c09080cf04a606a40d68e6f003a095c30f8167098a07340e5834301d219f41dd8f5d07161c3c1bf8d0e803b059c2628c80801f0a4401c826f0682))))) (q (q (q (ReplayFast.packedGroup 6 0x1e043c484251d8e3b943eb816117260c64166846118a212ac1a48e5f013632ba166cabf0c6a10745208c4d0902105c0538e69088e2af4277837f07de123426c84b10aa505867638645184609f4331861d0a42058462d8c5108c2313427c801d06ea06fc2bd415f8ab6308c2ea815f059a3124236845b18a2313426882cf18a6020c5a342cf859e2d1a166c55b184609f431e825514fa1d2c799872715520b3415c8c5d17da309c31f82f505ce2ef42ef819f18ad175605280a9157e11a4626428f8ab6308c18b829905523c4430e86430c8231241478bbd03920d2413a81ef147e054c051819704aa2afa147cc571892317418b8c2303b6067c2ea8ce11d3a0d241478e5f168e12cc0448dce8bab161c62c8c5a8b97029c15145bb814e09522dbc3030669078e0e1858d03c5167624984c68afb0a2c37880a71d0a1d243a98ec710761114309865a822f395408b87610f3d15d61bb8d04871727041c5454584ce1f8c22445419b3203dc6a14119822e03dc08c412b81b204aa296c9d300e514a613e8e7a8a4f022404288728a4b18ec0cf89ca8a43071400e44fb8ea6363a151c631054513ae05288fe89c30a3417683428973031c00744a3820e043469b449b8606070414089c287470f6c1d14497895638da225c4810ff6121a1ddc3bb1b6910a609d876e884f125c33d84c8884710bc72f40f781ee32ea0ebc57d1e26075c49d4421826a28fc475441b953a1af421486aa882309b4134814e881f022412243c9851a0a540dd42078b66081c2e643c78762004c03042178726085c09643b7842e3a8a1d7c6a10d5a15921c9c6a90d7615921c4c077091e107c4ca87af0f6a39cc3a38e8710890e160e285e51cb504ae18582a502561d9c3cf4383860629b21bfc6330ce6149430c404d8a0201341698a1686fb12343c94371879e26021b5c3d30d263af443c43698cea02da1a0c3fd09360f2a191c39b01410c4e027857507110bfe1e8854e85530a64336428f849a00f46fd425d8c5e105c40242578c6e0b4412142558fd63c7453e425382ee200a11bc4d50626109c72382158fc6214a077c00f052e032c07741e98c8a389a0f3c645052609620eac62d0cb90746177871506850586052816114f9030605380c0839718ec0cf8abb03c506d631a82450f1210943eb884b0846185434e41b18b620fe43c14195830201b2092c5871e9103a611989ec81271b3c27a8b9a811f162454b407d87fe3c52028c3931b5500e62708327016a1b8c3118454803b0c3c0528a44801f003c1768291003603540498e6f012a049401c82ef19da07a41b4820518fd006e00d800f05da0a4400e82151cde024c77e401d803a1174233801b0522033c77e800f024a00e429782ed05de02e411e816718fe33b40f48ca7011e083467480a119e5010636b865c803b010400d80cf051e0a4477e800f067a05f40928039003a0bb417082ef00fa01441298ae715da06d45774051832e0a3c0d88cf701d20bfc676863509562d7c3758b6318e606fc60f819503aa0142074cb6116e22cbc5a78b570de20a2405481ab16ea1f9463981bf11fd01f677e833d05c20bbc074807d19ed03a617682ef00b607a4676407d9a6a356407d8d3f01ca19f4074807d1ab6128c4e784f10a8e355c11b8bc48083006c067828f001e0cf419b817d02a6049401c801d05c20bbc2398167008106d637b8d1682cf33b463f8111194d01060d881b500822c9c0b38b2c83632b5c56a816715a1010618581b500822d540d88b5e836b2d845ab81b189a20972020c1b10082059c5a941b182ce06c2020c0a90c5606d457386f709a2010432b41b5851219744178a45037e1a6a0d8cb5f15ce165459e41a786aa0d441d884c7087d009e0da81a70c9e277c0e88027018901460288afe832b2d747b78b5e81eb09843ed860f07fe17ea062c68b0ac900e6148801b03061c8401c81af0123168c1a4826f03dd00e60c1829108c611e401c8093001e0bb4237872104c239bc126809103ce065417083490fb609bc18c80c50362095c12a8d3f01ea351a0d8c0910036193c00782e105de3bec6fc81cb03620d5c2938529070a17fa0f3c72103060a4413081e715ba0aa423c8b0c8553003c00e8b1705de2c6431585950e4226341778b19037e31cc58d86eb19ed079e0ca801d001e0b840f381f71659079e0ca800f05de0b8400e846f064611e415481c103cd0c8e007819505c207dc56f41e798aa079a154cef10c562d3a0f3c1f71645065600782ed032a060c2378afd003a1c84148826103ce11e457d41e7960a18bc0f38ada84c30c5c1a441e78b2a079a0cac7210306003c17682ef052206545d78869001e0bbc176801d182211bc5fb82e117ba18bc1448b87061611e42318beb17fe16541b680a9105e184452284d5037e31cc60a4195803a003c176819504c2118c5fe4261803a003c17682910e420b845ed867506d6060c15b88690882304c1868c09170a036405b80a90f3e1d9c0ab812a832b0aa40c1800f05da0b841488195174a09843ed8bde84c3003c23782ef056e1bac3388322832b0aa431a84b3001e0bb417082b7052219d40ca836b17621bac1a08ab5108219543cc826086d7060c3ed41958cea18d4259800f05da0adc144836b061602dc3ce87a11bca212c0ca86eb06da0dc46398463037e1e3c054847917c5) (q (ReplayFast.packedGroup 6 0x19cc5128d97071e36720f3c2910ede0d4c0f38f65096603fc52f85990b4e19cc2308a53144a365c1bb8a4683cf1d8c65741cb8ec633dc1e183b1077219142ad81e703d215943ca81cb195e1a4c07f8d9f0b3e085a0e5c3b10eba07a42ad858103ce33dc69c86931a76072c10b429187860ec41dc878305221d8c3b7864503d21d742b2879501ee17b47b28c868bdb0ec43ae83c3077207a432285650f2a1474055429199ee1be4194861f0bee184c33980f70e221e8452b841f010a17b4148864f152e0d6c23c837e85230a441d889f304b2383c6ac47a186a20d54328843e8e231c4467b478399ee1bec3c1876f0a4e11ec3c9c9c50112292a3c1c6f9065217dc4e88083011217b42378a568a4f149c4df808311051dbe23681a68edb18745108a1d0dda28323b2ce95013d1d8e1e083b1098e11b4264475d83ce383c0f4470b8e16207a3a7c46f10f5093e1ab83551cc6093c76d46738782008c075867301cd184e30986f90de62ada3a5c9a510251d1e52f808913b11cd61ab83550d551c561ab83510f891c4628885f68d430d5c1a886a0889b0094009844d03791c2e3858a8f0de62a0a385c6fd0dea2aca36bc37708c2299a364c5a903e11af619285f913791aee1b9891883370d5c1a881990336275454d864f0abd1aa600c83b900da3a642fc83728d4319042cf855682c7058c64941a78782190c0d342bf804a004c32382be8d3b0bbc745469b814a095234cc3b100263a44111467d91ba236437b88cc8ce7137c409466d8026008c04b846f013d175e1ab83530bad199e4a78a3d15363cbc4ea46658cca199c54786eb1511199e37886f7156d19965578ab30dda2a0a0cac01907720652331c31713ad197e05280c88c77192421f45f586ae0d4c2fa8e5c8c73244c0cc819b1391187e1a88ce88c3b187455b86f51511187637d86ef151d17de2fb8aaf0dfa2a2230bc37714dd075614581d48c272acc3778aae8c0f0c9c76245ff99ee17dc37c86ef06e62aca2fdccf7143a286437586f714420dcc50645f78df21bec54145ed912e1be443d45478d16151c10b45df864a26f22ebc5f30aed07b614a8025002607b40de8ea08bab09ac75245d386ae0d4c555873512a5164e1ab8353142a1cd4498456186ae0d4c54987351285154e33c85648a9728642c18a1084af09e412b453f9e120e541c044d992f6160c4b9446987860ee40fa829504c217ea047c469011e28c2234c58508d112d65128585149d12c62c5858d1471128e51c8a3d0dd6290a0d5c1ab131d111e223894e89030d5c1a8802500263374320855c88d3160c51c444d829a06da1c4c389154d091e2b48246888f24c437c894a87132a8c37c8a1486ff280451c86f91479038615080e0857f192c0dd425b8ca2096a15dc37f05760afc4bf437f92c60b2450e437580263a4a17ac0f9079a00cc1c442cf917a27741658a1c851f09b42b041cb8a9632220cec045119d04261e6848d09e212d2082c1cb033a042408681051a71099638a82a8848f0fc43e041df850e18dc0cc844d03bd0906043852883eb0a543ed41ed85de1c641468e9c83972a440ce8d310226353a0dac67f0d9106ae4d586f9134d06760ce8ebf094635920ceca911a91057e1458827019502ee13e863b033e164c12381cb0f12099477280ba819718bc32e40af8c561bdc32d401b853202bc38f801b04c2306200dc0cb02be1c7c15480af00362afc14c82cf177a0a1c41e859918ae316c1a3834905c60bb418c8b47184e308c5c981ed0a421e02065c15f059a0a6405780cb0e3e0d1c5f6815f0552160400d8abf177a0a1c41e82610b32315c60c8c5b03363b4c0ce85230eda31743e786330b8e14fa0adc6370332056c121419d850e0bbc5a38c2301060664120815b94163a02065c71f056e02bc1a340c984fa020c31b82dd03e902f61048ce6815f054c00d8abf02be1c7c15485810ea2166441e8bbd18b6315c14381c3015e02f40e5874f18462a2c6808197033638941768bec815f070c291801b157e0a1c0af8081168e020c6118e7d03ce2214176819718ba2fb431985c71491006e057817d17262d1c23d8c5108d211d40658c4d1892006c0d58c230fba22040ce40af88f631440da8c23001e2d1c05680af1726139c62684d102b611d40648c49110a12b42628e10836b1c7c17a82cf177a09ec0da847b18a20a6423a834508d2312415b8c4d0c7a0a3c12242f5859e2ef413d847b18a20c5c18c831518322e4c61381c108ea11a42ea8c49189a380c0d541b588ea06d413d8bbd059f057c166c71f0ea106d60af81b5107a315a0dacc4902be06d438f82a8836b06d42d48bbc836b02040cf863d053211a406a847b0cce31340568c510b4a2e4c15b81ab048610943f24161814e29f20afc6451846190c624863f18ba1984167815f1886058416e8b4682bf191461182cf157e09f43218c49010e1984331864118ae18fc62e815f05a22aa43c08789084a3b1c3eb82cd08c2314425586fb03690b3e3218c490c8a308c1678b930c7e317423d8c51095611a462686290baa174c0448b46859f198433282cf18860c640be8348859f190c62482cf0c7e31743228c230c5209e4168840f168d0b3e2348c4d08f631443228c23051f1e243eb819d168d0586331828f18321914611864118ae317431a841d05322afc043827d048a) (ReplayFast.packedGroup 6 0x22cc67082171b89058621287530482058415b8153068d032e29d85311b0e1faa061c6cd00e6187c67b876d08da281404ac2f908ee28441ad8a0080e7187c67b832900e61b34377876d0c2611dc23682f9147a296c1ad8a9a80e7025455b8cf7018617dc1948aaf050a01cc54d8641155e187c67b858f06b6296c457882f10763cd476380cb06e6246419089f903ca115c53941e5815223fc0bcccf706ae0d4c0df857f071207141bb81ab0892133472940cb8bc617e42f981ab0712071472d407380e633dc19480c3012a2adc0f383890bee2abc14281790196111c0e5837f064a17e43728373099a136c48c8a73060a0ddc054854480e733dc19480c3012a2adc0f383890bee2abc14281790196111c0e5837f0b2a00641dc81ab03ca09e42f18373123201cc11642798eea20ec3b58f351b2108b60338c9683cf165c2eb41cb838607041c485f50355032e67b835706a61ccc1c480cb038a1af40d540cb955e33dc1bf835706a61ccc1c485890196079c0e58a5a83cf1624317865d105e3cd4763846314e60ddc2b784f90bc61aea065caaf19ee0dfc1ab83530e660e242c4889b0396296c065883b090a0d4c26d80391026246427589f88397168c1ab835106aa193475a8edb0aba176c4fc8197035e0aec33589d482f3030c67b84130bed030e17c80951536187c0618a8908ee28f41ad846d14b5030e04a8ab7029a2a9c54d861f06ae0d540e585a90b4e253c51e835b14b611d4321889b1db605e406189f88397025455b814d154e156c4ea8279038e28f42388a5b024a1d44232847d0c3629cc44d8c7d014e05e44d58a7d0606071473b412593aa2a6c0128013129e06ec09241c78ab62a6c30f802500260e341ad8a5b0c861d440dd8666829b16642eb40c383860c0423a889b0506116c53980a71cee030a04accf70df60254466814d012a071c30f846d05f211dc2fa844b08c20c942fc8f0d06e61b9430d866f0d0a133423d875103960bcc182822d1272294c44181e7148d08b61ad89431526223c53381e78502070c05383770a89072e49a8a25146221fc51489e1146a0a040e18635014e105c180822c829b02540e3861f039610dc236814d03ce11dc17c844a83cf187c230837303ce19bc23d847705f2178c2288935144a28c451485f30c6a105c1608a3488a317cc240835b1342250c549888f14ce16342284481932e24e45298883096a291c228c0a70935053630f814d08ee112c0f3861b0ea1112e5218a9f06b6297a21bccf70df6187c1ab83530c3a267401c830314c610dc0a686c50b521e143998a7b138a190c53f8279149607141ad8a2d08fa222c0538624886f33dc30e893f086e0a040e085810b32167c2d38a7f14f628b41bb8ed10ad9072e04a81c719ee1bec0e5861d133a242c225893f090210de2288a7b05f30be421b44818b02169c51685ed08ea222c052849a88a314bc49f80250026156c2eb81bb138a049453f444b860633dc37d861f06ae0d4c0a686c50b521e143998a7b138a190c53f8279149607141ad8a2d08fa222c55480a51cf110de0a6859f0901072e04a81c708ee14740e542f98bb61a820e5c61f049e0be423d81ca85f300641dc80730c3e053423682f302c626841ad899685e7243c1ad8900849f00641dc80731326058c47e41cb80320ee403981cb10de0bcc47641cb86a6058c43188e508c205d44828ccd014e0e3c24d41c799ee1be446c415982b217cc2fc8389038a06aa0acc1bf19ee0d5c1a9857f071207140e181ab0bbe111a05fc6a90291025667b86fb0df20ca4009802305ae072c04081c705f217dc3098673012a025c44b8099049e0a0c0b589f5060202fc48a83270bfe115c26f8a850bf229bc1c481ab014e071478c40bf814a0da43ce874d017d025667b86fb038e0be42fb86130ce6020416b86f9052224540ac8437060a02544e882791e4a39ea21bc15901020b5c0098023013e295c12784b313ea0c0406c811685f30be423a847b08fa17b451642f9810233dc1ab801306aa008c4dc809908da11c422d861d1116112c5318edb0b320a0c0b5893f014e27ac53f81c3017e0c0473b41c78026008c0e382f90ab63a5217cc1c701020b5c67b86f906520d5c1aa85f70c26175c1c4843708de115c76d889714de27d4141816b014e0c0405f87490caa29141b481c5122a06ac2fc85fe85230c9c0bf8f4a83cf0c9c22841c799ee1be419483c10762004c01184c9013e02642ad85f70c26295c33985d709660e241d8801306a611e423180cf06fe29bc1bb8e91038d072e14881cb05f2079a320c41306fd0be667b85f70df21c443d0845713a211bc537889702d6032605380c883cf33dc37c83c1076213247148a5683970a440f382f90b02072c3b1876f05ae33dc2cc85a90b3e19043498691096626fc5298939149e09e473d8523033e3adc3c346418762004c7488d388bdb187c525859f06b629ea17cc29103961dbc30f835305f211dc3ae8f1719650be60e587630ede0b5c67b86fb06523d946e18dcf0c820be20f3c29103961d8c3b782d719ee1bec194861f06a6079c2f68dc71b86373c17c838f0eba11dc320c61f19ee0d5c1aa861d1db6190453d85370a76374410b8db68ebb0b5c67b86fb145a26ec512847b04f239ec230887f0f1228a40b58ee502c117b630f83531eca12cc07f8a5f08ee))) (q (q (ReplayFast.packedGroup 6 0x14744e281e500da077c6f1899c83cb09fc0a9835302fa00e444585cb14c5077e2a1890a838f03640338d2b01ee35d20ccc2cb19ee01fc37b8153003a00640cc896f130606040c1831b11d221ac18580d906d20a2c052879d0f3e1e3c3b381bf0252275c03389568333008c1e080eb19ee00740cc866503023bcc48e419980b607dc1d880131d2233dc03f86f707820d4c69f80d90332131c4ce890b1ab217e40be80391eca1b7411a8429090d06660c081951bc623b203fc01d00e62864559831b00fe0a34270834312f60b844fa814b803207dc4d385f904be394a08bc1c103bd01fe4e8807f05ba236203fc073143227440cc807f022e225c294808311b1045e541807314320074559815307820ec4009802302fa245407388d9098e3a4425780c313ea0c2c06c85410102045a061c31b1e0d01fe0398a19003a2acc18d83c100461e0432a807f112e05f448a80e711b20da478389f480ff0074559835300fe02940538915007229ba03fc7891dca274413e86c6804f020c0a5401d80e633dc36680c30cca009c3758a1900fe274400e819982a606040c18915112e197c46c414b9b0239ea00eccf70dd6007418a89d1004a004c011834706920b8c14a829712f623644a581b7112e025c0cc80831b61007667b86eb13a219c41e0835700460d4c4fa830d11b203ac00e894b052a1ccc234826106922a8c4d383190bca245406c8dec803b0a3c162863704f6071c4d381c1003a0d2418c8915016e03643ce8cb90e6e1e3c0aa840f0152225c52b845d14dd00761348297112e020c73d8781003a052c52241c784f60b1418b85f504c22a8c14b81c3112e020c73d87810caa291405b814b814e2454537812b89ba052a03fc0c300e633dc01386eb14321b34332828d00fe09840658cf70dd627d44d3834705da07dc4bd40cb851a0c54170834480ff33dc37583c10046054c0c08183122a039c44b88d9014a01fc4fa831505c20ab203fc671059602dc06c812b0f3e13543b08a6f023212cc22b8a56804f33dc06186cd0cca104c0e38a5b00e62874065828d19ee030c36686650c3e128c1ad8a9b0c9e058403f864f051a004c00f80190046026473e8efd05c2009a0e3c6cd00e62874065865102c20a341e183c106860b84062416187860f0418a80c4824b0b841a140cb81862abc0398a1d19ee1b34332835706a6275413f863102c20a543998aa7019616042d185ab1536128c457882f10623cd4799838513560c5c784807f056e226c122808311b9032e0618aaf19ee1b341ab835302c21ccc55386650196296c23584a30b1201cc50e829513aa18c413f8125037e07ca0b0c0cb14b6030c55789d50c6209fc67b86cd0cca0d4c4a7816108d6128c2ca84570cba29cc41b8f3115162a9c2fa8f3b135505864a780cb14b6030c4ea8cf70d9a19940b0846b129e2a6c2c08aaf04fe128c2d688af0bea20dc4d58a8b1e7505862c080cb14b6030c55789d50c6209fc67b86cd0cca165c2d08aa70946070c092c46f08ae197444d8a73105e029c1bb8f35148a1b442b740cb8186275467b86cd0cca071c55380cb024a253c0f285a102c107964a78aaf04fe18c42c0865d10623ccc54d85ad033e11e43f5889a824b33dc06186cd0c3e168c2d58a9b06b6128a065c1c713aa01cc50e8cf701861b3433280cb03ca07ba065c1c7154e27540618aaf06a2253c092858b0196065c0cc834b0bb625fa065c9d504fe18c432e88311e66032c4a241ef80e6287467b80c30d9a19941e183c106aa0a540f78197042e03d41a48347062a151a10bc1530302060c48c869b11350796135826f0a3a0d220e3c0c3155e27543188cf70d9a19941ab83530e6617d44a789ab038231542098a3c82c3128c0618aaf0c620db44188f33106e2a2c13f83b10026078c0cb819912fe176c0658245056e3a4411240cb81122372061c6cd19ee0f041d880130772008c06180cb08fa11dc2d3847111361194544855b14b6130453984e313aa027426780a7010e09f47348dcd0fca13dc78040cb85f2030c54d86cd0c3e0f041dc8353147a0d6c0e38a5b042e166422d8a89154e29cc27184cf06ee341a061c2f901861b3467b86ed019629ec236822d08f60be44e48477146211b4527801300460d4c447809d010e05842cc8a930dae32b20b0c46d149e223c0438a3106a20d4c78d40cb8ce233dc376861f07820ec400980230c66058423e84770b4e11c444584650ab6292c2608a63138a027420b80870196373c7b288cc82c333dc37680c30d9a0f041dc835302c2079410b8a4b08ea190c22d888b05520b3453184e30b3224fc0538a7f050e0ddc0e188991a0e203c3698796842f030c366846d045a11ec23689bf042e065c0cf86c91271085e2368461148e004c011809d05f20d5c1a98217127216a43998a530b0a0ddc6e485271189085e4df802500260d4c0ed81bb19be3cbc1bb859914a50796516846d144905863388cf70dda030c366861f083a0d6c51681e50b3216a451a8935045a26ec0b08461145105860cf827b19ee1bb430f835b145a18cc3388417042e10940b0824310fe0adc728422d87860f04009802308f619142b2868b05c202640f442178a4618620f2c61f06b6107431982f919ee0d44009802308f6156c230887f137602745148087082e032c0b087d90c322af429a85330d2a) (ReplayFast.packedGroup 6 0x9c00e8cf707820ec400983b9004602ec05b823d017e2a3c00d847d08e2227c23284c114be027404384e3095636a427a8dcc817f0a643ed40b780820a6401387db003a276405b85a70ab502ee1d883b9117502de17c8041004e007430f83c30782112c4ec864301960312035c3b107721052020c01d00e6187c1ab8355144201ac4db804105f205340618a11142a21ec13e80b706b6161450286431db61d444ee8931058a070c29240b780e6010405b8a0d018621ec03583c10762280423884c102ee02ea05bc04100e602562368a05012a187a020c07300d626dc31b801d144233dc1aa835314321bdc13f8a0d016e204c4ee82c50082282401c845508c623e422b827110f628143728a850e4e17e41c487810a4206aa020ccf700e60074510806b136e18dc50c827f0dee283405b881313ba0b14209837f0cea02fc06485fb052217e42f980d703560e24184858900820a92064c0bf00e6286467b801d144201ac4db863704fe1bdc506841306fe187c47c846f140a0d6c50881e707120ddc2c4855909f102fe67b8073004e0074510806b136e18dc50c86f7141a02dc409841306fe0f04011887b0d5202fc47c80ed0192057477c40bf99ee00740398a2106a617ec1938411029e17cc3018273071207cc7988446816f01cc67b8a190dee283403589b704fe18dc00e8a21099a136c26f8a0911f202a405f89dd0cea0b1405b887b01920dfc08c8e6901b504660398a1904fe1f74799872701b711ac50240c980e6286413f80bf13ba02a467b80c90fca1f8c47f8839039624bc2c085890b2503260398a1901520074510861f08920ddc1c78a15164217cc0bc40bf815201cc50c8cf7003a28841ab83550d0a3b6c1908f0d0bc617cc0d58389061e07143c8826714461f8c1178e691422193450240b780e600745108cf714321bdc50684db1412137c47c80a9099a01ac4db827f08de281473486110fba1f942c0825d11fe175c2b3838880d700740398a2119ee0d5c1aa806b14321bdc50688bd0192159476d866f13ba0b3c06d8a09017e133426f88f9023202dc05481550f3a21ec3ef846f1cd2281205fc073003a2884013806b143233dc37b8a0d0ce6049405f88f8824b0d541ab801d00e628840648edb00d6286445e811b02ae046206dc35506ae00740398a2101923b6c0358a1919ee1bdc50688bd06a600e423188f90232055443d40c980e601ac50c8cf70dee283430f86510c9e2814508835b0c8101ae039855b0b4e280403988bd004e187c1e083b105f2030c508887b06b628142368a0d098e12bc0b68cce804f007403983c107620d4c0a9802700d6288428e8a0d029a285406188bd0312131c2578039017628242ad85a70aea2802061c2f91422187c23a8a0506b611f450040bb936e0be4508861f0026008c43d80bb140a0274255835b010e28042d384651b9e282429d85ba81770be4508835106aa190c238843f0ea2280404080bb126101ae28e8027003a0f041aa83b906a601ac138831b06320c540b08337151e27f448e84e90c8a11544ec8a77058a3ca2035c02705320d0c07780130046030c270876506ea009c0d3802305c60be407782b70c3e009400980190192170406d8125116a003445c88c50c6e19d4255835b0d3e01ac423847d0e6e090442f412587620ee4257841508fa04b206dc1a700460f0407582f90ca60074039861f19ee0d4c37f8a7b119a27ac52588570f263d941ae8d991b8e036c4818601196d032617c829902a60ec41ab802500260ee41a98221037616a439987510c1e186c0f981c907023acc20a84cd08fa119409289c5119a222c0648a62824b0494257812d8a4e32ba092c85f116a2314464808718a503be1e083b1098d030e00e802705f204b41e380c305320f0c1e080250026008c1a982fd0ab6191436285990b4e15940dc868b04b23004077809912de22b44bb896508b612bc2ba896a81870f1c0118125089a30044c1874b018504a609b82d480ff01fc45682cb12bd01fe16f82c91171009e67b807f0dee0074039802714422834094850b102504a667b807f0dee01cc0138a0d003a28840a9835313ba04a42fd803902fe17e42f98a0910f606ac1c480a705160c240e2829e8253009c03f81530233008c1e080ed00e623e44ee867519ee1bdc50688bd059e02dc06c879d0f3e1d8408c84b3140a1d3c185801d00e6288467b815905b1009e67b807f0dee009c09488cd003a06040c188a311c222e442f830b0332077c14580a50bc617cc45888d500ce07141154129803a0f0401188cd0302039c06188e0804f33dc03f86f7003a0f040118129024a009c33289c505ba079407380c2804f0c541e080230302039c7828183024a06040ca81ef02a6077c48e8983113e0b7c14580a5004d049618a828d0249009e44f802713b107be01183c101ce0c541d880131d22085c15a8685130624744d7806703dd085e18a8f0482530ec40098e9119ee01fc37b801d025227ac4fe81810306065418d88f510ee0a2c0ef898b00ce06642f989f103de257c27089b305ba020c29087810a5107be02d8d2c83bf17e40ccc50d0db904a601183c101d60664165807f02a6007467b801903be19940c08183123a227c18580d906d20a2c052879f0f361ca43b381bf0252019c33189ae83bf0b2c67b807f0dee00641dc831b09c2)) (q (ReplayFast.packedGroup 6 0x2a24233889b02ee06841a981f1032e03544ea808704aa075405286e90cca00e448c40d5834207c403f80a908ca2abc1ab83530e662a9c1e183b1002606bc0d485e1153601844bf85831aba083472640a987620ee420a807f06ae0d4c399851b0a3a141c00e807308d21b7455b407f801a146c054800d03420d5c1a9873300320ee403f81a7052a1c7c38781f303923a640a6817702d2233203fc07f199102a603f83b10772105400686050c1606841e0829b08fa04940e181f11d62065c6eb846708e609cc06a8081015205c40b7817b119905c600686e902fe07540d5800f141a05c445e40a985363ac413980d5010207c40cb82fb001a1ba405481e5035607540bfca8302fe295a0f2ceb104e6003c0f741d584fe25246d641ab938a26fc0bfc4ab19d902a61dc80191d320034194872303ca0ca40cb83c107720adc1268a0f028e1394373817f01522644537407f87620ee420a800d0c0a182c0d0835706a61ccc1e0807f08fa04940e18dd708ce11cc06781ab03de07545518a83092e295a0eac15303a907be0ed83530b26283424b8a0483cb075446c82d719cd075600686e9050a196c41c883b0ffe13b42db800d0dd226744cb88b1096613fa0bfc8f911da24540bf83828153003437480a903ca134427e81d50ffa295c5028de5050a196a0f2ca0d15062714168899083ab00343748e690fba1f7c79987fd09fa283412b89c48357003437483c100461c3c19e817d06ea039c08088e1118a228c11b88c880ff063c00681ab0762182c0098e91001a0cf4111807f19cd072e1aa8353016a11520d5c00d031e0cf419c82af001a063c14a833d03561c3c38f860b03420d5c1a9873306a2004c1aa861b0aae075474981e50396079e1118a6b14de25ac5338583179907961e083b9026613a20eac00d031e0ce419e82ac83971dc422a41ab83420034305818f0e3e070c19c8605137a06aa0e1c35706a218a431586330aae2a5a0d5c00d031e1c3c1ab83530e66054c38f81c30356227c267888a8357074400686e9039620bc41c87990ffe075453f8a8f133a19c40d541d5801a1ba426784ff095e23820e8cab3099e2a0a0a6c893113e222c0a6889683870ee400c8e99078200340c7870f0882138c38f829502a61ba40d0835706a61ccc1d884c703a2070c449889f029a222a0e1c0a70386072a0e8ca8311b212bc71f41cb8516196a0e1c82f10721e6476387ff088a13f430a8a7f151e06ac4ce41b985160a0c50c419b899e200a047c08f0ac228d42c78aa2829b18ac00686e906ae0d440a688511bca195c6d6858310e6223c0d7864f0ab90536338800d0dd2053443181ab10de066c4e385e3110e133c36a41ab8bca2eea0d3c1a702ea05dc50641a790f605ec44541a18b56068414a83b10c1a180c006801d156e1f6c18d82eb0dc9068630680728337072411c41999bfa0cd2039c073001a28720c4c00d003a2ada0bfc8f5058a23c20bcc1970335030e24a80c28123044c04841738e1a1aa20b6c63d081d05861aa834082bb0a4c0e8415b87a621e20acc65102e505562c781d4829b1bb411d413787f63baa096c62f06d904960e48ecc823314046cd411787b623ea07ac3d91e8503b631f826481b7101418940d786363ab2006c68d001903361e984a881930f344ac40c5819a3912061c623077902fe1e68d4481770f5441a40b78056276a048c3d31acd01061da8a1a804f3c7c74f401b87a617c2006ccf7004e010400d800d0cca03140208027068e0adc67b801b001a19943ed828d04d602440fa831b1db202dc37b889702ee332205bc93f138a222c4b78117133902460208cf700360034332831b004e0f041d88013004613843ed83470cfa131c1ba829705c6025c07580aa801b104c00d8041004e007430f8cf707860d5c1a9800d052a07d4399826106922acc2518aab135e0c6418a81610c5616240e2891d13fa0244225865113b209fc59080c281230a5404885a30aa203d2006c01b0082009c00680bb03ce02fc4a58935128e162431587db068e09dc14b828d056e219c49480b70cb902fe0f380bf147228d431584b103ce28d40e1898c817f02fc062c2970fb502fe0f380bf1546225c2c6828703ce2a8c0e187db068e031414682b7134e274431b815b139625ec0cb85db06ea088205fc62b017e0322065c1c318a903262ca82890c561f6c1a3828d056e03144c3886f0cba20c47998529010622c2062c7db04d617e4354888c8177003400d8041004e007467b8ab30946254c31582890b2a02ec4ec80c5135e09841a38297056e227c32e88311e6614a404188e0818b007467b801b09462acc3158953017f070462a40bb8082009c146864f0189003600d8041004e007430f8cf7001a2acc2258a9f0946254c05d8261135e02fc4ec8651018b05841a440bf833e02fc061c46f113d02fe2c78e5903a902ee54f8ab30b1e254c0128013052e0a341e4889f13b20754797819f106e16b454585f51ae626ba006c041004e006c1a382b700261f6c14b835706a609ac53a802507920a341ba800d1296250c494886703aa02de4188f330a52020c453400d8026008c0068673012e22d428880aa801b009400980190046336c0cf888f012e003404181691945006e0208027003a187c14c801b08da0be423b87db0895027631c894312520684490401b8082) (ReplayFast.packedGroup 6 0xa5c09ac719068501ae040800d02a60ec40098e9107820ee4011809702ba01ac271813508660f040118d6f11ed04d646688d910be15f4464406b88b201aa092c64906a2004c1aa8023015212fc04b843e81df0bc417782950726279c60040ed8782008c33f86a301d60772057c719001902762a98a5e80e7295c55986490aa500e638c8346801f003401c8885083a004c0118099001e12e413887190d3900e6057800d0e32004c20e8023013e01cc70e803903b6009407682f1013903b60ed800d004a004c6dc809d836e02746d840af8c3e107c0068719083a01cc70e803903b6009400980ed1b7202ba076c1db004a004c17880af836e027470c4073883a00340098023015e2214039809904e2003a057c013007210740068023013e03b40778125013a02ba092c71b068e14546dc40ef801a1c6c0c185a481db004c20e8023013e0ec4748800d0e3600e41e082e505e203ac04e80af030603b439a80aa81db00e4006809d015e0a5c45c88ad04c207dc45840af83b6009400981b7083a008c04f80af116a266442f40af83b6009400981b70a4e329204ec1db004a004c0db835706a2027432380a58bb2157a039c8850e36004c011869d0306026201cc0a500e61ba430f800d07620d5c00983530e6617f401c8aa3015e035c0768ab3152e0d6c51c85ab0c1e1774030897b03da269c2f28d61072602f2057c00d0bfa0d5c1a98733052a0ee429f846905ca0bc419b89f512f6052c1c081c9026a1cb201cc00d014a17f41ab83530e6601cc374841d003200e42a980af0a7e11a41c0833703921cb44eb8439032a072c0be8482815f003403980a50dd202bc076c5a30bb2183a057c073014a00e4374841d001a02bc17780ec815f0a5437480250026008c1a180ef04e202bc0de800f013239f2057c125001900e600686e9004a004c323864b015e00e407680ef037a04962ee869881df1ba414a81d881db187c006802500260dd41788393037a183c60085ab12e60d6c4b2403986ae0d4c3998295077214fc2348381066e072401c40af801a192c32385fd06ae0d4c39980250026035c1ca8aa50bc60adc1ba82f1072606f4600897712b6255c456897309b209fc0e28ce302d90296006835706aa02944a9867901ae17cc0578627128e3cd4323863f0c9620bc4a1894b1252160c49740af8bc619e41ab8355154a17cc3138925128e191c31f81c5128608bc4a540a5801a01cc076893f0dd2029430f800d06a2104c49a835b0a223b544a140a580e60034076893f0826160403986e9015e252c30f800d06ae0d4449a835b1286191c2ec855f114e065c05280ef06321a7449489e70cd60b0c173892c81df229c00683c1004623940738157197203641a382e5125902960c1818110ce239404280a502bd02be30f82f908ee02bc4a140ed8dd2187c378894b05f203b44a185a7015f0d6c49a4073801a1c6467b401d88e21052006c01d06ae0d4c057860b0c0218240068073031215dc4a7831b154e1b8430d82a9155e162c67840af81de02bc0cb835706a20d4c3068605069615dc0928a9319e233ac2b48cf4824b04941638d02824b14ec29e8e4c81df02bc0cb801d07620d4400680730312253c0bc831b12fe13844ea819f153636cc7a68bcf1d6502be00e80af001a06244a780ef0b02175c55385870b162a6c17c8aae81df02bc0c48073076233c4301839f179e1b72057c0af01de00741d883b90c0a049428d8414824b0d4c1ab85810aee251c1a88413024a11c475a894b0b06250a092c93f06a60d5c2bb8947129e0f041d884c1092e24e2057c6e906ae0d4c07785810c0a15dc0928413015e1c1c38f86a108fa11c423281a7029a29fc5558a15112629ac14080a7033505361d883c1098216041a985871c6e293c54d84ab14f502be1a983570b0215dc1e083b106a202bc2c3858b155e2a5c5418eb514ae130424b40af8b022a8c5538a7f051218ac2c880af152620c438a8f33139a090c16e88d4824b0d4c1ab85810c0a15dc1d883b9082a1c742588a350b2a2a8a077c60d19e103564418175140902a60c18e7e80ff00bc4d84067862a0aba01cc135046100761e083b100320ee40d0807f015200e4539801d01aa2abc077889b0536049423c84731bae3a644d582fb1512296c0a68073069205f448c84e511ba134403384ad1b150536374870f143a0a14181817b03321522077c07f034202a401c8a73003a0354557835706a61ccc55380a701de01cc50e86e9029a26ac2fc80a7029a177c4d5414d82ea0a2c0e28eb881df02e400e80a900fe004c011870f03ea0dd4077846b02e606040ef850b11ba19cc04c89191356204c0e389f881df00741ca82b703ea054c03f81a1015200e453980d5155e0a2c05380b9090603bc46e82a313aa21343d040d588ee11c423e87071512296c44d80730d8a0aa40bb839513aa186c15b80871d661334629401d80fe00e453980a906ae0d5455b801d0dd2035450e8307029a2abc23b847108fa19845448a5b1136189c26780a70cde39a410a86d8829b2adc00e865308261c8a06ac07f156e007401c8a7301520d5c1a98733154e06841e083b9052a1c8438f8a8909c62abc26780d51136049430289ab0bca347206ac4cf003a1ba40bb80a7051607cc0df81c909fa26ac18887f8807301fc0548465155e116452d862f08be)))) (q (q (q (ReplayFast.packedGroup 6 0x18b4065403986ae0d4c2b185d70af6174c54f8a43037e00e200fc019001a0d5c1a985810c0616b443e857f153e254c0df862d13190076009851100d6008c00c8cf7001a0d441aa86470bb2007417c801f0aa61b2c0cb85810b2e0adc04186f30cd6297c4ec824d087d020e035801306a628e45518a5708ae185c675406b8046006430f8cf7002600341d884130a0e1474288806b0c8e176400e82f9003e1b2c3018e0f01061bcc51c8ced19e633bc67a8a3b18fd020e00686470aa6006417c808280d7004c209841d0046187c006806b08961c0c5528173049e0d6c1798163134101ae00c861f0026104c0118cf70de6021423d806b02ea3322042ca3906b62a5a041ca43001a191c00f85970b46154c5598953155618bc065406b90fe0d6c4474025803233dc01186f314ee227c0ba8f4e8047187c009800f001a008c3248647140a28441ad84131401008e00780190026025450c802500d61684508862d0b5624c4144859b142a00342a98a21004633dc235845f08f219745028a0910f620bc0538f350c221b3c419406b804a003c00c8013012a286430f800d06a20d54500806b1262168c508835b140a12fc21f845708de0204504887b014e06e4413815480d7003c0128a0100d6285400c8013012a2864006835106aa076c14485ad003a065c0f187730eea3b9441d812d140a12fc21f845708de020450480c110f501ae00780190026025450c835706a617d43998597131e24c450881c1007318b462a402599e2008e007801900260254006835706a2160401186471ed1008e2c08a190a9628442c88592803f00341ab8f6a8033003438b80138032003c00683c307820ec41ab801306aa007c1dc8023004a0adc3538e91098619242a986270e1619fc0ac82230579009600c800d06ae0d543558ce680470064006835706aa33dc35786a30c4d00661d880131d22006200ec35706a2029200cc00f001a0d4400980230032069c0c7801d0dd2009431486490d62191c31f864b13721ab4082885f118a234446c88b5010e369c6d7853d03a9009601c800f0032069c0068553003a1ba41ab8355004a22f442f88e10d4a0ebc0da88b900d6020c26681e112e1020e00788bd05060d541a981cb08aa228c05184d304a501ae14188e11192029c2678252804b00740078019031e00341ab8355004900e600e800f0032063c006835706aa2334012c02501da189a00ec00f0032069c0c7800d07820d5c1aa802319ee007446680390c4e19fc0758809197100e6466800f031e003400980230c9218fc32589b901060adc082401d99ee003c00c818f034e00340098023010a007404c80390c7e192c05440398dea003403585530112238452f8747007102261e183b106ae0d541dc81e90aa6189c3ca80ab11c1007667b800d07620ee4324801d00d5021667b800f0032063c0d3800d07620ee404480850aa60074385408590f622f400980230132281425680851b51022600788bd001a004c01186490c9626e455c8a05007312b46d44019801e0034009802300320adc01c86490d6218fc3258cf7013e020c05488bd140a02244db40a98026008c04f86fd14ae23644e88089895a02246de4083801e1c2c0068a0d119a292c54189c502de0a140b68f33154a1e9c432899c80730ec41dc803919ee01ac23e841480d7003c00685530e1500e600c8025801a0d5c1aa86a480330064011800d078235ba00cc00f001a0ec41dc801903ba22f4466817b082a119c239847d1192231446c86fd050a33dc2a48701107223843ff84cf09f900666a0800d001e062c47788b9001e22f40068ce70572033c069880d1169003e00683b100263a440128da10072147400c8039062a0c641d880131d22003c05481868073009401c800c804b006418c831507720ec40098e91001e00341ab835106aa008c17782f10d56020c324843f012e19b479640198762004c748800d07820d5c1aa802300320b9417880eb004a02bc1a4815701de1aac05588ac804b003400c82f105ca0bbc1d880131d22003c19e802500d605f4054c14b0107008c1e080eb118a24044f2896901b2016c69f406b801a0bc417783b100263a44007835106aa008c04b806b0c921cd421f406b8046004c04b88c512d2149c42c402580460f040758013015206040928097118a24044f289690a4e1cba00cc3b100263a44007800d0782008c00c871b068e0d0c0c0828d02ae039c09288c50a32040200cc00d0072003c00680191496009452f8135067e0a6467b86f114ad009600c8e1d001a1c1406b86010d95006600686490aa605740a68025001a057444289d90296227c13e88e10106061c0a983b100320ee409784390562072c4fe8a77082a0b0c62980a708e20a8c0e8402580d600940aec00d026a055e0098023123d0096266814b030e009400683c100461c641a18d6f0fa10096266835106aa0034324814b030e072c21f88850762004c74883c306ae009400f801907723a6420a839f0e3217d42388ea70d4e3ad411181bb03ce3004267896e80d70034324835106aa0064035843f029a10e467d83b100263a4400683c306ae007c1dc84150e3211c467b86a70426088c4b786f112f505361a88355001a192421f83b107860d5c00f83b906a610541cf87190baa189c353823111c6183a0a5c3b107723cb2035c00d00d6) (ReplayFast.packedGroup 6 0x14c04cc0751991025e2198116801b14741ff89b508660f6c7658251144e003430286c2812b147406789b508660e8c699815d0ab612542418489016a0e5c22a408980ca0082029cc7f1c2a0042026c5070812014a002c04d0009017e1a683cd118d015e0328149197602ac08e8ac901e6339a008c6010021014e1cb844f0355005628883db07fe015c4488a5101d6025c00a401199d2004467940158b7a1e32008c01519d600442d9820d0112267c7558e8c802300546758ca7002231fc1ef805300be33b43018cf1071e14dc302899519ee1edc349881502da0e842d785c3013203ec65d405f802231fc04a85bd00a60f7c057878d1aa9004600a8ceb194e31fc008803307fe33bc676841f0182332428e860500be0422060c769071e02263018cf08023004463f405f87be22ea008c6030a2200cc1ef83ff079e33bc678838f0a6e0d8c3db87af102a39cc3dd83790ac60224664805f113a17147aa80110366080466d8e8d0ef616bc34681ac811314441ef83ff0a3e32ec09380c101d500560d78ce919e6329c0d3857119e214dc00a8ced041a0cb200ac3970f5a00541ed817b092602220d3cca70c06069c08883d1005e0d342d9820d1c420cb439c853706fa39220d7c1a719d231fc67981a90c0a16cc1e6834d1992329c67b8107083e12f43f387e906fa3aa467783f30ae214dc67841ab929a0eec79541a987be3d020d3c71319d9069603a8ca280d7381c0358086812b014c1f48094821333dc349810882a308340a88ce681d7015c24c80868047126402b808701d6008a0c9c3db0325068e3f684bc834301d463f409987fa0262009ce710025067e3d78ddc829b1f440a6419b808a10d20ccc53d0f92083c73640fd8b9e33da070c0fd01c1027e1ee809e804b015c012419787a606c2066c34d005a16c4108853d019906561e6854e8267081409989a2831f14dc1e7856b0886063c2e441938a2e1ada0c7c35f0d1a2a620c5c5030b3906260c484e481af1464773860701ae062a0c4c60709c5061630585e70d9e33da01cc53b0071060e2858d4c82e30fa44484113841e107c0898170810b0c947c04039810a19dc01c40a78b66254204cc49f010d008628a8ec30866033c35a803d0e6202640c3882b00420c6405340c580da002c062418181e232ea0bfce830fce2eda0bec0fd197505de5408c7901f231da0a3c811040d049e1f48d7081c716d44be404d8542082c07140418082013208cc5b502ed037e03b812701be1fdc6b4404188760fa4201844f0a0210ac1698a1f008101361f480530806113c249811902f6013404387b1064e0e2c0a382730a5505ee2808dfe82f3336c20e833282ef08a449b4175894a29540888ca282e71a1c0b940c7855e1a1c0634005841600120b9c689010d05c634b83cd0a7a1f240b887b7075632820b8c3cd1aa61f22066c0cd0f9105be38b8e04826739d42aa40678a0a04cc59a818b11960aac033416d879e36ec1f9416982221a4c2aa80b70e7a0eac25d41638c761924360415f8a6e01fa0aec5130749038610480e082b31a0436f8683010d01ce08885551d1201ca0abc3f9032216d411482030ef9031e06382ad00ae021a039c3cd00e503be02c80ee800b0f4c002404d873201320a5c3d1029505561f386b281530f9c054401f8d1e007a026cd77009903261a680c882a30f5461040a7814e0542041c3cd0105053e12482f681b7101406d89c108a609d20a6c1871e8e063a0a5c02f06c104d672b812d9f163c0c5b84125807a015c03d81930495031e34482ae80f300f412680c700f1041607e820903fd040620f8033017d02ce35f8422814714ec03fc3d100fd00c61f384990145002601881910542080c0598077001103fe09782e881df32ec07f8cc081db03fc65d40a5814a14b2075c43d0859026e1268d790136008420e8df1076d039e24983e081b3132c3de408d80ee03e404640d59dde339a069c95d19b5032e28a8420818316f420d400980120eac6f940b381f201dc0c882a10e4a1d6442140b19a661f446ef40af881212742df8086815b0dec70f85e6813b16e404e40ab99ee0cac67340a98d7210c200dc3ab003500360068426814f003405840a5801a074a051c00d04c5027e0068954813b00344b64097801a19ea04ac00d14c1023e00681ce811300342f74087801a0f2a042c20311b5020e6a9835e80e7107c25b406b8d120aca002c00507d500e610181a2804b003403d803713d2039c405814f082202b405989b9034a025a011c3e710e21afc3bc401f801a0c846a58812803b00344798f370dc5006601f8ca680270f5c4fd400f841e339a006c023003233dc009800f001a01ac00e847708d611e452b86f314be1c0c55281731202265c0c28162803b01ac01180190c3e33dc00983530a0e147400e86f3003e28e452b846f112e05d46668cd1071e1b3c669860319ad007e009800f08da11ec06a8cc8803b01ac009800d003a11b431f809c803b01ac0068073003a004c283801f0072008c142801d0026144428380190c3e00341a883550b02180c43e844b153e192421f845708de18b404084fb004900e61ab83530e66076c00c800d06aa1f8417d808f08aa29a453b8a431a122aaa00fc01d0026141c035800d003e00e404185530c92192c15f8939149e26fc7978a2481072a7c52189531556)) (q (ReplayFast.packedGroup 6 0x392c10c8e1a80270184009803b00fa005402c839b0efe14bc0b280271d3e392c10083d313f620443a1822900d101860278061006f01641ef803680c3183403e83f9008a182c679802119e1004e009860b19e500963068e48802700ec67780250ebe005402c83df0c1a004c247811d12c2016a009c07d07f200442528cf11976004c6bd8ceb0042013a012c07d0b62146c1fc8011094a208c3e1802507fa18340308cbb093e004c6bd8ceb19e215a4056406180fa01641ef848f032e0d3c01bcf5319d5009601d807d002a054c0328025029237ac247811d1212065a012c03b00fa004400a8065004a36fc083823504522c4a012c03b00fa00540a9805907be019401f80371c6201841a680250916065a01dc065002208d400a812309e601f41fc805907be00ec674839b0efe16d4114806719ee146c3068f5319e20ea467585691839019e36780890fe61fd42f5403b80b20f7c01d805b9cc2329a01dc07d02fe0052010c38f00b6233a00accc9002a01640d480110042123401d8cf5004e33a42da80af19d5009e1cd80268077004467a802100b206a470a8ceb008a01d465a8067007501d624680590b6202bc1f28ce880770f94681402180b206a470a80750022341c6588d1d008a019c1f28cfe802b332403a8cef19e20084679801100b2183467b86930a3a0f7c1cf841507da0f4c0d48075091a00ec71d834f002a08044a0403b99ee13c4246869307a61b3c060809a804301640d480750022086410d860919c238e46738e4f1c920d3c24681571d260f3401d8e328027127c28383fd072e113c7a2801309c6051401040c1951a21f454340b1801a004464640af869e0fe41e687bf0339026e1fc85b51d76046203ac04f002201643d281a9073e01d204bc5b5019101d670a8ca719ea33c46bd806719d5016e25387bc80b3003463f404f81ea33a2010c621009e0162006c00d194e016c010850707ba0e9c03e809b012e01d420e8ceb016206741c78974812f025c0104075813602bc03a40b18162016a03ac07500b6182403e8cd301663332057c09b07a200bc02d80210c1201f41df80af1b0603bc05e805d0e721eec675819d19e102be675805b0c1233c4022807d05fe336a02dc05b0042025c0574099873e128202dc00d194e00fc010850707fa026403e85e319d233c402d8ceb072e034204cc00d194e01f4060839f0042141c1fe802f19da33cc2d880990c1a0eec1df80cf19ee04a40768693112a216c673820104223b0466d833703d61eaa068c44f002618841dd804f872e1eb402783fd089e141c77b84e3064e1b842e880d110c102ce02285b504520e3c12340838a22020a052c3dd0a2232f2044c48d10e9008604c808919d60084679851d07ba0e9a010c00d194e33bc03e80d50112019403a80a500421c4c66640a587a200bc1a685b10b820fe42f1809919da029406787c70fe222546738d510166183a06ac089001a026c6558cad1eae0692044c089018302bc04dc03f19d1022604c807d0136022402dc05b19e502260068ca7013633cc067807d19e20f441a783f90b6233bc05287c70fe2022467680b38a3a18340c38cf7023621d2052c48d092233b40408cba8137029467480751992026c058c60919e1026e05780cf008a01f417f88cf071e1ef42218ddd083a0f440178cdb007a026c4158ce7020a32ea057c00d194d0296006801881071afc764408187b628ba02cc3970f5a002c4a6844f07f6004c2e8836f0cd211fa009ca07070d003603a8cc900fa003404080130646016410e80bd00ca178c11a8ce7021e08a4579400d801a33a2040c00d19d2004c0598011064633b467a813319b5004e0088cf519e60034674839b0102004c6764081801a33cc2d88ce90722248c21780f719b6073410889fe8027003467481110056020410685b102220f5401588170a5e1d6c66d801319e102061ea839d19b6084402e80830e7d01f60088cf4801b01f4006805387ba14741d3860919d60e3c678400d801a33b403e83dd0a3a014c4ca87af074e18243dd8ceb1bee33c2033c8cf071e0362006c07d07ba147402983d106b2003404080a519ce02bc65d84991122055406b8cf700ce33bc36780bd0bba2c22057c02b020902961ee851d0f16372c35f8eef083633bc7738cbb0c16188424583bb19ee1b7c06f84710259020607b810f01a901f60298cf30056020402c807d19da059c1068e2110321cfc6788083902a183407e407d80a614741ed871319d6016c678839f0c1a2f3c1dd8cf719de3b9c34681190f9a3b3a02dc19b133d014e1ac800d19e9004e108853900260172026c05501490046006807d002100562d98a58802302640088c7b034200461f2800d99d2016c026860119e60044029805b015e00540328601001a33b407686030c0a33bc6788cf70a6e08341b540158c020054679400d8c06003200ac3970a3a033c098801501b609b409286051dd2336c67b833b0422339c77f8cee802b0054676405b99d233ac3008053002201943028603015e003402d83bf19da03b46798cf719e232ec349838f0a6e123c0af808302a2084420e8d8319b5016e03286030c0200343028ced19e633dc677805b19e102561c78d1e80b714dc4cf86930f6e1ed440a8e870742016c0ad400d8a3a10cc04b83db001a294404a80b0801b033c716800c815f) (ReplayFast.packedGroup 6 0x4c676800918fe045400c83d5001e00342008cf50b6a050c677832f01761f9c017802d12f205e46744019801a0d341a78ce900a233aa00ac0c702820052009c00f001a10041ee860b0062008c0528013003e28aa009c00918fe329c006893d1992040c67a8cf700aa1004677815909ea1b3c2888b62801f003c00c8ced0c02004c0418ca6802733d4006860b19ee002463f8cbb00aa03dc0138cc9004a004c67740278d7e1004305805507ba001c28c806502b202146e54019803233a465d800d0802002463f80ed091e009c653841f00721d54080808b023613bc0b280b911420484300818d199100e60138ca7003233a465d800d071a18243008cf119ea101c01c8cea804f006467480271992014c0138cc90c1633dc0038cef09e232ec247800918fe03b400c8ce9005e003c05f841d1b06182403a8cdb014633c2013ccbb091e006467485c100fa002463f83d1069a0034200860119ea16d4304839719e233ac2b483f1120617a43de82271bce233a00cc00f197600340048c7f00d201446648181004e33b400c800918fe0f54675834f00d2332407a8cef0c02047c02c80e319e9009e0348cc9001a0154200860b0d7e18041b38cf719ea329c0128cef01ce3b5a007ccbb001a10040048c7f19ce02f40be800f19d200fc035400f805e0f4402e81fd0e7e1ce4113872b1ce6018a004c0091c2a329a004c00d001e33cc10c8cdb008208fc0048ced004e33a40228cbb053a1e8c6648cef02fe180467a4009801e33cc0138ce9069a003410c8cdb00820adc20088c30a9a329c65d80f900ee0a8400481910406010c74c806d044e046c06e81f880b73824664400f87ca003467483df0802016c019838d001e339c7078cdb1d26002c4f7877680671ea4006400f80b60adc67488c3194e00cc0308cf50b62022466d853d001e241a044cce9001a016c4618ca70066018467a8eaf040224cc7878cf080b70f7c02d808919da003467489950f6e1ed43958e87011a339c04882f519de1e8c65d408d801a10041ef8e0f19b63a4c0058e231d31022667683df001a33a41c6806119ea2f3c32c8cef199205fc02d406199d20f7c044805b19ce0f7c2e0806119da044c1e28cda81130f7c7078cdb001a10341e7853d1d26002c74c822712ba3a3c0a340879a4a1814693408588e204d2003c007001900860178ce8803f0f6c1fe801f018e0c7c70b401381520f6c1fe8493010e008404e400793da14340038089027602340428012811b022409d840b024203a2003c13b0a1e102c0468dd5012e001c049409788ce0eea049c13b15ea28fa046c4390a1e04ec27386db011227b40248232811302241d9813b081618142868d6d13da3cfc23381868113142c09d881a80fb01f43048cf280fb054c044800d19e233cc200838f07ba105403e8cea8113022465d8153001a31fc6788cf3080203c41ee8601082a33d403e8ceb03ae15a45a0408982a60f7c00684011ada01f428d8ceb19e233cc67b80410c020adc19581d719ea0d1c2b48c4080fb012c4128bd11bea02d4095406b80d23324013807d0c160d1c055839b0c12028459981f115c2339c035825b163e3cbc59b85db0bb22be416d8b3880d70284200805507c607342ed89a900d60af203ec1771b2901a6034800c80eb081466d406988023c52033c33b1dd10196200889c80c7382c07040619eaa087a02cc3ef07ea38ea02bc1390841011603b8033083e04f43a2808c8083086c673403b8346173a01cc3f1071e025a006c00d192d00de0068c74806b003464740258d9e0fd427a8756802b0c744504013880204ec28682eb13da048479f82331d2e119c0c14011872e1962006c01319de0094006807d0022011401c8035013233c2008c0650022009402c8015008233aa01ac38f107e063c3de401380b2385402c8025006e004467a805907be0f140068059004a00ec01a85170326339c2d8801319b500ee65d8059004a24ac01a8ca707ee0034008803b19ea33a466485b1069a0dc201dc92b0b8a06a43068201001a004467a8ce919d600046784035807600d4664403b804a144402c8cf709ea01f43678123006a0094266801100ca00ec0b8887d01262d8c20888691dda31140b58ac08077003401c83cf07ee329c03e85b1069a260465d403980b200dc0124035804a01642e282011eaa24ac03e8ce919b600341e785b10a3214f401a838d113a208420e85cd1d561f2201ac0350019004e1e7833102e210743468198801b004c288805907be33cc03185dd19e601641ef80130436049c00681530316182c1a38056801b004c679805900ca01f42f18511001a086c00a85c5024e182c01c803b08e60eec2ee8ee6807717142ee84c4807305340c3400d8076004c006807d19e6016410d88c30c12380467380391b4500ee0098059006f24ac67440138022004c68a8cf300b200340098e15043636f4013860919ce38bc01c8e40804b004c676400d801a336a010c0c302c100367aa800d1916004c0068c8701620c8c006860900421c4c6424021801a32240598c82802b124c28383df07fa0bac58e818b08b211cc0b781888027004402c83df0026008400a8889179d00560098cf7002a054c02c83df00c6086c2ee8ce701560d1c08688de804300ec6774013806e018401d80131c620094022803b00fa0fe402c8021032a))) (q (q (ReplayFast.packedGroup 5 0x10641eb8cf2805b146449e83db002a006c003800f197e33141a783ef0b660f5c52e402787ea2972012c0671e45008e2848d18802733b401180ed002605d2011c009006e044401a4017880203fc69e812f1e15001e003841d0002003c0048cef001a31fc6798cf5080216c41fa801719da00940138ce9019a008c66d810b02ce045401e8cc900f6339c09782a700f20314026402787b20004677848d001231fc0078cf307ae0034704839b199229c427987e70f96142426b8cea804b0004677800f19e6002463f83d7001a32ec076802319d20f6401f8ca700ee249c02d4023891a0fd42d883d7069a00bc02f8e6b075a1d043d7805d0b8e0d9200bc017071a00ca00bc41d001e33cc0038cf50b62000467783f5085e33a400b8cc9001231fc6ee87b90e82008c2198ca68047003c679800918fe0f5c00d8da4802f0d340048c7f001e33cc1eb800d000233bc49e806519760e34532819e800f18140068015003610740038ce9085e00fc0078cf319ee33b465383d702d1001e00a801b000e332420e800107a200bc00b838d0f5233bc676810b152a29c200dc00f041a33ca00bc14b0216040c0c08ced0102329a003c1390a3a01bc51f8007025e061a003c60307fe3c5467480150042107400383db003602f40778023002e0e340258137133615cc62c401b87fe01bc28e8056802f0f44007814b00ba38d439f8815002e025468540178a6e16cc69189511a21001e00a83ff1e2a33a4007806f0a3a04e402a841d0012005c5098f230036008c033833b02c6001c100814f1801008e05e80ef0295006e20e8433019602f4003c14b08422a02000c00918fe007c1068007073e0002003c0010c1a00040038cc90c06007c67b8cf50b621284676810b0d2600ec42d841d005224440104001803633a401f80008037000400f8007199200347908cf119d614dc1c7807f10da0602000c001003e0f5c0038cc919e200346538f2102063694675873b0e7a3aa4743899f19d20e6c250860519da33dc00d80b68003007c6788cf5001a3c846758001009d007e0078cf280330e6c3d4401782e60ad200ac00918fd004e200812f1a7a228409080171b120392007c00d0802002463f800f002633b41ea801919de00542468ce90c1201443008cf119d6016467a8569120616d440e81848033027c0a14015801231fc01780150032004c67683d5001e33bc00f8cc90216180467a89f702fe1ce43f38ca700ba25e42bc8074803f0054007800d080204bc69e88a10242005c1538601046500560098ced001e003420083dd001231fc67380bd002a28ac677801f0c1601a467b8eff19d1007e6738cc90c02) (ReplayFast.packedGroup 4 0x388401f80208007003c67985b30022332465d801507aa006c7398e8f0a121c246758003154207ea008c01119d9004e0088ced194e007c00e85b300220054009801919d2006c003839b13fe073200ec01f002a006c00e8ca70aaa1cfc40a80a6803b181467b40198022005400d8001001e0d341e880191a36344c65a848d0aaa01cc39c84f113ee021a00cc01119da0054653801b0aaa1cf47438a79071a1ce4088801907a20d342d9860d00660cbc0ad85091a1a20a46944019994e00541e880110036000400c8cc91b4a1cf4743801d1a222edc68c401d8022005400d80268033329c00a802f07a2004400d85b30032017439c873b1ce63aa400e8ceb0096209469e811b0046009e29b832d19d9008e68889671985007600a83d1002200044cf80231a210066008800902cd00460088ca71e1e007c2d98015003633c401f8ce9004214dc51989068023007c2d980111e1e1ea41c6851107b6007c00a801919d20f441a680330056006c00389070a6e009c6904011801e00cc0088cc90062001c1ed8511167e1a3420080eb0b5e0054081802b0036216c67940118066144400a83db0036100402a8001001e00243028e09027200440378ce9003a00b41e884191e46032c08d826d044601c476f8b80806700046774031802a006c0078cbb023e)) (q (ReplayFast.packedGroup 3 0xa401e893b00ba089c39f872b01a633ca000c003000e10040098017028204fc0088015000a3324085807b07aa006c02a8001001e002448d806f009224ec0478029007a01741108739115633bc4fb8cf4802f01ec03688a105d2002c023831d109e0132002c401002e04bc0628f228007003c6798013007e000c00a801101da0f5400d802100ba1cfc39c872b1ce6339c0028cba8007004400a80ed0026001c00180331b06003c6798013002a00642d980150036004c004800f044222ac00883d50e7e1ce439585091cd600744ae802519c90076113899b19d5000e0008cef002a00440768013001e33cc00187390033) (ReplayFast.packedGroup 1 0x34009800300f6001c002884f0001001600880150026000c0028cc902160f5400d800f0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28632 : (runProg 6 (evenMask 217) (s28632,get4 s28632 0) p28632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  intro h4 h8 h24 h68 h78 h85 h88 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z5981 u4 4) u24 24) u68 68) u88 88)
  have u89 := (R (R (R (R Z5982 u4 4) u24 24) u68 68) u88 88)
  have u59 := (R (R (R (R Z5983 u4 4) u24 24) u68 68) u88 88)
  have u123 := (R (R (R (R Z5984 u4 4) u24 24) u68 68) u88 88)
  have u21 := (R (R (R (R (R Z6806 u4 4) u24 24) u68 68) u85 85) u88 88)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s28632 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,Z4516,Z1095,Z1095⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5487,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u120 (R u104 Z2888 104) 120),(R (R Z7430 u24 24) u88 88),(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨Z459,Z4086,Z459,Z459⟩,⟨(R u27 Z1399 27),Z4662,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2271 108),(R (R Z6720 u4 4) u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z681,Z4220,Z681,Z681⟩,⟨(R u27 Z1554 27),(R Z5096 u78 78),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2462 108),(R (R Z6844 u4 4) u68 68),(R u108 Z2462 108),(R u108 Z2462 108)⟩,(R u120 Z3292 120)⟩,⟨⟨Z813,Z4366,Z813,Z813⟩,⟨Z1801,Z5214,Z1801,Z1801⟩,⟨Z2647,(R (R Z7083 u24 24) u88 88),Z2647,Z2647⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4552,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R Z2138 u44 44),Z5599,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2939 121),Z7516,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4122 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u21 Z1455 21),Z4698,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z2320 101),(R (R Z6748 u4 4) u68 68),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3186⟩,⟨⟨Z731,Z4256,Z731,Z731⟩,⟨(R u91 Z1592 91),(R Z5127 u78 78),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2488,(R (R Z6879 u4 4) u68 68),Z2488,Z2488⟩,(R u120 Z3310 120)⟩,⟨⟨Z901,Z4400,Z901,Z901⟩,⟨(R u37 Z1876 37),Z5310,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u120 Z2685 120),Z7188,(R u120 Z2685 120),(R u120 Z2685 120)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1328 u25 25),Z4587,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2170,Z5712,Z2170,Z2170⟩,⟨(R u121 Z2974 121),(R (R Z7674 u24 24) u88 88),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z4152 u78 78),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1505,Z5041,Z1505,Z1505⟩,⟨Z2376,(R (R Z6773 u4 4) u68 68),Z2376,Z2376⟩,Z3205⟩,⟨⟨Z764,Z4290,Z764,Z764⟩,⟨(R Z1653 u88 88),(R Z5152 u78 78),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2565,Z6921,Z2565,Z2565⟩,Z3380⟩,⟨⟨(R u27 Z941 27),Z4438,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1898 101),Z5388,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2753,(R (R Z7234 u24 24) u88 88),Z2753,Z2753⟩,Z3649⟩⟩,⟨⟨⟨(R Z296 u72 72),Z4054,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u27 Z1371 27),Z4622,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2255 108),Z5800,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u108 Z3090 108)⟩,⟨⟨(R Z642 u5 5),(R Z4188 u78 78),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1527,(R Z5077 u78 78),Z1527,Z1527⟩,⟨Z2427,(R (R Z6802 u4 4) u68 68),Z2427,Z2427⟩,(R Z3259 u123 123)⟩,⟨⟨Z784,Z4326,Z784,Z784⟩,⟨Z1734,(R Z5176 u78 78),Z1734,Z1734⟩,⟨Z2593,(R (R Z6980 u24 24) u88 88),Z2593,Z2593⟩,Z3456⟩,⟨⟨(R Z1011 u24 24),Z4476,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u101 Z1936 101),Z5464,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2804,Z7301,Z2804,Z2804⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3784,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1103 21),Z4524,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1998 101),Z5493,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z7447,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨Z478,Z4094,Z478,Z478⟩,⟨(R u27 Z1403 27),Z4668,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2275 108),(R (R Z6727 u4 4) u68 68),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z685,Z4227,Z685,Z685⟩,⟨(R u27 Z1564 27),(R Z5101 u78 78),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 Z2467 108),(R (R Z6852 u4 4) u68 68),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3296⟩,⟨⟨(R Z826 u78 78),Z4374,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1814,Z5221,Z1814,Z1814⟩,⟨Z2655,Z7133,Z2655,Z2655⟩,Z3569⟩⟩,⟨⟨⟨Z35,Z3835,Z35,Z35⟩,⟨(R u21 Z1164 21),Z4560,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2144 108),Z5673,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2946,Z7553,Z2946,Z2946⟩⟩,⟨⟨(R u27 Z531 27),(R Z4130 u78 78),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1483,Z4706,Z1483,Z1483⟩,⟨Z2339,(R (R Z6753 u4 4) u68 68),Z2339,Z2339⟩,Z3193⟩,⟨⟨Z745,Z4264,Z745,Z745⟩,⟨Z1606,(R Z5132 u78 78),Z1606,Z1606⟩,⟨(R u121 Z2523 121),(R (R Z6883 u4 4) u68 68),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3325⟩,⟨⟨Z920,Z4414,Z920,Z920⟩,⟨(R u37 Z1883 37),Z5318,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u120 Z2691 120),Z7196,(R u120 Z2691 120),(R u120 Z2691 120)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1344,Z4594,Z1344,Z1344⟩,⟨(R (R Z2195 u44 44) u59 59),Z5760,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨(R u121 Z2978 121),(R (R Z7678 u24 24) u88 88),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4160 u78 78),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1509,(R Z5062 u78 78),Z1509,Z1509⟩,⟨(R Z2380 u78 78),(R (R (R (R Z6781 u4 4) u24 24) u68 68) u88 88),(R Z2380 u78 78),(R Z2380 u78 78)⟩,Z3209⟩,⟨⟨Z772,Z4302,Z772,Z772⟩,⟨(R Z1657 u88 88),(R Z5158 u78 78),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2577,Z6935,Z2577,Z2577⟩,Z3432⟩,⟨⟨(R u91 Z967 91),Z4448,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1903 101),Z5409,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2774 u56 56),Z7261,(R Z2774 u56 56),(R Z2774 u56 56)⟩,Z3663⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4062,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1379 91),Z4630,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2259 108),Z5826,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u108 Z3097 108)⟩,⟨⟨(R Z668 u78 78),Z4196,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨Z1533,(R Z5082 u78 78),Z1533,Z1533⟩,⟨Z2432,(R (R (R (R Z6819 u4 4) u24 24) u68 68) u88 88),Z2432,Z2432⟩,Z3264⟩,⟨⟨(R u8 Z788 8),Z4336,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1754,(R Z5181 u78 78),Z1754,Z1754⟩,⟨Z2600,Z6997,Z2600,Z2600⟩,Z3491⟩,⟨⟨Z1019,Z4486,Z1019,Z1019⟩,⟨(R u101 Z1940 101),Z5470,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2829 u56 56),(R (R Z7337 u24 24) u88 88),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,Z4532,Z1114,Z1114⟩,⟨(R u120 (R u104 Z2049 104) 120),Z5506,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R u57 Z2916 57),Z7474,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z488,Z4102,Z488,Z488⟩,⟨(R u91 Z1423 91),Z4674,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2291 37),(R (R Z6732 u4 4) u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3170⟩,⟨⟨Z689,Z4234,Z689,Z689⟩,⟨(R u27 Z1571 27),(R Z5107 u78 78),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 (R u104 Z2472 104) 108),(R (R Z6870 u4 4) u68 68),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,Z3300⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4382,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R (R Z1843 u4 4) u40 40) u44 44),Z5275,(R (R (R Z1843 u4 4) u40 40) u44 44),(R (R (R Z1843 u4 4) u40 40) u44 44)⟩,⟨Z2662,Z7174,Z2662,Z2662⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4568,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u108 Z2155 108),Z5678,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2950 57),(R (R Z7647 u24 24) u88 88),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4136 u78 78),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1496 u89 89),Z4726,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2346,(R (R Z6759 u4 4) u68 68),Z2346,Z2346⟩,Z3197⟩,⟨⟨Z753,Z4272,Z753,Z753⟩,⟨Z1629,(R Z5137 u78 78),Z1629,Z1629⟩,⟨Z2544,Z6902,Z2544,Z2544⟩,Z3335⟩,⟨⟨Z927,Z4422,Z927,Z927⟩,⟨(R u101 Z1890 101),Z5326,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2703 37),(R (R Z7203 u24 24) u88 88),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3633⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3883,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1353,Z4602,Z1353,Z1353⟩,⟨(R u108 Z2203 108),Z5773,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2982 121),(R (R Z7684 u24 24) u88 88),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4168 u78 78),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1513,(R Z5066 u78 78),Z1513,Z1513⟩,⟨Z2389,(R (R Z6788 u4 4) u68 68),Z2389,Z2389⟩,Z3220⟩,⟨⟨Z776,Z4310,Z776,Z776⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5164 u78 78),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2585,Z6942,Z2585,Z2585⟩,Z3437⟩,⟨⟨(R u91 Z977 91),Z4460,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1912 37),Z5443,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2778,Z7280,Z2778,Z2778⟩,Z3670⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4070,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u91 Z1388 91),Z4642,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2263 108),Z5850,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u57 Z3106 57)⟩,⟨⟨Z673,Z4204,Z673,Z673⟩,⟨Z1541,(R Z5087 u78 78),Z1541,Z1541⟩,⟨Z2438,(R (R (R (R Z6825 u4 4) u24 24) u68 68) u88 88),Z2438,Z2438⟩,Z3270⟩,⟨⟨(R u8 Z792 8),Z4346,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1762,(R Z5190 u78 78),Z1762,Z1762⟩,⟨Z2626,Z7023,Z2626,Z2626⟩,Z3512⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4496,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u37 Z1970 37),Z5474,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2836 120),Z7348,(R u120 Z2836 120),(R u120 Z2836 120)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3817,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1140,Z4544,Z1140,Z1140⟩,⟨(R u121 Z2093 121),Z5550,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7506 u24 24) u88 88),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R Z507 u78 78),Z4114,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1427 91),Z4686,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2311 101),(R (R Z6738 u4 4) u68 68),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3179⟩,⟨⟨Z695,Z4248,Z695,Z695⟩,⟨(R u91 Z1585 91),(R Z5113 u78 78),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u104 Z2476 104),(R (R Z6874 u4 4) u68 68),(R u104 Z2476 104),(R u104 Z2476 104)⟩,(R u120 Z3305 120)⟩,⟨⟨Z894,Z4390,Z894,Z894⟩,⟨(R u108 Z1852 108),Z5290,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u120 Z2678 120),Z7182,(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1199 u88 88),Z4580,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2160,Z5696,Z2160,Z2160⟩,⟨(R u57 Z2954 57),(R (R Z7656 u24 24) u88 88),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z565,(R Z4144 u78 78),Z565,Z565⟩,⟨Z1501,(R Z4910 u78 78),Z1501,Z1501⟩,⟨Z2353,(R (R Z6764 u4 4) u68 68),Z2353,Z2353⟩,Z3201⟩,⟨⟨Z758,Z4280,Z758,Z758⟩,⟨Z1642,(R Z5146 u78 78),Z1642,Z1642⟩,⟨Z2554,Z6911,Z2554,Z2554⟩,Z3372⟩,⟨⟨Z932,Z4430,Z932,Z932⟩,⟨(R u101 Z1894 101),Z5377,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2732 101),Z7211,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3641⟩⟩,⟨⟨⟨Z247,Z3915,Z247,Z247⟩,⟨(R Z1357 u89 89),Z4614,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u108 Z2251 108),Z5780,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R Z3074 u59 59),Z7763,(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z621,(R Z4180 u78 78),Z621,Z621⟩,⟨Z1517,(R Z5072 u78 78),Z1517,Z1517⟩,⟨Z2406,(R (R Z6792 u4 4) u68 68),Z2406,Z2406⟩,(R Z3234 u59 59)⟩,⟨⟨Z780,Z4318,Z780,Z780⟩,⟨Z1712,(R Z5171 u78 78),Z1712,Z1712⟩,⟨Z2589,(R (R Z6976 u24 24) u88 88),Z2589,Z2589⟩,Z3445⟩,⟨⟨Z985,Z4468,Z985,Z985⟩,⟨(R u104 (R u101 Z1932 101) 104),Z5448,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨(R u120 Z2790 120),(R (R Z7295 u24 24) u88 88),(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4078,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1395 27),Z4650,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2267 108),(R (R Z6715 u4 4) u68 68),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z677,Z4212,Z677,Z677⟩,⟨(R Z1549 u78 78),(R Z5091 u78 78),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R (R Z2457 u40 40) u44 44),(R (R Z6833 u4 4) u68 68),(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩,Z3277⟩,⟨⟨Z796,Z4358,Z796,Z796⟩,⟨Z1788,Z5199,Z1788,Z1788⟩,⟨(R Z2642 u123 123),Z7047,(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3521⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z4508,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1974 37),Z5480,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2841 120),Z7384,(R u120 Z2841 120),(R u120 Z2841 120)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3764,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1100 21),Z4518,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1995 101),Z5488,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z7438,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z471,Z4088,Z471,Z471⟩,⟨(R u27 Z1400 27),Z4664,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2272 108),(R (R Z6721 u4 4) u68 68),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z682,Z4222,Z682,Z682⟩,⟨(R u27 Z1558 27),(R Z5097 u78 78),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u104 Z2463 104),(R (R Z6845 u4 4) u68 68),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3293⟩,⟨⟨Z822,Z4368,Z822,Z822⟩,⟨Z1811,Z5215,Z1811,Z1811⟩,⟨Z2649,(R (R Z7107 u24 24) u88 88),Z2649,Z2649⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4554,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R Z2140 u44 44),Z5616,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2940 121),Z7518,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z512,(R Z4124 u78 78),Z512,Z512⟩,⟨(R u21 Z1461 21),Z4700,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u101 Z2322 101),(R (R Z6749 u4 4) u68 68),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3187⟩,⟨⟨Z733,Z4258,Z733,Z733⟩,⟨(R u91 Z1596 91),(R Z5128 u78 78),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 Z2490 57),(R (R Z6880 u4 4) u68 68),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3313⟩,⟨⟨Z908,Z4402,Z908,Z908⟩,⟨(R u37 Z1879 37),Z5312,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 Z2686 120),(R (R Z7190 u24 24) u88 88),(R u120 Z2686 120),(R u120 Z2686 120)⟩,Z3613⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨(R Z1329 u25 25),Z4588,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R Z2191 u44 44) u59 59),Z5716,(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩,⟨(R u121 Z2975 121),(R (R Z7675 u24 24) u88 88),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z4154 u78 78),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1506,(R Z5057 u78 78),Z1506,Z1506⟩,⟨(R Z2377 u78 78),(R (R Z6775 u4 4) u68 68),(R Z2377 u78 78),(R Z2377 u78 78)⟩,Z3206⟩,⟨⟨Z765,Z4292,Z765,Z765⟩,⟨(R Z1654 u88 88),(R Z5154 u78 78),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2571,Z6926,Z2571,Z2571⟩,Z3382⟩,⟨⟨(R u27 Z945 27),Z4442,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1899 101),Z5401,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2760,Z7242,Z2760,Z2760⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u78 78),Z4056,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u27 Z1372 27),Z4624,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2256 108),Z5805,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u108 Z3092 108)⟩,⟨⟨(R Z643 u5 5),Z4190,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1528,(R Z5078 u78 78),Z1528,Z1528⟩,⟨Z2429,(R (R Z6803 u4 4) u68 68),Z2429,Z2429⟩,(R Z3260 u123 123)⟩,⟨⟨(R u8 Z785 8),Z4328,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1735,(R Z5177 u78 78),Z1735,Z1735⟩,⟨Z2594,(R (R Z6981 u24 24) u88 88),Z2594,Z2594⟩,Z3462⟩,⟨⟨(R Z1013 u4 4),Z4478,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z1937 101),Z5465,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2806,Z7303,Z2806,Z2806⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1104 21),Z4526,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1999 101),Z5496,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z7449,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨Z481,Z4096,Z481,Z481⟩,⟨(R u27 Z1404 27),Z4670,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2276,(R (R Z6728 u4 4) u68 68),Z2276,Z2276⟩,Z3155⟩,⟨⟨Z686,Z4228,Z686,Z686⟩,⟨(R u27 Z1565 27),(R Z5103 u78 78),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 Z2468 108),(R (R Z6853 u4 4) u68 68),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3297⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4376,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1817,Z5233,Z1817,Z1817⟩,⟨Z2656,Z7158,Z2656,Z2656⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3841,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1173 u24 24),Z4562,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2148,Z5674,Z2148,Z2148⟩,⟨(R u57 Z2947 57),(R (R Z7640 u24 24) u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4131 u78 78),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1489,Z4708,Z1489,Z1489⟩,⟨Z2341,(R (R Z6754 u4 4) u68 68),Z2341,Z2341⟩,Z3194⟩,⟨⟨Z747,Z4266,Z747,Z747⟩,⟨Z1622,(R Z5133 u78 78),Z1622,Z1622⟩,⟨(R u121 Z2525 121),Z6885,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3326⟩,⟨⟨Z922,Z4416,Z922,Z922⟩,⟨(R u37 Z1885 37),Z5320,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2692 120),Z7197,(R u120 Z2692 120),(R u120 Z2692 120)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1347,Z4596,Z1347,Z1347⟩,⟨(R u108 Z2197 108),Z5766,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2979 121),(R (R Z7679 u24 24) u88 88),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4162 u78 78),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1510,(R Z5063 u78 78),Z1510,Z1510⟩,⟨(R Z2381 u78 78),(R (R Z6783 u4 4) u68 68),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3210⟩,⟨⟨Z773,Z4304,Z773,Z773⟩,⟨(R Z1658 u88 88),(R Z5159 u78 78),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2580,Z6936,Z2580,Z2580⟩,Z3433⟩,⟨⟨(R u91 Z970 91),Z4450,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1904 101),Z5424,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2775 u56 56),Z7263,(R Z2775 u56 56),(R Z2775 u56 56)⟩,Z3665⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4064,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u91 Z1380 91),Z4632,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2260 108),Z5835,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u108 Z3098 108)⟩,⟨⟨(R Z669 u78 78),Z4198,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1535,(R Z5083 u78 78),Z1535,Z1535⟩,⟨Z2433,(R (R (R (R Z6820 u4 4) u24 24) u68 68) u88 88),Z2433,Z2433⟩,Z3265⟩,⟨⟨Z789,Z4340,Z789,Z789⟩,⟨Z1759,(R Z5182 u78 78),Z1759,Z1759⟩,⟨(R Z2616 u59 59),Z7003,(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3508⟩,⟨⟨Z1030,Z4488,Z1030,Z1030⟩,⟨(R u101 Z1941 101),Z5471,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2830 u56 56),(R (R Z7338 u24 24) u88 88),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3811,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1115,Z4534,Z1115,Z1115⟩,⟨(R u120 (R u104 Z2054 104) 120),Z5507,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u57 Z2917 57),Z7477,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z499,Z4104,Z499,Z499⟩,⟨(R u91 Z1424 91),Z4676,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2304 101),(R (R Z6733 u4 4) u68 68),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3172⟩,⟨⟨Z690,Z4242,Z690,Z690⟩,⟨(R u27 Z1572 27),(R Z5108 u78 78),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u108 Z2473 108),(R (R Z6871 u4 4) u68 68),(R u108 Z2473 108),(R u108 Z2473 108)⟩,(R u120 Z3301 120)⟩,⟨⟨(R u65 Z859 65),Z4384,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u104 Z1845 104),Z5276,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2663,(R (R Z7176 u24 24) u88 88),Z2663,Z2663⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4570,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u108 Z2156 108),Z5679,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2951 57),(R (R Z7648 u24 24) u88 88),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4138 u78 78),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1498 u85 85) u89 89),Z4728,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2348,(R (R Z6760 u4 4) u68 68),Z2348,Z2348⟩,Z3198⟩,⟨⟨Z754,Z4274,Z754,Z754⟩,⟨(R Z1630 u24 24),(R Z5138 u78 78),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2547,Z6903,Z2547,Z2547⟩,Z3337⟩,⟨⟨Z928,Z4424,Z928,Z928⟩,⟨(R u101 Z1891 101),Z5354,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7204,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3635⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3885,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1354 u89 89),Z4604,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u108 Z2205 108),Z5774,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3052,Z7727,Z3052,Z3052⟩⟩,⟨⟨(R u108 Z610 108),(R Z4170 u78 78),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1514,(R Z5067 u78 78),Z1514,Z1514⟩,⟨Z2392,(R (R Z6789 u4 4) u68 68),Z2392,Z2392⟩,Z3221⟩,⟨⟨Z777,Z4312,Z777,Z777⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5165 u78 78),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2586,Z6948,Z2586,Z2586⟩,Z3439⟩,⟨⟨(R u91 Z979 91),Z4462,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1913 37),Z5444,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z2779 u56 56),Z7286,(R Z2779 u56 56),(R Z2779 u56 56)⟩,Z3707⟩⟩,⟨⟨⟨Z352,Z4072,Z352,Z352⟩,⟨(R u91 Z1390 91),Z4644,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2264 108),Z5854,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u57 Z3110 57)⟩,⟨⟨Z674,Z4206,Z674,Z674⟩,⟨Z1544,(R Z5088 u78 78),Z1544,Z1544⟩,⟨Z2439,(R (R (R (R Z6826 u4 4) u24 24) u68 68) u88 88),Z2439,Z2439⟩,Z3271⟩,⟨⟨Z793,Z4348,Z793,Z793⟩,⟨Z1763,(R Z5191 u78 78),Z1763,Z1763⟩,⟨Z2632,Z7030,Z2632,Z2632⟩,Z3514⟩,⟨⟨(R (R Z1040 u68 68) u88 88),Z4502,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u37 Z1971 37),Z5475,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2837 120),Z7358,(R u120 Z2837 120),(R u120 Z2837 120)⟩,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3818,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1141,Z4546,Z1141,Z1141⟩,⟨Z2112,Z5564,Z2112,Z2112⟩,⟨(R u121 Z2931 121),(R (R Z7507 u24 24) u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z508 u78 78),Z4116,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u91 Z1428 91),Z4688,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2313 101),(R (R Z6744 u4 4) u68 68),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3180⟩,⟨⟨Z724,Z4250,Z724,Z724⟩,⟨(R u91 Z1586 91),(R Z5114 u78 78),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 (R u104 Z2478 104) 108),(R (R Z6875 u4 4) u68 68),(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,Z3306⟩,⟨⟨Z896,Z4394,Z896,Z896⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5297,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u120 Z2679 120),Z7183,(R u120 Z2679 120),(R u120 Z2679 120)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1200 u85 85),Z4582,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2161,Z5700,Z2161,Z2161⟩,⟨(R u57 Z2955 57),(R (R Z7658 u24 24) u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z586 u4 4),(R Z4146 u78 78),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1502,Z4980,Z1502,Z1502⟩,⟨Z2354,(R (R (R (R Z6767 u4 4) u24 24) u68 68) u88 88),Z2354,Z2354⟩,Z3202⟩,⟨⟨Z759,Z4282,Z759,Z759⟩,⟨Z1644,(R Z5148 u78 78),Z1644,Z1644⟩,⟨Z2557,Z6914,Z2557,Z2557⟩,Z3375⟩,⟨⟨Z933,Z4432,Z933,Z933⟩,⟨(R u101 Z1895 101),Z5379,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2734 101),(R (R Z7227 u24 24) u88 88),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3642⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3963,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1358 u89 89),Z4616,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u108 Z2252 108),Z5782,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨Z628,(R Z4182 u78 78),Z628,Z628⟩,⟨Z1518,(R Z5073 u78 78),Z1518,Z1518⟩,⟨Z2414,(R (R (R (R Z6794 u4 4) u24 24) u68 68) u88 88),Z2414,Z2414⟩,Z3247⟩,⟨⟨Z781,Z4320,Z781,Z781⟩,⟨Z1726,(R Z5172 u78 78),Z1726,Z1726⟩,⟨Z2590,(R (R Z6977 u24 24) u88 88),Z2590,Z2590⟩,Z3446⟩,⟨⟨Z989,Z4470,Z989,Z989⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5451,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u120 Z2792 120),Z7296,(R u120 Z2792 120),(R u120 Z2792 120)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4080,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1396 27),Z4652,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2268 108),(R (R Z6716 u4 4) u68 68),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z678,Z4214,Z678,Z678⟩,⟨(R Z1550 u78 78),(R Z5092 u78 78),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R Z2458 u44 44),(R (R Z6834 u4 4) u68 68),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3280⟩,⟨⟨(R u8 Z797 8),Z4360,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1791,Z5206,Z1791,Z1791⟩,⟨(R Z2644 u123 123),(R (R Z7056 u24 24) u88 88),(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3524⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z4510,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5481,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2858,Z7405,Z2858,Z2858⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3776,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 Z1101 21),Z4520,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1996 101),Z5491,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 (R u104 Z2893 104) 120),Z7439,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨Z472,Z4090,Z472,Z472⟩,⟨(R u27 Z1401 27),Z4666,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2273 108),(R (R Z6722 u4 4) u68 68),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z683,Z4224,Z683,Z683⟩,⟨(R u27 Z1559 27),(R Z5099 u78 78),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2465,(R (R Z6850 u4 4) u68 68),Z2465,Z2465⟩,Z3294⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4370,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1812,Z5219,Z1812,Z1812⟩,⟨Z2650,(R (R Z7112 u24 24) u88 88),Z2650,Z2650⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1147 u88 88),Z4556,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2141 u44 44),Z5670,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2942 121),Z7525,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4126 u78 78),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1470 u25 25),Z4702,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2329,(R (R Z6750 u4 4) u68 68),Z2329,Z2329⟩,Z3188⟩,⟨⟨Z737,Z4260,Z737,Z737⟩,⟨(R u91 Z1597 91),(R Z5129 u78 78),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2493 57),(R (R Z6881 u4 4) u68 68),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3321⟩,⟨⟨Z914,Z4410,Z914,Z914⟩,⟨(R u37 Z1880 37),Z5315,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2688,Z7191,Z2688,Z2688⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1330 u25 25),Z4590,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R (R Z2193 u44 44) u59 59),Z5737,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u121 Z2976 121),(R (R Z7676 u24 24) u88 88),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R Z4156 u78 78),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1507,(R Z5059 u78 78),Z1507,Z1507⟩,⟨(R Z2378 u78 78),(R (R Z6776 u4 4) u68 68),(R Z2378 u78 78),(R Z2378 u78 78)⟩,Z3207⟩,⟨⟨Z766,Z4294,Z766,Z766⟩,⟨Z1655,(R Z5155 u78 78),Z1655,Z1655⟩,⟨Z2573,Z6927,Z2573,Z2573⟩,Z3415⟩,⟨⟨(R u27 Z954 27),Z4444,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1901 101),Z5403,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2762,Z7244,Z2762,Z2762⟩,Z3658⟩⟩,⟨⟨⟨Z300,Z4058,Z300,Z300⟩,⟨(R u27 Z1374 27),Z4626,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2257 108),Z5814,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u108 Z3094 108)⟩,⟨⟨(R Z665 u78 78),Z4192,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1530,(R Z5079 u78 78),Z1530,Z1530⟩,⟨Z2430,(R (R Z6804 u4 4) u68 68),Z2430,Z2430⟩,(R Z3262 u123 123)⟩,⟨⟨(R u8 Z786 8),Z4332,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1737,(R Z5178 u78 78),Z1737,Z1737⟩,⟨Z2597,Z6986,Z2597,Z2597⟩,Z3463⟩,⟨⟨(R (R Z1014 u4 4) u24 24),Z4480,(R (R Z1014 u4 4) u24 24),(R (R Z1014 u4 4) u24 24)⟩,⟨(R u101 Z1938 101),Z5466,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2824,Z7309,Z2824,Z2824⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3789,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1105 21),Z4528,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z2000 101),Z5497,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 (R u104 Z2902 104) 120),Z7455,(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨Z484,Z4098,Z484,Z484⟩,⟨(R u91 Z1421 91),Z4671,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2278 37),(R (R Z6729 u4 4) u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3158⟩,⟨⟨Z687,Z4230,Z687,Z687⟩,⟨(R u27 Z1566 27),(R Z5105 u78 78),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u104 Z2470 104),(R (R Z6855 u4 4) u68 68),(R u104 Z2470 104),(R u104 Z2470 104)⟩,(R u120 Z3298 120)⟩,⟨⟨(R Z828 u72 72),Z4378,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1818,Z5249,Z1818,Z1818⟩,⟨Z2657,Z7162,Z2657,Z2657⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1193,Z4564,Z1193,Z1193⟩,⟨Z2150,Z5675,Z2150,Z2150⟩,⟨(R u57 Z2948 57),(R (R Z7641 u24 24) u88 88),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4132 u78 78),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1494 u85 85) u89 89),Z4722,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2342,(R (R Z6755 u4 4) u68 68),Z2342,Z2342⟩,Z3195⟩,⟨⟨Z749,Z4268,Z749,Z749⟩,⟨(R Z1627 u24 24),(R Z5135 u78 78),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2537,(R (R Z6889 u24 24) u88 88),Z2537,Z2537⟩,Z3331⟩,⟨⟨Z923,Z4418,Z923,Z923⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5324,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2697,Z7198,Z2697,Z2697⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1350,Z4598,Z1350,Z1350⟩,⟨(R u108 Z2198 108),Z5767,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2980 121),(R (R Z7682 u24 24) u88 88),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z603,(R Z4164 u78 78),Z603,Z603⟩,⟨Z1511,(R Z5064 u78 78),Z1511,Z1511⟩,⟨Z2382,(R (R Z6784 u4 4) u68 68),Z2382,Z2382⟩,Z3211⟩,⟨⟨Z774,Z4306,Z774,Z774⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5162 u78 78),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2583,Z6937,Z2583,Z2583⟩,Z3434⟩,⟨⟨(R u91 Z971 91),Z4452,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1910 37),Z5431,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R Z2776 u56 56),Z7278,(R Z2776 u56 56),(R Z2776 u56 56)⟩,Z3666⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4066,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u91 Z1381 91),Z4638,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2261 108),Z5837,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R Z3100 u123 123)⟩,⟨⟨Z670,Z4200,Z670,Z670⟩,⟨Z1537,(R Z5085 u78 78),Z1537,Z1537⟩,⟨Z2434,(R (R (R (R Z6823 u4 4) u24 24) u68 68) u88 88),Z2434,Z2434⟩,Z3267⟩,⟨⟨Z790,Z4342,Z790,Z790⟩,⟨Z1760,(R Z5184 u78 78),Z1760,Z1760⟩,⟨(R Z2618 u59 59),Z7005,(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3509⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z4490,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z1958,Z5472,Z1958,Z1958⟩,⟨(R u120 Z2833 120),(R (R Z7341 u24 24) u88 88),(R u120 Z2833 120),(R u120 Z2833 120)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1138,Z4536,Z1138,Z1138⟩,⟨(R u104 (R Z2059 u72 72) 104),Z5508,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u57 Z2924 57),Z7479,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z501,Z4110,Z501,Z501⟩,⟨(R u91 Z1425 91),Z4682,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2307 101),(R (R Z6734 u4 4) u68 68),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3174⟩,⟨⟨Z691,Z4244,Z691,Z691⟩,⟨(R u91 Z1580 91),(R Z5109 u78 78),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2474 108),(R (R Z6872 u4 4) u68 68),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3303⟩,⟨⟨(R u65 Z866 65),Z4386,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u108 Z1846 108),Z5282,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2667,Z7177,Z2667,Z2667⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4572,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u108 Z2158 108),Z5685,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2952 57),(R (R Z7651 u24 24) u88 88),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4140 u78 78),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1499 u85 85) u89 89),Z4730,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2350,(R (R Z6761 u4 4) u68 68),Z2350,Z2350⟩,Z3199⟩,⟨⟨Z755,Z4276,Z755,Z755⟩,⟨(R Z1631 u24 24),(R Z5139 u78 78),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2551,(R (R Z6905 u24 24) u88 88),Z2551,Z2551⟩,Z3339⟩,⟨⟨Z929,Z4426,Z929,Z929⟩,⟨(R u101 Z1892 101),Z5361,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7205,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3637⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3886,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1355 u89 89),Z4610,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2222 u123 123),Z5776,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨Z3070,Z7755,Z3070,Z3070⟩⟩,⟨⟨(R Z612 u68 68),(R Z4172 u78 78),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1515,(R Z5070 u78 78),Z1515,Z1515⟩,⟨Z2401,(R (R Z6790 u4 4) u68 68),Z2401,Z2401⟩,(R Z3232 u59 59)⟩,⟨⟨Z778,Z4314,Z778,Z778⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5169 u78 78),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2587,(R (R Z6971 u24 24) u88 88),Z2587,Z2587⟩,Z3441⟩,⟨⟨(R u91 Z980 91),Z4464,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1914 37),Z5445,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u120 Z2781 120),Z7287,(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3708⟩⟩,⟨⟨⟨(R u8 Z355 8),Z4074,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4646,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2265 108),(R (R Z6713 u4 4) u68 68),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z675,Z4208,Z675,Z675⟩,⟨(R Z1547 u78 78),(R Z5089 u78 78),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2445,(R (R (R (R Z6827 u4 4) u24 24) u68 68) u88 88),Z2445,Z2445⟩,Z3274⟩,⟨⟨(R u8 Z794 8),Z4350,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1765,(R Z5192 u78 78),Z1765,Z1765⟩,⟨Z2639,Z7037,Z2639,Z2639⟩,Z3515⟩,⟨⟨(R (R Z1041 u68 68) u88 88),Z4504,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u37 Z1972 37),Z5478,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2839 120),Z7364,(R u120 Z2839 120),(R u120 Z2839 120)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3820,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4548,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2117,Z5567,Z2117,Z2117⟩,⟨(R u121 Z2932 121),(R (R Z7508 u24 24) u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z509,Z4118,Z509,Z509⟩,⟨(R u91 Z1429 91),Z4690,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2316 101),(R (R Z6745 u4 4) u68 68),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3181⟩,⟨⟨Z726,Z4252,Z726,Z726⟩,⟨(R u91 Z1590 91),(R Z5115 u78 78),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 (R u104 Z2479 104) 108),(R (R Z6876 u4 4) u68 68),(R u108 (R u104 Z2479 104) 108),(R u108 (R u104 Z2479 104) 108)⟩,(R u120 Z3307 120)⟩,⟨⟨Z897,Z4396,Z897,Z897⟩,⟨(R u104 Z1856 104),Z5301,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u120 Z2680 120),Z7184,(R u120 Z2680 120),(R u120 Z2680 120)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1307,Z4584,Z1307,Z1307⟩,⟨Z2162,Z5705,Z2162,Z2162⟩,⟨(R u57 Z2956 57),(R (R Z7659 u24 24) u88 88),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R Z4148 u78 78),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1503,Z5003,Z1503,Z1503⟩,⟨Z2355,(R (R Z6768 u4 4) u68 68),Z2355,Z2355⟩,Z3203⟩,⟨⟨Z760,Z4286,Z760,Z760⟩,⟨Z1648,(R Z5150 u78 78),Z1648,Z1648⟩,⟨Z2560,Z6917,Z2560,Z2560⟩,Z3376⟩,⟨⟨Z934,Z4434,Z934,Z934⟩,⟨(R u101 Z1896 101),Z5381,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2738 101),(R (R Z7232 u24 24) u88 88),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3644⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z4050 u78 78),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u27 Z1363 27),Z4618,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2253 108),Z5788,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨(R Z639 u5 5),(R Z4184 u78 78),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1519,(R Z5074 u78 78),Z1519,Z1519⟩,⟨Z2415,(R (R Z6796 u4 4) u68 68),Z2415,Z2415⟩,Z3257⟩,⟨⟨(R u8 Z782 8),Z4322,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1729,(R Z5173 u78 78),Z1729,Z1729⟩,⟨Z2591,(R (R Z6978 u24 24) u88 88),Z2591,Z2591⟩,Z3447⟩,⟨⟨Z993,Z4472,Z993,Z993⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5452,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u120 Z2794 120),Z7297,(R u120 Z2794 120),(R u120 Z2794 120)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4082,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1397 27),Z4654,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2269 108),(R (R Z6717 u4 4) u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z679,Z4216,Z679,Z679⟩,⟨(R Z1551 u78 78),(R Z5093 u78 78),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R (R Z2460 u40 40) u44 44),(R (R Z6842 u4 4) u68 68),(R (R Z2460 u40 40) u44 44),(R (R Z2460 u40 40) u44 44)⟩,Z3283⟩,⟨⟨Z809,Z4362,Z809,Z809⟩,⟨Z1799,Z5212,Z1799,Z1799⟩,⟨(R Z2645 u123 123),Z7076,(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3525⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z4512,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5485,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u120 Z2886 120),Z7406,(R u120 Z2886 120),(R u120 Z2886 120)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3780,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1102 21),Z4522,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1997 101),Z5492,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 Z2896 120),Z7444,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z475,Z4092,Z475,Z475⟩,⟨(R u27 Z1402 27),Z4667,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2274 108),(R (R Z6725 u4 4) u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u121 Z3149 121)⟩,⟨⟨Z684,Z4226,Z684,Z684⟩,⟨(R u27 Z1560 27),(R Z5100 u78 78),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 (R u104 Z2466 104) 108),(R (R Z6851 u4 4) u68 68),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,(R u120 Z3295 120)⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4372,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1813,Z5220,Z1813,Z1813⟩,⟨Z2651,Z7128,Z2651,Z2651⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3833,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1148,Z4558,Z1148,Z1148⟩,⟨(R Z2143 u44 44),Z5671,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7527,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4128 u78 78),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1476,Z4704,Z1476,Z1476⟩,⟨Z2335,(R (R (R (R Z6752 u4 4) u24 24) u68 68) u88 88),Z2335,Z2335⟩,Z3192⟩,⟨⟨Z739,Z4262,Z739,Z739⟩,⟨(R u91 Z1598 91),(R Z5131 u78 78),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2516 121),(R (R Z6882 u4 4) u68 68),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3322⟩,⟨⟨Z918,Z4412,Z918,Z918⟩,⟨(R u37 Z1882 37),Z5317,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u120 Z2690 120),Z7192,(R u120 Z2690 120),(R u120 Z2690 120)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3876,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1331 u25 25),Z4592,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R (R Z2194 u44 44) u59 59),Z5759,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u121 Z2977 121),(R (R Z7677 u24 24) u88 88),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z592,(R Z4158 u78 78),Z592,Z592⟩,⟨Z1508,(R Z5061 u78 78),Z1508,Z1508⟩,⟨(R Z2379 u78 78),(R (R Z6779 u4 4) u68 68),(R Z2379 u78 78),(R Z2379 u78 78)⟩,Z3208⟩,⟨⟨Z771,Z4296,Z771,Z771⟩,⟨(R Z1656 u88 88),(R Z5156 u78 78),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2574,(R (R Z6934 u24 24) u88 88),Z2574,Z2574⟩,Z3417⟩,⟨⟨(R u91 Z964 91),Z4446,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1902 101),Z5405,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2771,Z7259,Z2771,Z2771⟩,Z3661⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4060,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4628,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u108 Z2258 108),Z5816,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u108 Z3095 108)⟩,⟨⟨(R Z666 u78 78),Z4194,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨Z1531,(R Z5081 u78 78),Z1531,Z1531⟩,⟨Z2431,(R (R (R (R Z6818 u4 4) u24 24) u68 68) u88 88),Z2431,Z2431⟩,(R Z3263 u123 123)⟩,⟨⟨Z787,Z4334,Z787,Z787⟩,⟨Z1752,(R Z5180 u78 78),Z1752,Z1752⟩,⟨Z2598,Z6992,Z2598,Z2598⟩,Z3465⟩,⟨⟨(R (R Z1015 u4 4) u24 24),Z4482,(R (R Z1015 u4 4) u24 24),(R (R Z1015 u4 4) u24 24)⟩,⟨(R u101 Z1939 101),Z5468,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2827 u56 56),(R (R Z7332 u24 24) u88 88),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1113,Z4530,Z1113,Z1113⟩,⟨(R u120 (R u104 Z2043 104) 120),Z5500,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u120 (R Z2907 u88 88) 120),Z7457,(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨Z485,Z4100,Z485,Z485⟩,⟨(R u91 Z1422 91),Z4672,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2285 37),(R (R Z6731 u4 4) u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3161⟩,⟨⟨Z688,Z4232,Z688,Z688⟩,⟨(R u27 Z1570 27),(R Z5106 u78 78),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2471,(R (R Z6869 u4 4) u68 68),Z2471,Z2471⟩,(R u120 Z3299 120)⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4380,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1821,Z5256,Z1821,Z1821⟩,⟨Z2661,Z7173,Z2661,Z2661⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1194,Z4566,Z1194,Z1194⟩,⟨(R u108 Z2154 108),Z5677,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2949 57),(R (R Z7646 u24 24) u88 88),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4134 u78 78),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1495 u85 85) u89 89),Z4724,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2345,(R (R Z6758 u4 4) u68 68),Z2345,Z2345⟩,Z3196⟩,⟨⟨Z752,Z4270,Z752,Z752⟩,⟨(R Z1628 u24 24),(R Z5136 u78 78),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2541,Z6901,Z2541,Z2541⟩,Z3333⟩,⟨⟨Z924,Z4420,Z924,Z924⟩,⟨(R u101 Z1889 101),Z5325,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2700,Z7199,Z2700,Z2700⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1352,Z4600,Z1352,Z1352⟩,⟨(R u108 Z2201 108),Z5772,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2981 121),(R (R Z7683 u24 24) u88 88),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4166 u78 78),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1512,(R Z5065 u78 78),Z1512,Z1512⟩,⟨Z2388,(R (R Z6787 u4 4) u68 68),Z2388,Z2388⟩,Z3219⟩,⟨⟨Z775,Z4308,Z775,Z775⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5163 u78 78),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2584,Z6940,Z2584,Z2584⟩,Z3436⟩,⟨⟨(R u91 Z973 91),Z4458,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1911 37),Z5432,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R Z2777 u56 56),Z7279,(R Z2777 u56 56),(R Z2777 u56 56)⟩,Z3668⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4068,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u91 Z1387 91),Z4640,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2262 108),Z5841,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3105⟩,⟨⟨Z672,Z4202,Z672,Z672⟩,⟨Z1539,(R Z5086 u78 78),Z1539,Z1539⟩,⟨Z2435,(R (R (R (R Z6824 u4 4) u24 24) u68 68) u88 88),Z2435,Z2435⟩,Z3268⟩,⟨⟨(R u8 Z791 8),Z4344,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1761,(R Z5185 u78 78),Z1761,Z1761⟩,⟨(R Z2619 u59 59),Z7022,(R Z2619 u59 59),(R Z2619 u59 59)⟩,Z3510⟩,⟨⟨(R Z1037 u88 88),Z4494,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1969 37),Z5473,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2834 120),Z7347,(R u120 Z2834 120),(R u120 Z2834 120)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1139,Z4542,Z1139,Z1139⟩,⟨(R u57 Z2067 57),Z5530,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2926 57),(R (R Z7501 u24 24) u88 88),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z506 u78 78),Z4112,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u91 Z1426 91),Z4684,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2310 101),(R (R (R (R Z6736 u4 4) u24 24) u68 68) u88 88),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3178⟩,⟨⟨Z694,Z4246,Z694,Z694⟩,⟨(R u91 Z1584 91),(R Z5112 u78 78),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u104 Z2475 104),(R (R Z6873 u4 4) u68 68),(R u104 Z2475 104),(R u104 Z2475 104)⟩,(R u120 Z3304 120)⟩,⟨⟨Z883,Z4388,Z883,Z883⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5283,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u120 Z2674 120),Z7179,(R u120 Z2674 120),(R u120 Z2674 120)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4578,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u108 Z2159 108),Z5691,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2953 57),(R (R Z7654 u24 24) u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z560,(R Z4142 u78 78),Z560,Z560⟩,⟨Z1500,Z4732,Z1500,Z1500⟩,⟨Z2351,(R (R Z6762 u4 4) u68 68),Z2351,Z2351⟩,Z3200⟩,⟨⟨Z757,Z4278,Z757,Z757⟩,⟨Z1635,(R Z5142 u78 78),Z1635,Z1635⟩,⟨Z2553,Z6906,Z2553,Z2553⟩,Z3341⟩,⟨⟨Z930,Z4428,Z930,Z930⟩,⟨(R u101 Z1893 101),Z5376,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2729 101),Z7209,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3639⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3888,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1356 u89 89),Z4612,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u108 Z2250 108),Z5778,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R (R Z3073 u44 44) u59 59),Z7762,(R (R Z3073 u44 44) u59 59),(R (R Z3073 u44 44) u59 59)⟩⟩,⟨⟨Z618,(R Z4178 u78 78),Z618,Z618⟩,⟨Z1516,(R Z5071 u78 78),Z1516,Z1516⟩,⟨Z2404,(R (R Z6791 u4 4) u68 68),Z2404,Z2404⟩,(R Z3233 u59 59)⟩,⟨⟨(R u8 Z779 8),Z4316,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5170 u78 78),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2588,(R (R Z6972 u24 24) u88 88),Z2588,Z2588⟩,Z3443⟩,⟨⟨(R u91 Z982 91),Z4466,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1915 37),Z5447,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2784,Z7293,Z2784,Z2784⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4076,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1394,Z4648,Z1394,Z1394⟩,⟨(R u108 Z2266 108),(R (R Z6714 u4 4) u68 68),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z676,Z4210,Z676,Z676⟩,⟨Z1548,(R Z5090 u78 78),Z1548,Z1548⟩,⟨Z2451,(R (R (R (R Z6828 u4 4) u24 24) u68 68) u88 88),Z2451,Z2451⟩,Z3276⟩,⟨⟨(R u8 Z795 8),Z4352,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1773,Z5193,Z1773,Z1773⟩,⟨(R Z2641 u123 123),Z7038,(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3517⟩,⟨⟨(R u21 Z1044 21),Z4506,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1973 37),Z5479,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2840 120),Z7383,(R u120 Z2840 120),(R u120 Z2840 120)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4550,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2135,Z5587,Z2135,Z2135⟩,⟨(R u121 Z2933 121),(R (R Z7510 u24 24) u88 88),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z510 u78 78),Z4120,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1430 91),Z4692,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2317 101),(R (R Z6747 u4 4) u68 68),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3183⟩,⟨⟨Z728,Z4254,Z728,Z728⟩,⟨(R u91 Z1591 91),(R Z5116 u78 78),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 Z2480 108),(R (R Z6878 u4 4) u68 68),(R u108 Z2480 108),(R u108 Z2480 108)⟩,(R u120 Z3308 120)⟩,⟨⟨Z898,Z4398,Z898,Z898⟩,⟨(R u108 (R u104 Z1861 104) 108),Z5305,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u120 Z2684 120),Z7185,(R u120 Z2684 120),(R u120 Z2684 120)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1324,Z4586,Z1324,Z1324⟩,⟨Z2168,Z5707,Z2168,Z2168⟩,⟨(R u121 Z2973 121),(R (R Z7673 u24 24) u88 88),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4150 u78 78),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1504,Z5020,Z1504,Z1504⟩,⟨Z2367,(R (R Z6770 u4 4) u68 68),Z2367,Z2367⟩,Z3204⟩,⟨⟨Z761,Z4288,Z761,Z761⟩,⟨Z1651,(R Z5151 u78 78),Z1651,Z1651⟩,⟨Z2563,(R (R Z6920 u24 24) u88 88),Z2563,Z2563⟩,Z3378⟩,⟨⟨Z936,Z4436,Z936,Z936⟩,⟨(R u101 Z1897 101),Z5383,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2740 101),(R (R Z7233 u24 24) u88 88),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),(R Z4052 u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u27 Z1365 27),Z4620,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2254 108),Z5796,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R (R Z3077 u44 44) u59 59)⟩,⟨⟨(R Z640 u5 5),(R Z4186 u78 78),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1520,(R Z5076 u78 78),Z1520,Z1520⟩,⟨Z2418,(R (R Z6797 u4 4) u68 68),Z2418,Z2418⟩,(R Z3258 u123 123)⟩,⟨⟨Z783,Z4324,Z783,Z783⟩,⟨Z1733,(R Z5175 u78 78),Z1733,Z1733⟩,⟨Z2592,(R (R Z6979 u24 24) u88 88),Z2592,Z2592⟩,Z3449⟩,⟨⟨(R (R Z1010 u4 4) u24 24),Z4474,(R (R Z1010 u4 4) u24 24),(R (R Z1010 u4 4) u24 24)⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5453,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z2797,Z7298,Z2797,Z2797⟩,Z3719⟩⟩,⟨⟨⟨(R Z455 u89 89),Z4084,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u27 Z1398 27),Z4656,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2270 108),(R (R (R (R Z6719 u4 4) u24 24) u68 68) u88 88),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z680,Z4218,Z680,Z680⟩,⟨Z1553,(R Z5095 u78 78),Z1553,Z1553⟩,⟨(R (R Z2461 u40 40) u44 44),(R (R Z6843 u4 4) u68 68),(R (R Z2461 u40 40) u44 44),(R (R Z2461 u40 40) u44 44)⟩,(R Z3289 u56 56)⟩,⟨⟨Z810,Z4364,Z810,Z810⟩,⟨Z1800,Z5213,Z1800,Z1800⟩,⟨(R Z2646 u123 123),Z7077,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3539⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z4514,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5486,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u120 Z2887 120),(R (R Z7428 u24 24) u88 88),(R u120 Z2887 120),(R u120 Z2887 120)⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28632 ok28632)
