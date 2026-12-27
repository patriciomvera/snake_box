import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s28908 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 8781695128555888640080) (lf 90117)) (node (lf 92919941079177) (lf 9150666016837537234984) (lf 92919941079177) (lf 92919941079177)) (node (lf 876623) (lf 135802974306374) (lf 876623) (lf 876623)) (node (lf 68726792429645) (lf 1071938082557329428) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1425542) (lf 9150287705672744402968) (lf 1425542) (lf 1425542)) (node (lf 97318524526761) (lf 8855473082258443518004) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332287332377) (lf 9127526408) (lf 53332287332377) (lf 53332287332377)) (node (lf 70926084153393) (lf 96762929217568) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 48932092846089) (lf 9371909843336049639448) (lf 48932092846089) (lf 48932092846089)) (node (lf 16711688377) (lf 9298276029010826690656) (lf 16711688377) (lf 16711688377)) (node (lf 1008928926708973726) (lf 8781343810401557757964) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 113643749955258445950812216) (lf 891802894763343908) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14966579355) (lf 8855211861385427648542) (lf 14966579355) (lf 14966579355)) (node (lf 12819325103) (lf 1062947927746248716) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777095) (lf 936825696897597452) (lf 131407277777095) (lf 131407277777095)) (node (lf 70926084087873) (lf 8707755012281399296048) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 2483101701) (lf 3359079) (lf 129750962896984) (lf 2483101701)) (node (lf 8560118005452542083208) (lf 9150449846254446313516) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7449862223) (lf 135805658841176) (lf 7449862223) (lf 7449862223)) (node (lf 139104127590573) (lf 6936714446720102334490) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10134659219) (lf 9150341748868272947224) (lf 10134659219) (lf 10134659219)) (node (lf 434227) (lf 8855392024062220468288) (lf 434227) (lf 434227)) (node (lf 14832853203) (lf 8117414143935113560072) (lf 14832853203) (lf 14832853203)) (node (lf 1085498367919587504) (lf 108860241657888) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 120409073885339) (lf 9372026936926361485336) (lf 120409073885339) (lf 120409073885339)) (node (lf 68723839311931) (lf 9372081028500401651824) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555800609) (lf 6493992581253686394892) (lf 53332555800609) (lf 53332555800609)) (node (lf 16846119099) (lf 130853695766576) (lf 16846119099) (lf 16846119099))) (node (node (lf 11208532131) (lf 9150359772062875484200) (lf 11208532131) (lf 11208532131)) (node (lf 869299194305118384) (lf 135802974158880) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 62129454243913) (lf 1044912087954685964) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227925) (lf 8560289146082511536176) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122439) (lf 3342703) (lf 1122439) (lf 1122439)) (node (lf 130304007577765) (lf 9150611975841031946284) (lf 130304007577765) (lf 130304007577765)) (node (lf 64327672078421) (lf 81372987424776) (lf 64327672078421) (lf 64327672078421)) (node (lf 132507192090855) (lf 8781442897289941483546) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 117110136283283) (lf 7379508360984463310872) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 8265105225299742343240) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709890978005) (lf 8781641045777941495816) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056403) (lf 1062970465587003424) (lf 2056403) (lf 2056403))) (node (node (lf 51129237069837) (lf 8264916049926136627228) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570745373) (lf 98415418212360) (lf 68723570745373) (lf 68723570745373)) (node (lf 15504023779) (lf 127552744914956) (lf 15504023779) (lf 15504023779)) (node (lf 1139548160517701820) (lf 130855172161606) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 95119098552453) (lf 8486367057400671240232) (lf 95119098552453) (lf 95119098552453)) (node (lf 98530627489893313900199942) (lf 135805658841120) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205487591464) (lf 936830091722489876) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3260709) (lf 8707800060372300988486) (lf 3260709) (lf 3260709)))) (node (node (node (lf 756688309476966532) (lf 3309953) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11879702695) (lf 9150593962542034059310) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568553951382) (lf 846751500763136008) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926084202605) (lf 1062939679260966944) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10268893331) (lf 9150449835259330035736) (lf 10268893331) (lf 10268893331)) (node (lf 2023591) (lf 9150666041026793046100) (lf 2023591) (lf 2023591)) (node (lf 69825498701915) (lf 666609716570521612) (lf 69825498701915) (lf 69825498701915)) (node (lf 16980549813) (lf 114360215797796) (lf 16980549813) (lf 16980549813))) (node (node (lf 121506572230797) (lf 9150485866255372320796) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100905971885) (lf 135799081533452) (lf 139100905971885) (lf 139100905971885)) (node (lf 15369789605) (lf 8707709956493916209164) (lf 15369789605) (lf 15369789605)) (node (lf 70927023841345) (lf 130856648556636) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 11745435815) (lf 8855401018067335692328) (lf 11745435815) (lf 11745435815)) (node (lf 57729796874249) (lf 15839158380) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835670185) (lf 7674638249566820237332) (lf 136904835670185) (lf 136904835670185)) (node (lf 3227975) (lf 1071965571556163654) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3277149) (lf 999920069864292440) (lf 155659)) (node (lf 101716705222821) (lf 9372062974519473537064) (lf 101716705222821) (lf 101716705222821)) (node (lf 1917146) (lf 108863664685126) (lf 1917146) (lf 1917146)) (node (lf 110016824881924623630434348) (lf 8781713109969049321492) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 3288440841) (lf 6346391613663047041048) (lf 3288440841) (lf 3288440841)) (node (lf 132503030849705) (lf 9298276004821570879540) (lf 132503030849705) (lf 132503030849705)) (node (lf 66526963769369) (lf 129751499767816) (lf 66526963769369) (lf 66526963769369)) (node (lf 111225898279994892218925104) (lf 1062946276330831904) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 828746454143238280) (lf 9150593950447406153752) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9150449853405299277976) (lf 9150621013826612281444) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690051161) (lf 792710503452639244) (lf 53332690051161) (lf 53332690051161)) (node (lf 136905708437688) (lf 8781587017975575740452) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 999903581552459926) (lf 9298023791147809767454) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325167) (lf 98415686975500) (lf 17114325167) (lf 17114325167)) (node (lf 131407143297191) (lf 1062926485121859596) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178761) (lf 8191291214212866113584) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3309929) (lf 999920072146010204) (lf 9463472261)) (node (lf 33538393350181) (lf 8855337969871575646252) (lf 33538393350181) (lf 33538393350181)) (node (lf 131956429430984) (lf 135805256335464) (lf 131956429430984) (lf 131956429430984)) (node (lf 1135037413930598572) (lf 103364428267546) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14161207443) (lf 7084324427007554584600) (lf 14161207443) (lf 14161207443)) (node (lf 1466515) (lf 9150593972437638709312) (lf 1466515) (lf 1466515)) (node (lf 16846151899) (lf 8707754990291166740488) (lf 16846151899) (lf 16846151899)) (node (lf 958547) (lf 1044949469739221024) (lf 958547) (lf 958547))) (node (node (lf 981886983952629915) (lf 7084306414808068325404) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33539064438813) (lf 693629112828510216) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010280529) (lf 8117306059743079727116) (lf 70925010280529) (lf 70925010280529)) (node (lf 70926889361469) (lf 12617187388) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1351717) (lf 8264925063722461151272) (lf 1351717) (lf 1351717)) (node (lf 106115490054320) (lf 135803645329440) (lf 106115490054320) (lf 106115490054320)) (node (lf 57731273269289) (lf 693635708623208468) (lf 57731273269289) (lf 57731273269289)) (node (lf 3375385) (lf 8781695110963702595632) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (node (lf 103915460010125) (lf 9150620983040286703660) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916693) (lf 8117233999950018412552) (lf 14295916693) (lf 14295916693)) (node (lf 132507192058031) (lf 8560226083593100328986) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516071190661) (lf 9297969744653746339864) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515699) (lf 9371909869724328706120) (lf 1515699) (lf 1515699)) (node (lf 121510733455517) (lf 8707908112678497615880) (lf 121510733455517) (lf 121510733455517)) (node (lf 1728691) (lf 1062971565098647584) (lf 1728691) (lf 1728691))) (node (node (lf 51129505521685) (lf 9297933718055750565916) (lf 51129505521685) (lf 51129505521685)) (node (lf 139101174472891) (lf 999897532694511624) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504007331) (lf 7305703363693911605260) (lf 15504007331) (lf 15504007331)) (node (lf 70927023726687) (lf 127557308317776) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 99517413499013) (lf 9371810772940340330536) (lf 99517413499013) (lf 99517413499013)) (node (lf 126457260597382) (lf 1112485875990003748) (lf 126457260597382) (lf 126457260597382)) (node (lf 128108608659657) (lf 1044916484389994516) (lf 128108608659657) (lf 128108608659657)) (node (lf 3440943) (lf 999907975236354118) (lf 3440943) (lf 3440943)))) (node (node (node (lf 106507) (lf 1135030259721961483) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 9150611976940543574062) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348821) (lf 1062924286098145288) (lf 53332287348821) (lf 53332287348821)) (node (lf 62129856913489) (lf 12616957984) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671546515) (lf 8265042148516679974936) (lf 10671546515) (lf 10671546515)) (node (lf 4362543157) (lf 9371954913417183887446) (lf 4362543157) (lf 4362543157)) (node (lf 105785658228184424664121374) (lf 693631310576697356) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 991351) (lf 129753378816036) (lf 991351) (lf 991351))) (node (node (lf 121508719730837) (lf 8486529180390187106332) (lf 121508719730837) (lf 121508719730837)) (node (lf 9298023808194401697964) (lf 891811141905858572) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16443580645) (lf 8117459182130410602508) (lf 16443580645) (lf 16443580645)) (node (lf 70927023743073) (lf 130856782774366) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 15503515811) (lf 9150593959243499175976) (lf 15503515811) (lf 15503515811)) (node (lf 13490512009) (lf 2023552) (lf 13490512009) (lf 13490512009)) (node (lf 9150666052578913616040) (lf 8707655917696434176020) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3195211) (lf 1062963868517204048) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204357) (lf 3211615) (lf 1044957166320730200) (lf 1204357)) (node (lf 128105521160357) (lf 8264952087519248678956) (lf 128105521160357) (lf 128105521160357)) (node (lf 7315628109) (lf 1112518864292118608) (lf 7315628109) (lf 7315628109)) (node (lf 139104396091627) (lf 891797393312579610) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5436219405) (lf 6641584554839210524696) (lf 5436219405) (lf 5436219405)) (node (lf 132504104607917) (lf 9298113878533520130106) (lf 132504104607917) (lf 132504104607917)) (node (lf 103972048137830297584074776) (lf 7674638242969750470664) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 132507192074449) (lf 1044938474622779424) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 101165338624136) (lf 8855464059666025971736) (lf 101165338624136) (lf 101165338624136)) (node (lf 1126004373065261234) (lf 9298276031209849946212) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690018385) (lf 76971719786508) (lf 53332690018385) (lf 53332690018385)) (node (lf 17114833147) (lf 103365904662576) (lf 17114833147) (lf 17114833147))) (node (node (lf 2214830105) (lf 6420241649148895789096) (lf 2214830105) (lf 2214830105)) (node (lf 70922862567473) (lf 98417296834592) (lf 70922862567473) (lf 70922862567473)) (node (lf 9076870068535266164902) (lf 8560280119092047478796) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178765) (lf 990888681219489840) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3260781) (lf 8781713150650979549278) (lf 10000375941)) (node (lf 59927477755949) (lf 8265105209906579554348) (lf 59927477755949) (lf 59927477755949)) (node (lf 14430150867) (lf 76974940848136) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574823) (lf 120956614574106) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 83417800140907063963435012) (lf 8264916047727113371672) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916265447589) (lf 8855473088855513284672) (lf 103916265447589) (lf 103916265447589)) (node (lf 9224371956933029675162) (lf 8707800026287440527368) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2007267) (lf 120952453791776) (lf 2007267) (lf 2007267))) (node (node (lf 18143888236565) (lf 8486258964412544385052) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738221977629) (lf 12013600776) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025212113) (lf 738667313292935180) (lf 123710025212113) (lf 123710025212113)) (node (lf 139105067180253) (lf 129754989428796) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88255274414894044227608610) (lf 7084360464600666636328) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15369576581) (lf 135804450734112) (lf 15369576581) (lf 15369576581)) (node (lf 66527500738601) (lf 7305604288900155785236) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244315) (lf 990895278289256508) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (node (lf 846773498580074636) (lf 9372026947921477763116) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16443416725) (lf 6493947543058389352456) (lf 16443416725) (lf 16443416725)) (node (lf 140203773485231) (lf 8781713113267584204826) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6641530511650192507012) (lf 8855274908481676066840) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2023609) (lf 8855473093253559795784) (lf 2023609) (lf 2023609)) (node (lf 139103322218653) (lf 1071931486695702536) (lf 139103322218653) (lf 139103322218653)) (node (lf 8121131093) (lf 1071984262045827104) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537050976269) (lf 9297969746852769595420) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021037) (lf 1062947927477813256) (lf 139100906021037) (lf 139100906021037)) (node (lf 59930162520101) (lf 8191147079233580695564) (lf 59930162520101) (lf 59930162520101)) (node (lf 140203773386943) (lf 14764703832) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8412490009117514285188) (lf 9150485872852442087464) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933703852103) (lf 1062947929356861476) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608430249) (lf 7674584206371291693076) (lf 128108608430249) (lf 128108608430249)) (node (lf 3309885) (lf 8191345269503022563398) (lf 3309885) (lf 3309885)))) (node (node (node (lf 94568470126724) (lf 7084252369413516525592) (lf 94568470126724) (lf 94568470126724)) (node (lf 35737416622125) (lf 9297996781644673400884) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287348809) (lf 7674584199774221926408) (lf 53332287348809) (lf 53332287348809)) (node (lf 62129856716849) (lf 14764703776) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14429642887) (lf 8265096191712208519192) (lf 14429642887) (lf 14429642887)) (node (lf 8120639529) (lf 9372026971011221946454) (lf 8120639529) (lf 8120639529)) (node (lf 123710025195679) (lf 6936669403027247153164) (lf 123710025195679) (lf 123710025195679)) (node (lf 2040055) (lf 792723700276658212) (lf 2040055) (lf 2040055))) (node (node (lf 990895282651873428) (lf 9150620974244193681436) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9298023808193998979228) (lf 98415686647820) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15906676901) (lf 8781541968785162420236) (lf 15906676901) (lf 15906676901)) (node (lf 70926889590881) (lf 15570305128) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 8486285992611741450374) (lf 8855464068462118993960) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399305) (lf 1112511165563125808) (lf 14027399305) (lf 14027399305)) (node (lf 15906726115) (lf 8191246162823429537812) (lf 15906726115) (lf 15906726115)) (node (lf 3211601) (lf 8560280156475442823248) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335443) (lf 3342687) (lf 1062977062656868440) (lf 1335443)) (node (lf 128104984289417) (lf 7084387488397454164012) (lf 128104984289417) (lf 128104984289417)) (node (lf 6376005711) (lf 135805256138840) (lf 6376005711) (lf 6376005711)) (node (lf 139104127639725) (lf 1044919782924877850) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5436219425) (lf 8264898033328603856920) (lf 5436219425) (lf 5436219425)) (node (lf 1080961229026328744) (lf 9298194943326812946490) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6241869851) (lf 8560081958509419560968) (lf 6241869851) (lf 6241869851)) (node (lf 132507057856689) (lf 999907975236206624) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 87421711769747) (lf 9150620972045170425880) (lf 87421711769747) (lf 87421711769747)) (node (lf 1548349) (lf 9298240003512342544486) (lf 1548349) (lf 1548349)) (node (lf 53332689952801) (lf 1062926485121400844) (lf 53332689952801) (lf 53332689952801)) (node (lf 17114816747) (lf 120958090969136) (lf 17114816747) (lf 17114816747))) (node (node (lf 6509830169) (lf 8264916056523206393896) (lf 6509830169) (lf 6509830169)) (node (lf 96718788228421268019740704) (lf 135801497583648) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 66527500755045) (lf 8707863078881247084556) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293453) (lf 1071953475720118320) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1220741) (lf 3211631) (lf 1071986462277091436) (lf 1220741)) (node (lf 59926403915789) (lf 8855446056262632734764) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 8117197971152999383048) (lf 14430134419) (lf 14430134419)) (node (lf 110621361578709332567834702) (lf 10335813658) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 99516071190675) (lf 9297933715856727310360) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996881045) (lf 9372026958916594040896) (lf 103915996881045) (lf 103915996881045)) (node (lf 105181121531399715726983196) (lf 1062924286098604040) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2023651) (lf 130849266401312) (lf 2023651) (lf 2023651))) (node (node (lf 15944730714125) (lf 6862963500321660567580) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311901) (lf 846775145363636232) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101313232) (lf 114358605185036) (lf 15101313232) (lf 15101313232)) (node (lf 139104127525053) (lf 13288276038) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 125905424130211) (lf 9297996775047603634216) (lf 125905424130211) (lf 125905424130211)) (node (lf 125358554284164) (lf 135805256138784) (lf 125358554284164) (lf 125358554284164)) (node (lf 62129453998121) (lf 9932374036) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326241) (lf 8781641074365243818044) (lf 3326241) (lf 3326241)))) (node (node (node (lf 92919001325703) (lf 3187075) (lf 92919001325703) (lf 92919001325703)) (node (lf 1062952877763625100) (lf 9297996778346138517550) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 52232641372183) (lf 8117261021547782684680) (lf 52232641372183) (lf 52232641372183)) (node (lf 1144046262788341934) (lf 891802890870751264) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7822230220957683957892) (lf 7896071238244798824472) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564839) (lf 9372062992111659581512) (lf 1564839) (lf 1564839)) (node (lf 1135030266232520860) (lf 6493920523659648335884) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16712114389) (lf 130850474541088) (lf 16712114389) (lf 16712114389))) (node (node (lf 86322065875085) (lf 8265006121918684200988) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557073053) (lf 135798813884424) (lf 106115557073053) (lf 106115557073053)) (node (lf 15638241507) (lf 792710508821479436) (lf 15638241507) (lf 15638241507)) (node (lf 1148553160883421374) (lf 1048664) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 3154452519) (lf 8855392010868080934952) (lf 3154452519) (lf 3154452519)) (node (lf 48933166964745) (lf 12617932860) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835899561) (lf 114359142055956) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522881) (lf 8707863110767084290118) (lf 3522881) (lf 3522881)))) (node (node (node (lf 94568470126724) (lf 8264843990133075312664) (lf 94568470126724) (lf 94568470126724)) (node (lf 35737416605737) (lf 9298122882434240004148) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106505241) (lf 96766150443016) (lf 48934106505241) (lf 48934106505241)) (node (lf 70926084186193) (lf 15972810784) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 18143619751945) (lf 8486466127796380549144) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416622745) (lf 9371981940512506298464) (lf 12416622745) (lf 12416622745)) (node (lf 122610245099679) (lf 8117261023746805940236) (lf 122610245099679) (lf 122610245099679)) (node (lf 2039929) (lf 7305757420083579682852) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 9298275991627431346204) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 999897532962947084) (lf 12953575611) (lf 12953575611)) (node (lf 57731273252903) (lf 8191291194421656813580) (lf 57731273252903) (lf 57731273252903)) (node (lf 70926889394241) (lf 891809489148756016) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 57727112224777) (lf 8855473075661373751336) (lf 57727112224777) (lf 57727112224777)) (node (lf 647245) (lf 891816092325429308) (lf 647245) (lf 647245)) (node (lf 1126030764565946594) (lf 8560226080294565445652) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3342673) (lf 8560289163674697580624) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 286725) (lf 3178845) (lf 1044949471350030416) (lf 286725)) (node (lf 128104447402149) (lf 9298239969427482083368) (lf 128104447402149) (lf 128104447402149)) (node (lf 876635) (lf 1044943977214443590) (lf 876635) (lf 876635)) (node (lf 110016824881924623630630988) (lf 81372451110932) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1425566) (lf 9297861658262689251352) (lf 1425566) (lf 1425566)) (node (lf 106114751783085) (lf 9150620987438333214772) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426865689) (lf 120955406614536) (lf 66526426865689) (lf 66526426865689)) (node (lf 62129454063665) (lf 990888681219162144) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84628054252200188107210772) (lf 8412724187497681911832) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416524441) (lf 9372063005305799114848) (lf 12416524441) (lf 12416524441)) (node (lf 1144037465621479582) (lf 693631317019148300) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 113643491687329514818043960) (lf 936838888352776228) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 122608365592731) (lf 7084360459103108497438) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325087) (lf 1112518859728715788) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777063) (lf 990868890010189836) (lf 131407277777063) (lf 131407277777063)) (node (lf 116061638501487749844697152) (lf 8781541988576371720240) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 1409392645) (lf 3178857) (lf 130850474541144) (lf 1409392645)) (node (lf 8560118009301034123400) (lf 9298023798844391161900) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1712209) (lf 1044957171353976926) (lf 1712209) (lf 1712209)) (node (lf 1135039063399416036) (lf 7674584209669826576410) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10403094675) (lf 9297915701458217795608) (lf 10403094675) (lf 10403094675)) (node (lf 1482931) (lf 8855401031261475225664) (lf 1482931) (lf 1482931)) (node (lf 16846135515) (lf 8560136001704948105224) (lf 16846135515) (lf 16846135515)) (node (lf 8892402629997261095088) (lf 114355115524128) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 102815008776339) (lf 9298275989428408090648) (lf 102815008776339) (lf 102815008776339)) (node (lf 33539064504365) (lf 9372081032898448162936) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010313297) (lf 7305649320498383061004) (lf 70925010313297) (lf 70925010313297)) (node (lf 2072701) (lf 11812208688) (lf 2072701) (lf 2072701))) (node (node (lf 15235063971) (lf 9297933724652820332584) (lf 15235063971) (lf 15235063971)) (node (lf 106115624304824) (lf 114354578415648) (lf 106115624304824) (lf 106115624304824)) (node (lf 62129454243881) (lf 8781713105571002810380) (lf 62129454243881) (lf 62129454243881)) (node (lf 3277077) (lf 8707863098672456384560) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134560903) (lf 3375473) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511117) (lf 9298185928430976794668) (lf 103915728511117) (lf 103915728511117)) (node (lf 51133264076821) (lf 6493920521460625080328) (lf 51133264076821) (lf 51133264076821)) (node (lf 140203907735787) (lf 8117414153830718210074) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 86321931657349) (lf 8264952076524132401176) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857884217955877012) (lf 8486466154184659615816) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 139103322218715) (lf 990866693402886152) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056371) (lf 1071977664975962144) (lf 2056371) (lf 2056371))) (node (node (lf 51131384569883) (lf 8412490002516081475612) (lf 51131384569883) (lf 51131384569883)) (node (lf 95509714830349899919622172) (lf 135798813556744) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15772459235) (lf 129751768203276) (lf 15772459235) (lf 15772459235)) (node (lf 9335178535360133824700) (lf 13959364688) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125905692598437) (lf 8855301938875533361192) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 12013535264) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205353373736) (lf 81369766297620) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3326245) (lf 8781587036667273412678) (lf 3326245) (lf 3326245)))) (node (node (node (lf 900803497552822404) (lf 1080947480969371672) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12819243183) (lf 9298167915131978907694) (lf 12819243183) (lf 12819243183)) (node (lf 1108003719927611542) (lf 936823494652723208) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 62129856946257) (lf 1071946878649925664) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671562903) (lf 9298023787849274884120) (lf 10671562903) (lf 10671562903)) (node (lf 2023575) (lf 8486511197877514797142) (lf 2023575) (lf 2023575)) (node (lf 69825498701911) (lf 8117234002149041668108) (lf 69825498701911) (lf 69825498701911)) (node (lf 16443547861) (lf 11006574628) (lf 16443547861) (lf 16443547861))) (node (node (lf 121508719730843) (lf 9150593952646429409308) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905971869) (lf 12013633548) (lf 139100905971869) (lf 139100905971869)) (node (lf 134706081112293) (lf 8781496932788888633356) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023808625) (lf 14764998748) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 11342766215) (lf 9150548923247225389096) (lf 11342766215) (lf 11342766215)) (node (lf 57730333745161) (lf 15973376110) (lf 57730333745161) (lf 57730333745161)) (node (lf 9150666052579048063144) (lf 792714904183635988) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260743) (lf 990906273405534288) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286739) (lf 3293533) (lf 1044956066809086040) (lf 286739)) (node (lf 97318121808009) (lf 9372080988917983051816) (lf 97318121808009) (lf 97318121808009)) (node (lf 6241787981) (lf 135802974634054) (lf 6241787981) (lf 6241787981)) (node (lf 110016824868412175078228012) (lf 1071938083765469204) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5435924489) (lf 9297870665461944008728) (lf 5435924489) (lf 5435924489)) (node (lf 132504104607919) (lf 8265006138411358617658) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526426767385) (lf 130851011411976) (lf 66526426767385) (lf 66526426767385)) (node (lf 132507192107241) (lf 1071953475719790624) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 84122707067016) (lf 9298167903037351002136) (lf 84122707067016) (lf 84122707067016)) (node (lf 1531963) (lf 9150666049822886068324) (lf 1531963) (lf 1531963)) (node (lf 53332690051153) (lf 846753699786391564) (lf 53332690051153) (lf 53332690051153)) (node (lf 1121531563521933496) (lf 999889283538681892) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2214846489) (lf 9298167906335885885470) (lf 2214846489) (lf 2214846489)) (node (lf 17114325151) (lf 135799082319884) (lf 17114325151) (lf 17114325151)) (node (lf 9076870068535266394310) (lf 1071933684510818316) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211529) (lf 8560226095687728234544) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3178861) (lf 1044956068419797084) (lf 10000343173)) (node (lf 26941055082509) (lf 7896161321232462676012) (lf 26941055082509) (lf 26941055082509)) (node (lf 15034097864) (lf 129754385612908) (lf 15034097864) (lf 15034097864)) (node (lf 1135039063399366828) (lf 108861986488346) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 14161240211) (lf 7379472332187444281368) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 9298167925027583557696) (lf 1482805) (lf 1482805)) (node (lf 14967070875) (lf 8781541966586139164680) (lf 14967070875) (lf 14967070875)) (node (lf 111830139851395718072385586) (lf 1062963868517138464) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 981886983818403986) (lf 7379454319987958022172) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723570860077) (lf 806229004821676040) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332287299617) (lf 8191093036038052151308) (lf 53332287299617) (lf 53332287299617)) (node (lf 68727329366109) (lf 120958896275516) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 29140078370853) (lf 8412499016312405999656) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 12013207584) (lf 581699) (lf 581699)) (node (lf 66528037642341) (lf 84672327663636) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522841) (lf 8781713125362212110384) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1368199) (lf 3539313) (lf 1368199) (lf 1368199)) (node (lf 130304812884133) (lf 9371981911925203976236) (lf 130304812884133) (lf 130304812884133)) (node (lf 16443482325) (lf 8707529810309797806088) (lf 16443482325) (lf 16443482325)) (node (lf 140203907735727) (lf 8781587012478017601562) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117108257235077) (lf 9371756720948718764056) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564857) (lf 9150593976835685220424) (lf 1564857) (lf 1564857)) (node (lf 139103053766813) (lf 8781695088973470040072) (lf 139103053766813) (lf 139103053766813)) (node (lf 9224480056518695862450) (lf 1071978764487606304) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537319477261) (lf 6862999529118679597084) (lf 33537319477261) (lf 33537319477261)) (node (lf 103916399665309) (lf 1112511162878771208) (lf 103916399665309) (lf 103916399665309)) (node (lf 15772442787) (lf 7674638245168773726220) (lf 15772442787) (lf 15772442787)) (node (lf 70927023595583) (lf 129756331606096) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 125906229502117) (lf 8412616109902717845544) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575462789254) (lf 891811143516471332) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 128108608659625) (lf 1062930883167911956) (lf 128108608659625) (lf 128108608659625)) (node (lf 3522869) (lf 1062958370959065158) (lf 3522869) (lf 3522869)))) (node (node (node (lf 221195) (lf 1144037459110920203) (lf 221195) (lf 221195)) (node (lf 1071961176731410598) (lf 9371972905825460846638) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 48934106603593) (lf 74775380885512) (lf 48934106603593) (lf 48934106603593)) (node (lf 62129856913457) (lf 13288128544) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14429642899) (lf 9150485864056349065240) (lf 14429642899) (lf 14429642899)) (node (lf 8120639541) (lf 8855473100950141190230) (lf 8120639541) (lf 8120639541)) (node (lf 105785658228184424395685918) (lf 6051225687487578062860) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 1040503) (lf 130852890460196) (lf 1040503) (lf 1040503))) (node (node (lf 121508719730829) (lf 8855464061865049227292) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298023808194401697948) (lf 1112497969007476748) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15638241445) (lf 8191246158425383026700) (lf 15638241445) (lf 15638241445)) (node (lf 70927023743041) (lf 14899216478) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 11745419399) (lf 9298167911833444024360) (lf 11745419399) (lf 11745419399)) (node (lf 128107132035271) (lf 1112497971423395888) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 8781442893991406600212) (lf 1925227) (lf 1925227)) (node (lf 3244363) (lf 1071971067906162768) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335429) (lf 3244383) (lf 1062971565098647640) (lf 1335429)) (node (lf 128104447385737) (lf 9150395803058917769260) (lf 128104447385737) (lf 128104447385737)) (node (lf 6241755149) (lf 1112519963803762768) (lf 6241755149) (lf 6241755149)) (node (lf 132507057873069) (lf 936833390257373210) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3288604681) (lf 7084306412609045069848) (lf 3288604681) (lf 3288604681)) (node (lf 132504104607913) (lf 9298167921729048674362) (lf 132504104607913) (lf 132504104607913)) (node (lf 103972048137830297449857048) (lf 792708307113869320) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 132507192074417) (lf 936857579513495584) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1269787) (lf 9150611964845915668504) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 9372063007504822370404) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010329689) (lf 990868890009731084) (lf 70925010329689) (lf 70925010329689)) (node (lf 16980599019) (lf 108863462883376) (lf 16980599019) (lf 16980599019))) (node (node (lf 4362346525) (lf 6641602578033813061672) (lf 4362346525) (lf 4362346525)) (node (lf 70922862567457) (lf 1466400) (lf 70922862567457) (lf 70922862567457)) (node (lf 9076870067985174806694) (lf 8781641047976964751372) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195149) (lf 999895880608448560) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074117765) (lf 3309933) (lf 8781713156148537688168) (lf 11074117765)) (node (lf 59926672416781) (lf 9150548925446248644652) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698586323) (lf 6493884492663606050824) (lf 14698586323) (lf 14698586323)) (node (lf 62129856897071) (lf 127553684439066) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 83418980732527781374738436) (lf 8412490000317058220056) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916265447573) (lf 9150620994035402981440) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810525) (lf 8781587002582412951560) (lf 1810525) (lf 1810525)) (node (lf 2007251) (lf 122052099637280) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236557) (lf 8855193845887406506012) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723839311925) (lf 16577003528) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709958095056) (lf 96766418878476) (lf 123709958095056) (lf 123709958095056)) (node (lf 139105067180221) (lf 130854501072956) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88255274378863047984037892) (lf 9297969753449839362088) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15302557896) (lf 122057803939872) (lf 15302557896) (lf 15302557896)) (node (lf 57731139051561) (lf 7674539170375017906196) (lf 57731139051561) (lf 57731139051561)) (node (lf 3277083) (lf 1044938474623008828) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 1062952877965025444) (lf 9298276000423524368428) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1098999269653364884) (lf 6936669400828223897608) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1144046262788374758) (lf 11006148640) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7822122132367603810436) (lf 9297996766251510611992) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564851) (lf 9150620998433449492552) (lf 1564851) (lf 1564851)) (node (lf 139103053717661) (lf 5682263784414951669772) (lf 139103053717661) (lf 139103053717661)) (node (lf 7852564533) (lf 127551939608608) (lf 7852564533) (lf 7852564533))) (node (node (lf 51129237020685) (lf 7084387479601361141788) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021021) (lf 1071955126732570632) (lf 139100906021021) (lf 139100906021021)) (node (lf 59930430971941) (lf 8560081960708442816524) (lf 59930430971941) (lf 59930430971941)) (node (lf 1148555360443678942) (lf 15570108504) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8412526037914533249156) (lf 9298059825442386935848) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874311) (lf 98417297588260) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803301) (lf 738671711339446292) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326269) (lf 8560280150977884684358) (lf 3326269) (lf 3326269)))) (node (node (node (lf 10470137988) (lf 7379400274593406222360) (lf 10470137988) (lf 10470137988)) (node (lf 4362477615) (lf 8265006135112823734324) (lf 4362477615) (lf 4362477615)) (node (lf 66526963769431) (lf 738665111585325064) (lf 66526963769431) (lf 66526963769431)) (node (lf 70926084186217) (lf 14898937888) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7895918115861830975622) (lf 9150539907251877609496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639513) (lf 9150612004428334268512) (lf 8120639513) (lf 8120639513)) (node (lf 140202833862871) (lf 7305604284502109274124) (lf 140202833862871) (lf 140202833862871)) (node (lf 2089207) (lf 8117360116132747804708) (lf 2089207) (lf 2089207))) (node (node (lf 990895282651873420) (lf 9150666010240467468316) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592303) (lf 135799081992204) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 891789700623810572) (lf 16443547813) (lf 16443547813)) (node (lf 70926889590849) (lf 130857722298476) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1384489) (lf 9150611973642008690728) (lf 1384489) (lf 1384489)) (node (lf 15638012041) (lf 1112516663121346608) (lf 15638012041) (lf 15638012041)) (node (lf 16846266603) (lf 8781541973183208931348) (lf 16846266603) (lf 16846266603)) (node (lf 3244369) (lf 8707854109065387671632) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 89070240841860) (lf 3514795) (lf 1071984262045827160) (lf 89070240841860)) (node (lf 6789194545579406164104) (lf 9297996777246626889772) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7449747535) (lf 135805524607064) (lf 7449747535) (lf 7449747535)) (node (lf 139104396091621) (lf 1071941381091754010) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1204243) (lf 8412471985918548705304) (lf 1204243) (lf 1204243)) (node (lf 1080969475564880044) (lf 9298239979323086733370) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6376087579) (lf 8781442887394336833544) (lf 6376087579) (lf 6376087579)) (node (lf 132507057660081) (lf 1044943972181000224) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 102815008792731) (lf 9298194924635115274264) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738222026805) (lf 9372026979807314968678) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010329633) (lf 1071933684510359564) (lf 70925010329633) (lf 70925010329633)) (node (lf 17114816731) (lf 122057602613296) (lf 17114816731) (lf 17114816731))) (node (node (lf 53330676293657) (lf 8412490009113151242280) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691421873) (lf 103366105989152) (lf 106115691421873) (lf 106115691421873)) (node (lf 57731273498697) (lf 8781650055176219508748) (lf 57731273498697) (lf 57731273498697)) (node (lf 3326221) (lf 8191345257408394657840) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1351813) (lf 3244399) (lf 1351813) (lf 1351813)) (node (lf 59927477723149) (lf 9150593961442522431532) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698569875) (lf 8190984947447971807240) (lf 14698569875) (lf 14698569875)) (node (lf 110620845065368920025317422) (lf 7674638252865355120666) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117108257235091) (lf 9371720692151699734552) (lf 117108257235091) (lf 117108257235091)) (node (lf 6936804533563976614036) (lf 9298276011418640646208) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 105181121531399715726917660) (lf 1071931485487562760) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2023635) (lf 8590655520) (lf 2023635) (lf 2023635))) (node (node (lf 33537051025429) (lf 7084324429206577840156) (lf 33537051025429) (lf 33537051025429)) (node (lf 33538661785629) (lf 891811141637423112) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101296848) (lf 9395961868) (lf 15101296848) (lf 15101296848)) (node (lf 1139548161054703836) (lf 120959567364166) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 99517413499043) (lf 7822284270745919422504) (lf 99517413499043) (lf 99517413499043)) (node (lf 15302557828) (lf 129754385448992) (lf 15302557828) (lf 15302557828)) (node (lf 66527500509225) (lf 792714901499150356) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178789) (lf 8117504250012521594950) (lf 3178789) (lf 3178789)))) (node (node (node (lf 92919001325701) (lf 3219847) (lf 92919001325701) (lf 92919001325701)) (node (lf 8707709976289488437388) (lf 8265006131814288850990) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103367511432038939215151126) (lf 8707556831907562078216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144045712696983726) (lf 936838887815544864) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7822230220957885309060) (lf 8265006119719660945432) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564823) (lf 8265105231896812109908) (lf 1564823) (lf 1564823)) (node (lf 1135028616763703452) (lf 6936642381429482881036) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16712114357) (lf 96768029491236) (lf 16712114357) (lf 16712114357))) (node (node (lf 103914386186389) (lf 8855301932278463594524) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472877) (lf 806229005090111500) (lf 139101174472877) (lf 139101174472877)) (node (lf 128108474425509) (lf 7305757406889440149516) (lf 128108474425509) (lf 128108474425509)) (node (lf 70927023841401) (lf 122060555403356) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 6912548903) (lf 9150539916047970631720) (lf 6912548903) (lf 6912548903)) (node (lf 57729259986953) (lf 13289021510) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474212521) (lf 9932832788) (lf 128108474212521) (lf 128108474212521)) (node (lf 3547567) (lf 8781650087062056714310) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11745353863) (lf 8412417942723020161048) (lf 11745353863) (lf 11745353863)) (node (lf 4362477609) (lf 8486511179185817124916) (lf 4362477609) (lf 4362477609)) (node (lf 66526426882073) (lf 103363220307976) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926084186161) (lf 1048608) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 48930482233365) (lf 8855401009271242670104) (lf 48930482233365) (lf 48930482233365)) (node (lf 16711622837) (lf 9150666047623862812768) (lf 16711622837) (lf 16711622837)) (node (lf 140202699612319) (lf 8191048000041778364428) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926621024345) (lf 8117414159328276348964) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 52229017165851) (lf 9372062967922403770396) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953575599) (lf 1112511163147206668) (lf 12953575599) (lf 12953575599)) (node (lf 108203214782563847118798886) (lf 8560226075896518934540) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 70926621089889) (lf 8117459201921619902512) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 57727649128457) (lf 9150620980841263448104) (lf 57727649128457) (lf 57727649128457)) (node (lf 745549) (lf 1044938479656304700) (lf 745549) (lf 745549)) (node (lf 1941613) (lf 8707800032884510294036) (lf 1941613) (lf 1941613)) (node (lf 3359063) (lf 8781650092559614853200) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 155655) (lf 3195229) (lf 8781713142954398154832) (lf 155655)) (node (lf 97318121824393) (lf 9372026945722454507560) (lf 97318121824393) (lf 97318121824393)) (node (lf 99740291233317385855844362) (lf 1062958375723958342) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 110016824881924623630630956) (lf 8560280123490093989908) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11678236806) (lf 9371648634557661675544) (lf 11678236806) (lf 11678236806)) (node (lf 132503030849709) (lf 9298239976024551850036) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769417) (lf 122054918258696) (lf 66526963769417) (lf 66526963769417)) (node (lf 70926083956785) (lf 999895880608120864) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 84122774184073) (lf 8486511163792654336024) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622825) (lf 9372081019704308629600) (lf 16711622825) (lf 16711622825)) (node (lf 1144036915530088606) (lf 738667307118886924) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 136905708437736) (lf 8191291207615796346916) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14966579351) (lf 7084387480700872769566) (lf 14966579351) (lf 14966579351)) (node (lf 17114325179) (lf 1071955127001006092) (lf 17114325179) (lf 17114325179)) (node (lf 128108608413863) (lf 999876089399148556) (lf 128108608413863) (lf 128108608413863)) (node (lf 3318163) (lf 936845485422542896) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3211625) (lf 8560289170271767347292) (lf 2483134469)) (node (lf 8560118009301034107016) (lf 9371810775139363586092) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 101553901350691461298487368) (lf 1062977067421630568) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1080994218402152620) (lf 738675009874329626) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14161191059) (lf 9371702677753190219800) (lf 14161191059) (lf 14161191059)) (node (lf 1532083) (lf 8486511185782886891584) (lf 1532083) (lf 1532083)) (node (lf 14832853147) (lf 8117459179931387346952) (lf 14832853147) (lf 14832853147)) (node (lf 1085498367650955440) (lf 990906273405468704) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 120409073901723) (lf 9372080980121890029592) (lf 120409073901723) (lf 120409073901723)) (node (lf 33539064504349) (lf 806221308240166920) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555735073) (lf 7674584201973245181964) (lf 53332555735073) (lf 53332555735073)) (node (lf 70926889492573) (lf 108864268189756) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 15235080355) (lf 9371720700947792756776) (lf 15235080355) (lf 15235080355)) (node (lf 106115624304816) (lf 114361222430752) (lf 106115624304816) (lf 106115624304816)) (node (lf 66527500755017) (lf 1062926486464200716) (lf 66527500755017) (lf 66527500755017)) (node (lf 3293461) (lf 8781650074967428808752) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208302727) (lf 3441009) (lf 11208302727) (lf 11208302727)) (node (lf 130304812916909) (lf 9371972904725949218860) (lf 130304812916909) (lf 130304812916909)) (node (lf 14832804051) (lf 7674512142180183867400) (lf 14832804051) (lf 14832804051)) (node (lf 132507192090799) (lf 8560136011600552755226) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339658901) (lf 8412526029114077249560) (lf 99516339658901) (lf 99516339658901)) (node (lf 466983) (lf 8855401035659521736776) (lf 466983) (lf 466983)) (node (lf 123709890977949) (lf 8560289124092278980616) (lf 123709890977949) (lf 123709890977949)) (node (lf 1859795) (lf 120954869743648) (lf 1859795) (lf 1859795))) (node (node (lf 18143888187405) (lf 8855211860285916020764) (lf 18143888187405) (lf 18143888187405)) (node (lf 95509714830349899516968988) (lf 990890333439754248) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15369789603) (lf 130851279847436) (lf 15369789603) (lf 15369789603)) (node (lf 1139544861982818492) (lf 120960238452816) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 125906229469349) (lf 9150449844055423057960) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044231) (lf 16576938016) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789404901) (lf 990873288056242196) (lf 132506789404901) (lf 132506789404901)) (node (lf 3457321) (lf 936857582734803014) (lf 3457321) (lf 3457321)))) (node (node (node (lf 900812293645844612) (lf 1008892084880957468) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16040468655) (lf 9371954891426951331886) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568553853078) (lf 74772696530952) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 62129856946225) (lf 90168543707168) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10268893319) (lf 9371810764144247308312) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361316282518) (lf 9150593984532266614870) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424664186958) (lf 8559955859918876213260) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16443547829) (lf 120957285662756) (lf 16443547829) (lf 16443547829))) (node (node (lf 103914386137229) (lf 9298167905236374257692) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100905906333) (lf 16577036300) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906709733) (lf 7674737324360576057356) (lf 15906709733) (lf 15906709733)) (node (lf 70927023808609) (lf 127558247841886) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 15503532199) (lf 8412724196293774934056) (lf 15503532199) (lf 15503532199)) (node (lf 14027399367) (lf 16577839214) (lf 14027399367) (lf 14027399367)) (node (lf 9150634525732254580904) (lf 8191147083631627206676) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3293511) (lf 999913472794493008) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548883) (lf 3342685) (lf 1071977664975962200) (lf 548883)) (node (lf 128104984289445) (lf 6862999537914772619308) (lf 128104984289445) (lf 128104984289445)) (node (lf 7315529805) (lf 1044949474772582480) (lf 7315529805) (lf 7315529805)) (node (lf 110016824881924623227781164) (lf 10335027226) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 3288604685) (lf 6346436649659320827928) (lf 3288604685) (lf 3288604685)) (node (lf 106114751766697) (lf 8855301948771138011194) (lf 106114751766697) (lf 106114751766697)) (node (lf 103972048137830297584173128) (lf 9127854088) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 132507192107217) (lf 891816085010481184) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 101165338640532) (lf 9371954879332323426328) (lf 101165338640532) (lf 101165338640532)) (node (lf 138001394393243) (lf 9298240002412830916708) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010329693) (lf 891789696731185164) (lf 70925010329693) (lf 70925010329693)) (node (lf 136905708339384) (lf 999889285820432420) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 4362346527) (lf 9298185920734395400222) (lf 4362346527) (lf 4362346527)) (node (lf 1581121) (lf 98416223059988) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266394278) (lf 76974404599820) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227913) (lf 8707800048277673082928) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3195245) (lf 1071977666184069212) (lf 11074084997)) (node (lf 59926672416805) (lf 8265096202707324796972) (lf 59926672416805) (lf 59926672416805)) (node (lf 16107839688) (lf 630578716770140168) (lf 16107839688) (lf 16107839688)) (node (lf 1957999) (lf 114359544709146) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 7822194189957278826520) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 9371954901322555981888) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569883) (lf 8191291192222633558024) (lf 14698569883) (lf 14698569883)) (node (lf 2023669) (lf 1071971067906097184) (lf 2023669) (lf 2023669))) (node (node (lf 981886983952621714) (lf 8264898035527627112476) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570860061) (lf 98415417753608) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010280481) (lf 8560027917512914272268) (lf 70925010280481) (lf 70925010280481)) (node (lf 68727329366077) (lf 122058407919676) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 55528357437477) (lf 8855220874082240544808) (lf 55528357437477) (lf 55528357437477)) (node (lf 15369674953) (lf 16576610336) (lf 15369674953) (lf 15369674953)) (node (lf 62129454227497) (lf 6493947549655459119124) (lf 62129454227497) (lf 62129454227497)) (node (lf 3162395) (lf 8117459208518689669180) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1630343) (lf 3506547) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 9150666019036560490540) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832803989) (lf 8781316786604770230280) (lf 14832803989) (lf 14832803989)) (node (lf 140203773485287) (lf 8560280126788628873242) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 117110136316053) (lf 7084387477402337886232) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515687) (lf 8486529204579442917448) (lf 1515687) (lf 1515687)) (node (lf 139103322218709) (lf 1044909888931430408) (lf 139103322218709) (lf 139103322218709)) (node (lf 2007157) (lf 122054381387808) (lf 2007157) (lf 2007157))) (node (node (lf 51129505521677) (lf 7084360458003596869660) (lf 51129505521677) (lf 51129505521677)) (node (lf 139100906021045) (lf 1044933528968298504) (lf 139100906021045) (lf 139100906021045)) (node (lf 1053968771944571042) (lf 792710506137124876) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 140204578824415) (lf 130855843250256) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6641602578041397330052) (lf 8486403086197690269736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 126458200121478) (lf 936847139790258212) (lf 126458200121478) (lf 126458200121478)) (node (lf 132506789404841) (lf 1071938082556870676) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424567) (lf 1071965570348023878) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1155085) (lf 1144037459110920259) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 7084387492795500675124) (lf 1450033) (lf 1450033)) (node (lf 66526426882133) (lf 90169080578056) (lf 66526426882133) (lf 66526426882133)) (node (lf 70926084202577) (lf 13959299104) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10671546503) (lf 9371846792941266337816) (lf 10671546503) (lf 10671546503)) (node (lf 4362543129) (lf 9150621006130030886998) (lf 4362543129) (lf 4362543129)) (node (lf 123710025195735) (lf 84671790792716) (lf 123710025195735) (lf 123710025195735)) (node (lf 974951) (lf 11006902308) (lf 974951) (lf 974951))) (node (node (lf 846763051944411276) (lf 9150611967044938924060) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9298023808194401632412) (lf 936847138179645452) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16443613413) (lf 8560181039900245147660) (lf 16443613413) (lf 16443613413)) (node (lf 70927023611969) (lf 129757942218856) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 15503581351) (lf 9371954888128416448552) (lf 15503581351) (lf 15503581351)) (node (lf 128106595147913) (lf 1112503468981616688) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 846758099712180244) (lf 7449976939) (lf 7449976939)) (node (lf 3260747) (lf 114357799944272) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204359) (lf 3277151) (lf 1071978764487606360) (lf 1204359)) (node (lf 101716705222793) (lf 9297969755648862617644) (lf 101716705222793) (lf 101716705222793)) (node (lf 7315496973) (lf 114361222824016) (lf 7315496973) (lf 7315496973)) (node (lf 139104127639781) (lf 84668301180954) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 5436088329) (lf 7822176175558769311768) (lf 5436088329) (lf 5436088329)) (node (lf 864788446912544936) (lf 9298185936127558189114) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1794139) (lf 8117360100739585015816) (lf 1794139) (lf 1794139)) (node (lf 132507191877809) (lf 108857557303328) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 85232590831888008332066826) (lf 9298185917435860516888) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1126003273486450842) (lf 9372081021903331885156) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690018337) (lf 999876089398689804) (lf 53332690018337) (lf 53332690018337)) (node (lf 16980599003) (lf 114361021104176) (lf 16980599003) (lf 16980599003))) (node (node (lf 6509830173) (lf 7084324435803647606824) (lf 6509830173) (lf 6509830173)) (node (lf 70922862469153) (lf 2023456) (lf 70922862469153) (lf 70922862469153)) (node (lf 1908841) (lf 990868892426141708) (lf 1908841) (lf 1908841)) (node (lf 3244301) (lf 1044931877553242160) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1155205) (lf 3342701) (lf 1062977063999078504) (lf 1155205)) (node (lf 33538124849165) (lf 8412724198492798189612) (lf 33538124849165) (lf 33538124849165)) (node (lf 14295916691) (lf 7305541231908302716936) (lf 14295916691) (lf 14295916691)) (node (lf 69826572574767) (lf 129752707727386) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 83418980840616371454885892) (lf 8855211858086892765208) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101716973625493) (lf 9150666030031676768320) (lf 101716973625493) (lf 101716973625493)) (node (lf 105181121531399715726983244) (lf 999873890375893000) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2007219) (lf 127550328864800) (lf 2007219) (lf 2007219))) (node (node (lf 33537319477275) (lf 9150341751067296202780) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738221912093) (lf 806241099449761800) (lf 35738221912093) (lf 35738221912093)) (node (lf 15101313244) (lf 103363488743436) (lf 15101313244) (lf 15101313244)) (node (lf 139104664527069) (lf 12617515068) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88255274414894044227608580) (lf 7084387486198430908456) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14228717700) (lf 135804584968224) (lf 14228717700) (lf 14228717700)) (node (lf 66528037642313) (lf 693635712381304852) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326235) (lf 1071960072789884988) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2751668233) (lf 3473785) (lf 2751668233) (lf 2751668233)) (node (lf 1062946280693858444) (lf 9372062976718496792620) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 7674539163777948139528) (lf 1761367) (lf 1761367)) (node (lf 1080995317913796782) (lf 792723697592205344) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7822230220957885309074) (lf 9371783742546483036184) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466535) (lf 9150666034429723279432) (lf 1466535) (lf 1466535)) (node (lf 1135030266232520916) (lf 666609712812425228) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980582645) (lf 1071986461069115424) (lf 16980582645) (lf 16980582645))) (node (node (lf 51131384569877) (lf 9297996768450533867548) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557138605) (lf 1112519958971924488) (lf 106115557138605) (lf 106115557138605)) (node (lf 13134604255219359170596) (lf 8707655913298387664908) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 1148555360443678910) (lf 15838576728) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 8412526040113556504708) (lf 7896161319033439420456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 12013928496) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789388489) (lf 96766955749396) (lf 132506789388489) (lf 132506789388489)) (node (lf 3350935) (lf 8781641079862801956934) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11543879812) (lf 7822122132363240767512) (lf 11543879812) (lf 11543879812)) (node (lf 62126769446959) (lf 8855301945472603127860) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287348761) (lf 8117306057544056471560) (lf 53332287348761) (lf 53332287348761)) (node (lf 62129722695761) (lf 15570108448) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1253401) (lf 9298113859841822457880) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 9150621011627589025888) (lf 12953526453) (lf 12953526453)) (node (lf 123710025162911) (lf 7674539165976971395084) (lf 123710025162911) (lf 123710025162911)) (node (lf 2023655) (lf 8191147092427720228900) (lf 2023655) (lf 2023655))) (node (node (lf 8117414155484147122316) (lf 9298239962830412316700) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523358271) (lf 990890333708189708) (lf 8523358271) (lf 8523358271)) (node (lf 9003074085041039229092) (lf 936825694213242892) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70926889525345) (lf 15838740588) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 26940786647049) (lf 9298185926231953539112) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035209) (lf 1112518862144634928) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943843) (lf 936830092259754004) (lf 16040943843) (lf 16040943843)) (node (lf 3260753) (lf 8781641085360360095824) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 872488965) (lf 3375461) (lf 127551939608664) (lf 872488965)) (node (lf 8560118009301034123428) (lf 8486367059599694495788) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6375989319) (lf 130849266401331) (lf 6375989319) (lf 6375989319)) (node (lf 132507057823917) (lf 90170288537626) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1812111379) (lf 8486258962213521129496) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475564880040) (lf 9298276008120105762874) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 104576584825608357357961242) (lf 7305757404690416893960) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 132506789224625) (lf 1062958370958917664) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 120407194837147) (lf 9150666008041444212760) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738222026797) (lf 9298276037806919712880) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555800657) (lf 76974404141068) (lf 53332555800657) (lf 53332555800657)) (node (lf 17114816699) (lf 127555160834096) (lf 17114816699) (lf 17114816699))) (node (node (lf 6510092321) (lf 8486276985408123666472) (lf 6510092321) (lf 6510092321)) (node (lf 106115557171377) (lf 135802302988320) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731273498665) (lf 8707908114877520871436) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178773) (lf 8560280138883256778800) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 103915728511141) (lf 9371954890327439704108) (lf 103915728511141) (lf 103915728511141)) (node (lf 981902380739747986) (lf 8559919828922833928200) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 110621361578709332567638062) (lf 8117360110635189665818) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 99516339626131) (lf 8264925054926368129048) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 9372062987713613070400) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 105181121517887267174711324) (lf 74775381344264) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2023603) (lf 999920069864292384) (lf 2023603) (lf 2023603))) (node (node (lf 51129237069845) (lf 7822194192156302082076) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570810925) (lf 1112497968739041288) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859683) (lf 120955675049996) (lf 1859683) (lf 1859683)) (node (lf 1139548161054703804) (lf 127556637229126) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 125905692565667) (lf 7896071247040891846696) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 135805524607008) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820872) (lf 846758097832902676) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3195173) (lf 8191291226307494019142) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110512261111941) (lf 3383707) (lf 110512261111941) (lf 110512261111941)) (node (lf 1433647) (lf 8412580084404233699374) (lf 1433647) (lf 1433647)) (node (lf 122609976631495) (lf 9127067656) (lf 122609976631495) (lf 122609976631495)) (node (lf 1974385) (lf 90165859352608) (lf 1974385) (lf 1974385))) (node (node (lf 5838675991) (lf 8412580072309605793816) (lf 5838675991) (lf 5838675991)) (node (lf 2023615) (lf 9150548947436481200212) (lf 2023615) (lf 2023615)) (node (lf 1135030266232471708) (lf 7305577262904345001996) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16980549861) (lf 103365099356196) (lf 16980549861) (lf 16980549861))) (node (node (lf 121506572230805) (lf 9298023790048298139676) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472861) (lf 1112473779751305228) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906676963) (lf 8117414146134136815628) (lf 15906676963) (lf 15906676963)) (node (lf 70927023841393) (lf 127558113624156) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 6912598055) (lf 8265105207707556298792) (lf 6912598055) (lf 6912598055)) (node (lf 57730333810761) (lf 13960110160) (lf 57730333810761) (lf 57730333810761)) (node (lf 136905372803273) (lf 127553281785876) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162439) (lf 8707908146763358076998) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11678236806) (lf 8486204919017992585240) (lf 11678236806) (lf 11678236806)) (node (lf 7583703081) (lf 8855446060660679245876) (lf 7583703081) (lf 7583703081)) (node (lf 53332287332425) (lf 108860778528776) (lf 53332287332425) (lf 53332287332425)) (node (lf 62129722499121) (lf 891809487940616224) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 48929945329673) (lf 9150548914451132366872) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526441) (lf 9298240000213807661152) (lf 12953526441) (lf 12953526441)) (node (lf 140202699579551) (lf 8559982881516640485388) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926620893241) (lf 8781496945983028166692) (lf 70926620893241) (lf 70926620893241))) (node (node (lf 10671579287) (lf 9372080982320913285148) (lf 10671579287) (lf 10671579287)) (node (lf 12953575583) (lf 1044933529236733964) (lf 12953575583) (lf 12953575583)) (node (lf 131407277777123) (lf 8707800028486463782924) (lf 131407277777123) (lf 131407277777123)) (node (lf 70926621089857) (lf 8191246178216592326704) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 89464347826477860678582280) (lf 9298194933431208296488) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 876621) (lf 936857586157355078) (lf 876621) (lf 876621)) (node (lf 68727060930661) (lf 990873288056700948) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227993) (lf 999913475076243536) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 286727) (lf 3244381) (lf 1062963869859545168) (lf 286727)) (node (lf 128104984289447) (lf 9298275998224501112872) (lf 128104984289447) (lf 128104984289447)) (node (lf 1925339) (lf 1071965574978715718) (lf 1925339) (lf 1925339)) (node (lf 110016382146554406048989228) (lf 8781650059574266019860) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 2214699017) (lf 6198817661073102192664) (lf 2214699017) (lf 2214699017)) (node (lf 106114751783081) (lf 9372026952319524274228) (lf 106114751783081) (lf 106114751783081)) (node (lf 53332287234073) (lf 127552476479496) (lf 53332287234073) (lf 53332287234073)) (node (lf 111225898279995991730552880) (lf 1044931877552914464) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 101715094446217) (lf 8855446045267516456984) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622809) (lf 8855473108646722584676) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 9395503116) (lf 1843297) (lf 1843297)) (node (lf 1121531563521933496) (lf 8707800041680603316260) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14966841503) (lf 9297996769550045495326) (lf 14966841503) (lf 14966841503)) (node (lf 12819226783) (lf 1112519959240359948) (lf 12819226783) (lf 12819226783)) (node (lf 131407143526599) (lf 1044912086343942156) (lf 131407143526599) (lf 131407143526599)) (node (lf 3547567) (lf 8117504237917893689392) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3228009) (lf 8781650099156684619868) (lf 2483200005)) (node (lf 1417261) (lf 8486403088396713525292) (lf 1417261) (lf 1417261)) (node (lf 132506252353737) (lf 127555362357352) (lf 132506252353737) (lf 132506252353737)) (node (lf 1135039063399415980) (lf 96767358402586) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 10403111059) (lf 6641602569237720039448) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 8855446067257749012544) (lf 1466531) (lf 1466531)) (node (lf 14967070931) (lf 8191246156226359771144) (lf 14967070931) (lf 14967070931)) (node (lf 1085497268139327664) (lf 999913472794427424) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 981871590655615122) (lf 6346436651858344083484) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723570860085) (lf 806225706286743560) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010313249) (lf 738667310608580620) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889492541) (lf 114361826410556) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1017911383462019235) (lf 7084333443002902364200) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 106115624272048) (lf 114357195898912) (lf 106115624272048) (lf 106115624272048)) (node (lf 66527500754985) (lf 1071933685718958092) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326229) (lf 8707908134668730171440) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355786375) (lf 3457393) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577741) (lf 8855473077860397006892) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330785941) (lf 666607517547266056) (lf 121510330785941) (lf 121510330785941)) (node (lf 140203907735783) (lf 8117504225823265783834) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108525703317) (lf 8855247886883911794712) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123072213014) (lf 9150548940839411433544) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103053766869) (lf 8781650052977196253192) (lf 139103053766869) (lf 139103053766869)) (node (lf 1859763) (lf 1044957166320730144) (lf 1859763) (lf 1859763))) (node (node (lf 33537319477269) (lf 9150359765465805717532) (lf 33537319477269) (lf 33537319477269)) (node (lf 106115557187741) (lf 1112510063367127048) (lf 106115557187741) (lf 106115557187741)) (node (lf 15772475619) (lf 9396289548) (lf 15772475619) (lf 15772475619)) (node (lf 2089087) (lf 122059750096976) (lf 2089087) (lf 2089087))) (node (node (lf 125905424130181) (lf 9298023796645367906344) (lf 125905424130181) (lf 125905424130181)) (node (lf 117661167575174) (lf 12013830180) (lf 117661167575174) (lf 117661167575174)) (node (lf 136904835916005) (lf 999880487445200916) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359023) (lf 990900775847395398) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7379454317793297612932) (lf 1035951066443415563) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040452263) (lf 8486529190285791756334) (lf 16040452263) (lf 16040452263)) (node (lf 9076798001593970114710) (lf 990866690986475528) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926084202601) (lf 11811553312) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 14429659287) (lf 7896107267041817853976) (lf 14429659287) (lf 14429659287)) (node (lf 1515577) (lf 9298167937122211463254) (lf 1515577) (lf 1515577)) (node (lf 105784551419033653416149022) (lf 8707529812508821061644) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16443416757) (lf 127554355527716) (lf 16443416757) (lf 16443416757))) (node (node (lf 121506572181645) (lf 9371954881531346681884) (lf 121506572181645) (lf 121506572181645)) (node (lf 7084401006900703232156) (lf 1112485874379390988) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 130307766132901) (lf 891789697939456012) (lf 130307766132901) (lf 130307766132901)) (node (lf 70927023808577) (lf 129757271130206) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 11745419427) (lf 8486511172588747358248) (lf 11745419427) (lf 11745419427)) (node (lf 15638012103) (lf 1466496) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579047833768) (lf 8560081965106489327636) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3162443) (lf 1044949469739286608) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3162463) (lf 120954869743704) (lf 1106053)) (node (lf 101716168319113) (lf 7084360466799689891884) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436448781) (lf 1062963873282097232) (lf 5436448781) (lf 5436448781)) (node (lf 132507057873125) (lf 846761396367786010) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 5436088333) (lf 6420223625954293252120) (lf 5436088333) (lf 5436088333)) (node (lf 132503030833321) (lf 9298023806540972556346) (lf 132503030833321) (lf 132503030833321)) (node (lf 103971162662587912732344344) (lf 7305703361494888349704) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 132507192107185) (lf 990895278289027104) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 101165338640520) (lf 8486529178191163850776) (lf 101165338640520) (lf 101165338640520)) (node (lf 855787295844221082) (lf 9372026978707803340900) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690051105) (lf 936825693675978764) (lf 53332690051105) (lf 53332690051105)) (node (lf 8389615707) (lf 1071946879858491428) (lf 8389615707) (lf 8389615707))) (node (node (lf 6509830175) (lf 8855473070163815612446) (lf 6509830175) (lf 6509830175)) (node (lf 35738221944865) (lf 98416625713178) (lf 35738221944865) (lf 35738221944865)) (node (lf 9076843046387410583718) (lf 8191345237617185357836) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293449) (lf 8781587024572645507120) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122437) (lf 3244397) (lf 8707908159957497610334) (lf 1122437)) (node (lf 33538393350157) (lf 9150539918246993887276) (lf 33538393350157) (lf 33538393350157)) (node (lf 16107962577) (lf 6051162634893771505672) (lf 16107962577) (lf 16107962577)) (node (lf 69826572574827) (lf 10335485978) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 46732801155093) (lf 7895981166252251250712) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337380) (lf 9298185939426093072448) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846119067) (lf 8560226073697495678984) (lf 16846119067) (lf 16846119067)) (node (lf 2056437) (lf 114357799878688) (lf 2056437) (lf 2056437))) (node (node (lf 1286173) (lf 8412471988117571960860) (lf 1286173) (lf 1286173)) (node (lf 35738221977645) (lf 806234502379896840) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010214945) (lf 8781388846397831544844) (lf 70925010214945) (lf 70925010214945)) (node (lf 68726792364093) (lf 127555966140476) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 55528894308389) (lf 6862999535715749363752) (lf 55528894308389) (lf 55528894308389)) (node (lf 14295834757) (lf 120958292295712) (lf 14295834757) (lf 14295834757)) (node (lf 66527500738633) (lf 6936669407425293664276) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195163) (lf 8560181066288524214332) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (node (lf 130304812884109) (lf 9298239971626505338924) (lf 130304812884109) (lf 130304812884109)) (node (lf 134705007206549) (lf 84671522357256) (lf 134705007206549) (lf 134705007206549)) (node (lf 131407411994799) (lf 8781641055673546145818) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117110136348821) (lf 8264979098121896673304) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515671) (lf 9150611991234194735176) (lf 1515671) (lf 1515671)) (node (lf 123709890928797) (lf 1062924287440945160) (lf 123709890928797) (lf 123709890928797)) (node (lf 8121131109) (lf 1062977062656868384) (lf 8121131109) (lf 8121131109))) (node (node (lf 51131384602653) (lf 8855247889082935050268) (lf 51131384602653) (lf 51131384602653)) (node (lf 103916399599773) (lf 1112516660436992008) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876069) (lf 8117360102938608271372) (lf 1876069) (lf 1876069)) (node (lf 140204578824383) (lf 13959692368) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8412526040113757855906) (lf 8855337967672552390696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1646665) (lf 98417297260580) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 81372450652180) (lf 136904835915945) (lf 136904835915945)) (node (lf 3277117) (lf 108860241805382) (lf 3277117) (lf 3277117)))) (node (node (node (lf 81000834017453136196747268) (lf 6346382606463792283672) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26941189365801) (lf 8264979113515059462196) (lf 26941189365801) (lf 26941189365801)) (node (lf 48934106603545) (lf 6936714436824497684488) (lf 48934106603545) (lf 48934106603545)) (node (lf 70926084202545) (lf 720928) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14429708439) (lf 7896161310237346398232) (lf 14429708439) (lf 14429708439)) (node (lf 8120705081) (lf 9150666042126304673878) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862875) (lf 6493947545257412608012) (lf 140202833862875) (lf 140202833862875)) (node (lf 974935) (lf 7674638258362913259556) (lf 974935) (lf 974935))) (node (node (lf 990878240020267148) (lf 8855473069064303984668) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 9298010295745849426076) (lf 1112503466565697548) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134706081079461) (lf 8707754992490189996044) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926889590897) (lf 130857453863016) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 15503515783) (lf 8486529186987256873000) (lf 15503515783) (lf 15503515783)) (node (lf 15638077641) (lf 1112510066051481648) (lf 15638077641) (lf 15638077641)) (node (lf 16040960235) (lf 8117414150532183326740) (lf 16040960235) (lf 16040960235)) (node (lf 3178833) (lf 8191345275000580702288) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 122054381387864) (lf 1335431)) (node (lf 128105521225897) (lf 9371756731943835041836) (lf 128105521225897) (lf 128105521225897)) (node (lf 5436465223) (lf 135804584968280) (lf 5436465223) (lf 5436465223)) (node (lf 130307900350637) (lf 990876586591125530) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 5436219401) (lf 7895963151853741735960) (lf 5436219401) (lf 5436219401)) (node (lf 8855301943827497320616) (lf 8855473085556978401338) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6376104027) (lf 8191147077034557440008) (lf 6376104027) (lf 6376104027)) (node (lf 132507057856721) (lf 990900775847247904) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 85232590957988797898440714) (lf 8855473066865280729112) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1126004372998078618) (lf 9150666050922397696102) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010329681) (lf 1044912086343483404) (lf 70925010329681) (lf 70925010329681)) (node (lf 16980598971) (lf 11811881008) (lf 16980598971) (lf 16980598971))) (node (node (lf 4362346521) (lf 7822194198753371848744) (lf 4362346521) (lf 4362346521)) (node (lf 96718788228421268288241712) (lf 98418102239264) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 62129454243941) (lf 8560289126291302236172) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260685) (lf 1062946276331159600) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074183301) (lf 3162479) (lf 1071984263253835880) (lf 11074183301)) (node (lf 59927477723173) (lf 8486511174787770613804) (lf 59927477723173) (lf 59927477723173)) (node (lf 14698602707) (lf 7674476113383164837896) (lf 14698602707) (lf 14698602707)) (node (lf 69826438291503) (lf 130852219371546) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 86321931657363) (lf 9150359763266782461976) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025301) (lf 9298239982621621616704) (lf 134702591025301) (lf 134702591025301)) (node (lf 105180088500219139439820828) (lf 1044909887320686600) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2056439) (lf 129749620555808) (lf 2056439) (lf 2056439))) (node (node (lf 51129505521691) (lf 6641602571436743295004) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723839311917) (lf 1112485874110955528) (lf 68723839311917) (lf 68723839311917)) (node (lf 123709958095056) (lf 108861046964236) (lf 123709958095056) (lf 123709958095056)) (node (lf 139104664527037) (lf 114362497499206) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 95119098552483) (lf 8855274917277769089064) (lf 95119098552483) (lf 95119098552483)) (node (lf 15302459524) (lf 127555362160672) (lf 15302459524) (lf 15302459524)) (node (lf 66528037642281) (lf 8117261028144852451348) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178785) (lf 8560280145480326545468) (lf 3178785) (lf 3178785)))) (node (node (node (lf 79791760605869319544422404) (lf 3539321) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1062952877965025420) (lf 9372080991117006307372) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 52232775721031) (lf 693629115311538184) (lf 52232775721031) (lf 52232775721031)) (node (lf 1144046262788374702) (lf 846766893925957664) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 7822230218758660702340) (lf 7822284261949826400280) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466519) (lf 9298276015816687157320) (lf 1466519) (lf 1466519)) (node (lf 1008927827197329564) (lf 81373255860236) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16712114405) (lf 129750962896928) (lf 16712114405) (lf 16712114405))) (node (node (lf 51131384569869) (lf 7822284264148849655836) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472885) (lf 98415418540040) (lf 139101174472885) (lf 139101174472885)) (node (lf 130307766132963) (lf 8781442889593360089100) (lf 130307766132963) (lf 130307766132963)) (node (lf 1148555360443547838) (lf 15972810840) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8412526040113757855876) (lf 8265096200508301541416) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 57730333745223) (lf 16577331248) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789388457) (lf 108861583835156) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440961) (lf 8560289158177139441734) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11544002701) (lf 7895909108658213191704) (lf 11544002701) (lf 11544002701)) (node (lf 7583703087) (lf 9298023803242437673012) (lf 7583703087) (lf 7583703087)) (node (lf 66526426882121) (lf 738665114269679624) (lf 66526426882121) (lf 66526426882121)) (node (lf 62129722695729) (lf 15838576672) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 48929945346057) (lf 8265105198911463276568) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416622761) (lf 9298194964217533874272) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862815) (lf 693631314334793740) (lf 140202833862815) (lf 140202833862815)) (node (lf 2023639) (lf 8707655926492527198244) (lf 2023639) (lf 2023639))) (node (node (lf 990895282651824268) (lf 9372026939125384740892) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4228243487) (lf 1112510063635562508) (lf 4228243487) (lf 4228243487)) (node (lf 61029942616135) (lf 8117504218126684389388) (lf 61029942616135) (lf 61029942616135)) (node (lf 70926889525313) (lf 7674737344151785357360) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 57727649128485) (lf 9371972902526925963304) (lf 57727649128485) (lf 57727649128485)) (node (lf 1044949476249747592) (lf 1112519961656279088) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16846282987) (lf 8191291198819703324692) (lf 16846282987) (lf 16846282987)) (node (lf 3293521) (lf 990906275821486160) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1409359877) (lf 3539301) (lf 1071986461069115480) (lf 1409359877)) (node (lf 8560081976655523119240) (lf 8855301941074556616748) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7449731143) (lf 130849870561368) (lf 7449731143) (lf 7449731143)) (node (lf 139104396091565) (lf 6493992588950267789338) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5570207763) (lf 8855193843688383250456) (lf 5570207763) (lf 5570207763)) (node (lf 1080969475564863656) (lf 9372080998813587701818) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14967087323) (lf 846751502642413576) (lf 14967087323) (lf 14967087323)) (node (lf 1085498367919587536) (lf 1071965570347876384) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 102814874558611) (lf 9298239960631389061144) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738222026781) (lf 9372063014101892137072) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010313305) (lf 90169349013516) (lf 70925010313305) (lf 70925010313305)) (node (lf 16846250171) (lf 129754184122416) (lf 16846250171) (lf 16846250171))) (node (node (lf 87046201075363972919820312) (lf 8855211866882985787432) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 869299194305118384) (lf 108863664209952) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 66528037642343) (lf 8781695091172493295628) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195157) (lf 8707854091473201627184) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764803079) (lf 3309935) (lf 4764803079) (lf 4764803079)) (node (lf 97318390243469) (lf 8486529189186280128556) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 630578723212591112) (lf 1744981) (lf 1744981)) (node (lf 110621361574202983892762670) (lf 8560081968405024210970) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 117108525670547) (lf 7084360455804573614104) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424759956) (lf 9372081002112122585152) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 105181121531399715324264476) (lf 8560280116893024223240) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2056419) (lf 1044956066809085984) (lf 2056419) (lf 2056419))) (node (node (lf 33537051025421) (lf 7895981168451274506268) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570810909) (lf 936847137911209992) (lf 68723570810909) (lf 68723570810909)) (node (lf 6913040483) (lf 122055186694156) (lf 6913040483) (lf 6913040483)) (node (lf 1139548161054572732) (lf 129755660517446) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 99517413531813) (lf 8265006128515753967656) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821735768226848834) (lf 130853897093152) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807456308923179341512744) (lf 891794094777696276) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227941) (lf 8560226107782356140102) (lf 3227941) (lf 3227941)))) (node (node (node (lf 110512261243017) (lf 3277185) (lf 110512261243017) (lf 110512261243017)) (node (lf 11142328850567662002214) (lf 9298023799943902789678) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1108007568553951430) (lf 792708304429383688) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 62129856946281) (lf 999889283538255904) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5838725143) (lf 8855301930079440338968) (lf 5838725143) (lf 5838725143)) (node (lf 1368215) (lf 9150593983432754987092) (lf 1368215) (lf 1368215)) (node (lf 1826911) (lf 7674512144379207122956) (lf 1826911) (lf 1826911)) (node (lf 16980549845) (lf 108862657576996) (lf 16980549845) (lf 16980549845))) (node (node (lf 103914386186381) (lf 8412616103305648078876) (lf 103914386186381) (lf 103914386186381)) (node (lf 103915996946589) (lf 98415686189068) (lf 103915996946589) (lf 103915996946589)) (node (lf 130307497681061) (lf 8560136003903971360780) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023841377) (lf 129757136912476) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 11342766243) (lf 8486466136592473571368) (lf 11342766243) (lf 11342766243)) (node (lf 48933703852041) (lf 16577593424) (lf 48933703852041) (lf 48933703852041)) (node (lf 132506789159081) (lf 130851816718356) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211591) (lf 8781713137456840015942) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1294470) (lf 8855139800492854706200) (lf 1294470) (lf 1294470)) (node (lf 7583834161) (lf 9298167918430513791028) (lf 7583834161) (lf 7583834161)) (node (lf 66526963769429) (lf 114358336749576) (lf 66526963769429) (lf 66526963769429)) (node (lf 70926084153425) (lf 936845484885409824) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 48930482233353) (lf 9298122867041077215256) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953526425) (lf 9372026976508780085344) (lf 12953526425) (lf 12953526425)) (node (lf 1144037465621479638) (lf 8707556834106585333772) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 113643749955258445950943288) (lf 7674737337554715590692) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12819095707) (lf 8486276979910565527582) (lf 12819095707) (lf 12819095707)) (node (lf 17114341567) (lf 1112516660705427468) (lf 17114341567) (lf 17114341567)) (node (lf 128108608643271) (lf 8781587004781436207116) (lf 128108608643271) (lf 128108608643271)) (node (lf 70926620958785) (lf 8560181059691454447664) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 97318121824421) (lf 9371981909726180720680) (lf 97318121824421) (lf 97318121824421)) (node (lf 745551) (lf 1112503470458011718) (lf 745551) (lf 745551)) (node (lf 68727060930637) (lf 1062930883168370708) (lf 68727060930637) (lf 68727060930637)) (node (lf 3277145) (lf 8707908152260916215888) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p28908 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d23d7c85b0f5d384e7238143029e384a723cea5026a391a8a9c4ab0302454a707ce0f1a1633c409b8d5c9c1f383c099814d1c85383e74781411c1d45fe1198d348f27216c3c9517d8386087a8bdc03b076d45e624f84d6a2a7454c09351778e361d5a8bac72f0c1145ce50389eb0eca282a8b8c041005601828b7cd850df6365a189c2a507060c4a887d10f029604d40a78cf8a21f443c0ab814319d1443e689813f1c2d100620083ff07f21cbc88750838de2420a32dc6bf0bee163c32d516d833223943b288e088c745b40c284090c8617dc27f86f70c8e135439e86b308c545b6041864b0a0545ae29384baa22f445c0415169854a0c4a188c2a50621459e1f883b485570aac06b47ad8f5a02cc42c879ca2cb04bc03951638dee118a8abc00f22ad458621886caa2bf083c0838060a21f443c304515d8062056405180d8a2b7024c63f5159802e07428abc017039945560969153802a01fa8a8c9890316238a3dbc7ad0f6e067a8a7c083229b1944204514b826a051c6d951498a9e181a8a0d14100ad451e07190eaa28b12dc8a1c8050fe144160c09104905b20b442d87f0a2831e2c3cfc85b0f3d44fe16d839ea26b44d426a513d88961114893513b81c620a289cc1e104d544de01c83baa26b112c899c445225144c63488428a25f13fc37b80ef08c51e8642787a0a25b018408682cd04d51ede42c87b6a257010401480648f731f543dc5129a24e1022323c6f70c8d449e2fb85f50d9544960e982b505c93f0e7ed8fc308423ef27edc41b08323f6a891c09d016144863a88502a23f1ac435f8742a23b132c204511b8e2e0c4288cc9b9063626ca88bc6450811445617f839ea227143425d5111808202023e7c83d0f9d1e6e3ea879a900b216c402510f9062202425d510d8dbe1cf2885c14f0975442601a856b076d441e020807ea20b028c2558126a2071bdc3798504a2031bdc37984fea1ff0b54363858ca1fb1a4c32a50fb84ca02023d9c83d0f65019e0178066a1f3011c1f483c8a1ef182487ac833101543ce15482a7003543c68248608a1df16041f383c89ffb43bc7fe85110a3a40a27fed0ef1fee14247fe50ef8a2614a428f8feea1db00e422683b4a1d701940318303021940ee01783b683b7076c81d4833902e20ca874c03b0771439e181810ea1cb101c28046438c861022871c0eb08c1430e379838521851d5e3798756a1c30d4438b873ca1bf0a8c06282f9057d0c3e152830ea1bb112436550db9a120504741430f87060c3a384c6f10e11178637885e08f1b213c3c6470d8de21c3286cc2fd00c1435e42d882ca0c71bc48314e3d829a38f286ac2db074d434e3ee882aa10f045482587908bc3178484346478862118a2e6c6f30b9a191c11250d18d0a19ec3379004a17f1bc485f461b8dba186c39d50cf8d821cfa866c3890ca9214e36e90cc90a31b8416047cb82aa33e23c3c7870f950bc637987110ea507f617886e903f9212630f87408faf1f5c3e2c85310a11c0e36e873e85870a8c16141fd83fa1c0c3e2884910a9433630d873ca19704f46744daf9b5e05046f750c98dc21cfa3ecc7870fb139367268d9102663afa863c6f10db60bec38350c58a82163a861c71d0ead208642e8820a18307b43248590a17f1b5438348479092211a6d4c14d1b5142f636182e4a1771b9416050b9828204cc6e242bd85460af2160c2a3058142de78f82391a6542d611d8f108ff721743fd50b38e221d52858c8b708fe22b20f8c1a103e11e8e41e87a28e8b129409342bb85460aea3a0c7450d5e1d02857c92913620c944da50ad8de21b5c47950ab8d7e15d2854c2a5061d1c2e378870aa1031b7c3a149bd8de242024ddc6f503d215242c643a9938a26f423689ba82231abc360845282170444167810a874b0ea416583a4a14f27244df876513891c2e18286d90e1542965568aff0efa2c0a851c303021e0b7c11050a185960b64110509f956a2c743b08b1ea13b028c093509b806a01ca84cc37f0ead425e1818222a12b031c849c03100e520a617f810e8f0b1e144145091849a423e0198074a11b00c40b380728f9b0c0438647c9806a0eda163c25f058e1f2442987cca1171bc48435089806a01d2843c3050e19421611f8074844b07942c8421f843e0b3411248f3860a1c2a478c8f111e623f42348908a1070c1c3865081860e1c2a83fd07f13c627a423489daa0ff41fc4ee846d13ad41fe239847f13a923c647788f708da23c2477c47308fe23ba83ec1ed0a82163283dc6d70e0941e607784fd071611843608756a0ef01fc040806500c603bc1c38303208941d617a83a2a0e71e5c404c83d101141c62f790710026069c2c785710ca60eec311871b0dbe10cc365507183d2079c32a506f8dba1b2a836c5ef081141ae34d842ea0d31a342f78624a0cf12ac20450658d2210b2831c6d50e11418610c8064a0bf0194031905d8606087282dc2ff074d1f7642c87dca0b3199430350578416019282ac25d0101414e346842ca0a30e2c3889046a09f1a6c216504d8ae21892825c8590f59412641988170f311efe42787bea08f1bcc27b8756818702dc061801aa08b1bd40f282e4838f06e40e3801aa08707b42c95041a0822c5c2d689faa083165c2ce8a00a07f07942c6503d842e081c172404f809e0f3281dc53f0af507060db81c10035) (ReplayFast.packedGroup 6 0x159494d529d9e4e0254734529b80f20eec269862aa533129409552978282126425b4405880a202425a52958de2178a8fcc62b0c4a1c4c8fc51c58aca4712949d1ab092e495a948c6c50bf14a3e12e8082a51b17cc2f8844b2517111436547c38f8620d2155d0b90bda1faa04dc09b0555487e2b8921ea51312643f452878a820f22942c5ef0cad4a0e107820103824a0605082e4a4ff492414080e322e149f68cc927b830a01fa93cc4a9094e496293bc4a908111fae3f087eaa4170fcc905527582b2426a939d107070e4442938c187220d49be0b88072909b011c426526d805249ae0b08072a4d31c9429384bea4cf1fb440152658e3e48ea38ec09d24490e1638e83850ea9498e1c1812aa4c30604883525f848e01d292ec7ff0fc5496e25784ad24b148b60c084ab00fe020c204801504c648b409652598aba15b4365525790121012928c04724a1451e8a3806288fb11f423483c0a4ab058484d5085806a4212929c6d70ae949461f4884ca49301048cc88592491493e015844d1fb6034c06c86e5020e0af2518c457146149360be817f10b2492e1729249820e45c2923c0ef08c941662f69058a3471264912850f2096468a922c4210fcd48d6020923520ed21361e3884d0791490e051801b03420b940bf826300f94906099849b02f6139c40888130f5e1f8408a80050781466603f9199010148fe17c82bea47b1e9c406523b87020c4291cc26704d20b92223c44723f541de0209076a46f06140c382e4a46b01fc0408107020a46661c39198a0af00b40209056a46710e48b151c18a1e4702918c15d014604aa917c409025648b638f8310a457127c26a40a5814a117421e52298eee220a913c2cb031148960bd849b0229488e024804b05c942e620f90b8a30f05fc8c352218146427426d812b02fe1f6a90fc241039d48768fd8408a4370e1438e8310a433112488d5217802e074a909c4432425217e0ae885ea42b0274059521381f602ca908c5ef20cd472e2b891caa41f091c03b520d8f421ec28f5c6db23d5482e2b2903aa413115c8fe52078aee2b0a902c2fd0439480e22b91ab23ea47f2900c2f7057947fe2bb8a46a3fb107c2bb83bea3f717cc8fcc5f10d9547de37282c2a3eb1f8440351f388ae0f028f8d1850d9617cc20451ef8b5e24d28f6c6c508c147ae17d8708a3d3029421e40db8ae245ea06ac0db002203528f3c55d0ada0eb48c284db23cb185420451e3895a1b2a8f0c62323a31cd48e851df87021f6a8e5c5ef0482472a8cdc02f233547761f485712075476e17b86e7057d47661239088a3af09448eac03b0ae20eea8e9c5410b1947468c28408a39f10c423051cd8bde472e3478624a39300a403a51c78f6610128e2c5ef0d1618928e1c7150811470624b84b6a357125c8d551bf89ce46f640a87e28b7b15b431486df077506b62e081ad0b7946ee36f873ea3731f743c451b7886a02b28dac09d027a0452189c721062546ce17291b181d203b400d51af813a04528d6c03100e146ae28484b6a3530ed48d3c6e30ae902d601381b5016a153c21f83baa34b1ff440351a3900612da021c04300c1468611390888ab7068c2ad519b808e466a8bfc153004601ba8b6c4030975446e2b085730d95002e00581b2a1ff0fcc1dc50e3805e011c8d0400da096126408a800d0fcd045e24c809d022d42e62bb83c2a10f18ec41f87e4a0ef00b410580609fb700e422683ba9f8740f414e455b8ab615f42a648ef84ca020a430c04d0109217e05180d290bb16041e4485b809a43ba42cc205042a0b92427c04d00fd213602090768cb71adc32d483d833a45b241bc023210d206e118917e83b71bb40ed4701827242e2377c48911dd15ee376857a88b71bbc22d46e98dd21c0237fc6e90dfd045e0358116877f0eac1df43c387560f0a08ac06b02290abe15082ae87830eac1e0406f80d201ba3edc2a522351f567e184171fb51eae3ed87aa8fa71f543e947c38faa1f0a3dac7d50f691e9e3ea87a68fd3216c3f447bd90b61ef224ec81b09391f1e42e87c6902f205c43047d1902e1f42413c83d10bd1ffe41e87fe901f213c41347fd909e1ff23f0c84f0fc11f9e42c87e69003216441b47ed90b2203a355c84d0d551276400849c880b1fb420247eb8fd610123f4c7e908091f9e3f38404a18b10e487150b38de642ca860c6f5218142b637a90c4a1331bcc84c50798de641e283dc6f120f51f3637887cc91e71bc4479507d8dea41f2112c6f504491d4e3798752862f0a9418b4315854a0c523aac6f30ea91c1e37887068e0b1bc438247598de61d62056c2a901590afe15182be8b1f1bd42c750438dea410a2c9c6f50b25162e37a858aa07f1bd481f458d8dea16322c8c6f50b21069e15381a688bf1bdc22f44678dee119a230c6f708c1119637b84648d7b1af487f45d98bb242b240ac83d1029421e0348139013a421c03751a187d201928cfc03b089646762b983baa30b128c8c2519b87d2018a8ccc26105c920fe40b883ea32f15642b486caa32b0fdc1db519384ca1952022c25d0c75010e021804505c918f62f6863ca32315dc2de518f805201ca8c6c4d32269462e36e873c83af1cbc25d41cf83ae004c0e751898096099c040518782fa0b928c2c4a10d953f0e7e1841d083e3fea8c1d0f50c15456e8ad8e6ca30302246314e47855a)) (q (ReplayFast.packedGroup 6 0xaf637282bca79b1bdc07782e4a52b1bd494a53cb85320a6c17e8220963715dc3338749163511de020885900ba11da9e4c39d053d4f1e0829170a643038c08652d78572073a920c41d24810036035800c941b1074990431f941a0c7a8d1c40d25ad42d609b91a291e30f4c4784ae586322b922dac233216916862d085b4a58300ac9604a1b8476286a9e2c54b21d14f0e1be92f6a65700ac995517f882645fa08bc13d022d076e2ce81daa78300d41da455b8bea156a862c6f721894efe2528408a77b0fac34b53bb85ea0e9a9dcc739276143a638f85f8a19b4334329503f8a82172c81f47f98ad643a23d3c7a70ff14ede01a8070a76b0fa481d53b387e240ea9d8c4a502c6136a9d7c24f00e94eb628a8457083a139a9d5c531085d4ea62eb842ca74f441c88893a5870e09aa9d1c04120c300bc1f99060a74344440769106a73f110c25b539d82e2426a05cc0b90035130e2618408a737125c25d539982c2129403980110e8a05fc917471d82621c729cbc24d0c514e560ac9104a42b04c490a53938db21c129c8c4030c0d44a622284c122514e3e1f7938d8ad645ea9c5c69508594e261d58497083a1f9a832c3ef20c94e1e32a8659071617dc823538587b60aaa9c1c03923294e061f78565076d0c4e01783e9076904960928312a6ff04a409680a302ed4df6218845ea48b125c922537b87a642e29bcc3db21714b2e2f6865f0c0d47ce34a92caa21f10748f94e0fa21e383a91fc6e7019a48fa081c0dd02054dde1809062a6eb08e477053738daa1c129b8c3890eb14dbe26783baa6db0e0418b52e38d1e4b8a9b5c37d07450bee17d82bea6d30bec36d82bca6cf4d9c09981391b854d9e6da81451c294d961c090a8a6c71ce43135147827a33da076c38700c601940769147020e078417253618db226f29afc2df04d50c0e18182e4a6bb0d641d2535382d64d4a9abc49f26ad4d6e026801aa6b301ec00d4211856208440e653578a62140a9a9c03326a54d56019824900e94d4e1248078a6a30bf41d3534f85f20aea9a6c179263d4d2e0d3801aa693110c2475347a28612ea9a2c26525694d0e11a806ea683089c14a533f801e01c28acc00f22b10f0e20f83c2a67b107c84383c2a6770be40e753398e922c0a559cab30eda2bd299bc5410b1546e68dc8056a66b0dcc163533381024cc60078074a65f0bdc15d532d82b64412995c0a1020a035a994c56f0abe1b2a993c35b0e8143f613290fc8d2f1a5c21653258bde4abc8bb8408a647093c03b532187b200fc22b91bf07814c7e24c81370229075e0a7850f092e10440eb531d8082451c883531b87e640ea98cc3e507650f0e01f83c2a62f0f9421653158a6210aa989c37b04d54c46844909b048648b40b8530f81de118283ec5c520f94c361f283b4a61702ac21e52d5a5aa01ba984c6df08a54c1e1ce8296a60b0e74104829ea60706040965301806a0eea97fc41f07814bf629685131d914bee1be8189059e0e8a6b0c145028e358297cc04d078d4bde17f83a2a5eb0b6c165810ea42f003c90b52f38032074a978c5f90811177e2ef821ea5df00bc1dd52ed82d20352975c4cd0dbe1cea974c4f707161d62065c16b00f102ee06580bb00354b9e88d92e580760eea506c33506760ca45364325941a0c7c49b831b12750c7e506831f064a283a474c23b11d116d62da89d10b3e2732971c24125654b867b6823b1e5d286623083cc941b24e4506833114314b665ea8bdd012e2cc2572c22f216a3c7a565d0b51a652b0696c8d48943708e476e48e9846a3ba23d9c7b31446285418d8a1a8f671ecc50c8327141d1ece1908333141918360fd81f91791004e009807281c30394070801a8c0b18141fe860c8aaf19241e4448b8f661fd2243c55723091216075801a88f3161c1e6447781d2006a238c47108ee11e4474847311d511e623d8475159511de2388ac111ce1224563447188e211dc47b848511f911de245848715c911c6238847708f2242296fc587009d4b7620c85110849250e4a289430bfa2522422c8b9116a17f445947c58f8a21122dcc5a712dd16d62db85a315a516862d085b50b7227ea56fc40715bb1bd4379865295b700dc06848f187a20f5465b46ef91e21bbc56d847508de2b7a56dcadd09022b92377c4830dde11ec56d52db8b9242b2940c03701aa034c1519280a5b3354422b8d4ca5af17b420d87e6a5ab41cc25b40ed81da038c03152d38052497a968c80309754b3e252816100e6136400887db82561f6c09352cd82d6090c03b52cb87e210b2420c79b108143c620a90f100dd49460179250a36b12648da505387e2414a964c44323554b1e849816504a54b163c8806ea587107422b9240a583041c15980d0a57f00fc1e052bd808243ea95dc64903da163295cc71109e642628e1c01b21e6079c17247138e26470a95bc307021d2176007801703a90fb61f6804710b94ad60268080959f3b3c76987251d7d2b361c4864b2165272e56689d1139a16644e54acd959e16c42d38acc959f2b4c2ce8acea56717bc31352b18e221d5a889c49722254abe24f8408a55b1a3c32a42ab87560aaa955c50b08494aa62bb92a78b7e1e143f250e5a1ca13fc1c58754a54b17bc3115263a4c642723edc3830fb54a8e2038624a543129426b529da53a31ea94fc45121b94a6e34c8035048e) (ReplayFast.packedGroup 6 0x4e8ca5c805d042a49f43ea82050bda0104a5e840d0cc652dc6728d171ada0eac8e3918700fa0a0414382891302063450f54bda7463d22a5cc02f008201941e783e9297202042a9865f04ba52ec2069465105620cc40087f7093a4f8c2bb8f390a5639aaa5dc5530cbe17b469c8025082a181c41a879b1bb201bc0a28e6ca9733d246a094b7811e39d2420c06f108218eaa5ac553133552ce0138147296528465088999035e28d2a59c2ad0161039e0738464a79309149e44071848601c293fd111220e4724131927ea963203c3f9549788ae05ec9fc849b026a204440987af0fc2525c08a54af884e2b8a8e3cd971a2e471c67e54059cf23dbc7b4867528092d6e5ae8b5b05c952b65b28b6305c92bb64ef8aeb0b6e2bb2a55c02d290952a62bb94a78df6199c58b44e98f5e204427452c38cd247fa3e0c7a30f8128fe1be829c933728fc4cd85a71481390e09c8e42a19f14549614e4f8266393a6dbc6b3219d286636486bd143136be6d7813f02ae36da925d3c724952eee5dd8bbd05c95296334867f1db1528e41f8638a943038c0c450298e72518a708c525205136c67088145026636c24b2c95912ca1d844b34e119c2204e46df50bd8d6e42f2a4fc73d293b1ac42fc4a1b86662522474ca1b11d12b5607189cf85fe04322d0c5a115aa2b442d389ce91d323a4798549b8a3e124a428c2f710a1082610481ff05c9526619584bca92f001488741eba38607ac172549598f608d463651cd8906120451d50438d3218ac31291cd053e0a642f893772086178aa49c53120d5524622b8ae98a261d24574548f880e136a8bcc53122f103661a680d8a91b1ce4314548b860e0432890d475105a4f920c1c183224152260a2806ea13b056c84e45e78dea1bc42f3548785c60b44086548585460a9c0e6529580920df494a4c49829a051462445e98e1217a2a41d03d053151f61328e78a52b4a54a3e5481a0c61c2436c84daa24b00dca0a801700924492a3fc39d05390fae1f5842ca8fb074ca27c2a3289d07c602581f0a8f71c9c1c983448213038c08454798116023c635547789621022801d0030ce64002a3ac72728490ac611e82b0a8e71c94a1250038cbe19848015471901212f2a37c6c10e752d365a78b4d05c951b62f686610c0551ae3798658a84b1984a1254698fe2435ca33c5ed0cc61822a32c5ed0cc6181a8b5c72522d51bae37586ed0c71518e252816309b14f3e15c93cea74301049d0546182ba129491053fb82ba4fea915c5312455517e21093f8a737143c9cd545d810e3242a15c0a1285546060469180a8b7461c43054598cca19dc80054578346006a4b5c5b112d551560f68590a8a71294096544584ba127620d9444813f027c04e849ca8a3022c0478c5ea89f0bd4172544d84563ba2a25c04d0792512695a81ed2461511e07e813d016551162f6863aa88743d43025441856a0352a1fc82d084950f62bb85bea8771cbc0a184baa557106495554398fe64b72891c13501f20ab48915437807e443aa1ac3911d5d50ce3d79224a86317b420f87e68fd317b420f87e88f070dfc3ac46ab8cf6149c3c1449d893a1aaa7c8c52b0a4a3e42a17c71f062950b604a8e88a857028c0c44783872a1c943c15429834615328d1c06b2345509e2c083cca84b17b4304542382ce136aa10c0931aa9507e24b93aca83b0604427541b83e616faa0cc403235d468e24c91a2a6bf0b6c9af541782be094aa0ac2a3054e074a46ec19d03322372a09c16b04a501c60b2807081a700ac08280a101a54bb608382b325d95046107820105c926a60ad812a84f3115c9fc427184f209c44d4540f81c60b92079c105014203caa06d33715a1048e0748122a81705a426b54098cea198c7d454078ce21a0c8195405883214642125403870209aaa00c02d00820614a00515f805a01048af9186a803457c1725175846245d28aac18122a946be09891aea7ff12649ff4827904e1e0a3e9c7d310694ffe09b84b6a7fb09a40c38084a7134e2440181d6814f029c09653fb894a136a0f8c58303e11eb607c871d026202743d653f982f6126c27351c780d6126c8e3871ca1ef075c39790f6801720ac417904b0f7e002c98f53cf8146056c56d53a589564f3a918c84f274a4ad21c1c0991a35048e1c181230311385e25292309b53010401690f28537098c041837d05351c063808da9028a054c70b4da98e0236a46db53f785460a9c0ea53f589f20f329f9d04307d616329f8c177279e05ca93dc04924f54fbe59f808717494fb624c814109754fae042801502594fa60259198a7cf098c0414e8f8dea1bdc02683cc9b7b3a3c0ab81531b793a3e74781511b894f9620d866d0a521092822c2450e7218aa426c41b082e3a7a23bcebf02a6372210cc05d256a098c130884f008200ac9e3917121e6041c92493cd0dea0f3202ed2b504c6213c95e80410432085423b805d07920f1c35e80ef208911de10a8219256a098c130884f257a0104879884d279a0f3437a89bb08ed4d8e1229362a7c7106c3348424a7c3107c95f53df9c5a1c747a353dd839e2174144808085630824158527d808249f29edc2a9054a04aa814c5190a5e40a29ecc07f02fa46629ebc18100fd4f561078060a7a7028c0ad8037057203628f1c4af23c5124e37d8492a7a315dc99e42b18562073a9e7c0a30259))) (q (q (ReplayFast.packedGroup 6 0x34ec41a80ed02f6102c67c40d3800e107c41680a11cb61e6c56a83d30cd215dc22690ed1fb634b42a781f3042a017c2df80d3057a208c06a87dd025e25fc3ca8cf695ab35d467a8d0f07ae05ec56a4e5b8f3601048308d171af6361c67e851907a2115c0bd949727f2357c40888130f5e1f848878005263e36444c7c44d25da034a42cd27b24fa0b2c9244205804a4d0a050c0a11cb61e6c079ce6d081e2a5a050ce5b0aee1e6c00380f3081e146433483d327c602843fb8fdb1a5a1e142a7941a81e7396c3cd8041000e3fc4050844d1fb634b410a80d3057a4cac8cc40a189be001c0158219008246bc10288590142006c0d386c508be263c0794859a35e010442c8263131e01f28d7c007008246bc4c7c179131d34b60208d2ca35f01f4843c26104c6492a7f8c3d71e85396e02090611cea1e6c0209061011e3d22069c041089a05a40699198905b0104003882d1a5b45c49e381072331348e8418af4952f03b4737498f811e263a112c5150449263e7a18f45092e01724c0c40f08263fc23cad04b0fba1e54912482d842a01049ec422588ae2b8a022c7e502f220fc022807c835b20fc0224195883e263a003c79b105a001c9698ee9105a494476f80072112090c92889810cbe20b401493a300824af42bb819524f64f5c9389107222242a442c8225050a0a0c54b806115624d3c540831b1db906562bb865f032a396c72e81ad1cbd260641693a31dcd20b63cd80071a464b4c41692511e7d20b69d180071a4634b4014908924a2089c98e83cf1cd6154c32f85ed13023ce4206852b0c0e20b49f150559376069c8f683cc9a5b494479e4d23800e00a496993a300824af41de90890486348c2bb8d2d210e49ec9eb9271220e444442c90a9044a0a141418061269e415454b8ab115020c6c79850879a5a15dc1de92d320aa065473b50558cd23d2a696c5772112090c84d83bd00524b4c02092bd0cbe154c69693d7220e44440b88225050a127c2048b071b63150c2fc86af0ae934b632f8577077a0654693ce6d1cde39cc0d6c40d01d90656844802900824af40ca807d044a06b4030828d051e2ac40cb8916832b4224113802900824af413082810b2201840d681949a47001c96993a31eda001c8448243044e00a49d1931d079e3d247978f53081a44847b841ada13600a499080e3059a0b2c0c4926d0232006c0d386c50d62151422983ba800f1e6c0d68d1f24a2001a541cb0321062432003c1ad000e34da420cd6b1ace01846b9853921061d6437d9338906f49446b64007800e444241ac3d3106d06ae1e98d89106e3662003d3a3000e06b41de92bd04c21644131825d1a7235042bb8041005e206493d927d10b2018484182f9035634ec37d8d46903319a42bb841f1a7634fc076897f07fa421a3dad3f90f6a20620d6c1ad106a3b840d6c1ad108226069288f36835b260400381ad1505335e29c8ecd0df614a457a41ad87a619a42078577011e39bc73d86fb27ca52c40d64a839302001c541911095ab126c02e4a838aee0ef49d18041257a09841318e6d1bb216440178f4315aa3d1c93d927d10b2018417c83071e9e1bec0d5ca83035627ea56ac0fb07ae25fc28a84570fc61ffc24886fb1e9d26069d194b71e9120de07683fb00b9001e41b8007274601044c08080948f0034401498f92fe115c28891be9303494495e82610b22350469b866904ba106c02083d30aee34ec66b8d07032a05e44c083fb07fa017431d8d3f10724f5c3d791af19d92606295841b0cd215dc1e980ed084a34fc3f887f727ae1ebc41f8ced283218ea41bc007106a001c41b8841a4a252ea41bd3a3000e4444012840f0836010412e94b70cd215dc0478e6f01da39cc9eb807f1c1a05e46dc88370272100c42040ed87a619a44c0897e800f34e47708007297a01049d180ed01011e5600290b8844b08942c883f980c20b3499040eda4a24af4130859101da0fe41fd83fd1e6e39b46ec8f430f2a199c7a7479587ae15dc12e8041032a18ec0bc883900ba1ebc7a391af27ae38b2076ce6d24a23cdc13180ed0cba00947a58dd91e86051407d83d700de1e443ca87dd0f4225fc85c8f47000a49ec93e94b310b24f24793497f87ae4822076c57704ba00940178041032a05e407683cf0aee107c6ec8f43028a01bc3cc8791107e1f7431d91fd080617ac22b883708123d1c2558e2c832b0654142828b12fe063450e4195948e263c141818d1561017622b93ad237a47f2003d3a3008217b4928879b000e065456a841b081a198c41a8d231a0a34b41e985771a4e4f8c3fb883f00b9349e2958d2695ab4dd46924195a4a2010411c8d411b62065404041b380c22b5414a4195881a106c2a9865f0472097469b8cd71a0e0f4c2bb8027093a20e441d883f0f3e1f8440787f7217206cc2128005035606640ca80b09b6334e43cdc02f07e24e82003d251274601040038ee70f3620d468f49818fc250e241ac08f1ca51e6e6928e5b1ba23bfc20a8023028a01bc3cc883f0cbe17b420f857700bb415431d40078bda4e8c02092bd297207cc10a820500ba089493e89810cbe154c8e3840d0c0e20ac417883520961f743df880f0f364b0c03e9187000e06cc6798d6b19ba1c7468641b387a650f2003c02500de06cc6d8800726f54b0e1408289258634dca5dc08f1cd5471ea5d8981a57a) (ReplayFast.packedGroup 6 0x146442c83fd042a01f40bc818903560df4120829481cf03cc003908520ae0fa4020906101660284105802d01ce06b40d980e704ba02cc0798007210a010402280a1041641dc40c927d05f2487c6a141ad80820204003824119ce08f46b086690aee010495e8261050a0a0c2c8896f156205b40c693d7035503ce003908520ae0fa40508d370166001c8428041008a106c05080f310b208540d68d3e842b010402288590a32001c84290611cb6365a079c00720ae0fa402090610166082c01680e701e6085405080b3000e415c84280e70aee1034331841b079e127441f87f7084a14bc2958d8c81e715dc02080f3010106b620680ed1a7503ce2068663000e415c1e792bd04ba09841428283093a1644558883f033a1fdc9f140e7800e4214020906101423502059c041014201143cd8007210a34e2050c0a1000e415c1f480e71cd50286050800720ee415c1e7820b005a010495e9061008a02cc07380f3035a15dc1df927d05f2487c73b43bf88463b2475982410ae2487c0e890c71376335a0d6c041008a4184003820b20ee3b3c0d68ec681e7103c21180f301ea3b3c75a91d508ae144421f848f0ffe3b4c3fa93e4842b09740d940b38082011483080a10846039c0598859042902ce07380a10cc617b4020906109ce103c20d800720ee03d482b83cf008239cc73a8e6f1b724f5c2bb80232222383412e809d027218ec41c883b107e1e7c3f087f701660efc23493e289cf108c26f82159a4e39d2073c08f0143001c82b83e901420104022879b1e6d028607380a1082a0852050c041008a1e6c73680e70142085210cd1d5048215c406681ce842b0104022879b000e082c83b8f471e9606b693e82410ae24cea050c0e704320104022879b20c2085405081ac87fb001c1059086842b17ec00392bd044e08ec7a38f2724fa1a7c98241ad8cbe17b42bb8041008a1e6c20f8dd9042a44440d6879881cf0ef4003907701ea415c1e7820b00824af426f84e707f60ff420a841320c201143cd80e70b8203cc3c98fe91fc6467c8ea82410ae211140e791fb291a48fa3c9c97f0fc61ffc3f2883f08ae15dc20f83bd0082145402e848f092205e421f86f900fa4bbc12e93370c76197457645c1800e415c02080450f36418420a84df079e082c83b8ea91fce26047ff84570a2a475412085712482073c7248823247d139e02080450f3608640798041008a1e6c2738f428a33001c83b8107020a0104022802d2485139e10c8577000e415c02080450f36107c83b80f5079e25fc22b85150fca1f8c920883f0ffe123c21f91d509ce089c003820b005a01047168f4b0bda197c11d863b1e4e09749e981b3836601f2273c21912fe1f7c3c98215000e0104022879b246a376210cc041008a1e6c8308f48842b008ca4440d38f0a1702003c215000e034c5b24215805e010483080070d761ae435682e105c64b4c84d8575034e4c0400d80bf08a649b405640d381a6001c0c8c08f1729034e069804120c2001c35c86ad07e24ecc827857481a72f7c003c041008a034c00392bd24a23d02069c007257a1e6c10a88591ed24af4003804120c200bc3cd821510b2086427380d307f610342058ce907a6064469687950a32346c8468ec28f2b362c846900c8a3305ec95e804120c200bc3cd885909ce14641de87d5292e4eb440888130f5e1f848878005244a04bc84d8d93131e358a0c8c8590f364af493a8d931b461134411946081a74af4003804120c200bc3cd821510b2086427383bd0faa034c73c92bd1eae010483092bd0f2a115c1e8851927f2204440988150f5e1f843fe87f5221e0efc96e8005244a04bc0c8909b0922167c6cf4795a57a38da273c3bd0faa35fc8008ead1ff63fac038909b07ae14547938159292e392a10cc0410f36085442c9061000e4af410c840f082a104c8008ead1ff63fac8028ff507ae115c28a92411c96028c411815d249d08663cd821510b2001c95e821909ce023c76544e784324af4003879501a6086495e879b077a085442c87d50082418400383d108ae023c7688e1b28fa126c2888041257a01f40bc84e7102a1fd4a5292dc8f2b023c75c421980821e6c10a885920c2001c95e90011d5a3fec0698feb1c960f5c86740d38f36034c10ac007257a377c10c8007257a08547a6840d15aa4b4c7b942158432001c95e87951dd620d410a84170082418495e8e37013a2b5496990891ee639e47b7824307a619d47998f570f4f14ac07d84250f4e52ca56ad2bd1a8920d602092bd27ae3da23cac795000e20d495e8ad49a5b34049698e5099d3367c969903295ab3d5c20e851108ae38dc73c87b58f6a1c7241ac795043201048308007257a137c6a28f6f1eae4b4c84d926d07a63dcc0978f61280a450c9644795800e085210cc00704321e52416c15322fe41cc96448238a7240a23cac007257a39e210cc08f042b4af47a640078082001c022c02f21e5001e003927f0089065684d802b00c6031c9e04045800e08640ca80451a6d06560038045043252ec00380450f36086479b40d3a222441c130924c808b0114069800710b234fa069c007008a034c42c8e7281a7023c3cd8045000e028642c8f46808b1e6c416841f000e01040508e5b0aee2b5433480d319d2344424d80ed12fe06541fe804481a720b43cd80a1000e107c72d8ad501a6)) (q (ReplayFast.packedGroup 6 0x5240a68ce4935b13bc20449a78ae200ec0e84439887203ac05647098db21c22139c27304fe09dc4d34273935a09cc4e14a3f844228fc1724b65809a0f222b3c2a30ace2d925efc04517be022c5984bdf808a2f845ef842325b12f7e8ec82d305920b5c16a94ac8acf09041068567039d2e5e15382a926b52e3e2f792ae970708740304b6585aa0b244c78b650482088a5b2c2a7054615c40e94b358aca0f9c1db405b97aa08ac5e3405980b6016400d4b298aca188a42cc8c5129904fe152885902ae04fc5c68baf1c2e2e3a460cb29118202640488b5e9653230404c88c11652010456a4b29812e2cb2460c8c1000e2e4c04a8b3095ab00d48794ab1854a0aa4a2949bb848605c24d4c10f01a1263e15382a30ae20752105c20b29552166097815302722ebc42c8b8e8a330f9c28c498184ca17bc956495d89564552462c95d064e254a460cb97012a2cd4022c0410089216625293da8e6b47e439a862a9083013497c83c9218a16149a5430d81460c344d440e7829e039a3c9c3e7271915463c985d50aa120ee0478c308e5b118436092908bab02543c9409f8a8e1632038c0070ac631742ea809f0062497c2b18e770baa4224113809f24ea00c40388563083e0eac00385ed1cda0f54331840d0e5a20ec304872f253920ee2068663105620cc8d187f71c2a20de28e84248e5b423473845d5800e158c2ea8c5c8bff147463245d58baa022c2b18e6c8bab341c2b1c09f000e17fc2b1908d006201c48449275044e31fc3968c830baa0f4464045d58a4a1034331841f075617542128c5323461fba396c03124be001c64445638bfe158c2a8c08f0aa1158e00385ff18fd121e2b184868bff1cb404f803124be01c404a908d106e17fc7a548379e963c9c84d812f24ea0eac41b872f1e8638b4290806b093250c49684837a11a3d12396c0950e5920d6a5187e4903300c403847b1a90a08345be40b1841a159c821409f8a22027c05890890c0f091c73b40b1813e001c62e85110162027c303470f8a9e1bae1fb87c88c0f4224121822707aa10347348e6f224239ea04fc0b10a22027c37546018c0e422204fc0b1000e025462080070a2202c440c809f012a1c3c3d883bd2112090c1fb86008f6323c4966840d190e31ec84d8553046e0584a328c4f105e20cc04e87a10fee52cc0cc93e28e1f02540038c6c813f02c4288809f0dd7025484480070c0f091c6444601881a001c84d908927821f240978171044e10fc2a7922d28ca20c44048c832382321204fc5110162027c84d860104864222300c663012a10342f6800702e242249168227190631ec87b8c848bab103433185250e5e51a4212409f8162001c04f83d107aa320204fc5110162001c04f840d012a180204fc0070baa31042ea8511013e001c300d29b1911027e288909b0a2202c440c85d50cc617b4966841f000e04bc0b086010fe21fdc86b879f107e1bac6368027013e027484482270c0e153c980929d087e391a04fc4b318a62ca404f8c568c03198c20f8007084a14bc2958cbc8bab0254058c511000e206473680b10baa31146fc8dd1036647646fd45d5800e31fc73680b11032007c07c8ee103563d22058cdd90162001c63f83d91e8502c640c8511000e175484d9089025e091c1218171245a31fc7a580b10bff10447a240b19e4e0eac77082ad01f2007c7a28f470e5e125c9cd8803100e50c43d080090161175640c8511000e4b3484d90892536089c63f81611e4e0ef431680f91e9620d43d8849f08123b8415685d509a6112c08582c3118223241d68601118917569e093010baa1564085870f0bf2231c38985ff11911ec600f87b11c5a448c3ce904b27bd1ec67118f050e3a1ec43f094371e0520d600f8f271dc238b489187a5106651d47a74819a10a1442409c1810105140625581810a011e5633186691991144628887950fa702543d3c08b1a0d1e6601f93788f2b1e4c73644e982f61c7424d84e88323051c15682370e4e06423c9c5110e5b021c69c470f85861b9438745118a221542387d36905860aec17b85e30d620b342c945118a22023c2e0c00718b915460038c30813f08dc2068663083e0eac1e8852b0f4e109400280090fe21fbc86b87e90fba519ca32870f221e1cb42a8809e8a3315941d94511800e31fa273c41f08ae50dc3a4849d8fc62054272412789560604093440f83024e921fec82b0c0d0f0e01f841f27090efe1d584970fd650da10cc41128e50856392946c836715dc32f83db03f2154c95383c2835b090c0af807683570f6c01f81f9237242e20c8d47b0fa61812082d0b921a6181a079c15501cf1cbc25f40a18a8617e203ec6e10585001e95e807d17ca01f495e8007210a3514050807d257a023c73c40a180fa010495e80450f363d3203ec07d1d1e001c82b83f1210a02845b58ba1011e2ffa050c00720ee082c03e82d105c6415c0868219210a0fc40508c11177a023c5c140a1883e01f40039057210a0fc40209061079e2f7c206866301422d845b98b7f0a5602ce2bb84250fee444441f94448143001c82b807d07e206445ef407d8142001c8428d07000e421482b8041008a0fa483080b308460284105802d20ee4af4079807d106e359c6b7852b23aa487c17c80cd24fa043416d884080fb03cc003908500820114059841b0142082c83b80e7020a) (ReplayFast.packedGroup 6 0xc4039812f00ea089c846925f210a10fc84a8451122a3d4c7b68521082212e440588330c1617b47b7938b23e60eb47ad8c8682d338c470a91c7006201cc0978075044e49d492f8169087e1e2a48ac915075a15d42a1842d0522222c8f6833b0855245648a8197155e0a441468b0d13ea16dc5888e1d86021c1a3c5ce331c5e38d42908411097e202c41986050ce638e20b4c073025e01d4113925f210a4c341da83cf07e238cc7178c4f1c3a38d4715852103f2008407f8411007e015c3c5880521ae05a2718d275211a38c470a91c7274a42347ae8f511e763d849d99301190642547adc0ff12293cee7a892031eb63cec28a841d07ae525a7b0c03124be42347af91c7274a01d48428f61278210b4215909508a20a442ba888b0a860cea7b0d0851dca3d741f283f11e76320c0d98f610d2a23bc1329189085e42b49c34e15a11a39c4018925f24ea471c73b93a500e604bc03a822708224f7c9ed84991cea38549ec8e7b097e1bec339843f237a0ed458e842716014f7e40588330c0a39d43398e7aa7b7497c73b841100e604bc25d8e6f27b3147c73d5151a8e220c24c6c5270a5a146c8044923955e06344c643bf883a0efa47fc0e50185222e44591508a97069c36286bf0a9651da47ac92311ea11b447f488b831a065c44553c78a6a10ba368c03100e6425406788c883fb1b4402a848303f94eb60f78080960f168c4f949f1a75a2c1c4f8859913f12c1e2d885a7160d1f163e286fea75b16dc2cf85ab13dd4e9684688190062497c9d286dd0dbe4c029d2c7130e850f16862801b078a4e8e07884648a9307a42a481a6a73f06bc77353858d3a1c329bcc075210a006c04081e7050a069c217854b067713c4204416582ca0cea90ed27924394dd6224845123f14a8e93c92a2a6e349e430b8408a6b7195c32981ed0b1d3dce24f8fdb089a3dcc915861588121b7438986150e790cd61f28039076a10ac19a92f8a69f4bd4a5051e7a1da3f6c0b391e6a69749fc8fa92c8a47f027424c801f247d474e28a91ad82f6126c50650b788664bc250ac577122d0d0613480848677093c8d64335a2ea213a198c331066a0d0419d8a76866b0cc4511833f141d0cc619a8339066228523e2c7c50d0d0cf615182f705c90cae2e491d286530ca4191833d06762552194c32912960d04538432986560ca44a8509f867a0cac5364ffd8ece1dac500450b89be3ff4285432fa16e3b6a18ec31d066e0cbc5384d3599e22c86839909f16422ae2474c8e91a694d2616682df021d4d0e2ae91f081a7034c3f24def9bde4cee0fa908783f63b9a6f7cca303ee31ba572c14d028a37ba2dacae50b6941ce3a39086a0c31d9c8394d2d8ece41822b3c03b0acd20b61158d2c842b104410a4203882620b20f8c20303e1400e33c9002a6731034a32532b8cfa5162982c40d28cd46060489180a5db0244a2852d18cfa501a961c67d28114aae20592aa8f5b007c3d652bd847a4c1295dc1ed27e54ab646093eea4c7028c931498f8076263a09fc14b027d1e6e022879a814b129c0525251808a4942919c00f24d545d6077917481d703ac9194ba591822e92607cbdf181d4a6e014931c8557107c15552918e321022943d2e926e2020a3c7c7850f1d49fe1ec9436835700840d5527d8892465a903c3d7240d48fe22183b9247a511a1dcc40b0a3a4e7a109c02f0ad6084c1dc81cf247e019a927c50926910efe1ec83bea49b0eaca1845b58b6a3cc2924c3f32211490e1299088966b00d459a5219a4320ed291ad0fb00920994349829b290543be877800f166948963628574a43f194c8669176a4130e5479a520387ca47b629a842aa38f1a741f7842ca37f1b143588452a37b41ec9c99136a2630fbc89851b9a13610ac26793c0a0fb192483e51af801e02028bac4f5239d0816119944c82af055c102463b8cbe15dc2f6841f0c7545b61eb9202a2bb192c8aac3890ea9450e0d7875f1e1944865f2826aa1a71b248b150cf9642427c83bcb2120ed421e843909f164241ca843c7630ed61d7455d50778eee2c8a590c77d0ece2c82839c7630eb62ada590c773164141863ad87651555415e16b86c908c1410e97c804d079210b4427808101de47b495d464f894a057426b44af8c9e07b404f430d895e0c32819c6b30d5e1b948ae84b09bf34ed41f48047250e37e2814d10f237a4eb280bc02f01460574226924f01b303649d84ff58a9e4c027f8d301276e188426d4fed8a8615d27f5c24f01953fa694684089fcf011c1e4903f00c93dce298940a9ed3057c8a94f4182ca424a782d3d703022574025940301053c0e2f684110cca45d2775c6d90e0d396e0c085029c97153c89b4e47a782388e89e92ae9c3700a49d74e05935a195a2abc557085937e69da91a706253746427842b09ea4be26b1c68d085d358620993ec9a4f0104042495383d215242c74169a2da182a06cc1690146036470b43258ba641ea18fc325063e254c4a5831d1299254e197832312a533c66788d2715521dac5814d2d846a3c42693c7690f022af2678c77d0ef61d8c5564ce9806e0ae40ea4ce781c6039403f45179aba336c09e8cf08a17145c807850b1fd9145e28685171fc5335e7fe90171fca148c8044c578be21532608c0e9023202fc8db4be581020e1c03f447797ca11dc68b4be597ca36440a28e0497cb)))) (q (q (q (ReplayFast.packedGroup 6 0x1bec58040c9809601fa05cc0c90171077e0f181de940f007c221944693eb00cc039498b808201824c4d1a310564ce24c3c3e5261a133c2154923882249a22abc5572895245633386fb163d194620385050ca2455247fc5f7081123d61f98041032923ce392911282cf127c0b38fdb089a3fc4a1187132315155e02685572569222e923835c9023433495840b78a2a02da3c5c5ef231209944c092db0106195c82886228da71c1483d86d50c450c0e020918900c601945f28ce70605040e23d810283bf077c00d46d18d9e16ac37f46358e321d4a246c4570a261232305c2ad00050d7642793a300fd06d61809480836313441ae8740800706d400181b08a831504779908718e915062a08f9d03ea32fa2a0c1f703f232520fec33b085d002e0fe800b0a821cbc393908d1ec51506018925f211a002c0fe8f5f0e523dd213cc41d292d07f60188819001642340fe8f2a816f126c05b41fda4be3cc43928f34816f05ec1eb841d04f240a440880052865002e0188073025e49d4846881924be42149d291c70016153c05b8f31032e07f47738fb71c8a1f249d9930107ca104424c8fb3079e328c21f8faf097a03fc010803f100e1b443c681af00ad07f68428819001602dc018925f1e62154c76e41979d22154c72b40b78016471c018925f210a02dc73b8e530aa639d205bc03100ea4e94005854f016e020c141878b111502de018800b0a9e01cc47980b726f202fc98040b7a38e00c4842881900ea4e9400585410c16001c47984f1081213dc27a81fd016e153c039826d0846012c03d804d2602026c8de9095019e112447f82d105920b9c8938591032e0a3431a86d313e24102369cee71ee206bc5018a070ec6282a31aca89119226cc47a8a7900aa11ec65b41978c6a23240cb8a768c6b1b4c18d8a5f156e2aec55f85ab20c218d43e248ffa6d6088414e48f3a38e001c2a0800b0a9e00c40399275211a421498080bf11e6012c024807b03120b7416982cb147d23ce040801b04c2152a3c5d0952601182e217854183fa02dc005854f238e4e94018807324ea01d4846881924be421434a8291051e1f249d9930107ca109c84a80cf0a82182c1a2878b18ba06740cc88e28f171e2c2a981f91cee3dd41c989c68f173bb4729852d1dc5182e79885531df6388477e8c6f1df215ee208849900d60f0a2a0cf710a823a447d98ca30a5a03fc4854541868a39d42968f528a7b14f4555818d131514f60ce818f131107f693a881902d30c54390942f081102de005854f238e4e940188075016e4ecc980809b212a234c0b487c91536109c1478a93237a26e454e8055091231920b4ce750b5616b454e88f3137102de005854f238e4e940188075210a4c040188073212a033c4698a71032e2a3c148828d153626e42d6939e81371144980400ba38e4e94018807324ea01d4846881924be421413684231c2a002c04d80e5062a02dc1488283051a2a6c52c89b903b205a42ba86ad0d6a114436b83b515222a741f885b703fa234c97a82ff26920b942a288fe82d3076429e85430a822a6431985a30af620844218687237a2a743bd876315262a7c4d68534816f49d40188819210a497c8e393a51c2a002c04d80e5062a02dc54740e58d5e42aa05bd1c70062421440c9275274a3854005809b00e606340cb819d01ca0c3c4698a93212a02dc1da83f1084e428c9a4829d0a8a4d62072c031103249d49d28e150016261c44590a9212a459c97a409b952a42a418783791245002e846881900163cac04d803124be206470a91c7274a01d484690851e5e0394228891481cb2064018927500e604bc70a925f1e621044714849902d2202c41980e50a423ca20b4c41122d63cd2072c031076a0fc404d925f10323cc470a8075044e182c2f58c7b1e5203fc58640c5a30612ea04dc03124be20647988e15238e4e94039812f00ea089c93a908d210a03d484a80b726024c341da83f121464d2485685450036039408782ff060e026c32e8695084e181479a882b10621f7440480c50822149c25d89eb15ee2c0424c85a71c8903166508fb71f5a1e647dc409b853a09947978edd18f63ccc0d58f24801738548e393a5006201cc097925f210a38c40b4806b09321e2c980930d076a0fc400580c5016e428c9a4809b0a42151400d80e5021e0bfc4fa83451eda3cf42138411053a12ec1328803249a3dba2a2c545034d27d617f8307068a109c47a831b138e2aec2db8ab691eb2a244d985b715090d1653f831b1555026e07a8ee31ea63ce464081f9035626cc7ab831b11de44ec4e3400b806212643c583b507e24c34980806b1c2a471c9d28073025e01d4113925f210a27d404d8f551dc63ce4640841103f200840d98f570d2a23bc8c4826502f242b400586550bd6182a04dc03124be01d41138073025e4e948e38e1500d612643c5930d076a0fc44fa9301210a148404d8ee9191207e407f88a312160a042ec808311ea062e27a9246813738542908499006201cc0978075044e104425d880b100620cc3e8904b0c1617ac586819703160d1404d931e961b00c498091c7274a49d4846925f210a242c2048b0d09da46f447a4b0da06615d4557c6c50d7e12c24facf531eda3cf46438521082203fc25d890b1016200c21388330fba4934305927f1ede17ac7b282651c091e2e70a91c7274a) (ReplayFast.packedGroup 6 0x109c85389ff0ece27ea4d5ca27149629242138765146d184652c813f0c221a6c5f046118c22296409f80070ace303a308c31914b204fc5ef800716a22f8c1c886c705aa0b2430885930f6226ac34e869b133630941108bd103f215dc4d7899d13fa0a444d849ab827e2e42308c319027e296436186b5054a0a8c95a828b050a1ecc18f899b181e184488e873e93371b0c35a869b0e791ec609f8bdf14b22ff434d8c04827f296409f869d07fb23045ee413f8bf61ec41fe813f16fa296416482d505ae0b4c003859b969a021c5db43fd94b20e4436386c30d6a1b24842800b213615d42fc930108121324229413f85a61b0c1c88a590eaa0ff414292b5051e0a4435e8be30bda001c32e859b16d22cec604801d133608f45fc8727027e43c24cdc5fb0d8e1ad42ba8bcb0aa607e44d589ef0c6e27da2cdca5907fa0a143d88081007a0b2435a8707051e0a441c886bd17c617b42fd80070cba1b1c20f8577133615d42d2859b084e42e43f2883f0c7215dc508855303662c245fd8b5694232f4c5e786fb1565266e5f18577083e29641fe8285256a17b42fd80070722197436386c317e217e42a78409092a2f9c508879907b61f7c3f290d7107e1e1430286390eb646423d8c5fb07221a7a2ddc55117490ff64608a5921120ff41c886bd0d6a0b246068b6d082a16ec5fe8b97256a2d9401d828907622f3438394b48b7729640038b3f17c617b432e879903661f7c5e690d722922fc21fed08907221af45f185ed0bf62964003865d0d8e1b0c35a85bb0a9e15d401d8bbb290a07cc2fc8409092a28444cd87b107fa300a508c5ed164a2cec1fec069082a0eaca1883fc9337266c5b487990aee0f6c953499b80d210541e18bda8b770b2435a8a590e0e0e4435e800705aa0a8c9ee8221133616ec61394b517a5266e52089a1142629242ce939e8b77296400382d505920a8c9ee822105a61b0c1c887551336291450b89a50b764e7a4cdca59000e0b5416482a327ba088435a870707221af45f185ed0bf619743a4875b0eca266c5978a110b4a109c53c4a11854a0a8c7738b7d1846008450890f112ba14c4585499b85921ad438386c31336290c51a8c230a621cea4d5c2c90d6a1c1c4d58a5d14d229ac53387670b4e309a5a8cb3f0d362d425f8c03b13e60a3c9fb4be387222f8a5c9d0a722e61d843b98779160529661c88a5917262cc40498bd494b30b541698bf08f971f2c52c4bf184d644425ddc3e516c926d63ad875f14c126c615282a313620c9c4da49af854a0a8c88c82a505460c8419989ae973717ec5c8cbdf17b92ce61f287c8965f153c16a82d305920b5c5a68553165e27ce01d94148723011466b839113e62c940468b2c93e7024c0448b5e8723335c1c889f301260b2416a82d305ae2eec3468ba493e72f7c59f868d16a10e465f88cd705920b541368223072234f459c86b50e0e0b4c16b8b9116ae2d34597855317f627ca5c8cbf101262e6c5f882c90d6a1c1c5e18d3d1ab2154c5c84d5993e61bec5d54b9b81262eda59cd33b05aa0b4c16482d7169a07dc597439185920b5413686b50e0e1b1c36182d305ae35642ba93550e7a0e845cd8b5116722d5c5a6872707222aec5fdc6fb16812e6e13682c905a6356435a86c70aea4d541d086c30e7a0b5c0498b9b00aa07ec13d8c2717f63094393810f11c52e6e13682c905a60b541118d590d6a1b1c2ba935507421b0c39e82d717762f0c5cd87270722271a6acc61d211134f601994149a3f109c4844cd799ae2f522abc3e50aad335e460869517b92fc63498691008a4b625a5c56d24392c465f88b4b1a9d2c1e5888b068c1f183c7f64cd38eba25ea64ac137028204f46848e8902ca36ea63acd3d1e3208ac7724c6f8e0231bc67c8ce30262344a5d4cd590e4a3552588cb11173202445d446bb8d76114a100c02d040131be63790cb19a931be0a4813719a50cbe197822d1a3d31961be837b1a4d30e60ef821c97e301b45a58e83010e32525b7c06d25da2a248c0945c96972d2c049808d18712d2e689808918cd2c567438f8b011e354a589c0071a9d2c46046808f17d92c365f98bb9011a2dfa102c205065d08061008516961739345858cfd029a3862585ca9b1c992c1e5b08b6701322dba54fc26b01052a7617093e8953704dc0a08d16953330cc6a981f91a412a562f7862894bf33848a38d8292d302340478f8683c707840f18080926324c452f896c926325a44978599126125a62d385b112d12a4638990c895132a248c092ed1cfd2a266848c2d012e343a2ddc9a50b6229122d9c7710ebe25ea2d4c5a90b7616cc8f745bb92da16ec497495f894a13522d4c5a912bd2a160d186ca93972dec5a5808917e125f61be81888a17142c66b49778eca25f24bac9610ede1d6c4bb49719d8e33140438d968a2f06840e8415182a2145c6d781531c85145e0a8851692c325d44bc876312f924ae0438da08b7324ac2dc89310b3e24ca2dcc5b70b7124ae49a89730b4625c23e5c7650ee22c520a8c1510f96334c0a18ce28f9704ec3e5415182a236ba2d7c75b13d916a649585b112c116964e5859b8b4a166c2d985af13f5169654285a50b5227ca542c9ef0b762c22294c5230a523ec253cc9990b6228ea538c75f1411297e4b8859d126929665898b110ebe2bca4f8c9f120822c2c5838b08947f)) (q (ReplayFast.packedGroup 6 0x136a399c7330e6e47542b88449150a29123b9cafb15fa1dcc5534aada0f64e4c1dd4a798aee2b8a535c59121824eb209cc14502723832534c749084220d62bb88350f31299e5818b050ee62ab252ec68f256529662c3942894af46148994a239bfa05046da4a2194ae288c3ad8a2094af1d9c3b08a52944b295c512877314a9036601c844d01b1292e93c906c94930bd417e81d2948b092c67446e18806180a15fc6e1057d290e389910c94830b641658222944f13e49874405892e10842024a198aee3b9a503c09d140d285e0078285010102c69de80b08c6f0f9431b4a13805e3f9a0f0c2fd03c2086a508ca8916de352c04a8c32841b083468349fd82c64a62100c233040239da4bdce8f1741259e25384088403080411585711ca5080611582270402024473642019ca641a4136808918ba08049d3496392ce25ec3b6896292cf1d9c3bf896693f70f9406d49ef97ca06224ddc445268526c658e89af8e264baa4d5d27f23ea46aa2c4c6fb1401014602885890791267620591450849266e36f843308a523d61f988f525350386070810c932b0fcc9c64991899e13248c6498f8d2a10bc13291890fe6020a494d0891376426a082c5ed0cbe0f5c0824927889644a23f0c189071619643f086568fe713c49c384090fc3151c2c7478b8d36413c1f2878b20d51ec61f783b68db700e41dd80a516951b260fc8e60841b39dc11c8e528163090405841f184ca07c4349820d21f6020c14e800f002e4a5235ec08100920a6414d82088c6f374482146118c2209f413d895a8c2324cc13f89288b77249c02a886e8b430c04384459b86fe45da094c3a326d60de40944575870e46ca273c387281d0bee36d82fa890b046c18740f181e21212246c1b31d2911c6397930487fb10fc7fa43eb8d3a0faa1dfd0892826426a1c8c16b264508ee2898390827f2f5400383fd027e08ec5ea439187b2139a11dc23b00b60b5416982c905ae10b41f7859a84430a9415484ab260504fe5ea813f07220884132823b256a1232110c26500b61b1c2ca82d5077a163c32c823b0aea0884132805b0d8e165416a83bd0b1e19642ba82d70592043c36491630d6a1c1c11d8083077e10bc1fb8470877f016c32a85eb0cb201a427b8087175e2ecc20983be8aeb230402d8b45167e2cb45a0842f01020f5c041803d02f213dc5a48567892e40a21c8c59517aa08ec02d86b505921af41c893170e0e12342b38b53168215dc2ba8b170cce2d5a2bac6fb16ad159e35a82c90b2a1c1c11085950d7a016c0438bbf0aee529c5e1448d9676021c5cf4391847601b42dd413f97aa04fc5a0823b0443021c5d5413f847604fc02d93ab255904fe82b8595047612341108b3b16920f5c09f90f3007a443c3f087f307222cfc5ef840d0cea4b721c8c45707ae1ad416485950e0e016c16b82a5085e2cb40878b570a0e490437d8b2b11fa385c07d8b2684431b1c2ca82d5091a163c02d86c305a60e441108757180e099432c42218d6a0b242ca870700b60b5c0878b9f181203fc37d8667123904fe363859505aa163c35a82c90e0e016c01d82210b4204fc1fb448d85ae013487d8a188723415c11d8391010e2eca1c8c6c70b2a0b541de858f07c61ad4164870700b6115c1c883f715862b142cf8ac6872308ec043803f07c6443c3f187ff08ae1ad416485950e0e016c16b82a3055210b4087813f17861bec47e848d01fa10fc06b8b8c8477016c35a82c90d920b5c460823b16da0e441f783f107ca2df43838b2516e2458c5b4856727562d7c0878b8916f203fc37d845711f9159e460823b16da016c217850707220f945b483f1164a00fc16b86c922c62dc435a82c907de1c1c5be86c705aa163c1e78b750ace2de424b910f08ae28343f28179107e020c12e8265170a15dc31d8aed17020884140898e8acf230411d8b7516da016c1c88b7107e22c9435a82c907de1c1c5be86c707ca0b542c782d305ae0a944ae8b5b16be043c5c480ff026e1bec48e89191102168c339817311422e04122898f044104fe1f883ef05aa0b2401d83b1044204fa1c8c8c10476016c2168b6c854f1d24274423b8d6a1b2401a8bdd23b2002c842807304760a4c26784528527016c217423b8d8e1ad41dd83b507de15d2105c57708ae2bb20e6d073219e2afa09fc59500b61b1c35a82d505920f94383858f13e1016e11d81cd041604fc113898f00b508ee0e68bd5041604fc1198be084170b5416982c905ae0e44a5641cd87222d8c09f820b0d36073411c8be0839b082c34d8be104161a6c36186b504761cec11d813f044e2f1c0e682930416266c09f8227054a0a8c1b384cb04161a6c34a86c30d8e4bc211dc391027e089c15282a3178e0734149836916c608ec5ec41cd854e0a8c01d81cc84172e6c09f91a104162f1c09f8c0f04722d8a1c8d1a1027d082e1c8813f044e082c598439197ba0b5416982c905ae421404594ac827f2964003813f0f62303c2b387b1027e2f7c52c8c0f182a1a6416486b50e0e0b4c36183910eaa303435e86111e4e09140038b5117c60b541108bcd03f226744d289a10c6e1d9c4c8828b13291ec652c83910d3a1af44d58bbb0f6126ae52c869d05921ad438382d30d860e443aa8611027e1a6c7988c2b184a1af45ef800716a22f8c36383db0aee26ac148828f047a15d45e885a503f2) (ReplayFast.packedGroup 6 0x19f49808561037a070c8c291b1003615d40308409229a062421c8307222a191427f84d1164239ea245c0b50ad6441c0bc909b006a19c47a093af02be38344608e6b1cce2e547388e771b72105c181867d236a0f3c737848b09f919c605a856b24e6010488891072112426c01a84230ce249842df811d0232094c204914d0036070492485f7095e19140de8061077644549b08533164a27c469a8ed28ce302d42b592732112426c8c488c102e219c41298b950f3f0104941924a8ce3399c84d8171016a41b424a90910ad601040ca83f3079e49cc883909b025e46244608e6b172a39c47378e75082e492c28e8683043a2674167843f0312292c9804607a0da121c25084a324b21baa2edd26d24e601040149107231242445c78189059e0b8c6738487170516fe883906d023a463a18ac7210629065e3978196816b02d4426856b1cd600d420685fb0b7e42341df92491cf201044608b951cea39bc0768e7324f649c48889411225916fe733909b211217ec73c85bf24c2057c12992491ce239d42ed8e728b7f19f41d58227006a383473891a313121fbc2a783b7079e13f473740b59cee399c01a93af212215ac905909b025e42241138607211a49ac7068e790ce223047358b951ca639a473a8db91cde07dc2bb83d3013a0ab405a87df104a25fc2df8e730a9e127c7f483ba8c0f15ac73c8e6b006a4ebc9058041213642244608b951cea39c42ed8e7324c249c40b8911126e244e41dd909500c1176e2058a968ad7037462e44fd881620da05ac79f0f7a02d21eac21728fd037606e87a683e3467c1db83b50ac2295a08ac56b03e1037669e8607181e39e487d800f01ba49ac70680532112090c84d8ce9211a04bc1138a8511de05e400a9189081a23045ca8db913220ab404e93012782153c96d81031cea19d40fc80030f761efc825882f27220452081c2650d2615642b485db21fa19648c29127053a17dc21e84fd2131037669e90890486089c5428e6b0c0e303c73c8021081a00fc20b83d51ce239a43978daf1cea19d42a981f90c0a20ac41788330fba1e343df880f0fee4afc02b80030b8610949558475055a040c29180dc9b5f39c4734872f0bf6108c3498e6f0a7639ec3a0851d0cf22bf2542cd3d210a394a408c3f72781181e0458d07012e36bc733860719b5121e2f7906d0d162e3c54284870afa188c408832e9b5f34f46078d59a3b23b5269ec0971ccd33a6211929c99c71bd4a354cdba66243ea065c2430195335e2f7869913022b742be8a84987f091c8e24c3386fe4ac2615d2371611309e11f82650d79309625084452615308e2b8862a950b17bc54291e08c131cbc2068609080250fa60ac179030246d47064c0f884630360388e6a981307440e781a30dce1b2a160c6e705ee0b02603c1e50b9642b2602d1a92075300e371916095671cbc559434da5320d34a314bfba8c21ce49fd41ef888a135a0f4c1e903de006a5fcd17725221d5a5f8cbf1026638f25f8d0db1c192f9e20a92ca946f00fc1ed8497055528d651b8a350b3a26625f1c2cf227d215e75b80f91bfd1fee6e18db5026a37b23d5ce131e4d0e5e16e83a684eb09d41cb463383ba18cc16347a986ca212238bc2e104d51ba616882dd073d0d2638b837906920c42354c45b1f164cac7ff445ba5a24b0c7d340dd81ba1ea43d587fb10ae116c35486e897c30b3c16f82228a07458c077850297bb022468b46e985e61ba25edd12101012f6620390e492ab1a144aa4bd3808e0f1a5e8c00718f523ce20888f282070bcc0814337866e427a5dbc76b176d2f3e09e923e979b06b49164a278daa3872512c3f1144910de21b8a2697970dfc8594adf95be41c25e3c187280101761eb805c977f012c8924bbb882243da109c3f304252ede32e90769767052490940e78822039a5d7c41122d52e9601091228fd30eac3f44b9f884e14ea5cdc5dd27252e461c5904686af0d5c83a4b8d8c9602025c4c0931a392e160438ed296fb02340448c6a96eb2dd40038f230132024468e4b75a8f2347404a8c3e96db1b9c1614b6981263c8a5b1c481090627a25adc0891e4523fe25488fe839306ec0e4801a96af38447f1850f1fc92d4e16790d4962735dc68980991625123e92e848e92ab19e43368faa918b231418d833312a9286e7738239046e357a49bc937143624ea5a8c4a520d909e628a82789677486c5954ac78126345a52ac67f1e4528f659d8ac70296053c0a38ce28ca72b8c85686529477129c994476996a21da451e876314751da63b4877b14a92d465268a510eca28e25a4d0bf059642ca5a2c365167d2d0620893c10f9210fc2a7944309792cfe26991ba967736f45638cd502aa344a597d0b1090212245174b2d9d063a0428e8e7e95cb33640a48d4e958f2cb45728ac71ab92cb66de8d0a965712ac72d437d9f2e001c65c437b8b924cda143c37d06f6020a0f0c28703c12c9e36c86d707652c9626990808faf0d3c24246d1837e4cba146c2fd051a0e7a1cbc373072d0e6617783990fae1b4252fc6d91c39288e52f813914452c26911808495db13bc2cd4ae38ca607b432b4ac78292053c66d4ac592a6006a197c5ef0d16194a102c32f040a350a561c327126d0cbe102832e944b00bc1da4a2194422892559c499028608dca2184ba950b121c8364a458e261cea26dc4a30e26))) (q (q (ReplayFast.packedGroup 6 0x26400385bf24a2482c7bf45bf8b2a494400385bf0bb6463c8e4824f13361cdc01487f48e6f494421c46d393de01fa35ed251016a34dc04880071e251a0e6bd8d750df63602028c3ed00a118962a483cc824b3b7c0928d368b831a0c52a443b845234ca092c2351e4901461f4919b21c6014482e40e98bde2b742048a4b165102d62f780b5212203a4544826d0d1e0904132813f15ba1af2074c04117ca01fc05a9091000e2c1c6d4802d23aa04945a88b8f233e295c0c480e928ad049621d85ef081202d48ea84330ae2010403f9091000e2c1c6d491890b823a4451e81770222114c05e91bb074a3c9c09286e710b110ee05a9091000e0ef421c8099011e34ca05ac43b130202d48ad8f14816b1894836843b1c363c9c8e4804100fe463c4c085db0b7e370c05a802923120ef477291371822031c00d8061034e152c10e83050d7e13c48dd8e6d1e8a3d247a78f430a4e1ca451f462593022c1c0208be500fe462405a802f008a148c3f6802f008201fc5f28981160e011405a91890a4630fc1dd8081247217bc2048303087630dc66b862517362e7c78a808d1a4a35ec5898d751b0207dc29083950df627a417e8aa88c4b10cc312862306ca0d6c39b853b0da6114c96080a3285613ec3a6808d1af62c4c4998d808e9b14ec6a58f851f0e3c8c5f885210e99335e12885bc987f17bc3cf8a4b031130de21d8e6c930302d48c483bd130243ec00790ad000e465221dcc3f08760ef461b8438887730fc1de8439013202d421d85bf0052176c8c791c91c36370c3fad06d008201fc8c48ee5226e3e4460880c7003601840d3854b043a0c1417e86bf09f613c47918b3f19d2299c6968aa8887730fc583804117ca01fc2fd8bdf231202d4017852308761fb65a88ef888770ef421c8c3f011e026402085fb17be2c1c6a6852b016a2c541e9807f02f2105c1d58b130876102c32e84250fe21fbc3f6941f1c323542291c04117ca0b3c673821d008510ee1de8439187e023c04c8d4d0a5617bc2048495005e02d458a83d3082e2c4c21d840b0776188c21f8723096a20245ba87f50a4530fe1de8439012a023c00387bb186103569c980d4985f30bc61e4b29894e0eec984862292c70b0c373856d25dd19fe2058729268e148e291867f0849166e5948962816b02d461f80b504ca020c3459285071609b409f8ce321f6012481e829d246a091466b85ef1dfa3bcc2cd84089dfb4bec27d906c96df00d49d740b5a4162a241de8b6f016a30de04c809518f12dbe78a8b6f012639b25b7d20b18fd2a265b78a891422024c04c8c368283104c24c814125a93bee04b809118613be65c781889def026421c4ef38d1e09940c084ab250a486c9bf49a980722b7a154c2a905460b5c16489a88bb700a402090f30bb53bb62cd86569dd33ba489b4b2996524754774c713253d266e2df8dc292c71024594899b23a916f62f785bd12c618a26b0c51f1ac13b9630e843a9d23092c2274adfa53e0eea21dc045008200bc836855d1d222b7c21d4e918bde41b40228add0ca61c6c93c925b0961398632584fb1a4d393605691c2887710ec00d4e439c8646ec8ea4c2f9c9a07dc6174e57955e10223cfd25b0811099e8e4911124e63d04133879f04a537be0fc8ef69b7b48348da4caf84f23a1a638cdef1e2102f605e8f26977f395c6388cae926b115c4ee4933872a149c3408aa6817b33a4a1a8e7e8173148407f88da806f068c01b8bbf28ae074c05c80bd018236f2497c933125e16ac49a4c719cae32440fb8c709cb74c0431186df12c5395e99d8f8b03f23bba726d33b153128ee83688ff147539168df930085b30b6485690cc889f00ec8ea85ef0b7a113a6fecdfd1f4d390e2f7824b209938f606681d283d307a42c94e35861a4a7c9e94671a3aa114422491fb0ae219c24b1c7130e7d1d364b18958889f114c219906c888f113c223465b8e9a196a718d34d19dd38be8cf803b077650a49454e2b87a60f446c34e23893250ea710c44523a9004600892f28be717cc93b4baf826e12645d74e199c3248446774e19900a15ac9ff85eb087e102493c92ee9977001c65d47db894a1f6c26680110775081e10382171855385637384529c270ed41db844b0ab2295a708c7510cad15f62be85f50a99381624f91011c4537fe0b5918e9bfb19d43348faa9bdb149421c46e58dca4c026e1c029275e49ba6ded4412501296e3978f3484df09bc52d4213a416095c10946e184964b5a1fec6e107fa039a370c72f0dc220926dac0f919c136be00383be9a7b48cc87d44878bde1a2c56e84869a6b09e471f4ce98e663c8c1c98f10981f00a4938908d008244441359139059a079c0708060972b0b340f54b8398ca0a32592c2f505752a5e003918f282e4722542c0071e392626397803527820edc21f854f2306039a426c15f213511c611b8470906f099467148258e5e442a407c0a324c648ba3dfd1970f7b4c0404d90dc8f77091c66d4733871e482233ec14f026e314a2b5c06b251104ee09d8e0c887310e4003856a8ce3092c39986288b8301045f2807f0f3e2f1c8af86290e2612c221cc4390122399a2bac38b091713ec5fc4439816a341a183c4571a2903762f68608816b03742e080b50ad6122c84488c10bb60efc8cf909b02d649b48469273008244448839189006a399c5ca8e771322) (ReplayFast.packedGroup 6 0x142442c492f882226aa42cc72f09692106208934a8f87449c52c40038f86000a3c9c03507ce2e5c3e493c125f21564088855e87930f9c02683c90afe1e4c01a88408f074c6c1f68782897b49241df447d8ade11f425e4835a47a12f2412d107239249cc936804303111fb601d87130e8642048ce47cb84da04fc120919f0ae238848fc45199fd214623ddd3b50f0709c41894773949e1d6c52642f18ada188a0a8caff0f060bc40a847678ece1e0c3e682f88ecf1eec0a8c1510b7d18d631a87530e361022398c5390e611a3e1c9868e8e630e946748aa68d17115c578459ba0f62a1c50281af161d121e4e18ffd140911e623c84870b363e2a342cb2f0fd919b626691d48b2717c42c9431d99e20c74336877f0eda2c7a336c31d19e22ae43b28ab48b3719bc800455b8482308a243c6670d023e3a23cc6850b8219b47d4433788f210220a8c7590ea60b2c3578706816b4e4c8ea409184d23842009c0910d16004c2ad85ef066e17ec05a815115ba121c2cd47159d1e516a370d2c31bf919c62038eec8c9310444124213a492084a2bac5751b5d0d360b1834c8c53107c41a45db80da2fc22ded07b10b110ee11a843a8aeb4b4c2ed456f8822388a2afc6f71805092e16a824a8a530ef421c44f98c86192c2ba8082889f36a45e3439988222aca15fc77d073109c61d68a1284df141c3e5424b85be2a7206dc6f912e90246009909101b617ec05a833702a2024400991cb23aa23fc5c78e432376187c2278b070ce106fe35886bf0e7d05d616882e10445036e2fd80b5066e0544048801323aa036c263906c81b7004c8ea85fb016a0cdc0a8809101b6092c8dd871520d9036e00980db007647540ba87730bf602d419b8151012241b42de8713086612c4324844f00be4f3a0bac7730bf602d419b81510122004c2f781750c3e073c4d38953037e1cc439c8fdb1c5e0b4415f41bf866e004c2fd80b502a202440ba87730ece1b8474841b784e209bc4df41758bf602d419b81510122004c8ea906d0e26131c721415197be2ff2048c151002617bc97180910c52092c1d2409180264b8c32481510122010451d93fd05a20e9a0a8c091002617bc3248773272e06dc0208b8f27fa14ec0a8908b242218a447f906d062e092c0df8e6102e6383c27c415181222e3c324853b00824ff400981b70bde1dcc9cb802d066e02d4908862911fe41b418b824b094e39840b98e0f23aa4e4c00881510a52302a0a8c1c928ae2b1494f815102ea16cc4988fae802300440608e14865f10e474941b78ee64a92048c013212224bc009809116a2192402086d30087010403f8be5005a0b3c1718ce7236206dc0214091925e0cbc19b8013016a17bc314855f0ade41b40489184925f004c8488649065e0cdc00980b50bde1dcc4a5824b008214dc28583a523aa188c5c69393095a24ba4a6c01115b5252e3b98a9481232dac5f5809117fd24be5ba8fc48c930cdc1fb8648918b1bec55d4859a18e422c0e747ed9162473451642f995f60be457e46078eea181a3ddcaff15fa1d8455343378026424419b47b3805a0e7c88a93d48ee715c400942f98eb62bfa107c02d041e0be403047678c3e2a440e746bd97c6273a347ca8d14ea0c9c55b44f98b6613e2324c0db0025181e3bd8781157514a629489648b7f1dcc2df8b010efa2aaa2dfc7770eea1dbc55445b3918a252c4a88321129916be53189b514c9161e8b985af13d1152e1c58bf88a5316cc4bb897889f33c9c79a852909590d060bf8340895b299c6968b010ec22aa219bc01323ba0cda1a2c4ad068a2a4a256c4ad06660c9c54544ad94de0c84539439187160e1c32b433795120cbe8e5801286470ca44a48ac312710c7667890a515f61d9c5534315925e0c542db896a862b25cc2d6896c81d303a43d9833714ee0c8c54741cda0e607345908bb70ede2af2074c38d063a1eca009c013016a3cdc2f780e9062a1a2c2c0832f219a4c9218ac6bd01d20e4418a44a386de0db417a90ba862b1af401a80131e4e16fc07484ad177e087c83684a1094617bc9df8e8f172e479c92c8315260202f41d2899108960b0c85744ad84da04fc25640e9a1de03a400985bf0fda2efc10f86bd20da17bc0268e8f15aa13e4525854b1cb513e60098533017a0e9428589be8027161c2df84f9016a2cf400985fb17be181c35e45878d7a1eec04b86bd002616fc27c85fb17be02d45f5860689f31af400985fb17be41b425084a31d1e00d492c909b13220eea256d06d171e17bc347824714ba2b748e88587243d11e6390831081d32dbc35e4013816a004c35e87bb0b7e31f404b8f1280271af483680130bf62f7c2f7804d1d1e213c2a584f908f200d4525885901d1004e35e906d0bf62f7c02692b5109e10dc1e68649006a004c2564933930226fa2a5c04d256a213c32493f4895b01348c4884f0da6152c8d84159a6763a1a009c5ef15ba41b425680350f3e0eec31186df08a6056456e91e30b0e004c2a647eda3b21af23a6c38b25611af63a686bd0fda24ca4c0c9eb0ec227b2499c74d1a71216677486228fdb1fb43a685bf18fd1fb69a2874d01123c523a6c5bf0e9a013487d8a888e9b1d342df808b0fd91fd604784388fdb02d463e474d816a34da39bc0950871148e02080072312148c36945bfa4a216fc35ec0b51e6d16fe05a86bd0e6e)) (q (ReplayFast.packedGroup 6 0x384c4c893010b92040a20bd345082e1cda20cc2c308961b9220bc7a700f24ad40369089210a4764548828505020f9c20b908d0216106442b8095151e3b3c3648669113d106604a8e790cc636e473a8e5303f225ac7374417812a39c21f0c7730eba1d8c52943cb855a229a06cc44d094a057406c922087932c9c3824391a4fe115c24742f9839a3cd20ddc5511a0d061637b83ca81bb113432740a5830225747b4808307020cda045c04d109e4ad49188be502fa04645ca4079811631e439b808b00f2216c2118013009a12cc20b80dd014a213c0c281810c0a02b601a807323124d540cb801b015a30444bb40a5882e01e406e88ff0846004c747813f014a06ec103d2c7211106ee973911b08a21f0c94f4197834e151472240dd884612cc2998417006a149403c885b07c2004c09f8073025e037404a8e811d0a3a246dd84430832125c0cb899c81bb00d4039884f21121f5c0268be51d1e49d4a158f410da6006c788825301de4b7c5f181bd03760d1438987bc81831b7489b407981ba0f9c5b285850afe4be402684b3084604fc2928207082e00d488487c927821e4c2e385c50abe1c4c1e484a90812152438f8719003602fc060807904a60dac17c931310c10be68ba8f2312aa0be2103cb35151103762058423040e0f84292857d0dc21a8c06e810b072211c420d8863084a1fbca1691a3149d03762be8417040e03747a08f1081bb050c370852507c2422411380951d160374744457d882e00d4103857d0b1a4ebc302c4b32739163609f909b0be63a3c36d929f006a013405f801b034a48c20a1c14f028638322bec4b30b1a081e02693d7040d149625984230a4a2cb2238ca130c0a03f46dd4207827e105c01a804d256a2f949af804d1d1e081a20bc42315110e467cc8deb179e390217aca4122710af60e68f22840f48c4a2482cd079a43140f54197884619e4516408b8966108c09f808b032e1f4c844803523b2089c121807317a204bc63e841700e210e46f68c8b04ca23bc87d9189002a005c41d8929057a32140c388ff07221a4c6718c2b040e0a7417f82f501ae11c42ac857c872323c41c8872f1472321a1c8cc5b093219fa15ed0fb00924224121803500e623bc2428ded025e4214259842309be125c1c8818912fa197442482cb13de14dc15e834490772f34642840b084601c464588ef006a01cc08e84090bd605fc5e690fb00920994844824317a2089c8ec84b3027e20ec3498ce3207a14cc14e932719121cbc4349388907732245dd8675190d1f4e41d84388cff105c7988cc9199e0f4c33f440187a64f8a0cbc08b009a1f4c84480351522476487d8227048601cc1e783e717a204bc0cb8c890e5e10043ca86751995098654883e7006a01cc427804d21f6421413047d3811617fe211855118b9065e29285fe81172a34316808b009a1f4c8448035210a2a448ec82270486213c03983e702f204bc0cb8261979a0464130801a832f106c20589b50bda0254706800d10564ce40cb9304936b025473b458d909e01342c647218e3e1c823d3c4230aa21e9a2c6c58d0da5215e42b80ff13691fde18f86190b651e7e2b6879e8b1b0b7c07783cd0b1a027c72b433786221c7c19b4261809a4ad4427826102fa41523dfd23d27fd13f608885f888e311243df40a588920292045c42300e2022a1efc72514b5022e0458a931a6e422412190850cc6106c76f847110661fdc79c83df09f911c6211847125392a4e2118071011634dc8ec8f3e8f3f47ec3cf4a8d951a025473c4a9196ca013401a9085278201cc2a48a6f109d2a3e6ac8d1a8723099467188ef21f624a4024818912fa0e2c1c8829d0cb217dc2fa8c070f792a3613292b50e6d1b263648ece80070ab40014a8ba3aa15c49ba4a77a7fe48f490a4a4f812a3832123c24724be01dc0188170947319d420047218e4210224a8c041170625440304a1f845e08c46be41e7808249849389111231e370c135913922e2079c06149459472251450f81b1149d04f67138dd5027a3c5a53ad3370b222b141dd82df236d29be608801a94cf1ca46b0451d8e5e14742004a65805a50440304a4d8e4e1ca47cf47e780361a9e36281a68c131a9c00986a487bb0f747158d6688031034304840108064d1c2124769949a141c3bf87710ed2287c5e58a4e8ad7503481d413d8a3a110c24c813d133911f639783ab093215ac3f387df100611f2354c66b0d5103b678b8f1b01da3c72218c3e906264ed42b6843108a5297699b858b237e0eea52cc57708ae2baa52ac025045601ba3dac4570f6928fe4128574947b3dfc69a8f9487c30f7c1f08f9494771e845034a2d93563c8a509c0ff0c0b3a0464980f91bc50f2e37a83ca8007000c30247eb883a1fac93f49f9989632e407d8c68936b03f46e549ab935627e235dc6ad0d7526ae4da8051135527e677b8f4e93df1f24980843f079e26724dacf4f012f026404b8c5c93573d3c77b925113550f7671583dd1ad926ae77d8f4e934f4cec617443188622f4a4cdcdbd140d26062a9839892f300bc9e091bf180925de98089758d6648924b6c415082235da4b5c0fd113d09c62bb89f880a30c4c9da908921c6014413849658082422401a87c9032a44ac03190eb03860b7c82e495198ca4452028c1c300a107060e0917092972c1c9d04931899e426a42cc4970822) (ReplayFast.packedGroup 6 0x14be0028ff88a5700147544529800a3d0a28ec00518fd12160028f1488bb00147a2445b800a3cda21dc0051e8d10e60028f48884b00147a74423800a39b220dc0051e9910360028fbc8817001477f4401800a3efa1fec0051ac90fb60028fba87bb00147bb43d3800a2ffa1e8c0051f890f1e0028c62878b001464843b9800a3bba1c1c0051dc10df60028d2484cf00147844249800a352a109c0051af50546289874902a1061631a8b02827b00d44c3909a81e71bec0fc855300ae1e3c2e140ed800a39fa059ce8f16d502667888a4d1e45000e11b8002811f4b0461c4079888603ca002c3dd01da02cc047842300f204f446080050026014c22e843901322fd47c08d551f46099c8c79107092e37a4097817906fa507c93383b881db02cc047842300f204f446080050026061404c8d55147e3e7a059c3dd016612cc047842300f204f446080050026117421c809917ea35541339261231e441c02080ed24f6065e056817081670f740c2808f084601e409e88c1000a004c017809917ea35547cf927124c24abc844909b222203b493d857511fe4db412489510c8a3e9c2e080b2830b023c2118079118200140098439030a3b02047c45d011d011e87c802f008e0fa41e385490789061602383e9030a0fb401781f11bf1023e1ee84390132023c09e8f16811f10e404c808e812f14ec280408f811e19d404b867500f223d4542409780f204f40178d5307e6025a047c60500f204f4844909b044e04bc047924926aa3c440cb8965079e147478c4197827a023c9aa908900f2426c211843911820014009802f220e44440218951104a121493992af11fe19145eb80b38082467c788899114ca4bbc86f918b0d1e3c8a047d089027a108c03c8005002600bc047804111ea441c8c4820704a62a5c0cb91b10159023e03c8575000b0f7404785ff00f204f40598005005e084c7f58079087202647c18f991e22355c1e8926d181e390413c8fa4811f0f74047813d016600141e9935304270e0c6ab408f8bfe10e40478423027a001403c83fd132a1a8c059845d087202646ab86e104250ff61e983dd88ba1fd21e9c07907ba0ff447a859500f202cc1e943fd80f204f405980050a52026425e8d5687bb01e409e80051bf210e40598099077e355a1e9cd710f06367a059c079000a00bc1e983bd016604f421c8099011e0f747f58d3287f3010403f8187010244e41fc826a87bb0f4c1de813d0872023c04c80b307ba424469943dd87a60ef42118079027a10e404c8f11011e02cc2fd8bdf241600141fe908d1fb6405c5838b151a9a0f74690933719de15dc13c8d5126e210ec1d28ce914390ff61e983bd00f204f421c80991e2202cc905800512c6102c84d926d2112259460783cf1e2e0ff451e8fa087fb0f4c2bb8669016601e401783bd000a04f421c80412416026453a852b081a0ff41568de504f236b21fec12f2416100453d861d07f9103670f82791de9102e03c800507a602cc09e83bd084610e404c8f1112c6023c9058b151a9a0f746908cd90cd215dc29582ad028e1a94200c56b150229f44a7837b07fb133c97740b387a60ef403c8005084604f421c80b3213605ac1fe89950d46116c109cc0f0846084a1fec3d3027a00141df80b3877a108c03c8439011e0264460802f1aaa35340598601162902ce1de8079087214ac1e886630836103405943d38bfe04f43124213945a14bc398413d800e01e2002c45d000a01e4003843901323c62076c8f500f100160028079000e117421c80991e41001622e8079000e102c21c864f013204f4905800503ce03b2002c0792416108c0038439011e02646f6840b00822c541e984010fe21fbc3d787dd26f647f40028ac124c238c403f413d88ba01e40038439013219e409e88f50dc104f609e867908ba10e404c8ded211201e40038f110836102c0208253042625941e784250fe2201486b83fd1e3d19e622e8439011e0264302464f80f21174003862588720264789413d88ba01e40038439005e0264047813d275e34ca300c3f3129504f622e8439011e026409e860126aa181603c80071a65180603c80071db504f622e8079000e10e40478099035218046998f41152e25e41e7845b083604f2300c07911ea01e401783f30846001c022894a8bff1eec03c445b8cd2116a22ed25100f110de3d08bb2812f230403c84231295019e1f48047078e117487c87c927821b8c81f845300ce031c05d93b7037a152203cc09700f107be230843703dd172608890b708a5171e21f8e4a8b1b4d7c369457f84da081412a933b043e267a292c52501fe03f46e645259c0203e475c448f8d263f0a20bc4a502ba203a0a1c1431942319c09a8c588287050c33e8c6083ff17cc0c08f6912ba48ec0414103809a213c36980ef0c4a46c2065c1ff0a2d02560978137220a33ca03cc07918f201e404a8e6680f3105c03c8423027e032c64185250afe004c08186eb210a426c24788108aff108c63e80711915157e24d902881974d142928079082e320c2af90850afa180462e803501961064085908921362f4495a884f050a0a0c3eb8c41191617ec3ca857f01f632022bfc8c711be0c6c468457d87ce2a422afc52500f2105c8468c828a8b0ac417245258bfe105e20b8736891f264435c91a682071a4c01a826521f623bc67180152136))))) (q (q (q (q (ReplayFast.packedGroup 6 0x287c9ff4203800a2a244268202846321d429984fd20cd080e0458195084608c420885210a3a1b6c2e184430f7e281a0f3c08d12a9065600284231e820596046883a82ab02341be4147811a253a045c485000a022c0a38e1b1075051e0028b6f1511022e046800501162dbc434408b811619fc100917f040602243c886e1078e412c60a9106811700140b28079972a20ea002c48501162e5c4b18005028e14841c7815500f200a48c788f5211205c4351863324c225442998aa680f3258c0f382310a423c0c418880900f2024c3524155929e25543478f0321ea01e20a3c8d10f862e7c33f8665105620c4221815520961f744008809126e216403c83ff09321b842838e0d182a2cac93085010e8e0f1c22a863d04ba218419783d9257d00160458b9712c600e42118521071e00140ca918f11ea422435186330a76051c553423181261fd20cac963172e022c2118521000a258c0ca81e7812619a20cac52101262e8c3fa8831046217b43328bbb10121b742b793950b81051e354932b12d500160a7894f12aa001478185ed0cca20c45dd87cf10121b940a3856f0616103c431408b890a2e5c4b184230a420e3c0ca8401008210c48e4802903ce463c6e190910c6643cc299808b11ea1b9c52e8a73154a1b6c15682671432102a045ce8f011510c64b1838f029e25540bb868f088603ec29791bf241610c42c5821307fa19ac2bb8bb28a5f21d435e895688032e9c211419588462e9c5db81e70a66106c4b1838f0a42424c01591c90c66424493a81030082065447a83cf080219ac3048aa6880314bc327827908012ede5cb883a976718244b74ba7812614725d1c7f51e0619a25cfc8d11e061f0a5cbc485172b02342114b8d88264a5a23ec06b08f92e0e04386008ff30fcc3fc4b75811a18025a8c2351dc52d2e7788c9303f23e5259acccd0aa631da52fd173141627ac52f876d138d2cbe6d085531a612a6628684ac830712ac0c1411b82364f0c1a240a3a67632dc0fb8c72811f028c015815b279e023a4d3c9a715312cb61008e808687021c7644147871e1cbc1a1413b828e04ea594c68d0bde1594593c65305b22fe2590d0971c7929fe1568a7e962b4e4c83d9300906b110c41a8a0696271c9c397871e961f1acca374b03a27a4efa57fcc6b01fa373a57ec7251a39217e01c844d10bd2b7e56f8172867717bc19d4adf8d1a17bc52d83650c452b7634d904485e310cc1784447894a10242238bfa85e34c24178845285730ae409b814d1a010ae67278d92834714b42908cc280b3028c01c8e3505724f3c2b081a300b2074a182c02b020e0c1403046eb8a2a14843754adb8a62127c897935695ab115c1e04ac5955a14b437d8908924743d449140f387c619cc0794ac38bee17d456f4a9d8886052407d8a9c9583291458e4ab380720fbc3d8927d07692a76a4d91a512452a56842800b006a01cc03a824302e2419c27e8a8da6024f041f78db08fff2a3466483d7195113f68df84fc8923149407d8c4c87830f043f187ff0921041620881048d5318b4354496d8966104c4b6894e95270f641f18e9a9523104482c4a8f87b20f8c7eb4a8d87b20f8c7ee4a85a0922f9a373d1f705861b9c9804a81a23645ea53ec241151529ee4b38b4a8733154c32f839882a318b40a849ab8a261bec0c24951a1a226aa49bc4111e061cbc8a8447d882211f2319c35912a10dde1bb863283cf4b4c0f347eb87561faa03cc41100f10cc6198893693f3215c4fc447180a611c206ad08301a926ae13689aa94eb101c90f4a4d8d6a2932532d0530025092e166824a8f171e2c0094a5ba0d2004a376cd6300251a3634680128c671bb431947db89a21f6a52bc44b14ad294ea0a8c08806f1ae401b4a4f8bda35120f8c03b03e1004621a801080870b5c0214a4d8d5a1acc357845125cd28fe9c9907b25c9075628f84ac83a307448ed81d481a715dc0694a3d8e9227b251cc56d08a244da50fd24d1005287650e83e307b23f4a50eccbf07ae3292509cc3b1ad606cc6cc44bf88ae1f8c3ff924e82af104c0ab44b9897e0fec25c40d5a18e03524f7c6610e9226724c2c0ff03550f2e07d83ca9307261419389828d2f0fbc34b44938a5a124a4dac1cd133f03a479a499d8c6a24824cac995186a0f8c6b6499587b20f5c61e40f3804203ca4c3c49b00b925e63339190926324c49e04005800a287a4b6c00512d902f600280bc8d0700143414977800a452a3d5c0050f551f1600287c492d700148024965800a40024b1c0051e4d25560028d7e929f00146be48f1800a35d2468c0051d59231e0028ba2918300145d34869800a343a431c00519e920ee0028d38902300146c0480f800a304a343c0050d0d1a260028688900b00147ff47f5800a32c23f8c0051e0d1fbe0028fc08faf00147a547d3800a401a3e1c0051d551eee0028dfa8f4f00147c64795800a3e3a3c7c0051f091e0e0028f868ee700145f64737800a35da398c0051fe51c7e0028ff68dd700147f746e5800a35e2370c0051d4d1b760028cac8db700146ec46c9800a37da352c00518891a3e0028cde8cff00146e0467d800a378233cc0051be919d60028ffa8cd300146594663800a3e22327c0051c9118960028eae8c0b00147524601800a3a8a2ffc0051b65170e0028e2c8b83001462a456b800a38ea2a4c0051f15) (ReplayFast.packedGroup 6 0x30c0d48001002601140038319019a096c0178041231201fc5f2942b0036069c35c86bf223e4e84925831107e630e490282f701d103360038206818714ec000804127fa00bc00383190426000400983190e82004c003804703520c640718131040e0c643d581a90186096c0b980cc82632cec20740cd866224ec4a080cd033621ba071c007008e06a418c8b6d01c605dc061825b0661038e9308130805306a418c851d008e001c099908d24da463c01484cf09a601d431980e3181e004c12940e3863206a40238b6d02960d140ce8199031e065c15688bf2642038c91341978cf21454364418f868a063c0ce89830a79052e18793651a4d04ce023844d000e011c242831903522db4128808d01860c64347824911e20ab41e5838f0d7a283a098c171231d04660a5814f0e6d030e18c882d0452092205ec71d02f6146c3db4079a4c22a22030c4ab0302057c204895d24ca020a023c041005e02f40238079231e4c04844910726aa06f40e1801b00c20464061817080f301e4078410782de31bc2dc40f1800e1212054c041000e0e1c89c8064808f00bc1da80bd0002441c023804107d202a41a0818101e102a600380bd07e6011c8838001002604cc294820504aa0fa4022802f008246245f280a90262065c10e82e5020e0c1618288af1466120c5154305860a22b423d8a2e860b11bc23688b6843b001c58341978de20c141724131826205bc49f893d08de11b4437948b128d04ce0208007231e081c54b819681e3000400980070a6611940c48a9704aa0814294845b084610ec3758a30815303ac3f39162808f49ec05480bd19ce0b7c167802f000e011c29980f102661bbc18985d921fe0872189c02f19ce262a099c0070f1e180418988f5026503c616f80f10d4e117a189c0410152001c16782df043a00bc6738060815302f4000927b015104e647f911a8267023447840a98ff20b3c05e8045005e0c4c1dd85730a661c1c0548407000e182459340a985c60b6c16780070082102489380a9087a03bc0428645229a28b41d3831c817b49cc01783b507e64bbc0038041027210943048aad026601fc00383a5017a2ad4550839f154e11fc294439f800e0e9429c84f7093e18540e64213a22a43641cf4139a20e04e46ff800710223c8c0468624827337fc01783b507e60c4c0038aad027204cc10984790a921bec3c74479805e0ed41f984790df62dd223cc08d0a5504ce23c80130266201433d854884270c4c01783b507e637fc5568139000e182457084230a52001c30480410a5a2bec0c5853909ee2bbc24f846f0812247402f905b0102073455a808d095e13440c985b90a9104e600386090d0621a4124821311e214b4352868115f62ad4570818b20b62bbc237891c82671a0433987a6826304c443481390cfd04c6099886302621a3a099c139026617fa076c007049215ac076813307bb001c2b5866301da152405b83dc8d4b09241ca8810804f148407d80270cfb110c53b44e98e92108428d84e88ceb0c8419388be8cd3154437043818702020a068c015001e0342327c013000119260af833712b918f6020910707e649ec05680008c77247c3ad891c8c1718d4578457d8afa320c305878317de1e6a305c007190517061f2904e893b115c24e910e8afb320c316857d0001162e2138ac88afb01045f291110c5a1e6c136871687eb0fd401793b32752019221bc4370811158e330819080071c9c001452f846e182a288c81b15950c7e03e831e8a0706b43a04501998a15dc65344bf8bda197c314443797b2102c27f4431801624a2206c6c10952102c28184fe881712a494844018d8a17e44b3430d861a2aca1ffc4110932495c5d743fd985a34343cc8d16878f14d47588ebb15323aca117c22f09090f160b785a8854f146c15343999f321a347cb432f8bda197c534426787ca3de211cc1fb03f23bc2118d28d26c5080e332865f1931079e139829d1e21054e24c815308261e743d187a120961e5c4038117293245fa0cac025029308e42a98a8500dd051e78190f50c91039e07390f51e050006000845c8117126c3f5406792d601c43f740018a520004033808b013b116c038841a81170984494881912c60984211852123b242142be87d70872170c20d83990705019e288800080b3303446840238dc219d42b1840c8013021c211400581fa0f6425f927e8003117429480050116000407687a70a42002433e8443029203ec01180590ad6057c8c7810b046221e202cc4110f2a01ac24c809d27fe29dc85a8803003e198c92683c500ce0f72011c0ed01f6052422184110a421e542f68249142201a4011804114ee15ac92893d707ba1f5433183ab2525002604587a70f2a0014004856b265a14cc93a932d0cc6056c20880ed0a4217b43b98bd504922844034814d00b221941dc92450472009496240099e821264035803908222f543ca8a11008249441ee87e91072252c04083f304ba18ec2a440018a52001410182670002057c8c740018846079c294808b032a080c2118267028e25b402085ed011a49449eb868f07fa1b943ea844302920eac9649293100e0004004843684cf001404581950406108c290802f04ce463c47a908907f20d9435189510a661d9c51642678846079c04581950406108c0a3896d0a420234928868f10c60ff4221806b0932)) (q (ReplayFast.packedGroup 6 0x69462b425b991a2c6c64341e98e9207a2124d3bd0c6d091e16f804917b508a62bb8af8830f061c9f3421d811a31720f4c42108ae15dc4bf87e50fc620fc40a84e509d6100c0bc928f0c7d0756142800b04864eac0b840319e8200c4005825300e9069e39286730df61c14560419b8eaa061c0d3418f83aa2e4c2568513204a07ec7cd4121802e29241d0822322b20d5490b40a9958a3c8a051c41d08423e0a030c2cd17b500a6030842323b201840f3802901261212030c03523b2079c18c9091270201cc054908901464c043e481e924ea4e6403086e7043a04449e383190d1a184c213875308124e4c1d2811d02420d140c7819b045107a60519301211200d403981e7063207a41238613081213240b84247806a01cc051930103d2079c18c842f099e05c210ec6190c3e134c178840883d3028c980803500e6079c18c81e90bde1a343118713167d07a601a807301464c040678449211a28e40f3831902d21f249c08637015242448ec81e9040e005c025859102aa315c16e82d305960a1c36591fb0e0e1c4c20486230e36109c1a2821d0336323404982299d8a3b3428483c68337087410f8b93131a066a10ec21f1e462e4c2a081d5169507a60519301006a01cc05f80c7019e112451c87c9270218dc84480a9212247640f383190be607a4217805b0c26187c53583a5068a0874365854d034b005c0d28bda843b4764846821d1e462e642938bee843b079c18c91d9006a42449c080730152422431b80a326021f2451c80cf018e02fc0f4842f211a08745a18c8d0a3e2d1a10ed1d903ce0c641d28035270202a4848821f2676024c10e8bc483d349ec32385f3043e109c1d28705168a0c2431185f103d227c477382290102020c025818725d22d340e68f2303ea09ca114c651030e01ec13582e12385028e8448035270218dc8ec80a92122087c0f383190ada185c310861d081210bc21683ad079e08a493a8169048e4cdc124825b09da0e9438280a284b7422430b84090c3a10bc01a8073098a14d2124c637027e3c5c124825b18be314459b8c8f04f229ec64b4249827e2fcc53d824884b73b6c7338f21130a3c4a123c0352112187430b8409085e4e0431b8246849b107424e42499c7e3e846578f7e81470924051827b04fa2ad4551846d15410926124824d064209fc501424d84fe26da124c3a91382270c4e2859f1ea5091e32982d909de45da114c1e70632422430b84090c3a10bc01a8073098a05c48448617081200d4039861d085e1314030853483cf00d49d789630152079c79a4213a4ea114a054c035220e444453283f10151079e4b19089006a01cc9c0909123b2087c638821304523cb40f3868d0c26187c30e863508124c043e484c92726109c7da8fb90a12161a0f3c22912c6424401a938123b231c410f855700e63c441d281e711162c541178487039a1a0413f8713167e0ea47d9422f87122fe2114c963212200d49c091d918e2087c03985f303fe2c541d2821d085e4eac0f3817114721cfc0e684f3135a13dc328421392c6424401a938123b231c410f8f110c5a19bc1098f2d0be60e9458a821d090e45540f3421d806a4e0458a85f32112184c30f861d08121f242138b9322ba13ec0414213a3b23c44337862d12c6424401a938118e2087c2ab908909be3cbc3a48635140a1874535930113ee27fc9c985991411083e2eb821e840f163404041c183fe091a0d3c389010506866e78dc91b9a2c6c6df419b8146150499d81d518d5065e0cb80550c7624820cbca0514021d6c50141658b0e3874499415597b601240c48a9e829715f466041338d1a17bc127824d00fa47dc311413193921d7c4e34119801606b449440f1948a03b6580842715ad038e972917b01da109c0718b0081db26c457d40e38dbe2912066c41d15a9030e43f936900fa0b0c8fb888111061b3443d83150dfe17f442a88470d11023e049802a80bf06845ed404392460862015c02b011a010a023c57710f9010e078851c805714740148963005600046ff883a805700ac28e802912c6010c41d8013005e01140208007008e463c47a85752312417c0af86bb0c7a148a021c02912c64d5441d402b805600a44b18f41107500ae28e8007008e00ac22680010026121411987d6805700ac28e8007008e02343c78521089a1e0a015c06d0a3a010401590f3008e10fc003802912c62c1c046878f00860c0c8c48be500fe0fcc1f4924b089a017c4b4808f0ad603b40a0844f004a0ee2021c51d008e1134000402d8dc626ea014c51d0052010c1c180f1005a0592028ce8f07a500b60168007008e4234936918f212225dc26784d3097a0144066852907f2030c1ee40cda31e133c6d48e051049030e00386a30a520fe451689510a5a1d9a021c0290086030c00383b902aa001c32782068187010c02080470186463c84480bf018e0702061c83b011a03c2021c0290186033418c8043023205dc00383190c9e095c020800706322f943d987ed066e24ec4a483211271010e0168da90082001c0238319231e42440b89261211218cc00081110d7614cc888834121020c440219239041e0d143758b56819b001c1139089045e20ea061c00707720c640008013011a490c1be4029863206a4014851d0002011c00380410026030c0888b6d2102094c5f29089062204640bb83228187) (ReplayFast.packedGroup 6 0xb945a68b5916aa52a459e41a58cce28520abc66d0ab5051e28e8697004e30c40ab862d0a3a06a40d2821d18f21a6c216824b24f6061c31b8591027e051ca4a8c7d19022ccc6468c870aee1bec1728667162e17849e441478a3a087463c824b02ae1a6c31b814703ee091463d41f78c5a16446468c8718fa199c8ff41a5834a055c641841305e231e428e823514aa1e5c404862d040608ac0d4821f0c6a32346428c870e92143424b81f713da12dc50289a5084e10fc30e83b285e314740d2825b8a6a41aa11ac14d18b906960d1851d040e051c835869b0a624a1c2168157034a328c79a8f2d1e521d243338915218e17842cd41a582ae14748358531040e4a1c34d8add20f632046428c8d0e9224546434157840e322a0a3c51d028e0c6410381a3034a061ca498337029625740ab8c4f0f2e20246408a67191906960d1904f079e1a6c98b820704961644835850718ba051c44586350a6a06940408c851916321c11a8c8d04531d24333839315720a0c52841a5801e2ab40d28f6b198e331428094a71969069601e826d027e0694114825b18f909e69df8c25251a1e7c1dd422998ba32ec6658cab19a21bec13c841d15aa313c2238490840f1e2c0d14203840633343358cd0840719bc3408cca83af1c4c83741a398f231740468147804e30c2089c5ef0b2503ee0468c7881471d241144033866e05fc1c04027873e009c2fd80fb0a3a422411381470296028c8e382430066317454a8c8b190e17b432f8bbb1909028e62e80270346325c0a38c9b0bda03ec0a584110a3a4224113803500e6143c0518c5102be00cc4c48bbb07de080a051c0fb028e052c01381a3192e143c64d84210bda104428e803500e604bc089817b001a200c0eb91c1006610fc7a0930d0146324a0d1c147004e326c07d814b082214740528c4f00d612640d18803249a323c19a87930c6d068e62e80fb028e052c0138c930a42029462784110ade4ffc01984431e82310a0a3c51d004e051c34a8c78828f03ec28e842f028e002c9888534828f009c63c40fb804e04fc01a8c5d00560ea409e83ef01f6092c0a3869504ca23bc2178ce3270e249c85683ba828f317401580fb210a00d403985fb028e10bc0b0c4cf098a2a34204414798ba00ac1d483ef01f62c5401a807302d64234842841924d605a40138033021604f484485fb0cba109c14882ef0c6a222c0a383bb0dde153c6398cbd0322311a0a3c02b07de134c1d6834511ba20f459a40fb98ba00ac1d483ef079e4234085803500e605ac935813d004e324c6218c9905e203ec29880a88287130c389949e80672f4478840278052322462e80271e8200cc93a8c8119061484627814318f612640a38c8a828700cc0138f4124ea320c6448c5d189e12646408521028600ac13684110e660e943a083df0976202c40b8c8d0cf61aac55b86fb0d22321a013c02702c24d546364161806631741368733273a0e946408c5d0216068c62080fb11b6029429a403398ba09b4846810b040e0ee44fa908f26ba00ac1dc935513ea05840b48c810066423c8469065075200ac39983e505ee03ec62042f7805628fc09788cd11c20f1c29884cf09a20bdc1dd88e3039619d21e3c02b085e236c02d847f0a5a235c5ac8990877309b41df420798ba00ac846826d006a0ea41f783e524d6313c64383b9007a081c0408be517b649ec298840d05c20b342008e4c8773322c1e78c5d00560f9463e866b0056107c2bb90b90fbe1f943d7883f191231042f6871d0c7232143a38531081a100456d402784da06a401483bf004d0ea64988c5d085600aa013cc83004e0e7e0148c88804f31741cf909b02be313c7a084111882009c640439f805206a41369242861f1cbc0a78411061d0e3e0fc81fb1ca90e2624c883485e70f94177c49f086e1034200916315b60b6c3aa42ed85da2aa417988da85db0bb4177890883db07b42f243878e5e26e44d9831b138d0dfe99d8dee86ef3e9c7ca8fa91f3a3dfc71f8f110bda107c23e435788220f0a074c2fd067a03a20f0c1e1240203a2060d08101821d0a175c25506d10a8636a873a84ef0de41a3833681bf0e2444c8427113e037c451876f0eee228444983ef0f99037e1c48899084e227c1c388a520a2221c1c788a10efa224c6198bcb25722bb41bf89ad112e45341ab864d01be223c448889d04ee0a841758376871f418c36a82cb21664ac429889ad0bde29121c3c7630eba1dac1c34389871e0e24452438f871e0e7c45183a911421dec3bf889f11261a445e543a9873e228c2ee9377113e1e04449439f8ee21dd445085dd113d0e3e1c788a30ee21de445087cd11250e3e9b9838f073e228444f877f159a224c321837f0743122c041439f8ef61e044508a2711250e3e5a48bcb11421dfc44943898ebe1d943b68387914622849bb889286fb1f3438293730e1a224c35788a305961d843ab88a48683014c19880f901fe380a198caff1d7504669668118826304c43bc876d14150c869c7831380621722188c4070ca2102c282430f9312100c5a0430395de09943e6908b0539028e64b80a318a2323c3da8c4285ef314c7968c9d193e02dc65142f1992e314464782791e210b7e83685ef0f161a340148b2914b6188c39c84c723ad0b663a3824c834b2d3c5ac8b3d16aa2d0c3338a58805b112c222802d23e2))) (q (q (ReplayFast.packedGroup 6 0x13fc25384530db20c2491b91890d4102b60c6817100de42241ac8365029a24a418c81e726aa042c93d84f709e2102406491bf09fa4624832858f015a469c03d87c9084e1962064d08927824c041f7842722fa2c5406482bc8443092c85e85f90d721b1c8cc40c98192237c13d889e819309fc13e889280df06340298c6f02de0884037830b087e28940a68025021603240bc84f504ee21dc8e3898f08d611b44398881084e28fc3e6937310fe0ee49148870819310fc064807f001e0ed41dd83ef084e4b6c83d887f10fa22042cf8ce508863642185c06f044249ec0c6816f18de014c108814d021621d48df86470616032403f8083001e0c444b389ad08a64c2444286e30db2220c43d87b111021d6c2c78da10b3221f2185c18d18de01bc0b78211021621d48df814d0442014c0bc84f7110a09dc12591c7131e163c4ca939310fa21cc4408427075a21fc43d85ab0c62367a13bc025162209dc0498e0d1336335213bccef13363362037c05300dd08860298277044201be08b806e84ef08440854221a4f606340b78c6f10f2053421583ef044221d4323887708e64e4c440422188d211fc43b888122c61acc38241539a1207ec68b411781fe03f466a4053831a014c037c2110049014e1108e0d00da05bc380806900a603f46e28413093202246dd824b238e18dc6e48341131e36fc2c88dcd0cce15dc1e1896f0d36372a029c05302160884036816f0e0201bc588824b238e18dc75f8e97131e3b0c2c8804680df014c08582211c1a01b40b78701011201bc12581170886471c31b8dc91b7e263c2c880471b99045e110870100da05bc706808900de49ec1258053021621d48df91c70c6e4e4c54986470b1e2204439887710fa0eb4239887b171a16644038a3b1b9101be209801d1b762e64221899b140e0e240bc879d0f46054c391904b0f2e3c4408b806f0616089c1b6927b01920dbc143944e84430864108c3f1005e4c72100c00704310606255840903021414188838527d506360ad80791e09049e2da85111a8501e6409941d00f209a493080252422056c255818122060884204914d0c8a0c440758127025a07ac13b8337213a057c1a7834b0216080493d93d724720844444818d1151084600b800f040a2174108907b039a2da2100c02508e2023404b4079902601e42558201079e1024322842c8403204c134807924c20094908815b09560604204914d0c8a0c440758127025a07ac13b8337213a057c1a7808504020fbc93d91630d661c140e683539e46022468e4347a4f6458a100c10b004a22ac514847113f219ec19841839a220f64686409781fe36d2042cd070402399a03cc11f0956060404b8079010a216c0758127025a057c19b853b0305021603c9261012e06041a3808510c201241fb864727810d1e03c82690c92426a03cc15b00f107ae1a991de82b7060408f815b11de00020add1c70302020c13293d70092003c2559103002a08840c381eb014a049c096804d007a001c01284090e420cdc328875502b60d4c1a3834b08aa458c323810b0d6610041da91d507761c1430783cf061207340f983410772007402b87890fba0f2c97f83d3810e3b621e5c0871d410ee66b98da11a6206ac6d3411f92ba454c08f83b8878f154433f43b9824e058c0c084ab006604b21d4cb2d1a210e7e36084008703290419e4303848649ba17bc68d085e0cec88342f18986188a16bd2f701ad050628f8140821b042c5129487124e0b5c164810c85634eac298849f08c50a6e290867c8483243c2cf8912846b2fe40e6422ba106267210ec093004908660438024840f0fbc01c83b484071644a2a804b010107de3a4890083630b44170821b0bcd05160a28878804f1abca4e4025804e009461841a38a6248ac1b28684804b08740128c78829b0f946e8414b8d2a051a0a4caf726e62bd20a3c42f238e18dc136813f049610b413290fb19c6020c0078927270e4b6c1dd40e38e420c5a058c06b07fd00ae20f83fe804b00ac28e80251906038c05880fba75614c434a82ee81c71474065c3eb0c6d02c6642851d18fa222c8e38c8108ae147464685130056322464386730df607a464586950605009628e91c70a3a02c40128c5d04ca020c0bc90fb007a4d1463e8695049610b421783cf1902159c3f98c848163009c11a8c30804b009c61880b118da00940158c891916105428e8149238e321a058c027186231740a6851d271e32042908c8b096600ac6448c870cbe02c464687250df6032c2de8c871902323437d851d005618dc0718c7d0ae60f5c07840cb805632243928227047a086463d88310726209a058c02b1912322c643865f0966147412580b1047a31ec39787ed262e31f42c88577163102c60158c891916321c32f8c810a420a6c6438c8109662ccc598802b191232342de87250df62bec58e89730a6a06c493d8209053d00ae06581a316662cc41038c8b004e30c40588c8504823174015869b271e1f2c8ea89fb1516321c0a5843f190231f4624841322d9032e0a38c6c8163051c63680271862317401580cb18ba02c412081a2819714c483580fa816303ec0588c5d00561a6c136813f0ab647542b8803b209a1b7c5a180cb23f60a6c93d85451b6d02c662e802b0d3609b4103824b0be60a6c058927b0b7a18dc2c8813f0ab647542b891bb0562) (ReplayFast.packedGroup 6 0x25e0cb80970256199c3398ed482573b443308ece812f042c04b802482474efc0928123004e1c12091d255277e04940a6808104420a04141825906120d849d8407b82b64f1a00dc007003205f40ad824b279601ec9e380070496042c0a6815b0eb2049401293bf24aa10b4217809f0442009c6d883cf0a0e1c1400d8163073a136c2fc86c508c20f340918097041a0c1475b8eb51cba123475c4097810e025c0d28d6f1ad627bc6b84123800e042c012826d06820ee409180870419048e43788a9116622d445b88bb03260dd415f401ba77e009c3828db10066050c16189b505fa27c400d81c10682211481a401ba5c2286c6a1401982b610bc29a84cf0032005494c8033000e092c0ad817d085e14d42678019002a4a64390807b007a4efc21683af00e60eb47ed84cd079e18dc9c9814d0eb2049401285f90d720b941ce92bd039a0a747b5834103e60ee400e80570f121f740438ebb24fe3a8200cc15b085e14d49df842d075e049400c8123278a006a00cc17d029a0494003824b02b610bc29a93bf04420b44040844b094a133c21683af00e60eb47ed84cd0c6e16449c98759025600640d081bf04120bf414081e105f106fe1688007021601cc125802513e206fc11a944f14920a0c0e0832911d107061f089a500aa22ea0dfcda104023b4a0d0d393000e00941ce92bd039a0dac1a082c1077227c45c24125a0d6413c0ad81250a6a2b741d693b8831b1dbc0cb4159970a3682092c15b20d61a6c29a815703421e2c34d814d0d2e056c0ac8635049641ac29a93bf013e04940c68007082e042c0be904f004a09246df8ea11d363a3474c8e9f1cb206fc15686670e920cf454341bf9b7e3a8474a8e9b1cb203f40df41a18f161a6c0a6869702b6056431a824b20d614d49df809f024a0634136813f000e105c0858507209e00941de9247184a055c3cf82790e6a1f6c007808105020a0c0d083411da63b640d58e64834318d41e782350df206847688e630a4a06fe0fc80de834339cc20f803f077a2c6c0d08eb501fa2b520c6c18d178904960038025010e05640ad86970c6e491c83585350d36055c136813f000e105c085824b0f164efc04f92550c6a413c1e78507004a025c1dc81a5016604946b68d5b1ad635c413c8229235d069601f81a51b0e367c6cb845703ed06960d28d8b1b36115c37d841d078106562cb85ab123105660ad906b00fe00540ac8033025a129429a415982b2096c34d8ab104624ee20acc69b0d2e05643c5824b109e1644003802517d218d4043818d92f62ed45e08b1b1771056603f800f24be1a5c3c5824b109e164434d81590dee1bcc5bf8b6b170e06045bd8b1b1715056603f800f20d609b409f815b06ba09e429a414d84c605fc0414107829a03ea056c0c313e902362178289051e4cca03bc073142e01da03ec38f02b1011e93d80ad00fa06348a989f518de08440a6938f004a042c13b8a3f04da092c0c3898f027e16440238eb1175a38346888e951d6a3ae4104806b0932104c08383c30d363ada023c08d010e03e46c38d67008e362a046cce1010e023401280071bc506360c680c3814a4d540b8407d815a030c03e8211213604ee01281139d76021c6c6407d818602b403e8eb10422426c01280871b0501f6056807d0186454c08984110422053484d802518de09dc8e3898f0276021c0998cf6827739746888eb9032a3ad2099c49900d610445d780871006359c9268d8a82273adc108909b004a021c6c440c3831a0294218824e80fb01f40c681ff03ce0c640b8407d80fa0a1c05680c3022604cc13b83a7004a0b3488882f7262504ce143927b000e092c1ce80250266021c5d58bad05c904ce5b98b7105c9044e8a980c318de49ec4e782870be602b41d2916907462c94003869b0f16413c79482fd060200940898299064616ec38181bf16a20c5495d85e31b0d044e14383a306020bf41d2869b20d6092c061828301064ad427884090c2e044c18a85e31d6a08046c340c3a646483c1d2407d815a01f406181ff03ce0c640b48171038201cc03b800f027616cc0998061057504ee18c813b0ff5030e061818d831a05ba061c07d015a454c637827f22a617cc0c3869b0f160c5c0cd80c30c56189c25191f70fee3ca2061c0070216009413682451e5216cc36882bb05f60b9c0e68341018501f62f9927b015a07f414d800702b6092c0c3906b0d36042c0b78317053e091430c807d0e7e102435686b50daa13c4172808305020c2214fc29f057a21441b342bd863e3ca20fec1ff03ce0c640b8807300ee003c30c861f03fa01fa14dc0ad04ff0844014827d804a09de13b80930112344213bce81010e3532127c0ad1cde084401280ad03ab024c78b40ad8422007e03780ad0106063403f800f00ea01cc0ea801f04fa00940498dd4803f09f40c6806f004a02b4041807f001e01d4039817103aa09dc127801f04fe08747138f1908220a6a13fc21d1e3d09f60c6806f004a02b4427808300fe003c03a807302e2075413b9355007a38346dc8e53003e39ac7388e6707b2281c0fa9140815b0094056827781fe03f46dc40ad80de426c085806f24f606340b8831926aa079c494814d21120d7c1ac80ad085e10ac1f785df04ee4c044ba9163162a1bba13dc469112d09de217927b0c8e09dc27d864309fa102213bc6bb00b6)) (q (ReplayFast.packedGroup 6 0x4ac4388846125ea1cec36f86ee83fb00640008265002618b42858537000e0094136871f0c4a3dac3e986870822125c07f88430f8e07f43e2872b088212d440187dd24fe4d141e841fd800e09b44848aa914c2439c1b989e903b2097a0fbc5f70cad079e343884310961f1c3ec825f058a09d20f0cb8311e106ee1f392f8828b14a4003802501fe06ec0858145078d06b696692ce834b0b3c16d817d1611029e0be80a68013006400380250012006441d4067a30e2c22011c0190052098484481ad00460164033822712c610e40d2841a80a301440388837101d06fe0288071101d069632f85ed00e22eec1f64149852205220cbc07f0106003c1428074830b12cc392892b159d053620884b921ea180a0a4c24b0516513c8ab8080825b115c06688fb0b3e23e2092c0071052439c14e40f59b36284c6cb40dd81ea037444e85ad121d03d648b889f0b3a244206ec5970b46226a051c5b306720cfc1968a6c8033056c00c80978d2a052c9e3407b87b64f4200cc0190d3a18dc0ad80970a6a01ec00c869d024a092c00380250b22028c7b5901d2042408c75d900f1f9e143c24b8411007e0f6c2bb88670555028e00c869d049616440ad80970a6a01ec0928007004a028c80490131d6640548088fc90e4a26340d985771e160524842808722dd028e0ad80970a6a01ec00c869d029a1d640928007004a028c75a901b2032402c4c687490e4a2c140438741035a361a051c0190d3a092c2c8815b012e14d403d814d0eb2049406e8eb7203e3f2c4c680a281bb056c00c869d012e14d403d814d0eb20494003802501ba3f347e387490a1a1c94582850301b1037600d824b0032016c0a68007004a04940ad869d00f6037417282e71116164404b85350eb20cbc8068eb90a1a1c9407a8741035a021c6c540f5983e3074003802504da2c145738af70e96116404385791b160b1c8448b15050a16ba06ecc191836300460b832f184101ee00c814d02b6061444580dd012e1a743ac8125000e00940cb812d0a2614d473c8749027601ec74d86fb150501ee07a85130e922ba409d807b10d621b42378e970e4a10442f68404825b144c003802501fe14d409683e30df6033454187491faa3f7c54e8df30016021c6b8412d800e009407f8f3d0a26222c003802508ae524447b812d0016042a0cbc0190d3a092c0c2859101ba025c0ad8125000e009429a819701fe14b40d281bf205e1c940438d97001606b40858741121506fe2968007004a03fc547824b0b221bec0d081bf010e15dc8188d9b153a002c70341bf800e00945478fd9153a37c400580871ad506968128fd1204e1bec2bb81a19a4624120cbc5351d7a3a647648ecb1d8e1c9428f86fb0aee05220c2c01902571a7431b40dd80321a7431b815b1ed6025c00c869d024a092c00380250b22222c06e812b032e03fc28a8535030a002c0d6908502161d0479a80331216233c84486e7052219d20cbc88b1d423dac22b85351d8a3b4c2848a788257006404b815b1ed6037434e8125000e009403480871d423b147698ed7082228da06ec007004a40b47f080051c16002c0d0409780321a740ad801b024a092c003802524aa4efc04f809701ba065c09581a187a6369a0cbc04d0e5a0f32095c15b1ed6495434e888b025606166b98da11a3a115c2bb9207084e0892095c15b11163dac9df85eb0d3a19740928007004a01a41008ed31dae3a8420a84570aee18a43f5920709c252ba06ec09700321a7412593bf013e49540a6815b0eb2049400380250c6e222c09580dd025a25c40aec637004a04ec74d80871ad904ee3a483d908ae162ca48412d9b3e021c76840dd8c6e00941f186fb02ba04b406e8d9b1ae2061406640dd8df600941f1863702761d240f48d0d01fe064c21380dd021624320c9d0ed021623b209dcd6b142615dc09d8d2a82bb1bec01285070a2614b406e8ecb1d32042c6e381b30aee03f472f8a3f123104b601286fb07c618dc096815d030a03340438e9e819b00fc066418581ea217c292415d84323b2a096c6fb004a0f8c31b812d04323a640d985771cbe04ee51f8ad3084e2bd2096c6fb004a0f8c31b874903d2021c096842707922b62096c02501ba042c6df80fd121904ae34e8007004a4bf4095812d1b32368c0f48d6e825b001c012812d010e3b52096c007004a0d0c37d92fd0d3a092c04f8007004a1d240f480871d3a2d9401384270e0a0612095cecf010e367204bc12502b6006432e869d24aa4efc2f58097000e009431b812b2032404c80f8a691f9504ae0ad80190d3a495404b8007004a04ac06c8eb3010e3612095c007004a362c0438eb881b318dc06c8d87065e359a06cc0d9010e3ad206cc637065e021c74a4097800e04ea00cd1c7003101ee3a49491121a03fc74e401b809205f403f401984da04fc00c807f002a003c217801b00f64dbc3a2401b824a006403f8015003610bc0ad93bf0a69006e203854321d204b200cc15b024a05340be8019003601ec9df842f01b21344972815d000e042c2a1907b085e141c21683cf0496027c8428759004a17e435b86c10c6e0824230809706820564091c123123a227c2d389168247048c44e859f1141048e2d185b7123103669df812509b60284972401b8036056c06c93c6803700640be8125000e042c00d807b277e048c0078db10775) (ReplayFast.packedGroup 6 0x18dc6b540279b2e345c6cf8da119fa364458585ed084205ec2088a4711e500366798d0d1ad235c40bd8137082217b4210800d100623cc6b94003800200240018027237210c2013d08500a21a74773819700ee1a5400585fb0012001c0128427011a42241218291050a3b740b4817101024ad4013804914d601c41a280750c6a008c084809d0942119c05381310e4e015446488d30636238a053ce651e023c3c786819d033212fc27188d8813b1a5431a84270d3a3b9c2fd8009000e009420484d51b6210fc5cd809d1cca38946e987ad1e190276098872704de167402a891a80eb4ad4177407185762db49158022804f1c4c265873d004e1022028d08500a2046476e40518bf60142033d2bb0a8e395a028d09b063210bc005800900ce05c2001c00100060142033c4c5099e10248428147151901660058009060601d2028c42f210a17ec00c93ab012e058484d4003800200242188077025e1a5434e800b0012001c01292cd00a2000c6ee8f711cea3cbc11b80aa80071a540058007004a000c6ef81b3027a375a001c007004a07e42a992cd0cba016473d80031cd10166004800b0d3a1a5496680510bf6001c01280591e6a3ccc27481071e5901660fc8553174a1f0429740519c1a36ac71c8e371c6638a42a9856280330024218400180320004028883b0fae01641c1865d00ce20644b180090846170c22e9089050a4ad422d807108361a4c21284390a4e260202cc383013a106c0388058813b4b344b187d7211a19740038693268a1094387842303221b6a033c009125101668448285256a116a028d0851075000600c883b0012000402c9085013a0004028826d027e0024003826511de43ec8c4802300920b944be838b053a196485085cb0ba21f2202cd085006a040a000c05900ce00044b14067a10a109402c87d70012061c18c824b00a209b409f927b05ca1c9c211841b0b860e0c09a839300e2198411b845b256a019c55b895b0e821344553852d0a51019e14183010ed2251202cc7d7001243ec007824b00a209b409f818724f60b941328c2700b2258c8b288ef02f2019c66d8227084a123c1c68007004a108c2e18383014e117484686db01572e9415687a50fa251ea053c4230a4e2ebc40687b9033e03fc2944067884a092c028826d027e061c93d82e504ca309c02c90fb001e00549a288ef0012001c033892907ee391a033c65b02ce03049c190ad12ea19549c391270dae0adc22882d701ed016600383d504864f2a011c2cf244d0066014883a80271c3448e40098012006402c89630026001c0128029211208fc92a927521362f3437387410a6e142c0338b1308461b6c07c80231216046c47740678fa61fc439887bb0e5229fa02cc059001243ec0af8243267d016600c805900034b340004059802600640ec816302b6019c34f80ab0cd2016429485390a2605444b288d10df6051406a8afa80cf00640ec815b10450166801896b0cce2012009c013014e006402c8067000e00940ad8539035a1752055c0190aa21892053c1bb00ce00640ad8539014e1a64427817d08c2473c35986c102021cf40b181ee814f056c86280190a72019c0558263022a040405384610d661b0495080670032004c0df84a504da04fc0b185190e79029e252817d014e07ac3a24115a18a12948e7817d014e1d140b18336820300640ad853912bd02ae0ad90c5003214e400981bf00ce09b409f81a510c211848e7817f207a04042c28715022a02ac4af411580ce006400981bf094a09b409f851881571b04359873d01564c1a080c3e716c902ae36086b30e7a43844fe401384ca1a4c009804d0b022184a1390790cb1004e1368019027e09943498ce3034a019c69e8013094a001c0128115023e04a432c85830156063470b93eb230e119429c810102160e7452186ef03c10636055869304ca019c2528115023e04a469e8019000e00941a481018a720402055c69304ca019c2528115023e04a432b85f70cb2338c00c801304da04fc36a85cf224e1cf4055816313fa06d487082968253430c3a693ea823f1a4c132811500ce00646718539094a09b409f9134822b047c03340f78b7e181c07b87790ee22ad207bc607156e1dfc58e406782b60064000818d01ee0064136813f002609943498ce3034a19c403386590b060454136813f230e0b941cd837927e204a2033c26d003204fc132869319c6004c84c8067022b0e74132869319c648d408a8258831b03dc1368019027e001c012802903b209943498ce311de336c8c48287230e090c146932705fe0c045fc850b0a6e10942c380551212063448541d98032000207bc01901ee14a2080c31d1022021c31240678e3209b409f91930e9e160c03340f78032142c29b859504da04fc00380010c5a004c132869319c606940fe91eb03ee03dc95b81e681ef0064000801304ca1a4c0fe81f7000e14dc285826d027e338c0d291eb020218b401280ff01ee231c46086050c4a1f0c3928a6315564cd40ec81dd13d6173c57b41e7920e22f446d88c303ce242a0fbc2a10e2207da0f3c37306661ddc0f34101804a0b9c080810f11b60ba446141fd84da006409f80010d26099467181a50026142c29b8595000e00940ff862501fe08340fe82e7021e0bb2106c26d027e1a4c1328ce3034a001c48392f5091d07fe2df831d161e)))) (q (q (q (ReplayFast.packedGroup 6 0x2c8e380a28027000c73b400ba38e002a006c4990785002e34a807480070804000c0030002002c87d800f02960162001c00d0002002c132808302f243ec01e878b268a1a5467180030496002400380251b1233fc5c08d6f1a3248dc1ec855f1b310036000800b21f60124007826501061e2c34a8ce30006002416482cb0046028c9d5848f07aa016497b8d89001a01ba005c00b00020064009400b8002004c01380290016000c0048007004a4b3479888571ece013c7288e091daa40e409a83930179013e00180130002002c0148051004e4b347b380070216009442b80091eea05a4798863525fa1d2448688d5028639dc4928393064e2394465828720e9009e014800b020e011a009c0031a86014400080090d36009c0c394930be601bc3aa8013170e346c6d382b9238e28e48de805d02e61cfc03540138002009ca49805100de1a6c00480670166004c31b804f1ad234346b68095237a017433386fb02e625ca033c001238e019a035c0db12c2334c4b94067877a000401381870be61d54a49805100de1a6c12580090b2228e48de804f29522dfc67e8d91153601740b98d5f0e7e1ca44b0405d849609b409f927b030e0b9400480e30be61a6c12282b3073a4a8c1b4840923ca17c44d4404f84da001c0008051027e009ca49806f0d3600945c58d1d14fa03fc1dc40278002413c835869b00a2092c0048007004a009c009802b02ae013c6cd8d971ad634ac4c28d14809f0024000824b0d3641ac82780130056141c0288007004a017404e804f00ce07a467e404f800241ac028800904961a6c82780130056027400380251a1a03fc035402b809a213c95a86d3005603bc027406b8c6a01746b687490cce08ac48a4067a4fe1f8c40a84570936517c11d8d1c804f00048e3800120d6141c0358067004e366a035c5c10001019e028824b0b2234dc0048007004a019c6c78cf9093608ec6ca40679a7e001c012888b00ce0fec11d800900ed019e000904f079e41ac283869b0012001c0128ced007e01ac24c8d3f1a82022c126862f14b1014669d802900063d52015c32b013e0bc40334013a38e0002001c001238e000a006c08104960024168821707aa0a740b9944f01a1000e0068001262e000401580a3012e17b40098003001201441d5841f00f6345c67e8d910162368203dc0510002092c006802b0146164404b85ed0026000c0048007004a197c2bb83db00f62b4412e8047010610bc8de818b011a2c5c575847b1a2233dc6c181331b190146000802b0146025c00980030012001c6798d731ada35a432f805081474d144c740978056004c00680030bf6000400380251a36367c6c98d8b00de03fc98b8d711b4e00fc0d380f3149a34ba015c0130056003400180010012001c0128d8f19f610440358499238e4c5c6cb8d6b00ea0f0c6cd40138002471c009408d879e001c012933d122e097467381248027000c0158001001a4eac68a8007004a361407f8f6b16f62de42fd824b001245bc04b8d971b36197c00980f51ad616446958577147e2c5a009c84f256a008c27380128057003400093170002471c00684df00ea00ac046409d9a36362c28a802680ef340c68e817b00ed01ee32f807a80ef340c68e8da11ae6261c6c640758496002413290fb010601243f0402b89be003400180010012001c012842f0c6a222c2838027084219843a480d90c16115c6b68d0d19e6245415391bd19b9009e0048007004a340468d8d71235a362a006c09d00021a7434a807700ea00340138635000600240038025111600ac0518d011a3635c46c5849b02f600fc1ed9028814700943a4832f01b234344ca85130df603fc54184270325027603b807500021a5434e808d8006002402ecd031b4e34746d08d73093605ec02e8d8c80ef04ac0004075804e000434e805b0006092c0048007004a2dec68a8f6b00ea013442792b517ca008c273938522de36149e680ff0a5a347c97c40758006009c00086951b3617b434e8d971ed6345432e85fb0012001c0128a6b01ea35ac695857700f6097451f8083269e45bc6c280ff123101c63a489ab01b100ae6cb8d9f1b4205746c340278002003429893150d2a17ec179400d80021a7431b8001001a061c93d86950d3a016c32e8003049600240038025004e00ac6898d931ad236445bb85ed03660f6c172807b1a5209741048149147e360c14a806f0df614b411e8849056a038c6ae8173014603b2015c003004e000434a869d001201c468b8d9f19fa35b42f6806b075600aa038c003004e1c942088001001a061c93d86950d3a016c32e8009000e00940388b5d19e634040d983db0f3215dc2f68ceb0fbe4cf410490d704ba05249a0942480e31c9432e802500a2346c6b88baf0a4e00fc1ed88070ffa362c03786fb01fe124c8de80ed01e610fc389861b25ca34ba028c49900d61c9420880250bda0f0c6868baf1016201c6b388330ffa01bc4ca80ff0c06171c249402780021a5434e8009000e00946818da71b4236542bd8d72801b000434a869d000600240038025004e293c0288071001a01d46818da71b2a01ac24d835680eb10741d580030012001c012832f1a02346c0588d9280e31a5402d824b0012013442792b517ca1b4c01193cd25f2019c027405180021a5434e8009000e009467d8d9b1b1e01ac20884990786) (ReplayFast.packedGroup 6 0x9402292e507664c6489b83bb07de222c007821f23122f945fc8535021a0b7c12a82050b76013c35885f50e0a130c9df830503824d9c6c6404fa6b6163ca47937313e20c147a940498bea395a022c01d008a1adc36186bf0bee295c204811114ea1c6c01c8ae30f620cd42c740458002011400e93b30a6a112c02483ef271e06c449382c905aa086c2f44049800226bc9c98049124e0a8c15282c905a60e9c5fc82d5044627cc034404980020b440ba83970091011600e906d007b130429a401da766009403c88ff007a14c4022801d07de4e3c3d886910f9200e4085806f144605bc6ed804f254a000412a820510de250c07c8e76809f4bac98484a720d90076000803d008a14c447f93b3004a4e4c00e80290f92011c01a9089213642548c4927b25d600c4213844926ba033c01b85f5009e0b241119414809f000404d87bd02ea017201bc001213642249ae89ad039a014200ec001007a01e402293930a6223fc9d9802500b200e42248451076e109c8c4801d018e033c56f92eb006e05d411182c905fa449c4d681cd009d00de000853100f22b7c0b98037054a0b241699415074e0baa01bc0010a6201e456f817324f6462402e828706b20e9c01b81cf05a23c8c89389ad040a070202ec3090092449c04882e480931bd437989f1039a30a201bc0010a6201e456f8173050e0d641d381cf05a2449c4d6820501120704024401d8002109c9c9853100f20094154805d003a00dc03382872775019e000806b0c2201b458581fb0b1209da01bc001004a00dc029ce87010e354a01bc00100a6176c5888d09026e33ba00ec00100ba49ec8c48427272610fc29888ff00f20094033882925ea043c16891270d9626b401b80e300d217ec52d822704a201ac588801d134e121c0368d5319de3254029406d8c221a04585406b8002018a034c00125d609541b589b480cf00049c980d1129a01fc19d84f725d6081412a81c100c72d6c024405d800249ec8c48a4102ea425c19e912701a21024278807e80b314c402340538b52109c18a40458a6244dc023403d80024ecc0129131007a4b949809137043e042c023800100f245e49158b8f02da4dcc1b28363040a1a147a98ddb047222344c980af132d00f601e82931c0900f6000803d075e44c49d980252726011c2288045005201cc844842f148a4d7427c802b00a33c8c0498e7a808b00049d99131007a0ebc023845108924e4c47f8025008a01441d28b531052019c522805d00a60124031800100b24b5c4d34053844e014a02ec00100a20e9402e806794b61a342f7835b0c45017600093b300a22d4c41483a5008a011c02e8063a6ba0d544a6825480bb4ecc03c803d075e011c0288045089210fc47f8053003901664cc89a30ee22682029c001050e0e9c1688a5304090146898804708a24e4c029822714b62914028805901ee00ac321864b0ea20e8202cc0011e4608cc7ba40518002014c1138a5b008a4ecc898803d075e011c22488ff004a01447918da11b1a34746ca8b8b1b4a07ec2908a53165e2792028c00100f244c401e83e5075e011c2288053044e296c52280452726014407b802b0752344c684864b0a3e06da029c001008a4ecc03c9131007a0f941d78047272610fc012805300b2014468b8d111a26342437d851f03f627a2028c0012766009402e8f531b063534293839500a1017600093b3004a14b407f805d1616354c6c883950172031c4ac405d80024e4c9d986fb13d22bcc48489a70b3a4d245908953034101660008f230226368468e8d951a0603fc0fd81370a4224b4063889880a701e400e405183f626fa00ec001004a007413b808701122c4470681411e45011600093b300f244c401e83e5075e011c2288449272623fc012821f02ea011405f8adf03be291411182c905fa2b0c3659429085e1734015804f9e462df4024c00117123c8a022c001276644c45f090e702ea290410f803d07ca23fc1548ac30d9650a40f2833d01a210bc8608080807b0004898807927661f248bd83b7076610a410f80392726016c702806f1ea6288c1e2402b895a00ac3b887650efe2afa015c02b0eda1de4591402b95761d7c55e4027800201f200cc8b1116622ec45388b9115e138c8a1401380020114017804127424ecc51282d105c2018c82f81b901760382005c3071a190026000802503aa39ba003c00104f9000e78b80018032000c00380010016004ca49824b0d361e2c73780531cd639e473d8a39238e1c142c894a91ce9001e0018e6f004e00240018e0d00161e2c00380251ce639ac73c849b047639ea013c0130496002c34d904f20d61e2c00483eb0055006606580128017002c009c003084500363a4813b0d15002e0008013082a01a40048007004a471c06580031c1a00640058eb51d2a0f0c24c849b1d6203ec759400b803200240018e0d0196471c0008013082a01a40038025001603ec7358e75001a39c2005c0130032000c00591c70012009c3868aad059e003c36940278002105406585ed0c6a0024706824b238e16440348007004a009c01e808b1ce500f606591c7000201b400380251d363a640388ea0804f001c0128a930bda000420a80271d363a64750865f0df61d2458f842715b1009e0048e0d000201a4003802501163b1c7b586fb295215dc2138ad28033000c73c800b8196)) (q (ReplayFast.packedGroup 6 0x1c31b82030022005c00e842707664e4c2d2401d8002005c9d980252676087c0038637040627c400e8be5010209ac166870c803b00040038637040627c4007804b07763bac2d082cb04d609ca00bd3b3004a001c00b801d0112367c3378da0803b009401480931da219947674017800200449d98025043e4cec00b84270126022468b80292602426c2678acf135e280a00bc7c900d90046000800727660094215842f079e0fbc1f2865d14d600440ba8017003a014499d805f01262ee2028c00117d62fcc5fb8bc903662fd200ec001002e10ac1f793b3002205d4003842f07ca29ac32e83cf004a00a40348beb17e62fdc5b3860d010e014200bc00108560fbc9d9801102ea1bcc37882e105ba10bc003803b002e1a845ed801d0242019a00bc0011e46000421583ef276600440ba8007085e0f94535865d079e009400b81fb00bf024c5d08bc100a31bdc035857713ce277c2398bac802f10ac1f78c290023001c2178051276610ac1e783ef07ca00a400b805f00d2004401280891a8d01a60008a6b0cba009410f933b00d201c408980891b4e35cc1dc806b0aee12244f3407181123682034c02526761974034806d81122b1a034c0010126022413b8d1b1a1a1bec035405f8002001c21583e500a2005c01483ef27663c8c008805f0067354c0008025010e3a1a00bc635081a066a008c00100a210ac1f78007085e0f94535805b25ca00b405a803b2766005c01e8011003a072430f804b00560a1c090401d800200ca00bc001000e10bc028801d08560fbc05a803b276629040f18017067a048442e80678c3e00aa02fc001085e0144791802908560f941f780072766087c03480670c3e184c036840d03364abc02f86fb00de44dc22891bd14be29c40b2405f800200a402f406d80024ecc003842f08560fbc1f2802900d2087c79185fb14d619741e780250c6a222c036839904ce3e4c2bb874913fd01b6000806d1f063df42898a3c80db000437d806b1f4a144c49a406b81a61e62034c001004a269c043802680cf000421583ef2766087c79183e5004a019c031913708e2042c06f4067800210ac1f793b3043e10bc0288f230052001c1f28a6b00b6019c5cd802d0006000437d89a113d2147c63a40678002087c1dd800f17b60b34386907f1e2d018e323927b26f9017e9d9827c80ab015444c405d890211d44ea405584f62252028c001000e10ac1f786a1085d00f600081d3242e017a019c51722b22f6a00ec001048d00660008f12802f00040f1800717b500560008d4f1e22053c68440078002019c01e9131003a4ecc012842b0dda18dc1e78015002e44dc22891bd148a008c0038ce7105200ac031400780461bb489b8451148a10fc8de9189004a001c02a8001111609dc00080ff003200ac00d8287074e0bf4244847513c5008e2a5822f0105006e000802b02ca0a1c9a8401980020d4a003c0010032001c03488991482088c17e8bf9005601747b540198002009413b8001004a01a458889091206242c2d88acf030a021ca1040178002007401e91310c6e222c376842b00ce4ecc012810b00a2005c2f090c7147e1c349b982cb17f2095410280191119005e00093b3004a00f489880670dda18dc028810b002a00744459189085618b401191bf0d76163c0198069120a2424481806b0b321b3c0b7817702b2006c18c86fd00da06a412a8205002d01b6000853f0aaa207440f88210f0e076c15780df0702230a034c00100d22c42035c879120a2424481859908ed01a6284851f1ed5008e000806b00490056000801d007a44c431b888b0dda019c9d980251fb6042c011801525ca13749b98255040a01a200ad3b3004a00f489880670c6e3f6c0288015003a222c217842b087e0ebc5cd806c80a30004028406d82160094038807300da33dc67087ad1b0901ce6888d170016347437d88fc80e300040128089010e399a036c093000202a46a940698002014400b4033800209da00bc001116222dc457847304ed00560008023007a10bc02d86ed0856019c898801d2766009425293bf09ae13643228641075e2c0c521808102ea005400b9299069a0d440e98205006609dc58689cb0a2628d2019c0011e4602245c5402380023f6c01e86ed085e019c8988023094a4efc0b180330c8619141d28257024e0204007801707762ab40e884d316da28844cf402380024ecc7ed810b003a00f48988637111610bc033802500d20eec007807f00461c34035c6ef04ed01a602d84c900d1019e01e801d006a10bc980909b00b6019c264926b00d3264488b82e305ba0622033c001213600f4844935d260210fc00e8b390f9210bc5cd84f9079e4ecc01287a900563dac7ac805d01fe39ea02ec0011e46009402e85090722024c750405d80023c8c0498ec4807b00f484d9301099e0172027c00108e207ec0274059a1364c042678534807b007401e8fdb0a6900f6000803d003a4ecc012810b00ba133c26284d125ca0ecc98c906d04aa08141f784271116087c02c8f5302b23b9c182804f218e0df445381af1165017600e853480b30004102810b004a0164422837f11190166000802508e2215c33b857e80a311c413b8089022d013e07f80fd1b9101160228917123a16644884045832a090201ec01d008a109c1db83b3001e0204322803d08110116000801d2766) (ReplayFast.packedGroup 6 0x1c009908922fa009c9aa909b003e002c217805b0ae215842b9802f075a0f94012840d0066129c1cf8643147e214c9ae802b1cf500ce00080450d96003c5dc81fb1731007e0098008801700bc2138007004e15c42b983ad07620f94009800b0a6249ec00f8a45147e00dc37b80eb09e6062c8b190d301060e7c93d9239056a035c4148032806f00040178427000e009c2b88573075a004c012801d004600e401b8d091a2e004468c8677008100de000802f000e00f4013800b11fe28fc2b985710a622914009801f084e0eb4012908921364d7401b840723d2012c0e68b91229d012e5e28bc3027100f6000802f004e002c51f80070ae615c42988a45084e15841f28013004a00741bd803d2112426c9ae80370bf21c64019403d807a345a005c02f084e002c00080270026009401783e5000e15c4445837b0ae60eb401180391cea012c0268e890cd63b52026c001009619dc32f8e8a8097000402081fb1d0a39f452c8e8a808327644f0846f08da227c4de8a008047000411390890109002e000802f07ca222c2138007004e15c41d68013004a00740118d091a2e004468c800b0cee278404280388047008c84685348047000400390890026426c01783e5231242b421383ad0762042c011865904d214d42688aad26ba08d419880c8804f0004003802f075a0f940098025004e087c020802912ea0114737800f00960efc29a404b800200bc00383ad00260094013821f07ca01040148975008a39bc00785310062007a007d07f0dae26f402a805d001e275a022c347111501060008013043e00940138007005e0eb41f2801d1a0a345c6888d0d00820114213868d1a3a0c9468d86fb13b62d8c0d54045800201040098025005e0f9400e8d0d007e344468b8d09043e009c1e78007085e141c022837b1a3619ac13840458aba34345af8b610bde292c836935b1a2a125416c4041800200bc0098025003a345c6848d05043e009c68c86770afe004c012801d07ca343401f8d11000e0eb42138d1d064a1bec0798b6313b500be0098025003a00bc01a8d06805f00042168013004a0074003802f041e070c8448d06805f0004017804d000e012c85683b50dc610ac2168013004a01442b880450082422449893550396014c16e8bb917322ef45d886e9173a0cdc0fd838680a710ac216802f009a001c02590ad00a20ed43718571008a0104498805b00a6102402c9127089202b48f64059800210b400380510ae21a82029c42d005e0134003804b215a014421583b50dc615c402280411262016c2198a81095214d2020c013004a00740204051805e0134003804b215a0ed4371842b085a004c012801d004e183c20484c10086343468b8d1307b627342bb8d1b0d1a011468c8d1d0e4a274a021c42b000e1b8c216860f08121304219802901ca010c2588031008d010e00386e30c1e10242198212805f001c1da86e3085610b4040807f20fa05e4017860f0812125427884c1008600a484d91a7023a2aba021c013004a2d942158507003a343468a8a0d1a2100be21683b5005e001c040907d00fe1b8c2158013004a00742b88043008a01065b08040808b13345224043a112426c0de8a6e8083001c2b88b6500b6004c012801d1a1a345c0088d1907b6274c4e685771a3607c457e8d12805f000403f8be5000e1b8c02d8013004a00740ba81e3041e070c0e28be10446071c2b0908905fa10d460886cb03ae0dc439080e91a15004e02083f1005e01941fa8012803b022400e40398002078c8be85d9212e0c12016c001000e10ac1d6906520f617ec31b82b1093e3dcc26b810b010a068a00ec0011ccd005e37d8978802300040a9400f88de2772003c01107de0ecc3d8800f0102001c00b800117ca44e40f68bda802f0004030870880230004008801722f6109c00e80070c6e080c01d92e5007227c40f9802d2766078c84b8045079e00947918009000203fc37d8e8b1cfa199c035402d80020074008801722f6109c0038637040600ec9728039276627c40f19097008a0094016808904ee03fc01ecd1b1a3a52a46864039a18e1c2c01e402da7660024000801725ca004484d84cf00524d543f690892766009400e917b084e001c31b8203005a030c51f935d212a27c402282f501fe020c9748033839a39ea016c0590021007600b863725ca10fc00893b3004a3d4c00e802d006600a484d812f099e024c74d8ec71d9e24bc75f4033803a4ecc0368024805b00749d98025005a08745ee402d8002005c0088a3f1ea64ecc8bd84272756007c00e92e5087e00ec28380070052422484d9355135e4d74067803d05ea020c97481cd1da640dc81a902b01ce3cd200ec001002e45ec003863725ca018c0088427276600947bf803f003a3e849d581811d0e3e7471f8087026e354c014935506ed007600086371efe3d4c00b92e5087e45ec1e780110a0e4ecc012839101fe3a1a00bc001003a005c9d9821f000e18dc10180251e4600b44f89083237a11c406e402d8002005c00380111f5200b47d3803321124c0484d8227087e04bc2678e8700863e72019c001276600ca016c001276600940148052803b000400b8bd52766087c003863704060044012865d084e1f241db83b3001e00e403f818b1e461a849c992e90b4a3ea47a98f7f17e60034016806f1f41005e00093b3043e))) (q (q (ReplayFast.packedGroup 5 0x94039806f002a03fc003813f009e292c02b8075003600fc006801107b623fc02e907b0df603cc4758021021600ec90c4075801a18da021c035001a010c1da40738016004c10e407188220312037c00b00260862000c00106ed01b600080a880d700040c7406980020262033c00108e101960008ce880c700041df406180022ea202fc0011e2101760008f2280b700048be405980024d7202bc0011aa901560008fa080a700047cd4051800238fa027c00116cd01360008d4e809700047d240458002379a020c0011c8100f60008f9c80730004129403780023c6a019c0011e3900be0008484805b00047bd402b80023e0a013c0011ef9008e0008f7e80430004690401d8002355a00dc0011a9100560008d4c802300046a9400d80020044003856507de002c00980250a9e024c0439065085a10ac6aa8d570cba141c2f68f23001a2c445d48411042a20c400a814d101210fc9cd8207008e354200ac0010016004c01280870022024c8328d5707de001c21685c516ca352420f83ab0aca35542f68f23001a2c440588cef16ce2f54572830d00290036000800b00260094043809300220fbc003842d0b8a2d946a48f230cba41946ab842b262a09dc4459287001a3542008d09b07de001c21585690aca4f0426790650ab20c82002c0011f3e3e8c7c080051bd1003e0008d531aa21bec28980cc8017004c012801d001e3444007800b07de10ac283842d000e197483285650a9e4f04498909b087e04bc75b8eb91d763ac42f687250299003e00583ef0856419400385650ad215649c7800f278224c4189400f8002002c1f78007085a17145b285d3271e004c1079065004a00746828d091a1a346c0c1802103ea00fc4e8800f105620bc3ee878d27c211ec02b400f8002004c012801d00164e3c6828d09000e159468c822d07de10b468e90651a3617145b28d0d0a9e416454883fb1a2608ec98a8d148017004c012801d000e153c01783cf07ca007c005842f0cba00ac68b80111a1a003c68d92a907f9003e0078027000e007c005842f00b6004c012801d00562d8401783e5081a446c25385711a3200442b9802d0c8628fc68e8a451a26147c00d400f805e0f940098025003a00ac008801f0016001c1d6888b001e008c01c402b8002007c005842f000e009c2b9802f075a0f941e78013004a422484d935522fa00ac445800f006600dc37786f90e0e0b341658155273249d4027804103f63a6c763803d1d7d01060008e851cfa3a0c01ec509019900de00080132692042c97a927502a900ce0008007002645f4007802509f228fc9ae86ef021642343d4818f1e4607ec769402b8002) (ReplayFast.packedGroup 4 0x33422b8391016e1be421f804104164f042bb94ae801f3d4c011805123a60152002c001001201d4445909b025e42241138035005201cc006800b00260094003854f24d649d40af810b00ce017c00f80050022003c01e805510820112008c02d004e00ac28784970e5e17b4038400f8026009401f800d000e01d499b80092112089c014800100e6002c2a780050022145422b800f11cd004602981050095003e0968457084e23da004c06f00e6005400080750036002c0098025001a00441ed80ff001e0172000c013004a01bc03980750002006c0068011001200743cc87e50f0a0f6c003854f002a005c02e400180e6003400580292112426c010804700023d0401c801f0fda00a458a805d00b2019401d4021800e002401480750a624abc20680a08003004c012807500e60034011803f213604bc05280290012011c7a08000801301d4039800d004200a484d804d001200ca026c16b05610026039802100ba003458a800b2112426c02c80290026011c7a08031001201943f6803b80d22312010c00700e604fc037804f14960034008800b0026009400a80ff00760ec401085311ee6042c0364021800e01bc039800b0026009400a80ff00ae00340088075003600fc02e80f3004215cc29686fb20f60f6c02681a700c203c201dc00b0026)) (q (ReplayFast.packedGroup 3 0x4c844805b213600a400080730016009407f801700c600c401c810b02be0d940078049002a494c091401780124d5400b800b0026009407f800921364224000807500e6003484693990216003c58a805d00b2019437d88e0802f00249aa800100521fb49e3801580120044002800123da001c009800d2112016c84d8073004a109c27c8b1500ba0164035401180124224113802900ea01cc006800b00260f3c021842d0856007c9aa865d0a0e24c450e87ff061e017a002c00100ea222c039800d0016004c0128005001e007c00c800100e600dc0058013004a03fc006800700ea4cdc004909b025e422402d80730a2a) (ReplayFast.packedGroup 0 0x802f011e108a000c073000601d40068007001200440029189215a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28908 : (runProg 6 (evenMask 217) (s28908,get4 s28908 0) p28908).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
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
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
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
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h71 h80 h85 h98 h102 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s28908 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,Z7813,(R u1 Z4 1)⟩,⟨Z1018,Z5412,Z1018,Z1018⟩,⟨(R u37 Z1880 37),(R Z6576 u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2770,(R Z7276 u108 108),Z2770,Z2770⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z4918,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨Z1228,Z5643,Z1228,Z1228⟩,⟨Z2236,(R (R (R Z6811 u21 21) u85 85) u108 108),Z2236,Z2236⟩,⟨Z2877,(R (R Z7427 u80 80) u108 108),Z2877,Z2877⟩⟩,⟨⟨Z585,Z5035,Z585,Z585⟩,⟨(R u91 Z1427 91),Z5850,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2430 u103 103),Z6930,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3075,(R Z7538 u128 128),Z3075,Z3075⟩⟩,⟨⟨(R u71 Z765 71),Z5218,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u91 Z1590 91),Z6090,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2626,(R Z7015 u128 128),Z2626,Z2626⟩,⟨Z3284,Z7657,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3784,(R (R Z7831 u108 108) u128 128),(R u1 Z38 1)⟩,⟨Z1039,Z5461,Z1039,Z1039⟩,⟨(R u37 Z1972 37),(R Z6648 u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2797,Z7309,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z434 65),Z4949,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5721,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2307 101),Z6833,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z2907 u128 128),(R (R Z7460 u80 80) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z654,Z5053,Z654,Z654⟩,⟨Z1504,Z5871,Z1504,Z1504⟩,⟨Z2448,Z6947,Z2448,Z2448⟩,⟨(R u121 Z3150 121),(R (R Z7576 u21 21) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u65 Z859 65),Z5324,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1654 u128 128),(R Z6316 u80 80),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2653,(R Z7033 u128 128),Z2653,Z2653⟩,⟨Z3415,Z7678,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3825,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1134,Z5496,Z1134,Z1134⟩,⟨Z2129,(R (R Z6751 u21 21) u85 85),Z2129,Z2129⟩,⟨Z2833,Z7341,Z2833,Z2833⟩⟩,⟨⟨Z495,Z4981,Z495,Z495⟩,⟨Z1357,Z5761,Z1357,Z1357⟩,⟨Z2356,Z6872,Z2356,Z2356⟩,⟨(R u121 Z2940 121),(R Z7476 u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z680,Z5095,Z680,Z680⟩,⟨Z1520,(R Z6002 u108 108),Z1520,Z1520⟩,⟨(R u121 Z2516 121),(R (R Z6967 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3208 u128 128),(R (R Z7603 u21 21) u85 85),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z921,Z5368,Z921,Z921⟩,⟨Z1787,(R Z6344 u80 80),Z1787,Z1787⟩,⟨Z2672,(R Z7194 u80 80),Z2672,Z2672⟩,⟨Z3493,Z7773,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3891,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u71 Z1180 71),Z5569,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R Z2219 u108 108),(R Z6782 u80 80),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2861,(R Z7408 u80 80),Z2861,Z2861⟩⟩,⟨⟨(R u91 Z541 91),Z5009,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1391 91),Z5811,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2385,(R Z6910 u108 108),Z2385,Z2385⟩,⟨(R u121 Z2979 121),(R (R Z7493 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z706,Z5154,Z706,Z706⟩,⟨Z1544,(R Z6044 u80 80),Z1544,Z1544⟩,⟨(R u98 Z2577 98),Z6989,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3268,(R (R Z7621 u21 21) u85 85),Z3268,Z3268⟩⟩,⟨⟨(R u91 Z967 91),Z5393,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1837,(R (R Z6438 u21 21) u85 85),Z1837,Z1837⟩,⟨Z2693,Z7230,Z2693,Z2693⟩,⟨Z3645,(R Z7796 u128 128),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3746,(R Z7818 u108 108),(R u1 Z12 1)⟩,⟨Z1026,Z5416,Z1026,Z1026⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R Z6598 u128 128),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨Z2777,Z7290,Z2777,Z2777⟩⟩,⟨⟨(R u8 Z365 8),Z4922,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1234,Z5650,Z1234,Z1234⟩,⟨Z2242,(R (R Z6815 u21 21) u85 85),Z2242,Z2242⟩,⟨Z2885,(R Z7431 u80 80),Z2885,Z2885⟩⟩,⟨⟨(R Z612 u80 80),Z5039,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1446,Z5854,Z1446,Z1446⟩,⟨Z2436,(R Z6934 u80 80),Z2436,Z2436⟩,⟨(R (R Z3101 u108 108) u128 128),Z7544,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R Z773 u80 80),Z5266,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1597 91),(R Z6098 u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2639,(R Z7019 u108 108),Z2639,Z2639⟩,⟨Z3351,Z7662,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R Z7836 u128 128),(R u65 Z62 65)⟩,⟨Z1106,Z5469,Z1106,Z1106⟩,⟨(R (R Z2058 u102 102) u103 103),(R Z6700 u128 128),(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨(R Z2804 u102 102),(R (R Z7321 u21 21) u85 85),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u65 Z447 65),Z4955,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5735,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2316 101),Z6853,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2917 57),(R Z7464 u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z668 u69 69),Z5077,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1508,Z5965,Z1508,Z1508⟩,⟨Z2452,Z6953,Z2452,Z2452⟩,⟨Z3174,(R (R (R Z7581 u21 21) u85 85) u108 108),Z3174,Z3174⟩⟩,⟨⟨Z883,Z5333,Z883,Z883⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6320 u80 80),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2657,(R Z7173 u80 80),Z2657,Z2657⟩,⟨Z3432,Z7683,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1138,Z5500,Z1138,Z1138⟩,⟨(R u98 Z2152 98),Z6758,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2839,Z7373,Z2839,Z2839⟩⟩,⟨⟨Z499,Z4989,Z499,Z499⟩,⟨(R u91 Z1378 91),Z5767,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2362,Z6878,Z2362,Z2362⟩,⟨(R u121 Z2944 121),(R Z7480 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z684,Z5100,Z684,Z684⟩,⟨Z1530,Z6010,Z1530,Z1530⟩,⟨(R u121 Z2529 121),Z6973,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3219,(R (R Z7608 u21 21) u85 85),Z3219,Z3219⟩⟩,⟨⟨Z926,Z5372,Z926,Z926⟩,⟨(R (R Z1814 u97 97) u103 103),Z6356,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2676,(R Z7198 u80 80),Z2676,Z2676⟩,⟨Z3539,(R Z7777 u108 108),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4665,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u71 Z1194 71),Z5574,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2224,(R Z6790 u80 80),Z2224,Z2224⟩,⟨Z2865,(R (R (R Z7412 u21 21) u80 80) u85 85),Z2865,Z2865⟩⟩,⟨⟨(R u91 Z550 91),Z5014,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1395 27),Z5822,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2406,(R Z6917 u80 80),Z2406,Z2406⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7498 u21 21) u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z716,Z5178,Z716,Z716⟩,⟨Z1548,Z6066,Z1548,Z1548⟩,⟨(R u98 Z2581 98),Z7003,(R u98 Z2581 98),(R u98 Z2581 98)⟩,⟨Z3272,(R (R Z7625 u21 21) u85 85),Z3272,Z3272⟩⟩,⟨⟨(R u91 Z977 91),Z5400,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u98 Z1848 98),(R (R (R Z6448 u21 21) u85 85) u128 128),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2699,Z7235,Z2699,Z2699⟩,⟨Z3663,(R Z7800 u108 108),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3752,(R Z7823 u108 108),(R u65 Z21 65)⟩,⟨Z1030,Z5436,Z1030,Z1030⟩,⟨(R u37 Z1913 37),Z6620,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2781,(R Z7298 u80 80),Z2781,Z2781⟩⟩,⟨⟨(R u8 Z369 8),Z4939,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1242,Z5678,Z1242,Z1242⟩,⟨Z2248,Z6821,Z2248,Z2248⟩,⟨Z2891,(R Z7440 u80 80),Z2891,Z2891⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5043,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1495 u85 85),Z5860,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2440,(R (R Z6939 u80 80) u108 108),Z2440,Z2440⟩,⟨(R u121 Z3132 121),(R (R Z7567 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u8 Z788 8),Z5313,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1621,(R Z6294 u80 80),Z1621,Z1621⟩,⟨Z2645,Z7023,Z2645,Z2645⟩,⟨Z3372,(R Z7667 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3814,Z7846,(R u65 Z66 65)⟩,⟨Z1110,Z5481,Z1110,Z1110⟩,⟨(R u121 Z2093 121),(R (R Z6718 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2811,(R (R Z7326 u21 21) u85 85),Z2811,Z2811⟩⟩,⟨⟨Z480,Z4959,Z480,Z480⟩,⟨Z1344,Z5743,Z1344,Z1344⟩,⟨Z2325,Z6860,Z2325,Z2325⟩,⟨(R u121 Z2932 121),(R (R Z7468 u80 80) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z672,Z5083,Z672,Z672⟩,⟨Z1512,(R (R Z5978 u21 21) u85 85),Z1512,Z1512⟩,⟨Z2463,(R Z6958 u128 128),Z2463,Z2463⟩,⟨Z3192,(R (R Z7585 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨Z905,Z5341,Z905,Z905⟩,⟨(R u98 Z1754 98),(R Z6328 u80 80),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2662,Z7179,Z2662,Z2662⟩,⟨Z3445,(R Z7712 u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1142 u85 85),Z5505,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u98 Z2163 98),Z6767,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z2847,Z7395,Z2847,Z2847⟩⟩,⟨⟨Z506,Z4998,Z506,Z506⟩,⟨(R u91 Z1382 91),Z5779,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2371,(R Z6883 u128 128),Z2371,Z2371⟩,⟨(R u57 Z2949 57),(R Z7484 u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z688,Z5125,Z688,Z688⟩,⟨Z1535,Z6018,Z1535,Z1535⟩,⟨Z2548,Z6977,Z2548,Z2548⟩,⟨Z3257,(R (R (R Z7612 u21 21) u85 85) u108 108),Z3257,Z3257⟩⟩,⟨⟨Z932,Z5379,Z932,Z932⟩,⟨Z1823,Z6390,Z1823,Z1823⟩,⟨Z2683,Z7207,Z2683,Z2683⟩,⟨Z3603,Z7782,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4910,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1203,Z5596,Z1203,Z1203⟩,⟨Z2228,Z6798,Z2228,Z2228⟩,⟨Z2869,(R (R (R Z7417 u21 21) u80 80) u85 85),Z2869,Z2869⟩⟩,⟨⟨(R u91 Z558 91),Z5022,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1403 27),Z5834,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2412,Z6921,Z2412,Z2412⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7505 u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z720 u80 80),Z5184,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1552,(R Z6074 u108 108),Z1552,Z1552⟩,⟨(R u98 Z2586 98),Z7007,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3276,(R (R (R Z7629 u21 21) u85 85) u128 128),Z3276,Z3276⟩⟩,⟨⟨Z985,Z5404,Z985,Z985⟩,⟨(R u98 Z1857 98),Z6476,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u101 Z2732 101),Z7260,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3690,Z7804,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3757,(R Z7827 u108 108),(R u65 Z31 65)⟩,⟨Z1034,Z5443,Z1034,Z1034⟩,⟨(R u37 Z1960 37),(R Z6640 u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2788,(R Z7303 u80 80),Z2788,Z2788⟩⟩,⟨⟨(R u8 Z373 8),Z4945,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R Z1250 u72 72),Z5700,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u37 Z2285 37),Z6825,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2898,(R Z7456 u80 80),Z2898,Z2898⟩⟩,⟨⟨Z645,Z5048,Z645,Z645⟩,⟨Z1500,Z5864,Z1500,Z1500⟩,⟨Z2444,(R Z6943 u80 80),Z2444,Z2444⟩,⟨(R u121 Z3142 121),(R (R Z7572 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u8 Z795 8),Z5320,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1631,(R Z6304 u80 80),Z1631,Z1631⟩,⟨Z2649,Z7028,Z2649,Z2649⟩,⟨Z3378,(R Z7671 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3820,(R Z7852 u128 128),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1114,Z5490,Z1114,Z1114⟩,⟨(R u121 Z2106 121),Z6725,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2827,(R (R (R Z7331 u21 21) u85 85) u128 128),Z2827,Z2827⟩⟩,⟨⟨Z488,Z4964,Z488,Z488⟩,⟨Z1350,Z5749,Z1350,Z1350⟩,⟨Z2352,(R Z6866 u108 108),Z2352,Z2352⟩,⟨(R u121 Z2936 121),(R (R Z7472 u80 80) u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z676,Z5090,Z676,Z676⟩,⟨Z1516,Z5986,Z1516,Z1516⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R Z6963 u21 21) u85 85),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3204,(R (R (R Z7598 u21 21) u85 85) u108 108),Z3204,Z3204⟩⟩,⟨⟨Z913,Z5361,Z913,Z913⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z6336 u80 80),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2666,(R (R (R Z7189 u21 21) u80 80) u85 85),Z2666,Z2666⟩,⟨Z3475,Z7721,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z175,Z3866,Z175,Z175⟩,⟨(R Z1146 u85 85),Z5530,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2188,Z6773,Z2188,Z2188⟩,⟨(R Z2857 u103 103),(R Z7402 u80 80),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z510,Z5004,Z510,Z510⟩,⟨(R u91 Z1387 91),Z5787,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2379 u102 102),Z6905,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z2975 121),(R (R Z7488 u80 80) u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z702,Z5141,Z702,Z702⟩,⟨Z1540,(R Z6028 u128 128),Z1540,Z1540⟩,⟨(R u98 Z2570 98),(R Z6981 u128 128),(R u98 Z2570 98),(R u98 Z2570 98)⟩,⟨(R Z3262 u128 128),(R (R (R (R Z7617 u21 21) u85 85) u108 108) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u27 Z941 27),Z5386,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1827,(R (R Z6406 u21 21) u85 85),Z1827,Z1827⟩,⟨Z2688,(R (R Z7219 u21 21) u85 85),Z2688,Z2688⟩,⟨Z3619,Z7788,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z4914,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1212,Z5630,Z1212,Z1212⟩,⟨Z2232,(R (R Z6806 u21 21) u85 85),Z2232,Z2232⟩,⟨Z2873,(R (R (R Z7421 u21 21) u80 80) u85 85),Z2873,Z2873⟩⟩,⟨⟨Z576,Z5031,Z576,Z576⟩,⟨(R u91 Z1423 91),Z5846,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2421,Z6926,Z2421,Z2421⟩,⟨Z3052,Z7513,Z3052,Z3052⟩⟩,⟨⟨Z724,Z5190,Z724,Z724⟩,⟨(R u91 Z1580 91),Z6082,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2604,Z7011,Z2604,Z2604⟩,⟨Z3280,(R Z7653 u108 108),Z3280,Z3280⟩⟩,⟨⟨Z1005,Z5408,Z1005,Z1005⟩,⟨(R u37 Z1873 37),Z6498,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R Z2748 u85 85),Z7268,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3696,Z7808,Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3742,(R Z7814 u128 128),(R u1 Z6 1)⟩,⟨Z1019,Z5413,Z1019,Z1019⟩,⟨(R u37 Z1885 37),Z6586,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2774,(R (R Z7277 u108 108) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z4919,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨Z1229,Z5644,Z1229,Z1229⟩,⟨Z2239,(R (R Z6812 u21 21) u85 85),Z2239,Z2239⟩,⟨Z2878,(R Z7428 u80 80),Z2878,Z2878⟩⟩,⟨⟨Z588,Z5036,Z588,Z588⟩,⟨(R u91 Z1428 91),Z5851,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2432 u103 103),(R Z6931 u128 128),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3076,(R Z7539 u108 108),Z3076,Z3076⟩⟩,⟨⟨Z766,Z5236,Z766,Z766⟩,⟨(R u91 Z1591 91),Z6092,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2627,(R Z7016 u108 108),Z2627,Z2627⟩,⟨Z3290,Z7658,Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,(R (R Z7832 u108 108) u128 128),(R u1 Z40 1)⟩,⟨Z1040,Z5462,Z1040,Z1040⟩,⟨Z2011,Z6674,Z2011,Z2011⟩,⟨(R Z2800 u102 102),Z7312,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z437 65),Z4950,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5728,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2310 101),Z6835,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2908,(R (R Z7461 u80 80) u108 108),Z2908,Z2908⟩⟩,⟨⟨Z656,Z5054,Z656,Z656⟩,⟨Z1505,Z5872,Z1505,Z1505⟩,⟨Z2449,Z6950,Z2449,Z2449⟩,⟨Z3158,(R (R (R Z7577 u21 21) u85 85) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z866 65),Z5325,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6317 u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2654,Z7034,Z2654,Z2654⟩,⟨Z3417,Z7679,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3826,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1135,Z5497,Z1135,Z1135⟩,⟨Z2130,Z6752,Z2130,Z2130⟩,⟨Z2834,Z7347,Z2834,Z2834⟩⟩,⟨⟨Z496,Z4984,Z496,Z496⟩,⟨Z1358,Z5763,Z1358,Z1358⟩,⟨Z2358,(R Z6873 u128 128),Z2358,Z2358⟩,⟨(R u121 Z2941 121),(R Z7477 u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z681,Z5096,Z681,Z681⟩,⟨Z1524,(R Z6004 u108 108),Z1524,Z1524⟩,⟨(R u121 Z2519 121),(R (R Z6968 u21 21) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3209,(R (R (R Z7605 u21 21) u85 85) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z922,Z5369,Z922,Z922⟩,⟨Z1788,(R (R Z6346 u80 80) u128 128),Z1788,Z1788⟩,⟨Z2673,(R (R Z7195 u80 80) u108 108),Z2673,Z2673⟩,⟨Z3496,Z7774,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4107,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u71 Z1182 71),Z5570,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R Z2220 u108 108),(R Z6785 u80 80),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2862,(R Z7409 u80 80),Z2862,Z2862⟩⟩,⟨⟨(R u91 Z544 91),Z5010,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1392 91),Z5818,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2388,Z6911,Z2388,Z2388⟩,⟨(R u121 Z2980 121),(R (R (R Z7494 u21 21) u85 85) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z707,Z5175,Z707,Z707⟩,⟨Z1545,(R (R Z6050 u21 21) u85 85),Z1545,Z1545⟩,⟨Z2578,Z6990,Z2578,Z2578⟩,⟨Z3269,(R (R (R Z7622 u21 21) u85 85) u128 128),Z3269,Z3269⟩⟩,⟨⟨(R u91 Z970 91),Z5394,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1838,(R (R Z6442 u21 21) u85 85),Z1838,Z1838⟩,⟨Z2695,(R Z7231 u108 108),Z2695,Z2695⟩,⟨Z3647,(R Z7797 u108 108),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3747,(R Z7819 u108 108),(R u1 Z15 1)⟩,⟨Z1027,Z5417,Z1027,Z1027⟩,⟨(R u37 Z1907 37),(R Z6600 u128 128),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2778,(R Z7292 u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u8 Z366 8),Z4935,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1236,Z5656,Z1236,Z1236⟩,⟨Z2243,(R (R Z6816 u21 21) u85 85),Z2243,Z2243⟩,⟨Z2886,(R Z7432 u80 80),Z2886,Z2886⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5040,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1447,Z5857,Z1447,Z1447⟩,⟨Z2437,(R Z6935 u80 80),Z2437,Z2437⟩,⟨(R Z3102 u108 108),(R Z7547 u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u8 Z782 8),Z5296,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u91 Z1598 91),(R Z6100 u128 128),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2641,(R Z7020 u108 108),Z2641,Z2641⟩,⟨Z3352,Z7663,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,(R Z7839 u128 128),(R u65 Z63 65)⟩,⟨Z1107,Z5473,Z1107,Z1107⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R Z6706 u128 128),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R Z2805 u102 102),(R (R Z7323 u21 21) u85 85),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u65 Z450 65),Z4956,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1307,Z5736,Z1307,Z1307⟩,⟨(R u101 Z2317 101),Z6854,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2929 57),(R Z7465 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z669 u69 69),Z5078,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1509,Z5966,Z1509,Z1509⟩,⟨Z2453,Z6954,Z2453,Z2453⟩,⟨Z3175,(R (R Z7582 u21 21) u85 85),Z3175,Z3175⟩⟩,⟨⟨Z894,Z5334,Z894,Z894⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6322 u80 80) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2658,(R (R Z7175 u21 21) u85 85),Z2658,Z2658⟩,⟨Z3439,Z7685,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3832,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1139,Z5502,Z1139,Z1139⟩,⟨(R u98 Z2160 98),Z6761,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2841,Z7375,Z2841,Z2841⟩⟩,⟨⟨Z500,Z4990,Z500,Z500⟩,⟨(R u91 Z1379 91),Z5771,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2365,Z6879,Z2365,Z2365⟩,⟨(R u121 Z2945 121),(R Z7481 u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z685,Z5115,Z685,Z685⟩,⟨Z1532,Z6012,Z1532,Z1532⟩,⟨(R u121 Z2532 121),Z6974,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3221,(R (R Z7609 u21 21) u85 85),Z3221,Z3221⟩⟩,⟨⟨Z927,Z5376,Z927,Z927⟩,⟨(R Z1815 u97 97),Z6366,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2677,(R Z7199 u80 80),Z2677,Z2677⟩,⟨Z3570,(R Z7779 u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4669,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1196 u85 85),Z5576,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2225,(R (R Z6792 u80 80) u128 128),Z2225,Z2225⟩,⟨Z2866,(R (R (R Z7414 u21 21) u80 80) u85 85),Z2866,Z2866⟩⟩,⟨⟨(R u91 Z554 91),Z5018,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1398 27),Z5828,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2407,Z6918,Z2407,Z2407⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7499 u21 21) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z717,Z5179,Z717,Z717⟩,⟨Z1549,Z6068,Z1549,Z1549⟩,⟨(R u98 Z2583 98),Z7004,(R u98 Z2583 98),(R u98 Z2583 98)⟩,⟨Z3273,(R (R (R Z7626 u21 21) u85 85) u128 128),Z3273,Z3273⟩⟩,⟨⟨(R u91 Z979 91),Z5401,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1850,Z6460,Z1850,Z1850⟩,⟨Z2700,Z7236,Z2700,Z2700⟩,⟨Z3665,(R Z7801 u108 108),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3753,(R Z7824 u108 108),(R u65 Z22 65)⟩,⟨Z1031,Z5440,Z1031,Z1031⟩,⟨(R u37 Z1914 37),Z6624,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2783,(R Z7299 u80 80),Z2783,Z2783⟩⟩,⟨⟨(R u8 Z370 8),Z4941,(R u8 Z370 8),(R u8 Z370 8)⟩,⟨Z1245,Z5691,Z1245,Z1245⟩,⟨Z2249,(R Z6822 u108 108),Z2249,Z2249⟩,⟨Z2892,(R Z7453 u80 80),Z2892,Z2892⟩⟩,⟨⟨Z618,Z5044,Z618,Z618⟩,⟨Z1496,Z5861,Z1496,Z1496⟩,⟨Z2441,(R Z6940 u80 80),Z2441,Z2441⟩,⟨(R u121 Z3136 121),(R (R Z7569 u21 21) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u8 Z791 8),Z5314,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1622,(R (R (R Z6298 u21 21) u80 80) u85 85),Z1622,Z1622⟩,⟨Z2646,Z7025,Z2646,Z2646⟩,⟨Z3373,(R Z7668 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3816,Z7849,(R u65 Z67 65)⟩,⟨Z1111,Z5485,Z1111,Z1111⟩,⟨(R u121 Z2096 121),Z6719,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2813,(R (R Z7328 u21 21) u85 85),Z2813,Z2813⟩⟩,⟨⟨Z481,Z4960,Z481,Z481⟩,⟨Z1345,Z5744,Z1345,Z1345⟩,⟨Z2329,Z6861,Z2329,Z2329⟩,⟨(R u121 Z2933 121),(R (R Z7469 u80 80) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z673,Z5084,Z673,Z673⟩,⟨Z1513,(R (R Z5980 u21 21) u85 85),Z1513,Z1513⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6959 u21 21) u85 85),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3193,(R (R Z7586 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨Z906,Z5350,Z906,Z906⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z6330 u80 80),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2663,Z7180,Z2663,Z2663⟩,⟨Z3446,(R Z7714 u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨(R Z1143 u85 85),Z5506,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z2166 u108 108),Z6768,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R Z2853 u103 103),(R (R (R Z7398 u21 21) u80 80) u85 85),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z507,Z5000,Z507,Z507⟩,⟨(R u91 Z1383 91),Z5780,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2374,Z6901,Z2374,Z2374⟩,⟨(R u57 Z2955 57),(R (R Z7485 u80 80) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z689,Z5127,Z689,Z689⟩,⟨Z1536,Z6022,Z1536,Z1536⟩,⟨Z2554,Z6978,Z2554,Z2554⟩,⟨(R Z3258 u128 128),(R (R (R Z7614 u21 21) u85 85) u108 108),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z933,Z5380,Z933,Z933⟩,⟨Z1824,(R Z6398 u128 128),Z1824,Z1824⟩,⟨Z2684,(R Z7214 u128 128),Z2684,Z2684⟩,⟨Z3604,Z7783,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4911,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u8 Z1209 8),Z5601,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2229,(R Z6799 u108 108),Z2229,Z2229⟩,⟨Z2870,(R (R (R Z7418 u21 21) u80 80) u85 85),Z2870,Z2870⟩⟩,⟨⟨Z560,Z5026,Z560,Z560⟩,⟨(R u27 Z1404 27),Z5840,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2414,Z6923,Z2414,Z2414⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7506,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z721 u80 80),Z5187,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u27 Z1558 27),(R Z6076 u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u98 Z2587 98),(R Z7008 u128 128),(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3277,(R (R Z7630 u21 21) u85 85),Z3277,Z3277⟩⟩,⟨⟨Z989,Z5405,Z989,Z989⟩,⟨(R u98 Z1860 98),Z6480,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u101 Z2734 101),Z7263,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3691,Z7805,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3763,(R Z7828 u108 108),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1036,Z5452,Z1036,Z1036⟩,⟨(R u37 Z1961 37),(R Z6644 u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2790,(R Z7305 u80 80),Z2790,Z2790⟩⟩,⟨⟨Z406,Z4946,Z406,Z406⟩,⟨(R Z1251 u72 72),Z5703,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u37 Z2291 37),Z6827,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2901,(R Z7457 u80 80),Z2901,Z2901⟩⟩,⟨⟨Z647,Z5049,Z647,Z647⟩,⟨Z1501,Z5865,Z1501,Z1501⟩,⟨Z2445,(R Z6944 u80 80),Z2445,Z2445⟩,⟨(R u121 Z3143 121),(R (R Z7573 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z796,Z5321,Z796,Z796⟩,⟨Z1634,(R Z6306 u80 80),Z1634,Z1634⟩,⟨Z2650,Z7029,Z2650,Z2650⟩,⟨Z3380,Z7673,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3821,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1115,Z5491,Z1115,Z1115⟩,⟨(R u121 Z2109 121),Z6726,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2829,Z7335,Z2829,Z2829⟩⟩,⟨⟨Z489,Z4965,Z489,Z489⟩,⟨Z1354,Z5750,Z1354,Z1354⟩,⟨Z2353,(R Z6867 u108 108),Z2353,Z2353⟩,⟨(R u121 Z2937 121),(R (R (R Z7473 u80 80) u108 108) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z677,Z5091,Z677,Z677⟩,⟨Z1517,Z5994,Z1517,Z1517⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z6964 u21 21) u85 85) u108 108),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨(R Z3205 u128 128),(R (R Z7599 u21 21) u85 85),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z914,Z5364,Z914,Z914⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z6338 u80 80),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2667,(R Z7190 u80 80),Z2667,Z2667⟩,⟨Z3488,Z7770,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z181,Z3868,Z181,Z181⟩,⟨Z1147,Z5535,Z1147,Z1147⟩,⟨Z2193,Z6776,Z2193,Z2193⟩,⟨(R Z2858 u103 103),(R Z7403 u80 80),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z511,Z5005,Z511,Z511⟩,⟨(R u91 Z1388 91),Z5789,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2380 u102 102),Z6906,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z2976 121),(R (R Z7489 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z703,Z5144,Z703,Z703⟩,⟨Z1541,Z6038,Z1541,Z1541⟩,⟨Z2571,Z6983,Z2571,Z2571⟩,⟨Z3265,(R (R Z7618 u21 21) u85 85),Z3265,Z3265⟩⟩,⟨⟨(R u27 Z945 27),Z5387,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1828,(R (R Z6414 u21 21) u85 85),Z1828,Z1828⟩,⟨Z2689,(R (R (R Z7220 u21 21) u85 85) u108 108),Z2689,Z2689⟩,⟨Z3620,Z7789,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 Z343 71),Z4915,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u8 Z1218 8),Z5633,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2233,(R (R Z6807 u21 21) u85 85),Z2233,Z2233⟩,⟨Z2874,(R (R (R (R Z7422 u21 21) u80 80) u85 85) u128 128),Z2874,Z2874⟩⟩,⟨⟨Z578,Z5032,Z578,Z578⟩,⟨(R u91 Z1424 91),Z5847,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2424,Z6927,Z2424,Z2424⟩,⟨Z3069,Z7516,Z3069,Z3069⟩⟩,⟨⟨Z728,Z5191,Z728,Z728⟩,⟨(R u91 Z1584 91),Z6084,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2616,Z7012,Z2616,Z2616⟩,⟨Z3281,Z7654,Z3281,Z3281⟩⟩,⟨⟨Z1008,Z5409,Z1008,Z1008⟩,⟨(R u37 Z1875 37),Z6518,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2753,Z7269,Z2753,Z2753⟩,⟨Z3716,Z7810,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3743,Z7815,(R u1 Z9 1)⟩,⟨Z1021,Z5414,Z1021,Z1021⟩,⟨(R u37 Z1888 37),Z6590,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2775,Z7279,Z2775,Z2775⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z4920,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨Z1231,Z5648,Z1231,Z1231⟩,⟨Z2240,(R (R Z6813 u21 21) u85 85),Z2240,Z2240⟩,⟨Z2879,(R Z7429 u80 80),Z2879,Z2879⟩⟩,⟨⟨Z593,Z5037,Z593,Z593⟩,⟨(R u91 Z1429 91),Z5852,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2434 u103 103),(R Z6932 u80 80),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7541,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z768 71),Z5247,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u91 Z1592 91),Z6094,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2630,(R Z7017 u108 108),Z2630,Z2630⟩,⟨Z3326,(R Z7660 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,Z7833,(R u1 Z41 1)⟩,⟨Z1041,Z5463,Z1041,Z1041⟩,⟨Z2032,Z6690,Z2032,Z2032⟩,⟨(R Z2802 u102 102),(R Z7319 u128 128),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u65 Z441 65),Z4951,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5733,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2311 101),Z6850,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z2910 u128 128),(R Z7462 u80 80),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z660,Z5056,Z660,Z660⟩,⟨Z1506,Z5954,Z1506,Z1506⟩,⟨Z2450,Z6951,Z2450,Z2450⟩,⟨Z3172,(R (R Z7579 u21 21) u85 85),Z3172,Z3172⟩⟩,⟨⟨(R u65 Z872 65),Z5326,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6318 u80 80),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2655,(R Z7035 u128 128),Z2655,Z2655⟩,⟨Z3418,Z7680,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3828,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1136,Z5498,Z1136,Z1136⟩,⟨(R u98 Z2148 98),Z6756,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2836,Z7349,Z2836,Z2836⟩⟩,⟨⟨Z497,Z4985,Z497,Z497⟩,⟨(R u27 Z1364 27),Z5764,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2359,Z6874,Z2359,Z2359⟩,⟨(R u121 Z2942 121),(R (R Z7478 u80 80) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z682,Z5098,Z682,Z682⟩,⟨Z1526,Z6006,Z1526,Z1526⟩,⟨(R u121 Z2523 121),(R (R Z6969 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R Z3210 u128 128),(R (R Z7606 u21 21) u85 85),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z924,Z5370,Z924,Z924⟩,⟨Z1811,(R (R Z6348 u80 80) u128 128),Z1811,Z1811⟩,⟨Z2674,(R Z7196 u80 80),Z2674,Z2674⟩,⟨Z3512,(R Z7775 u128 128),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4163,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u71 Z1184 71),Z5571,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R Z2221 u108 108),(R (R Z6786 u80 80) u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2863,(R (R Z7410 u80 80) u128 128),Z2863,Z2863⟩⟩,⟨⟨(R u91 Z546 91),Z5011,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1393 91),Z5820,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2403,Z6913,Z2403,Z2403⟩,⟨(R u121 Z2981 121),(R (R Z7495 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z714,Z5176,Z714,Z714⟩,⟨Z1546,(R (R Z6052 u21 21) u85 85),Z1546,Z1546⟩,⟨(R u98 Z2579 98),Z7001,(R u98 Z2579 98),(R u98 Z2579 98)⟩,⟨Z3270,(R (R Z7623 u21 21) u85 85),Z3270,Z3270⟩⟩,⟨⟨(R u91 Z971 91),Z5397,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u98 Z1845 98),(R (R Z6444 u21 21) u85 85),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2697,Z7233,Z2697,Z2697⟩,⟨Z3649,(R Z7798 u108 108),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3749,(R Z7821 u108 108),(R u1 Z16 1)⟩,⟨Z1028,Z5431,Z1028,Z1028⟩,⟨(R u37 Z1908 37),Z6614,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2779,(R (R (R Z7294 u21 21) u80 80) u85 85),Z2779,Z2779⟩⟩,⟨⟨(R u8 Z367 8),Z4937,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1238,Z5659,Z1238,Z1238⟩,⟨Z2244,(R (R (R Z6817 u21 21) u85 85) u128 128),Z2244,Z2244⟩,⟨Z2888,(R Z7435 u80 80),Z2888,Z2888⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5041,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1483,Z5858,Z1483,Z1483⟩,⟨Z2438,(R Z6937 u80 80),Z2438,Z2438⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z7560 u128 128),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u8 Z785 8),Z5301,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1606,(R Z6174 u80 80),Z1606,Z1606⟩,⟨Z2642,(R (R Z7021 u108 108) u128 128),Z2642,Z2642⟩,⟨Z3353,Z7664,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3811,(R Z7842 u128 128),(R u65 Z64 65)⟩,⟨Z1108,Z5474,Z1108,Z1108⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),(R Z6716 u80 80),(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨Z2806,(R (R Z7324 u21 21) u85 85),Z2806,Z2806⟩⟩,⟨⟨Z455,Z4957,Z455,Z455⟩,⟨Z1324,Z5737,Z1324,Z1324⟩,⟨(R u101 Z2320 101),Z6858,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2930 121),(R Z7466 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z670 u69 69),Z5081,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1510,(R Z5970 u80 80),Z1510,Z1510⟩,⟨Z2454,Z6955,Z2454,Z2454⟩,⟨Z3176,(R (R Z7583 u21 21) u85 85),Z3176,Z3176⟩⟩,⟨⟨Z896,Z5336,Z896,Z896⟩,⟨(R u98 Z1752 98),(R (R Z6324 u80 80) u108 108),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2660,Z7176,Z2660,Z2660⟩,⟨Z3441,Z7699,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3840,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1140,Z5503,Z1140,Z1140⟩,⟨(R u98 Z2161 98),Z6762,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2843,Z7384,Z2843,Z2843⟩⟩,⟨⟨Z501,Z4991,Z501,Z501⟩,⟨(R u91 Z1380 91),Z5774,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2367,(R Z6880 u128 128),Z2367,Z2367⟩,⟨Z2946,(R (R Z7482 u80 80) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z686,Z5116,Z686,Z686⟩,⟨Z1533,Z6014,Z1533,Z1533⟩,⟨(R Z2537 u97 97),(R Z6975 u108 108),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3251,(R (R Z7610 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨Z930,Z5377,Z930,Z930⟩,⟨(R (R Z1817 u97 97) u103 103),Z6370,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2680,(R Z7200 u80 80),Z2680,Z2680⟩,⟨Z3575,(R Z7780 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z247,Z4671,Z247,Z247⟩,⟨Z1201,Z5587,Z1201,Z1201⟩,⟨Z2226,(R (R Z6793 u21 21) u85 85),Z2226,Z2226⟩,⟨Z2867,(R (R (R Z7415 u21 21) u80 80) u85 85),Z2867,Z2867⟩⟩,⟨⟨(R u91 Z555 91),Z5020,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1400 27),Z5829,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2409,(R (R Z6919 u21 21) u85 85),Z2409,Z2409⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7500 u21 21) u85 85) u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z718 u80 80),Z5180,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1550,Z6070,Z1550,Z1550⟩,⟨(R u98 Z2584 98),Z7005,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3274,(R (R Z7627 u21 21) u85 85),Z3274,Z3274⟩⟩,⟨⟨(R u91 Z980 91),Z5402,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1854,Z6464,Z1854,Z1854⟩,⟨(R u37 Z2703 37),(R Z7241 u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3666,(R (R Z7802 u108 108) u128 128),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3754,(R Z7825 u108 108),(R u65 Z25 65)⟩,⟨Z1032,Z5441,Z1032,Z1032⟩,⟨(R u37 Z1915 37),(R Z6626 u128 128),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2784,(R (R Z7300 u80 80) u108 108),Z2784,Z2784⟩⟩,⟨⟨(R u8 Z371 8),Z4943,(R u8 Z371 8),(R u8 Z371 8)⟩,⟨(R Z1248 u72 72),Z5696,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2276,Z6823,Z2276,Z2276⟩,⟨Z2895,(R (R Z7454 u80 80) u108 108),Z2895,Z2895⟩⟩,⟨⟨Z640,Z5045,Z640,Z640⟩,⟨(R Z1498 u85 85),Z5862,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2442,(R Z6941 u80 80),Z2442,Z2442⟩,⟨(R u121 Z3137 121),(R (R Z7570 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u8 Z792 8),Z5316,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1626,(R (R (R Z6300 u21 21) u80 80) u85 85),Z1626,Z1626⟩,⟨Z2647,(R Z7026 u128 128),Z2647,Z2647⟩,⟨Z3375,(R Z7669 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3817,(R Z7850 u128 128),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1112,Z5488,Z1112,Z1112⟩,⟨(R u121 Z2100 121),Z6722,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2815,(R (R Z7329 u21 21) u85 85),Z2815,Z2815⟩⟩,⟨⟨Z484,Z4962,Z484,Z484⟩,⟨Z1347,Z5747,Z1347,Z1347⟩,⟨Z2350,(R Z6864 u108 108),Z2350,Z2350⟩,⟨(R u121 Z2934 121),(R (R Z7470 u80 80) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z674,Z5085,Z674,Z674⟩,⟨Z1514,Z5982,Z1514,Z1514⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R Z6960 u21 21) u85 85),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3201,(R (R (R Z7587 u21 21) u85 85) u128 128),Z3201,Z3201⟩⟩,⟨⟨Z909,Z5352,Z909,Z909⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R Z6332 u80 80),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2664,(R Z7181 u108 108),Z2664,Z2664⟩,⟨Z3449,(R Z7716 u108 108),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3862,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1144 u85 85),Z5507,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2170,Z6771,Z2170,Z2170⟩,⟨(R Z2855 u103 103),(R Z7399 u80 80),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z508,Z5001,Z508,Z508⟩,⟨(R u91 Z1384 91),Z5783,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2376 u102 102),(R Z6902 u80 80),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z2973 121),(R Z7486 u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z690,Z5136,Z690,Z690⟩,⟨Z1537,Z6024,Z1537,Z1537⟩,⟨(R Z2565 u34 34),Z6979,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨(R Z3259 u128 128),(R (R (R Z7615 u21 21) u85 85) u108 108),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z934,Z5382,Z934,Z934⟩,⟨Z1825,(R (R Z6402 u21 21) u85 85),Z1825,Z1825⟩,⟨Z2685,(R (R Z7215 u21 21) u85 85),Z2685,Z2685⟩,⟨Z3613,Z7785,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4912,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1210,Z5604,Z1210,Z1210⟩,⟨Z2230,Z6800,Z2230,Z2230⟩,⟨Z2871,(R (R (R Z7419 u21 21) u80 80) u85 85),Z2871,Z2871⟩⟩,⟨⟨Z565,Z5027,Z565,Z565⟩,⟨(R u91 Z1421 91),Z5844,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2415,Z6924,Z2415,Z2415⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7507,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z722,Z5188,Z722,Z722⟩,⟨(R u27 Z1560 27),Z6078,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2589,(R Z7009 u108 108),Z2589,Z2589⟩,⟨Z3278,(R (R (R Z7631 u21 21) u85 85) u128 128),Z3278,Z3278⟩⟩,⟨⟨Z1001,Z5406,Z1001,Z1001⟩,⟨Z1863,Z6484,Z1863,Z1863⟩,⟨(R u101 Z2738 101),(R Z7265 u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3692,Z7806,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3775,(R (R Z7829 u108 108) u128 128),(R u1 Z36 1)⟩,⟨Z1037,Z5459,Z1037,Z1037⟩,⟨(R u37 Z1969 37),(R Z6645 u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2792,(R (R Z7307 u21 21) u85 85),Z2792,Z2792⟩⟩,⟨⟨(R u1 Z411 1),Z4947,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1252 u72 72),Z5705,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2299,Z6830,Z2299,Z2299⟩,⟨Z2904,(R Z7458 u80 80),Z2904,Z2904⟩⟩,⟨⟨Z648,Z5051,Z648,Z648⟩,⟨Z1502,Z5869,Z1502,Z1502⟩,⟨Z2446,(R (R Z6945 u80 80) u128 128),Z2446,Z2446⟩,⟨(R u121 Z3144 121),(R (R Z7574 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u8 Z797 8),Z5322,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1643,(R Z6308 u80 80),Z1643,Z1643⟩,⟨Z2651,Z7031,Z2651,Z2651⟩,⟨Z3412,Z7674,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨Z1132,Z5493,Z1132,Z1132⟩,⟨(R Z2112 u97 97),Z6727,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2830,Z7337,Z2830,Z2830⟩⟩,⟨⟨Z491,Z4972,Z491,Z491⟩,⟨Z1355,Z5751,Z1355,Z1355⟩,⟨Z2354,(R (R Z6868 u108 108) u128 128),Z2354,Z2354⟩,⟨(R u121 Z2938 121),(R Z7474 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z678,Z5093,Z678,Z678⟩,⟨Z1518,Z5996,Z1518,Z1518⟩,⟨Z2488,(R (R Z6965 u21 21) u85 85),Z2488,Z2488⟩,⟨(R Z3206 u128 128),(R (R Z7601 u21 21) u85 85),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z916,Z5365,Z916,Z916⟩,⟨Z1765,(R Z6340 u80 80),Z1765,Z1765⟩,⟨Z2668,(R Z7191 u80 80),Z2668,Z2668⟩,⟨Z3489,Z7771,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z183,Z3881,Z183,Z183⟩,⟨Z1148,Z5536,Z1148,Z1148⟩,⟨Z2207,(R (R (R Z6780 u21 21) u80 80) u85 85),Z2207,Z2207⟩,⟨Z2859,(R (R Z7404 u80 80) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u27 Z522 27),Z5006,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1389 91),Z5793,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2381 u102 102),Z6908,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z2977 121),(R (R Z7490 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z704,Z5146,Z704,Z704⟩,⟨Z1542,Z6040,Z1542,Z1542⟩,⟨(R u98 Z2573 98),Z6986,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3266,(R (R Z7619 u21 21) u85 85),Z3266,Z3266⟩⟩,⟨⟨(R u27 Z954 27),Z5390,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1835,(R (R Z6418 u21 21) u85 85),Z1835,Z1835⟩,⟨Z2690,(R (R Z7223 u21 21) u85 85),Z2690,Z2690⟩,⟨Z3642,Z7791,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z4916,(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R u8 Z1220 8),Z5634,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2234,(R (R Z6809 u21 21) u85 85),Z2234,Z2234⟩,⟨Z2875,(R Z7425 u80 80),Z2875,Z2875⟩⟩,⟨⟨Z580,Z5033,Z580,Z580⟩,⟨(R u91 Z1425 91),Z5848,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2427,Z6928,Z2427,Z2427⟩,⟨Z3071,Z7520,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z761 71),Z5192,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u91 Z1585 91),Z6086,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2621,Z7013,Z2621,Z2621⟩,⟨Z3282,Z7655,Z3282,Z3282⟩⟩,⟨⟨Z1014,Z5410,Z1014,Z1014⟩,⟨(R u37 Z1876 37),Z6570,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2764,(R Z7272 u108 108),Z2764,Z2764⟩,⟨Z3727,(R Z7811 u128 128),Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3745,(R Z7816 u128 128),(R u1 Z10 1)⟩,⟨Z1022,Z5415,Z1022,Z1022⟩,⟨(R u101 Z1901 101),Z6594,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2776,Z7285,Z2776,Z2776⟩⟩,⟨⟨(R u8 Z364 8),Z4921,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1232,Z5649,Z1232,Z1232⟩,⟨Z2241,(R (R Z6814 u21 21) u85 85),Z2241,Z2241⟩,⟨Z2884,(R Z7430 u80 80),Z2884,Z2884⟩⟩,⟨⟨Z605,Z5038,Z605,Z605⟩,⟨(R u91 Z1430 91),Z5853,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2435,(R (R (R Z6933 u21 21) u80 80) u85 85),Z2435,Z2435⟩,⟨(R Z3100 u128 128),Z7543,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u71 Z770 71),Z5256,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u91 Z1596 91),Z6096,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2632,(R Z7018 u108 108),Z2632,Z2632⟩,⟨Z3339,Z7661,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3795,Z7835,(R u1 Z43 1)⟩,⟨Z1095,Z5468,Z1095,Z1095⟩,⟨Z2054,(R Z6698 u128 128),Z2054,Z2054⟩,⟨(R Z2803 u102 102),(R (R Z7320 u21 21) u85 85),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u65 Z443 65),Z4953,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5734,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2313 101),Z6851,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z2911 u128 128),(R Z7463 u80 80),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z666 u69 69),Z5073,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1507,Z5962,Z1507,Z1507⟩,⟨Z2451,(R Z6952 u108 108),Z2451,Z2451⟩,⟨Z3173,(R (R Z7580 u21 21) u85 85),Z3173,Z3173⟩⟩,⟨⟨(R Z878 u85 85),Z5329,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6319 u80 80),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2656,(R Z7036 u128 128),Z2656,Z2656⟩,⟨Z3420,Z7682,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1137,Z5499,Z1137,Z1137⟩,⟨Z2150,(R Z6757 u108 108),Z2150,Z2150⟩,⟨Z2837,Z7371,Z2837,Z2837⟩⟩,⟨⟨Z498,Z4987,Z498,Z498⟩,⟨(R u27 Z1377 27),Z5765,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2361,Z6876,Z2361,Z2361⟩,⟨(R u121 Z2943 121),(R Z7479 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z683,Z5099,Z683,Z683⟩,⟨Z1529,Z6008,Z1529,Z1529⟩,⟨(R u121 Z2525 121),(R (R (R Z6970 u21 21) u85 85) u128 128),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3211,(R (R Z7607 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z925,Z5371,Z925,Z925⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z6350 u21 21) u85 85),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2675,(R Z7197 u80 80),Z2675,Z2675⟩,⟨Z3536,(R Z7776 u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z191,Z4653,Z191,Z191⟩,⟨(R u71 Z1193 71),Z5572,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2222,(R Z6787 u80 80),Z2222,Z2222⟩,⟨Z2864,(R (R (R Z7411 u21 21) u80 80) u85 85),Z2864,Z2864⟩⟩,⟨⟨(R u91 Z548 91),Z5013,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1394,Z5821,Z1394,Z1394⟩,⟨Z2404,Z6914,Z2404,Z2404⟩,⟨(R u121 Z2982 121),(R (R Z7497 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z715,Z5177,Z715,Z715⟩,⟨Z1547,Z6056,Z1547,Z1547⟩,⟨Z2580,(R Z7002 u108 108),Z2580,Z2580⟩,⟨Z3271,(R (R Z7624 u21 21) u85 85),Z3271,Z3271⟩⟩,⟨⟨(R u91 Z973 91),Z5398,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u98 Z1847 98),(R (R (R Z6446 u21 21) u85 85) u128 128),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2698,Z7234,Z2698,Z2698⟩,⟨Z3661,(R Z7799 u108 108),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3750,(R (R Z7822 u108 108) u128 128),(R u65 Z19 65)⟩,⟨Z1029,Z5432,Z1029,Z1029⟩,⟨(R u37 Z1909 37),Z6618,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2780,(R Z7296 u80 80),Z2780,Z2780⟩⟩,⟨⟨(R u8 Z368 8),Z4938,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1240,Z5661,Z1240,Z1240⟩,⟨Z2245,Z6820,Z2245,Z2245⟩,⟨Z2889,(R Z7438 u80 80),Z2889,Z2889⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5042,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1494 u85 85),Z5859,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2439,(R Z6938 u80 80),Z2439,Z2439⟩,⟨(R u57 Z3111 57),(R Z7566 u128 128),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u8 Z786 8),Z5303,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1620,(R Z6234 u80 80),Z1620,Z1620⟩,⟨Z2644,Z7022,Z2644,Z2644⟩,⟨Z3357,Z7665,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3813,Z7843,(R u98 (R u65 Z65 65) 98)⟩,⟨Z1109,Z5478,Z1109,Z1109⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z6717,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨Z2808,(R (R (R Z7325 u21 21) u85 85) u108 108),Z2808,Z2808⟩⟩,⟨⟨Z475,Z4958,Z475,Z475⟩,⟨Z1329,Z5741,Z1329,Z1329⟩,⟨(R u101 Z2322 101),Z6859,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2931 121),(R (R Z7467 u80 80) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z671,Z5082,Z671,Z671⟩,⟨Z1511,Z5974,Z1511,Z1511⟩,⟨Z2455,Z6957,Z2455,Z2455⟩,⟨Z3178,(R (R Z7584 u21 21) u85 85),Z3178,Z3178⟩⟩,⟨⟨Z898,Z5340,Z898,Z898⟩,⟨(R u98 Z1753 98),(R Z6326 u80 80),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2661,Z7177,Z2661,Z2661⟩,⟨Z3443,Z7701,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1141,Z5504,Z1141,Z1141⟩,⟨Z2162,(R (R Z6766 u21 21) u85 85),Z2162,Z2162⟩,⟨Z2845,Z7386,Z2845,Z2845⟩⟩,⟨⟨Z504,Z4995,Z504,Z504⟩,⟨(R u91 Z1381 91),Z5776,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2368,(R Z6882 u128 128),Z2368,Z2368⟩,⟨(R u57 Z2948 57),(R Z7483 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z687,Z5123,Z687,Z687⟩,⟨Z1534,Z6016,Z1534,Z1534⟩,⟨Z2541,Z6976,Z2541,Z2541⟩,⟨Z3252,(R (R (R Z7611 u21 21) u85 85) u128 128),Z3252,Z3252⟩⟩,⟨⟨Z931,Z5378,Z931,Z931⟩,⟨Z1818,(R Z6374 u108 108),Z1818,Z1818⟩,⟨Z2682,(R (R Z7201 u80 80) u128 128),Z2682,Z2682⟩,⟨Z3602,(R (R Z7781 u108 108) u128 128),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z272,Z4906,Z272,Z272⟩,⟨Z1202,Z5591,Z1202,Z1202⟩,⟨Z2227,Z6795,Z2227,Z2227⟩,⟨Z2868,(R (R (R (R Z7416 u21 21) u80 80) u85 85) u108 108),Z2868,Z2868⟩⟩,⟨⟨(R u91 Z557 91),Z5021,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1401 27),Z5832,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2411,Z6920,Z2411,Z2411⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7504,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z719 u80 80),Z5183,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1551,Z6072,Z1551,Z1551⟩,⟨Z2585,Z7006,Z2585,Z2585⟩,⟨Z3275,(R (R Z7628 u21 21) u85 85),Z3275,Z3275⟩⟩,⟨⟨(R u91 Z982 91),Z5403,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u98 Z1856 98),Z6472,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u101 Z2729 101),Z7242,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3689,Z7803,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R (R Z7826 u108 108) u128 128),(R u65 Z26 65)⟩,⟨Z1033,Z5442,Z1033,Z1033⟩,⟨(R u37 Z1959 37),(R Z6636 u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2786,(R Z7301 u80 80),Z2786,Z2786⟩⟩,⟨⟨(R u8 Z372 8),Z4944,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1249,Z5698,Z1249,Z1249⟩,⟨(R u37 Z2278 37),Z6824,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2897,(R Z7455 u80 80),Z2897,Z2897⟩⟩,⟨⟨Z643,Z5047,Z643,Z643⟩,⟨(R Z1499 u85 85),Z5863,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2443,(R Z6942 u80 80),Z2443,Z2443⟩,⟨(R u121 Z3138 121),(R (R (R Z7571 u21 21) u85 85) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u8 Z794 8),Z5318,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1628,(R Z6302 u80 80),Z1628,Z1628⟩,⟨Z2648,Z7027,Z2648,Z2648⟩,⟨Z3376,(R Z7670 u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3818,(R Z7851 u128 128),(R u65 Z69 65)⟩,⟨Z1113,Z5489,Z1113,Z1113⟩,⟨(R u121 Z2102 121),Z6723,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2824,(R (R Z7330 u21 21) u85 85),Z2824,Z2824⟩⟩,⟨⟨Z486,Z4963,Z486,Z486⟩,⟨Z1349,Z5748,Z1349,Z1349⟩,⟨Z2351,(R Z6865 u108 108),Z2351,Z2351⟩,⟨(R u121 Z2935 121),(R (R Z7471 u80 80) u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z675,Z5089,Z675,Z675⟩,⟨Z1515,Z5984,Z1515,Z1515⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z6962 u21 21) u85 85),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3202,(R (R Z7597 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨Z910,Z5359,Z910,Z910⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z6334 u80 80),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2665,Z7182,Z2665,Z2665⟩,⟨Z3469,Z7719,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z165,Z3864,Z165,Z165⟩,⟨(R Z1145 u85 85),Z5508,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2175,(R Z6772 u108 108),Z2175,Z2175⟩,⟨(R Z2856 u103 103),(R Z7400 u80 80),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z509,Z5003,Z509,Z509⟩,⟨(R u91 Z1385 91),Z5786,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2377 u102 102),(R (R Z6904 u21 21) u85 85),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z2974 121),(R (R Z7487 u80 80) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z691,Z5139,Z691,Z691⟩,⟨Z1539,(R Z6026 u128 128),Z1539,Z1539⟩,⟨Z2568,Z6980,Z2568,Z2568⟩,⟨(R Z3260 u128 128),(R (R (R Z7616 u21 21) u85 85) u108 108),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z935,Z5383,Z935,Z935⟩,⟨Z1826,(R (R Z6404 u21 21) u85 85),Z1826,Z1826⟩,⟨Z2686,(R (R Z7218 u21 21) u85 85),Z2686,Z2686⟩,⟨Z3616,Z7787,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4913,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u8 Z1211 8),Z5606,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2231,(R Z6805 u128 128),Z2231,Z2231⟩,⟨Z2872,(R (R (R Z7420 u21 21) u80 80) u85 85),Z2872,Z2872⟩⟩,⟨⟨Z574,Z5029,Z574,Z574⟩,⟨(R u91 Z1422 91),Z5845,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2418,(R Z6925 u108 108),Z2418,Z2418⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7509,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z723 u80 80),Z5189,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u27 Z1570 27),Z6080,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2600,Z7010,Z2600,Z2600⟩,⟨Z3279,Z7652,Z3279,Z3279⟩⟩,⟨⟨Z1002,Z5407,Z1002,Z1002⟩,⟨(R Z1869 u108 108),Z6488,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u101 Z2740 101),Z7267,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3694,(R Z7807 u128 128),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3783,(R Z7830 u108 108),(R u1 Z37 1)⟩,⟨Z1038,Z5460,Z1038,Z1038⟩,⟨(R u37 Z1970 37),(R Z6647 u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2794,Z7308,Z2794,Z2794⟩⟩,⟨⟨(R u1 Z415 1),Z4948,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1253 u72 72),Z5707,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z2304 101),(R Z6832 u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z2906 u128 128),(R Z7459 u80 80),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z650,Z5052,Z650,Z650⟩,⟨Z1503,Z5870,Z1503,Z1503⟩,⟨Z2447,(R (R Z6946 u21 21) u85 85),Z2447,Z2447⟩,⟨(R u121 Z3149 121),(R (R Z7575 u21 21) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z800,Z5323,Z800,Z800⟩,⟨(R Z1653 u80 80),(R Z6314 u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2652,Z7032,Z2652,Z2652⟩,⟨Z3413,Z7675,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3824,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1133,Z5494,Z1133,Z1133⟩,⟨Z2117,(R Z6730 u128 128),Z2117,Z2117⟩,⟨Z2832,Z7339,Z2832,Z2832⟩⟩,⟨⟨Z492,Z4980,Z492,Z492⟩,⟨Z1356,Z5752,Z1356,Z1356⟩,⟨Z2355,Z6870,Z2355,Z2355⟩,⟨(R u121 Z2939 121),(R Z7475 u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z679,Z5094,Z679,Z679⟩,⟨Z1519,Z5998,Z1519,Z1519⟩,⟨(R u57 Z2490 57),(R (R Z6966 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3207 u128 128),(R (R Z7602 u21 21) u85 85),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z920,Z5366,Z920,Z920⟩,⟨Z1786,(R Z6342 u80 80),Z1786,Z1786⟩,⟨Z2670,(R Z7193 u80 80),Z2670,Z2670⟩,⟨Z3491,Z7772,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z187,Z3890,Z187,Z187⟩,⟨(R Z1173 u7 7),Z5540,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R Z2217 u108 108),(R Z6781 u80 80),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2860,(R Z7406 u80 80),Z2860,Z2860⟩⟩,⟨⟨(R u27 Z531 27),Z5008,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1390 91),Z5799,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2382,Z6909,Z2382,Z2382⟩,⟨(R u121 Z2978 121),(R (R Z7492 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z705,Z5151,Z705,Z705⟩,⟨Z1543,(R Z6042 u80 80),Z1543,Z1543⟩,⟨Z2574,Z6988,Z2574,Z2574⟩,⟨Z3267,(R (R Z7620 u21 21) u85 85),Z3267,Z3267⟩⟩,⟨⟨(R u91 Z964 91),Z5392,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1836,(R (R Z6420 u21 21) u85 85),Z1836,Z1836⟩,⟨Z2692,(R (R Z7225 u21 21) u85 85),Z2692,Z2692⟩,⟨Z3644,Z7794,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z4917,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨(R u8 Z1221 8),Z5636,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2235,(R (R Z6810 u21 21) u85 85),Z2235,Z2235⟩,⟨Z2876,(R Z7426 u80 80),Z2876,Z2876⟩⟩,⟨⟨Z583,Z5034,Z583,Z583⟩,⟨(R u91 Z1426 91),Z5849,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2429 u103 103),Z6929,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3074,Z7531,Z3074,Z3074⟩⟩,⟨⟨(R u71 Z764 71),Z5217,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u91 Z1586 91),Z6088,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2623,Z7014,Z2623,Z2623⟩,⟨Z3283,Z7656,Z3283,Z3283⟩⟩,⟨⟨Z1016,Z5411,Z1016,Z1016⟩,⟨(R u37 Z1879 37),Z6572,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2767,(R Z7275 u108 108),Z2767,Z2767⟩,⟨Z3729,Z7812,Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28908 ok28908)
