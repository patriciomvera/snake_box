import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s20684 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371954888128416448552) (lf 57349) (lf 57349)) (node (lf 57727112241161) (lf 8191345237617185357836) (lf 57727112241161) (lf 57727112241161)) (node (lf 6376005711) (lf 120959567364166) (lf 6376005711) (lf 6376005711)) (lf 140203773386943)) (node (node (lf 9961593097067773902854) (lf 1080969476167958586) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 26941189365801) (lf 8781713106670514438158) (lf 26941189365801) (lf 26941189365801)) (lf 15101305045) (lf 3309873)) (node (node (lf 1253401) (lf 78074452492296) (lf 1253401) (lf 1253401)) (node (lf 138001528610971) (lf 8560226083593100328986) (lf 138001528610971) (lf 138001528610971)) (lf 128108608643271) (lf 3539307)) (node (node (lf 12819095695) (lf 8781641045777941495816) (lf 12819095695) (lf 12819095695)) (node (lf 12953575613) (lf 129756331606096) (lf 12953575613) (lf 12953575613)) (lf 132507192074417) (lf 7084360458003596869660))) (node (node (node (lf 2483134469) (lf 8265006130714777223212) (lf 2483134469) (lf 2483134469)) (node (lf 97318121808009) (lf 90169483231246) (lf 97318121808009) (lf 97318121808009)) (node (lf 1974481) (lf 8707908152260916215888) (lf 1974481) (lf 1974481)) (lf 1729450434685042752)) (node (node (lf 936845489046913160) (lf 9298113881832055013440) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 11363716797751741415444) (lf 130851816718356) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 139653010940062) (lf 3408193)) (node (node (lf 32437539397651) (lf 7305604282303086018568) (lf 32437539397651) (lf 32437539397651)) (node (lf 68723570860061) (lf 96768029491236) (lf 68723570860061) (lf 68723570860061)) (lf 13282196222757367775272) (lf 3506547)) (node (node (lf 1843353) (lf 8559955859918876213260) (lf 1843353) (lf 1843353)) (node (lf 125908377215173) (lf 8560172052492199690288) (lf 125908377215173) (lf 125908377215173)) (lf 7852564565) (lf 1080969474154692636))) (node (node (node (lf 4764852231) (lf 1117024660526923820) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416781) (lf 129751902421006) (lf 59926672416781) (lf 59926672416781)) (lf 1098999269653364884) (lf 3162383)) (node (node (lf 46732801155093) (lf 9371954905720602493000) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564839) (lf 8117504222524730900500) (lf 1564839) (lf 1564839)) (lf 59930162520133) (lf 3293521)) (node (node (lf 51129237069837) (lf 127552476479496) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557138589) (lf 127554355527716) (lf 106115557138589) (lf 106115557138589)) (lf 1941613) (lf 8264916047727113371672)) (node (node (lf 125905424130211) (lf 1146892) (lf 125905424130211) (lf 125905424130211)) (node (lf 57729259987013) (lf 8560280138883256778800) (lf 57729259987013) (lf 57729259987013)) (lf 136905641238713) (lf 8486529180390187106332))) (node (node (node (lf 9740205152083657170948) (lf 9371954891426951331886) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 61027123601455) (lf 8560172033800502018062) (lf 61027123601455) (lf 61027123601455)) (lf 6241869851) (lf 3490079)) (node (node (lf 7822230220957885309060) (lf 9372063005305799114848) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416622761) (lf 107762474844186) (lf 12416622761) (lf 12416622761)) (lf 134705812644005) (lf 3162463)) (node (node (lf 14832607389) (lf 108860778528776) (lf 14832607389) (lf 14832607389)) (node (lf 12953575611) (lf 120958896275516) (lf 12953575611) (lf 12953575611)) (lf 13503584176538450182222) (lf 6641602571436743295004)) (node (node (lf 8412526040113757855876) (lf 7674737324360576057356) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 647235) (lf 8117504248913009967172) (lf 647235) (lf 647235)) (lf 8389369917) (lf 8264979101420431556638)))) (node (node (node (node (lf 1106053) (lf 1144046258022760488) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 81373390077966) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731143) (lf 130855172161606) (lf 7449731143) (lf 7449731143)) (lf 140203706269886)) (node (node (lf 95668115988614) (lf 1080987068354265146) (lf 95668115988614) (lf 95668115988614)) (node (lf 1369121227842879528) (lf 90169885884436) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 69825498701915) (lf 3408183)) (node (node (lf 10330428896601853558792) (lf 8117206978352254140424) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 137451571470490) (lf 129752707727386) (lf 137451571470490) (lf 137451571470490)) (lf 131407143297191) (lf 3260781)) (node (node (lf 1302685) (lf 6936615359831718608908) (lf 1302685) (lf 1302685)) (node (lf 12953526449) (lf 1933420) (lf 12953526449) (lf 12953526449)) (lf 1085498367919390896) (lf 9297969746852769595420))) (node (node (node (lf 10000343173) (lf 9371810775139363586092) (lf 10000343173) (lf 10000343173)) (node (lf 128104447385737) (lf 90169483231246) (lf 128104447385737) (lf 128104447385737)) (node (lf 14430150867) (lf 129757136912476) (lf 14430150867) (lf 14430150867)) (lf 3318163)) (node (node (lf 10134659219) (lf 9298167925027583557696) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 8560081965106489327636) (lf 134702591025317) (lf 134702591025317)) (lf 53332690051153) (lf 3227973)) (node (node (lf 102814874558611) (lf 90169080578056) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738221912093) (lf 8117414159328276348964) (lf 35738221912093) (lf 35738221912093)) (lf 132506789388457) (lf 3187075)) (node (node (lf 1335331) (lf 84671790792716) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768226848834) (lf 8117459201921619902512) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16712114405) (lf 8265042150715703230492))) (node (node (node (lf 11208302727) (lf 9372062976718496792620) (lf 11208302727) (lf 11208302727)) (node (lf 11068532865974057410596) (lf 96766553096206) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 1540282755446358038) (lf 3326223)) (node (node (lf 99516071190675) (lf 9372062992111659581512) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543157) (lf 120956211920916) (lf 4362543157) (lf 4362543157)) (lf 57731139018789) (lf 3490133)) (node (node (lf 51131384569877) (lf 8117360100739585015816) (lf 51131384569877) (lf 51131384569877)) (node (lf 9298023808194401697964) (lf 107763951239216) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1639378441399468076) (lf 1080973871932833816)) (node (node (lf 95119098552453) (lf 96766418878476) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259986953) (lf 8560172059089269456956) (lf 57729259986953) (lf 57729259986953)) (lf 136905574121656) (lf 9150620974244193681436))) (node (node (node (lf 7379454317793297612932) (lf 9297996781644673400884) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11142328850567662002214) (lf 8781541969884674048014) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 6107586587) (lf 3408169)) (node (node (lf 2080563219) (lf 1135039062794535012) (lf 2080563219) (lf 2080563219)) (node (lf 16711688377) (lf 129752707727386) (lf 16711688377) (lf 16711688377)) (lf 134705543946405) (lf 3375461)) (node (node (lf 52228882915343) (lf 114358336749576) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325087) (lf 114362363281476) (lf 12819325087) (lf 12819325087)) (lf 140203907735783) (lf 7822194192156302082076)) (node (node (lf 6912598055) (lf 8707754992490189996044) (lf 6912598055) (lf 6912598055)) (node (lf 876635) (lf 120959433146436) (lf 876635) (lf 876635)) (lf 139104127525053) (lf 1135039058096914462)))) (node (node (node (node (lf 1335431) (lf 7084360466799689891884) (lf 1335431) (lf 1335431)) (node (lf 57728185999369) (lf 8781316789903305113614) (lf 57728185999369) (lf 57728185999369)) (node (lf 7449731087) (lf 127557308317776) (lf 7449731087) (lf 7449731087)) (lf 8523817057)) (node (node (lf 1450127) (lf 1135039059975962682) (lf 1450127) (lf 1450127)) (node (lf 106114751783081) (lf 90169885884436) (lf 106114751783081) (lf 106114751783081)) (lf 69825364418591) (lf 3309881)) (node (node (lf 10268893321) (lf 7231790284410349322248) (lf 10268893321) (lf 10268893321)) (node (lf 35738222026797) (lf 96768029491236) (lf 35738222026797) (lf 35738222026797)) (lf 66527500755045) (lf 3285391)) (node (node (lf 1843359) (lf 8559928838321111941132) (lf 1843359) (lf 1843359)) (node (lf 680003) (lf 129757271130206) (lf 680003) (lf 680003)) (lf 1666398940121808978) (lf 8264979100320919928860))) (node (node (node (lf 11074183301) (lf 9298113870836938735660) (lf 11074183301) (lf 11074183301)) (node (lf 8560118009301034123400) (lf 96766553096206) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 51132995625029) (lf 129757942218856) (lf 51132995625029) (lf 51132995625029)) (lf 3227913)) (node (node (lf 14161207443) (lf 1135039060378615872) (lf 14161207443) (lf 14161207443)) (node (lf 846777897163456660) (lf 8560136008302017871892) (lf 846777897163456660) (lf 846777897163456660)) (lf 15101321437) (lf 3211591)) (node (node (lf 102265185861787) (lf 8707601867903835865096) (lf 102265185861787) (lf 102265185861787)) (node (lf 68723570810925) (lf 8707745998485074772004) (lf 68723570810925) (lf 68723570810925)) (lf 9150634525732254580904) (lf 3408255)) (node (node (lf 1351717) (lf 6493992581253686394892) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 8191291214212866113584) (lf 127008023060679) (lf 127008023060679)) (lf 16980549845) (lf 1080980469271134236))) (node (node (node (lf 13355835527) (lf 8265006131814288850990) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884133) (lf 7231970431693979353102) (lf 130304812884133) (lf 130304812884133)) (lf 118211661586583) (lf 3375385)) (node (node (lf 99516339658901) (lf 1135039061720793172) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543145) (lf 8560280123490093989908) (lf 4362543145) (lf 4362543145)) (lf 130307766132963) (lf 3473751)) (node (node (lf 12684861595) (lf 103363220307976) (lf 12684861595) (lf 12684861595)) (node (lf 9298023808193998979228) (lf 120958090969136) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16175177901) (lf 7084306414808068325404)) (node (node (lf 99517413499013) (lf 7231970430594467725324) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 120958896275516) (lf 57729796874249) (lf 57729796874249)) (lf 8255266875) (lf 9298275991627431346204))) (node (node (node (lf 1155085) (lf 8265042163909842763828) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 120955809267726) (lf 131403519221903) (lf 131403519221903)) (lf 68725987057749) (lf 3440941)) (node (node (lf 10268893319) (lf 1144052859924365436) (lf 10268893319) (lf 10268893319)) (node (lf 9150449853405299277976) (lf 7231970438291049119770) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 9003074085041038983332) (lf 3359079)) (node (node (lf 10551960982613777399830) (lf 8781587002582412951560) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325151) (lf 129755526299716) (lf 17114325151) (lf 17114325151)) (lf 139654084813030) (lf 9297933718055750565916)) (node (node (lf 15503532199) (lf 8560226075896518934540) (lf 15503532199) (lf 15503532199)) (node (lf 1941713) (lf 130855037943876) (lf 1941713) (lf 1941713)) (lf 1139548160517701820) (lf 9297969753449839362088)))) (node (node (node (node (lf 1409359877) (lf 9371756731943835041836) (lf 1409359877) (lf 1409359877)) (node (lf 92919941079177) (lf 6936669404126758780942) (lf 92919941079177) (lf 92919941079177)) (node (lf 184723389923400) (lf 8707854109065387671632) (lf 184723389923400) (lf 184723389923400)) (lf 8389599297)) (node (node (lf 1712269) (lf 9298059838636526469184) (lf 1712269) (lf 1712269)) (node (lf 8855301943827497320616) (lf 114359142055956) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 140202833862871) (lf 3522875)) (node (node (lf 12416393353) (lf 8559955857719852957704) (lf 12416393353) (lf 12416393353)) (node (lf 33539064504349) (lf 1343524) (lf 33539064504349) (lf 33539064504349)) (lf 66527500738601) (lf 3359091)) (node (node (lf 15100780697) (lf 6936642381429482881036) (lf 15100780697) (lf 15100780697)) (node (lf 11953868501719538221060) (lf 103365904662576) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 2056403) (lf 7379562406379015110684))) (node (node (node (lf 1543577607) (lf 9150593961442522431532) (lf 1543577607) (lf 1543577607)) (node (lf 26941055082509) (lf 1163278) (lf 26941055082509) (lf 26941055082509)) (node (lf 117112149942421) (lf 8707908158857985982556) (lf 117112149942421) (lf 117112149942421)) (lf 3244301)) (node (node (lf 46730922074131) (lf 9372081002112122585152) (lf 46730922074131) (lf 46730922074131)) (node (lf 1396149973103722518) (lf 8117459186528457113620) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 7181492323) (lf 3178833)) (node (node (lf 15944730714125) (lf 114358336749576) (lf 15944730714125) (lf 15944730714125)) (node (lf 95509714830349899516968988) (lf 8707800041680603316260) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 8255283307) (lf 131956428505155)) (node (node (lf 55528894341157) (lf 96766418878476) (lf 55528894341157) (lf 55528894341157)) (node (lf 126457260597382) (lf 127555160834096) (lf 126457260597382) (lf 126457260597382)) (lf 16443416757) (lf 1080987066340999196))) (node (node (node (lf 9740061028098481635332) (lf 9371846805035894243374) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1433647) (lf 8560136005003482988558) (lf 1433647) (lf 1433647)) (lf 122060220711062) (lf 3195163)) (node (node (lf 7822122132367603810436) (lf 1117024664016584800) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120639529) (lf 7231862351899992031258) (lf 8120639529) (lf 8120639529)) (lf 125909316706469) (lf 3195229)) (node (node (lf 121506572230805) (lf 7674728314962298044424) (lf 121506572230805) (lf 121506572230805)) (node (lf 4228341791) (lf 130853695766576) (lf 4228341791) (lf 4228341791)) (lf 1135039063399366828) (lf 8486258964412544385052)) (node (node (lf 8412526040113757855906) (lf 8560136003903971360780) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128106595147913) (lf 130854501072956) (lf 128106595147913) (lf 128106595147913)) (lf 139654890217658) (lf 8264916051025648255006))) (node (node (node (lf 9887652997285959254020) (lf 9298167918430513791028) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071953480082833550) (lf 130851414065166) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 12839366271999406669852) (lf 3506479)) (node (node (lf 10671546503) (lf 7674476113383164837896) (lf 10671546503) (lf 10671546503)) (node (lf 1414197357364863002) (lf 7674728324857902694426) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 57731273252903) (lf 3506535)) (node (node (lf 12819095707) (lf 129751499767816) (lf 12819095707) (lf 12819095707)) (node (lf 35738222010417) (lf 1704016) (lf 35738222010417) (lf 35738222010417)) (lf 139654017630382) (lf 1080959578549895196)) (node (node (lf 8486285992611741450374) (lf 122055186694156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1941725) (lf 8560289157077627813956) (lf 1941725) (lf 1941725)) (lf 69826438225983) (lf 1080973873006575656))))) (node (node (node (node (node (lf 155653) (lf 1080989266169593896) (lf 155653) (lf 155653)) (node (lf 26940786647049) (lf 8560280119092047478796) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449747535) (lf 122059079008326) (lf 7449747535) (lf 7449747535)) (lf 140204511707358)) (node (node (lf 9961593105863866925062) (lf 9298023806540972556346) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 35737416622125) (lf 6936669407425293664276) (lf 35737416622125) (lf 35737416622125)) (lf 139103053717661) (lf 3326257)) (node (node (lf 31337759285257) (lf 6493893499862860808200) (lf 31337759285257) (lf 31337759285257)) (node (lf 104466222637210) (lf 8707800036183045177370) (lf 104466222637210) (lf 104466222637210)) (lf 131407277777095) (lf 3178861)) (node (node (lf 14966579343) (lf 8707908112678497615880) (lf 14966579343) (lf 14966579343)) (node (lf 12953575601) (lf 1802332) (lf 12953575601) (lf 12953575601)) (lf 132507057856689) (lf 8264952078723155656732))) (node (node (node (lf 4630618117) (lf 1080969475228434476) (lf 4630618117) (lf 4630618117)) (node (lf 128104984289445) (lf 6493992582353198022670) (lf 128104984289445) (lf 128104984289445)) (node (lf 5839167571) (lf 8781713142954398154832) (lf 5839167571) (lf 5839167571)) (lf 3162371)) (node (node (lf 1204243) (lf 8412724209487914467392) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 7231916391796985692180) (lf 103916265447589) (lf 103916265447589)) (lf 1144037465621446814) (lf 3547567)) (node (node (lf 85232590831888008332066826) (lf 7674539163777948139528) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738221977645) (lf 8117360116132747804708) (lf 35738221977645) (lf 35738221977645)) (lf 132506789404841) (lf 3252619)) (node (node (lf 15101075609) (lf 84671790792716) (lf 15101075609) (lf 15101075609)) (node (lf 15369674949) (lf 8707746005082144538672) (lf 15369674949) (lf 15369674949)) (lf 7852564533) (lf 9150449837458353291292))) (node (node (node (lf 4764917767) (lf 1135039059036438572) (lf 4764917767) (lf 4764917767)) (node (lf 33538124849165) (lf 130851414065166) (lf 33538124849165) (lf 33538124849165)) (lf 9003002017000365523092) (lf 3211535)) (node (node (lf 46732801187861) (lf 1080989268317077576) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564823) (lf 8191291198819703324692) (lf 1564823) (lf 1564823)) (lf 59930430971973) (lf 3342673)) (node (node (lf 51131384569883) (lf 129751499767816) (lf 51131384569883) (lf 51131384569883)) (node (lf 139101174472885) (lf 129753378816036) (lf 139101174472885) (lf 139101174472885)) (lf 68726792478821) (lf 9297933715856727310360)) (node (node (lf 99517413499043) (lf 120955675049996) (lf 99517413499043) (lf 99517413499043)) (node (lf 40136939708425) (lf 8707854091473201627184) (lf 40136939708425) (lf 40136939708425)) (lf 16712106216) (lf 1080989265364287516))) (node (node (node (lf 11342651529) (lf 7084387492795500675124) (lf 11342651529) (lf 11342651529)) (node (lf 61026184060943) (lf 8707745986390446866446) (lf 61026184060943) (lf 61026184060943)) (lf 6376087635) (lf 3457315)) (node (node (lf 1237015) (lf 9372081019704308629600) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 114359544709146) (lf 12416622745) (lf 12416622745)) (lf 128108474179749) (lf 3277151)) (node (node (lf 103914386137229) (lf 8117459179931387346952) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575599) (lf 127555966140476) (lf 12953575599) (lf 12953575599)) (lf 13503516619794991923246) (lf 6862963500321660567580)) (node (node (lf 2751782947) (lf 108861046964236) (lf 2751782947) (lf 2751782947)) (node (lf 745551) (lf 8191291225207982391364) (lf 745551) (lf 745551)) (lf 68726792364093) (lf 1080969474288910366)))) (node (node (node (node (lf 1204357) (lf 9298275998224501112872) (lf 1204357) (lf 1204357)) (node (lf 31339370061833) (lf 6493920524759159963662) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302181903) (lf 8707854103567829532742) (lf 5302181903) (lf 5302181903)) (lf 8523849849)) (node (node (lf 1171597) (lf 9298167921729048674362) (lf 1171597) (lf 1171597)) (node (lf 1369129474381430828) (lf 6493992585651732906004) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 69825498701911) (lf 3424567)) (node (node (lf 1261038683667218440) (lf 8559928836122088685576) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 137451705688218) (lf 8191345245313766752282) (lf 137451705688218) (lf 137451705688218)) (lf 1044962122311188646) (lf 3309933)) (node (node (lf 15100797085) (lf 7305550241306580729868) (lf 15100797085) (lf 15100797085)) (node (lf 869299194305118384) (lf 1949806) (lf 869299194305118384) (lf 869299194305118384)) (lf 1085498367650955440) (lf 7084387479601361141788))) (node (node (node (lf 11074084997) (lf 8265042159511796252716) (lf 11074084997) (lf 11074084997)) (node (lf 128105521225897) (lf 8117306060842591354894) (lf 128105521225897) (lf 128105521225897)) (node (lf 14430134419) (lf 130856648556636) (lf 14430134419) (lf 14430134419)) (lf 3383707)) (node (node (lf 10403094675) (lf 9371954901322555981888) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 8707655917696434176020) (lf 103915996881045) (lf 103915996881045)) (lf 6510338141) (lf 3260741)) (node (node (lf 102815008776339) (lf 7674584199774221926408) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723839311917) (lf 8707709969688055742500) (lf 68723839311917) (lf 68723839311917)) (lf 9150666052579048063176) (lf 3219847)) (node (node (lf 1306097770557636643) (lf 8117261023746805940236) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 98530627489893313900199942) (lf 8191246178216592326704) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16712114389) (lf 1080973872201269276))) (node (node (node (lf 13355786375) (lf 9372080991117006307372) (lf 13355786375) (lf 13355786375)) (node (lf 103915728511141) (lf 8117360104038119899150) (lf 103915728511141) (lf 103915728511141)) (lf 1540278906820018198) (lf 3358995)) (node (node (lf 99516339626131) (lf 1080987070099095636) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825639465) (lf 127553281785876) (lf 3825639465) (lf 3825639465)) (lf 64328745918533) (lf 3359063)) (node (node (lf 51131384569869) (lf 8191147077034557440008) (lf 51131384569869) (lf 51131384569869)) (node (lf 9298023808194401697948) (lf 108863462883376) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16175177957) (lf 1080987066072563736)) (node (node (lf 99517145063557) (lf 8117360102938608271372) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874309) (lf 108864268189756) (lf 57729796874309) (lf 57729796874309)) (lf 16712007864) (lf 1117024659453181980))) (node (node (node (lf 106507) (lf 8265006135112823734324) (lf 106507) (lf 106507)) (node (lf 11142328850567594819598) (lf 114358739402766) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1810525) (lf 3424553)) (node (node (lf 5838725143) (lf 1117024664419237990) (lf 5838725143) (lf 5838725143)) (node (lf 12416524441) (lf 7231916395095520575514) (lf 12416524441) (lf 12416524441)) (lf 9003074085041039229124) (lf 3391845)) (node (node (lf 52228882882575) (lf 8117504215927661133832) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325179) (lf 1605700) (lf 17114325179) (lf 17114325179)) (lf 132507192058031) (lf 8264916049926136627228)) (node (node (lf 11342766243) (lf 114358605185036) (lf 11342766243) (lf 11342766243)) (node (lf 12175328519692063621130) (lf 122058944790596) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 1139548161054703836) (lf 8264925063722461151272)))) (node (node (node (node (lf 1335443) (lf 8264952087519248678956) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678582308) (lf 6051225688587089690638) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1712209) (lf 129756331606096) (lf 1712209) (lf 1712209)) (lf 8523817025)) (node (node (lf 1712271) (lf 8265042170506912530496) (lf 1712271) (lf 1712271)) (node (lf 11879702697) (lf 96766955749396) (lf 11879702697) (lf 11879702697)) (lf 105785658228184424664186958) (lf 3391803)) (node (node (lf 10268876937) (lf 7674512142180183867400) (lf 10268876937) (lf 10268876937)) (node (lf 35738222026781) (lf 107763145932836) (lf 35738222026781) (lf 35738222026781)) (lf 57731273498665) (lf 3309935)) (node (node (lf 15101075615) (lf 8707502790911056789516) (lf 15101075615) (lf 15101075615)) (node (lf 1613893) (lf 129757942218856) (lf 1613893) (lf 1613893)) (lf 2056437) (lf 1080966175619760156))) (node (node (node (lf 13221798021) (lf 8265105209906579554348) (lf 13221798021) (lf 13221798021)) (node (lf 8560118009301034107016) (lf 103363622961166) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 64327672045637) (lf 130857453863016) (lf 64327672045637) (lf 64327672045637)) (lf 3326217)) (node (node (lf 14161240211) (lf 1144046259633373248) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675520925860) (lf 7674728321559367811092) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 123709958095056) (lf 3227975)) (node (node (lf 102265051635858) (lf 96766150443016) (lf 102265051635858) (lf 102265051635858)) (node (lf 68723570810909) (lf 108862657576996) (lf 68723570810909) (lf 68723570810909)) (lf 9150666052578913616040) (lf 3441023)) (node (node (lf 55528088969251) (lf 7305649320498383061004) (lf 55528088969251) (lf 55528088969251)) (node (lf 127008023044231) (lf 8560226095687728234544) (lf 127008023044231) (lf 127008023044231)) (lf 16980549813) (lf 9150539909450900865052))) (node (node (node (lf 13355901063) (lf 1080969475362652206) (lf 13355901063) (lf 13355901063)) (node (lf 1062946280693858444) (lf 7305757407988951777294) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 122609976533143) (lf 3408153)) (node (node (lf 117110136316053) (lf 1135039061855010902) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543129) (lf 8707908119275567382548) (lf 4362543129) (lf 4362543129)) (lf 128108474425541) (lf 3490135)) (node (node (lf 14832345243) (lf 8117414143935113560072) (lf 14832345243) (lf 14832345243)) (node (lf 1564735) (lf 122057602613296) (lf 1564735) (lf 1564735)) (lf 16980484325) (lf 7822176177757792567324)) (node (node (lf 125906229502117) (lf 7305757406889440149516) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595147973) (lf 122058407919676) (lf 128106595147973) (lf 128106595147973)) (lf 17114833147) (lf 9372062967922403770396))) (node (node (node (lf 1206980094170578948) (lf 1080973873811882036) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 131403384938639) (lf 122055320911886) (lf 131403384938639) (lf 131403384938639)) (lf 53332555767837) (lf 3457325)) (node (node (lf 14429659287) (lf 5239505895649074839560) (lf 14429659287) (lf 14429659287)) (node (lf 1414164371881811994) (lf 8117414153830718210074) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 1892455) (lf 3408231)) (node (node (lf 10551960982613777367054) (lf 120955406614536) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9371810785588751483038) (lf 130855037943876) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 131957436235950) (lf 7084333436405832597532)) (node (node (lf 15503515811) (lf 8707800028486463782924) (lf 15503515811) (lf 15503515811)) (node (lf 1810629) (lf 8191345268403510935620) (lf 1810629) (lf 1810629)) (lf 1139544861982818492) (lf 8265006128515753967656)))) (node (node (node (node (lf 2483101701) (lf 7084387488397454164012) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402149) (lf 8117261024846317568014) (lf 128104447402149) (lf 128104447402149)) (node (lf 184724396580942) (lf 8781641085360360095824) (lf 184724396580942) (lf 184724396580942)) (lf 8389402689)) (node (node (lf 1450121) (lf 9371846814931498893376) (lf 1450121) (lf 1450121)) (node (lf 1482805) (lf 1212436) (lf 1482805) (lf 1482805)) (lf 140202699579551) (lf 3277117)) (node (node (lf 1269787) (lf 8707529810309797806088) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 120957285662756) (lf 68723570860085) (lf 68723570860085)) (lf 57731139051561) (lf 3391859)) (node (node (lf 1581213) (lf 7674512144379207122956) (lf 1581213) (lf 1581213)) (node (lf 11953940559313576148996) (lf 107763951239216) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1859795) (lf 7822284264148849655836))) (node (node (node (lf 4764803079) (lf 9298167914032467279916) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416805) (lf 120955809267726) (lf 59926672416805) (lf 59926672416805)) (node (lf 134704470204565) (lf 8781695135152958406748) (lf 134704470204565) (lf 134704470204565)) (lf 3260685)) (node (node (lf 46731190509587) (lf 8412724213885960978504) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564857) (lf 8191246162823429537812) (lf 1564857) (lf 1564857)) (lf 126459139874978) (lf 3211601)) (node (node (lf 33537051025429) (lf 1114120) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115557187765) (lf 8781587017975575740452) (lf 106115557187765) (lf 106115557187765)) (lf 7449960547) (lf 8264843990133075312664)) (node (node (lf 88255274414894044227608580) (lf 103363488743436) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 126458200121478) (lf 129754184122416) (lf 126458200121478) (lf 126458200121478)) (lf 9298276040562678857908) (lf 9150593952646429409308))) (node (node (node (lf 9740205143286557491204) (lf 1080987067548958766) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941189316623) (lf 7674728318260832927758) (lf 26941189316623) (lf 26941189316623)) (lf 6376104027) (lf 3375389)) (node (node (lf 7822230220957885309074) (lf 1135039062526099552) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120639513) (lf 90170288537626) (lf 8120639513) (lf 8120639513)) (lf 134706081112293) (lf 3277149)) (node (node (lf 10537312397) (lf 107761266884616) (lf 10537312397) (lf 10537312397)) (node (lf 4228243487) (lf 107764756545596) (lf 4228243487) (lf 4228243487)) (lf 1957999) (lf 1080956280014962716)) (node (node (lf 8412490009117514285188) (lf 7674728317161321299980) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595131529) (lf 8560280145480326545468) (lf 128106595131529) (lf 128106595131529)) (lf 2072701) (lf 9297933719155262193694))) (node (node (node (lf 11610988677) (lf 1080989266974900276) (lf 11610988677) (lf 11610988677)) (node (lf 1071961176731410574) (lf 8560280120191559106574) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 12839492374438441861148) (lf 3522863)) (node (node (lf 14429708439) (lf 76974940848136) (lf 14429708439) (lf 14429708439)) (node (lf 105016045559963) (lf 8707745992987516633114) (lf 105016045559963) (lf 105016045559963)) (lf 61029808365639) (lf 3539303)) (node (node (lf 14966579355) (lf 130851011411976) (lf 14966579355) (lf 14966579355)) (node (lf 4362575921) (lf 120960238452816) (lf 4362575921) (lf 4362575921)) (lf 132507192107241) (lf 9150368772665060474908)) (node (node (lf 1384489) (lf 127552744914956) (lf 1384489) (lf 1384489)) (node (lf 1810573) (lf 8707863109667572662340) (lf 1810573) (lf 1810573)) (lf 14093884496544365527102) (lf 1080987067146305576))))) (node (node (node (node (node (lf 155655) (lf 1080990365681238056) (lf 155655) (lf 155655)) (node (lf 57727649128485) (lf 8560289126291302236172) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465167) (lf 127556637229126) (lf 5436465167) (lf 5436465167)) (lf 140204511707326)) (node (node (lf 9961593105864873598986) (lf 1080973874214535226) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 35737416622121) (lf 84672327663636) (lf 35737416622121) (lf 35737416622121)) (lf 1135030266232471708) (lf 3391797)) (node (node (lf 10330428896601853558792) (lf 7231763262812585050120) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 137451705696443) (lf 8781587012478017601562) (lf 137451705696443) (lf 137451705696443)) (lf 131407277777063) (lf 3195245)) (node (node (lf 14966841503) (lf 78074720927756) (lf 14966841503) (lf 14966841503)) (node (lf 12953559225) (lf 1818718) (lf 12953559225) (lf 12953559225)) (lf 1085498367919587536) (lf 1080962877084827676))) (node (node (node (lf 4630683653) (lf 9150449846254446313516) (lf 4630683653) (lf 4630683653)) (node (lf 101716168319113) (lf 7305649321597894688782) (lf 101716168319113) (lf 101716168319113)) (node (lf 5704933395) (lf 122060555403356) (lf 5704933395) (lf 5704933395)) (lf 3195139)) (node (node (lf 1812111379) (lf 1080987068756918336) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447573) (lf 7305703368091958116372) (lf 103916265447573) (lf 103916265447573)) (lf 139652943757470) (lf 3178821)) (node (node (lf 85232590957989897477251082) (lf 84671522357256) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738221977629) (lf 8781442902787499622436) (lf 35738221977629) (lf 35738221977629)) (lf 136904835915945) (lf 3449251)) (node (node (lf 1843393) (lf 6936669403027247153164) (lf 1843393) (lf 1843393)) (node (lf 1026937276696404100) (lf 7674737344151785357360) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7852433461) (lf 9298023790048298139676))) (node (node (node (lf 4765048839) (lf 1144046258291195948) (lf 4765048839) (lf 4765048839)) (node (lf 59926403915789) (lf 7231916388498450808846) (lf 59926403915789) (lf 59926403915789)) (lf 1098999269653250196) (lf 3244303)) (node (node (lf 83417800140907063963435012) (lf 1117024662405972040) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1368215) (lf 8707800032884510294036) (lf 1368215) (lf 1368215)) (lf 59930430971941) (lf 3277139)) (node (node (lf 33537050976269) (lf 7231916385199915925512) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100905971869) (lf 130852890460196) (lf 139100905971869) (lf 139100905971869)) (lf 1639370194860933164) (lf 1080959578281459736)) (node (node (lf 125906229436579) (lf 129751768203276) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729796874311) (lf 8560289146082511536176) (lf 57729796874311) (lf 57729796874311)) (lf 136905574121656) (lf 9150611967044938924060))) (node (node (node (lf 13490135177) (lf 8264979113515059462196) (lf 13490135177) (lf 13490135177)) (node (lf 61026049777679) (lf 108861181181966) (lf 61026049777679) (lf 61026049777679)) (lf 8255168603) (lf 3309861)) (node (node (lf 2080579607) (lf 1080990369707769956) (lf 2080579607) (lf 2080579607)) (node (lf 16711622837) (lf 1261594) (lf 16711622837) (lf 16711622837)) (lf 134706081079461) (lf 3318163)) (node (node (lf 8117414155484147122316) (lf 8191246156226359771144) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114341567) (lf 129754989428796) (lf 17114341567) (lf 17114341567)) (lf 13503584176538449985582) (lf 7084324429206577840156)) (node (node (lf 3154452519) (lf 8117459182130410602508) (lf 3154452519) (lf 3154452519)) (node (lf 876623) (lf 8560226106682844512324) (lf 876623) (lf 876623)) (lf 139105067180221) (lf 1080973872335487006)))) (node (node (node (node (lf 1335429) (lf 9372080988917983051816) (lf 1335429) (lf 1335429)) (node (lf 57728186064937) (lf 6936642382528994508814) (lf 57728186064937) (lf 57728186064937)) (node (lf 7449862223) (lf 120960238452816) (lf 7449862223) (lf 7449862223)) (lf 8523849825)) (node (node (lf 1171593) (lf 9371954898024021098554) (lf 1171593) (lf 1171593)) (node (lf 1369129474381430824) (lf 7231862348601457147924) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 53332690001951) (lf 3473719)) (node (node (lf 10268893333) (lf 8707502788712033533960) (lf 10268893333) (lf 10268893333)) (node (lf 1548349) (lf 8560280126788628873242) (lf 1548349) (lf 1548349)) (lf 1071983720075411622) (lf 3342701)) (node (node (lf 1302681) (lf 78074720927756) (lf 1302681) (lf 1302681)) (node (lf 565315) (lf 129757136912476) (lf 565315) (lf 565315)) (lf 1085497268139327664) (lf 7379535384781250838556))) (node (node (node (lf 13221568645) (lf 1080973873275011116) (lf 13221568645) (lf 13221568645)) (node (lf 8560118009301034123428) (lf 8707601871202370748430) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 117661972979858) (lf 127558247841886) (lf 117661972979858) (lf 117661972979858)) (lf 3178761)) (node (node (lf 14161191059) (lf 9298185939426093072448) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460773) (lf 7231970434992514236436) (lf 134702859460773) (lf 134702859460773)) (lf 6510338129) (lf 3342661)) (node (node (lf 837756402579759250) (lf 90169080578056) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723839311901) (lf 107763145932836) (lf 68723839311901) (lf 68723839311901)) (lf 9150666052579048063144) (lf 3416479)) (node (node (lf 11208532131) (lf 8191048000041778364428) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 114361021104176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16712114357) (lf 8265096193911231774748))) (node (node (node (lf 10134610055) (lf 6862999539014284247086) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577765) (lf 8560081961807954444302) (lf 130304007577765) (lf 130304007577765)) (lf 1540282755446259734) (lf 3227925)) (node (node (lf 117108525670547) (lf 9150593983432754987092) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825639449) (lf 129752305074196) (lf 3825639449) (lf 3825639449)) (lf 59930162274341) (lf 3408215)) (node (node (lf 10478164998020038606868) (lf 8707655911099364409352) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9298023808194401632412) (lf 114361021104176) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 16980517101) (lf 9150593950447406153752)) (node (node (lf 125906229469349) (lf 8560081960708442816524) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120437257) (lf 8117459208518689669180) (lf 44535120437257) (lf 44535120437257)) (lf 2056315) (lf 1135039057962696732))) (node (node (node (lf 122891) (lf 1080969475765305396) (lf 122891) (lf 122891)) (node (lf 131403519221927) (lf 8560226076996030562318) (lf 131403519221927) (lf 131403519221927)) (lf 68725987057755) (lf 3457321)) (node (node (lf 10268893331) (lf 1135043461646352504) (lf 10268893331) (lf 10268893331)) (node (lf 16711622825) (lf 8560081968405024210970) (lf 16711622825) (lf 16711622825)) (lf 9003074085041039229092) (lf 3457381)) (node (node (lf 52231030431759) (lf 8560226073697495678984) (lf 52231030431759) (lf 52231030431759)) (node (lf 12819226783) (lf 120959433146436) (lf 12819226783) (lf 12819226783)) (lf 140203907735727) (lf 1080958479038251036)) (node (node (lf 11745435815) (lf 8117504218126684389388) (lf 11745435815) (lf 11745435815)) (node (lf 1712325) (lf 127556503011396) (lf 1712325) (lf 1712325)) (lf 1139548161054703804) (lf 6862999535715749363752)))) (node (node (node (node (lf 89070240841860) (lf 1080962878158569516) (lf 89070240841860) (lf 89070240841860)) (node (lf 89464347826474012186542088) (lf 84671925010446) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1513262256791076936) (lf 8191345275000580702288) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8523620417)) (node (node (lf 1155209) (lf 1080973874617188416) (lf 1155209) (lf 1155209)) (node (lf 106114751766697) (lf 107762072190996) (lf 106114751766697) (lf 106114751766697)) (lf 105785658228184424664121374) (lf 3473723)) (node (node (lf 12416393365) (lf 81372987424776) (lf 12416393365) (lf 12416393365)) (node (lf 68723839311931) (lf 108862657576996) (lf 68723839311931) (lf 68723839311931)) (lf 66527500754985) (lf 3342703)) (node (node (lf 1286297) (lf 8781289767206029213708) (lf 1286297) (lf 1286297)) (node (lf 55531042054213) (lf 130857453863016) (lf 55531042054213) (lf 55531042054213)) (lf 2007267) (lf 9150422815860589019164))) (node (node (node (lf 1105927) (lf 9371909854331165917228) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 107761669537806) (lf 1417261) (lf 1417261)) (node (lf 51132995510293) (lf 130857722298476) (lf 51132995510293) (lf 51132995510293)) (lf 3178765)) (node (node (lf 945840594210685075) (lf 9298276011418640646208) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1098981675520925844) (lf 8560172037099036901396) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 6913040483) (lf 3162443)) (node (node (lf 102265185853586) (lf 103363220307976) (lf 102265185853586) (lf 102265185853586)) (node (lf 68723570745373) (lf 8707755005684329529380) (lf 68723570745373) (lf 68723570745373)) (lf 7449976939) (lf 3473791)) (node (node (lf 55528357404707) (lf 7674584201973245181964) (lf 55528357404707) (lf 55528357404707)) (node (lf 126458200129735) (lf 120958090969136) (lf 126458200129735) (lf 126458200129735)) (lf 16443547861) (lf 9298113862040845713436))) (node (node (node (lf 13356032135) (lf 8265042160611307880494) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877965025420) (lf 103363622961166) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 122060220809366) (lf 3522841)) (node (node (lf 117110136348821) (lf 1080989269927690336) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120705081) (lf 90170288537626) (lf 8120705081) (lf 8120705081)) (lf 128108474425509) (lf 3539287)) (node (node (lf 86322065875085) (lf 8560136001704948105224) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592287) (lf 127555160834096) (lf 4362592287) (lf 4362592287)) (lf 15906676909) (lf 8264898035527627112476)) (node (node (lf 125906229436549) (lf 103363488743436) (lf 125906229436549) (lf 125906229436549)) (node (lf 110514274869385) (lf 127555966140476) (lf 110514274869385) (lf 110514274869385)) (lf 16980598971) (lf 9372080982320913285148))) (node (node (node (lf 1206988890263601156) (lf 1080980470881746996) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 131404458745999) (lf 127552879132686) (lf 131404458745999) (lf 131404458745999)) (lf 68725718556701) (lf 3440943)) (node (node (lf 10671546515) (lf 76974940848136) (lf 10671546515) (lf 10671546515)) (node (lf 1414197357364871227) (lf 8560136011600552755226) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 57731273482311) (lf 3424615)) (node (node (lf 10671579287) (lf 122054918258696) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 1622086) (lf 1581121) (lf 1581121)) (lf 139654084812974) (lf 7379481341585722294300)) (node (node (lf 15503581351) (lf 8781587004781436207116) (lf 15503581351) (lf 15503581351)) (node (lf 1941701) (lf 8560280149878373056580) (lf 1941701) (lf 1941701)) (lf 2089087) (lf 9150449844055423057960)))) (node (node (node (node (lf 4630585349) (lf 1080966176693501996) (lf 4630585349) (lf 4630585349)) (node (lf 128104984289447) (lf 8559982882616152113166) (lf 128104984289447) (lf 128104984289447)) (node (lf 184724396580936) (lf 8560289163674697580624) (lf 184724396580936) (lf 184724396580936)) (lf 8120967233)) (node (node (lf 1712265) (lf 8265096213702441074752) (lf 1712265) (lf 1712265)) (node (lf 11363464596172608667668) (lf 120956211920916) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 139653010940118) (lf 3309885)) (node (node (lf 17044376608787) (lf 84671522357256) (lf 17044376608787) (lf 17044376608787)) (node (lf 33539064438813) (lf 129753378816036) (lf 33539064438813) (lf 33539064438813)) (lf 66527500509225) (lf 3424627)) (node (node (lf 1843357) (lf 81373255860236) (lf 1843357) (lf 1843357)) (node (lf 11953940565910645915652) (lf 8117450194722365145136) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 137455329886418) (lf 8265006121918684200988))) (node (node (node (lf 1543626759) (lf 9371954890327439704108) (lf 1543626759) (lf 1543626759)) (node (lf 33538393350157) (lf 122055320911886) (lf 33538393350157) (lf 33538393350157)) (lf 1098999269653364932) (lf 3293453)) (node (node (lf 29139004497941) (lf 1080987069293789256) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515687) (lf 8707754996888236507156) (lf 1515687) (lf 1515687)) (lf 1876069) (lf 3244369)) (node (node (lf 51129237069845) (lf 120955406614536) (lf 51129237069845) (lf 51129237069845)) (node (lf 139101174472891) (lf 120957285662756) (lf 139101174472891) (lf 139101174472891)) (lf 8255299691) (lf 1080949682676662296)) (node (node (lf 95119098552483) (lf 107761535320076) (lf 95119098552483) (lf 95119098552483)) (node (lf 1646665) (lf 130853695766576) (lf 1646665) (lf 1646665)) (lf 2039929) (lf 9298167905236374257692))) (node (node (node (lf 9740205152082650513412) (lf 9150593962542034059310) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026184060967) (lf 107761669537806) (lf 61026184060967) (lf 61026184060967)) (lf 6241869907) (lf 3408159)) (node (node (lf 7822230218758660702340) (lf 1144046261780856928) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 94300641436780481642561560) (lf 96767358402586) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 130307766132901) (lf 3293533)) (node (node (lf 12684861589) (lf 8117450172732132589576) (lf 12684861589) (lf 12684861589)) (node (lf 8523341871) (lf 108864268189756) (lf 8523341871) (lf 8523341871)) (lf 61030076833839) (lf 9150341751067296202780)) (node (node (lf 8412526037914533249156) (lf 107761535320076) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8560226109437932765320) (lf 8707863105269526151228) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8389501021) (lf 9371720695450234617886))) (node (node (node (lf 1171471) (lf 1135039059573309492) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 8707854072781503954958) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 12839492372788973043740) (lf 3178801)) (node (node (lf 14429642887) (lf 8559919828922833928200) (lf 14429642887) (lf 14429642887)) (node (lf 138001528627387) (lf 8117504225823265783834) (lf 138001528627387) (lf 138001528627387)) (lf 13208364209916567371814) (lf 3228009)) (node (node (lf 10671546511) (lf 8191345235418162102280) (lf 10671546511) (lf 10671546511)) (node (lf 4362543153) (lf 122059750096976) (lf 4362543153) (lf 4362543153)) (lf 132507192107185) (lf 9297942725255005323292)) (node (node (lf 22542605918217) (lf 129751768203276) (lf 22542605918217) (lf 22542605918217)) (node (lf 1941645) (lf 8707908145663846449220) (lf 1941645) (lf 1941645)) (lf 140204578824415) (lf 9150593959243499175976))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1117024660258488360) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 6051198666989325418510) (lf 31338833158153) (lf 31338833158153)) (node (lf 6375989319) (lf 129755660517446) (lf 6375989319) (lf 6375989319)) (lf 140204511576254)) (node (node (lf 11745353871) (lf 8265105217603160948794) (lf 11745353871) (lf 11745353871)) (node (lf 35737416605737) (lf 8117261028144852451348) (lf 35737416605737) (lf 35737416605737)) (lf 1826911) (lf 3359031)) (node (node (lf 1261038683667218452) (lf 78074452492296) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1126004373065261210) (lf 127553684439066) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 131407143526599) (lf 3244397)) (node (node (lf 8191210140077751713934) (lf 6493893502061884063756) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559217) (lf 1900648) (lf 12953559217) (lf 12953559217)) (lf 8892402629997261095088) (lf 9150395794262824747036))) (node (node (node (lf 4630814725) (lf 9298023798844391161900) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160357) (lf 7674584203072756809742) (lf 128105521160357) (lf 128105521160357)) (node (lf 102157552558725185994768402) (lf 127558113624156) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3252619)) (node (node (lf 10109185061857406386195) (lf 9150593972437638709312) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 101716973625493) (lf 96766955749396) (lf 101716973625493) (lf 101716973625493)) (lf 1843297) (lf 3195205)) (node (node (lf 85232590957988797898440714) (lf 8191047997842755108872) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723839311925) (lf 103365099356196) (lf 68723839311925) (lf 68723839311925)) (lf 128108608430249) (lf 3473785)) (node (node (lf 1008911880251736216) (lf 7674539165976971395084) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1630279) (lf 108863462883376) (lf 1630279) (lf 1630279)) (lf 16980582645) (lf 9371810766343270563868))) (node (node (node (lf 10134560903) (lf 9298276000423524368428) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723149) (lf 7305703364793423233038) (lf 59927477723149) (lf 59927477723149)) (lf 1761367) (lf 3260687)) (node (node (lf 83418980840616371454885892) (lf 1135039060915486792) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 104465954029718) (lf 8781587009179482718228) (lf 104465954029718) (lf 104465954029718)) (lf 64328477483077) (lf 3391829)) (node (node (lf 51129237020685) (lf 96766150443016) (lf 51129237020685) (lf 51129237020685)) (node (lf 7084401006900703232156) (lf 103365904662576) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1639378441399517228) (lf 1080969473886257176)) (node (node (lf 99517413531813) (lf 7305703363693911605260) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453641) (lf 107764756545596) (lf 44535120453641) (lf 44535120453641)) (lf 16712106168) (lf 1080990364875931676))) (node (node (node (lf 13490266249) (lf 1080966177230372916) (lf 13490266249) (lf 13490266249)) (node (lf 61027123585039) (lf 8191246159524894654478) (lf 61027123585039) (lf 61027123585039)) (lf 6376087579) (lf 3375401)) (node (node (lf 5838675991) (lf 1117024664285020260) (lf 5838675991) (lf 5838675991)) (node (lf 12953526441) (lf 120956614574106) (lf 12953526441) (lf 12953526441)) (lf 130307497435301) (lf 3514795)) (node (node (lf 1302559) (lf 8781541966586139164680) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 130854501072956) (lf 12819325103) (lf 12819325103)) (lf 13503584176538181550126) (lf 7379472334386467536924)) (node (node (lf 6912548903) (lf 8560181039900245147660) (lf 6912548903) (lf 6912548903)) (node (lf 647179) (lf 8707800059272789360708) (lf 647179) (lf 647179)) (lf 139104664527037) (lf 1080987066475216926)))) (node (node (node (node (lf 1204359) (lf 6862999537914772619308) (lf 1204359) (lf 1204359)) (node (lf 57727649128457) (lf 81373390077966) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989263) (lf 122059750096976) (lf 6375989263) (lf 6375989263)) (lf 8523849793)) (node (node (lf 11879440521) (lf 1080989267377553466) (lf 11879440521) (lf 11879440521)) (node (lf 1369129474381414440) (lf 7674584206371291693076) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 69825498701855) (lf 3522871)) (node (node (lf 84122774184073) (lf 81372987424776) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738222026805) (lf 8707908122574102265882) (lf 35738222026805) (lf 35738222026805)) (lf 1908841) (lf 3211631)) (node (node (lf 1581215) (lf 8117206980551277395980) (lf 1581215) (lf 1581215)) (node (lf 581699) (lf 130856648556636) (lf 581699) (lf 581699)) (lf 811091) (lf 7822257242551085383708))) (node (node (node (lf 11074117765) (lf 8265096202707324796972) (lf 11074117765) (lf 11074117765)) (node (lf 8560081976655523119240) (lf 8781388847497343172622) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1744981) (lf 130856782774366) (lf 1744981) (lf 1744981)) (lf 3211529)) (node (node (lf 10403111059) (lf 1117024661869101120) (lf 10403111059) (lf 10403111059)) (node (lf 134702322458773) (lf 8117414150532183326740) (lf 134702322458773) (lf 134702322458773)) (lf 6510321745) (lf 3162439)) (node (node (lf 86871888846994) (lf 8117306057544056471560) (lf 86871888846994) (lf 86871888846994)) (node (lf 33538661785629) (lf 8191237164420267802660) (lf 33538661785629) (lf 33538661785629)) (lf 8855486620552901755048) (lf 3383707)) (node (node (lf 15235063971) (lf 8559982881516640485388) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 8117504237917893689392) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16980549861) (lf 8412670146501176623132))) (node (node (node (lf 11208351879) (lf 9297969756748374245422) (lf 11208351879) (lf 11208351879)) (node (lf 103915460010125) (lf 8707655914397899292686) (lf 103915460010125) (lf 103915460010125)) (lf 122609976631495) (lf 3277077)) (node (node (lf 117110136283283) (lf 9298167936022699835476) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120639541) (lf 130851816718356) (lf 8120639541) (lf 8120639541)) (lf 107598678076773038304280612) (lf 3424599)) (node (node (lf 10537361557) (lf 7231970428395444469768) (lf 10537361557) (lf 10537361557)) (node (lf 9298010295745849426076) (lf 1441840) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 139104396091565) (lf 1135039057694261272)) (node (node (lf 125905424130181) (lf 8781442889593360089100) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729259970569) (lf 114361826410556) (lf 57729259970569) (lf 57729259970569)) (lf 8389615707) (lf 1144046257217454108))) (node (node (node (lf 221195) (lf 9298023803242437673012) (lf 221195) (lf 221195)) (node (lf 131404458762415) (lf 8707800029585975410702) (lf 131404458762415) (lf 131404458762415)) (lf 51133398294557) (lf 3375405)) (node (node (lf 10671562903) (lf 1144050660901109880) (lf 10671562903) (lf 10671562903)) (node (lf 16711622809) (lf 8707655920994969059354) (lf 16711622809) (lf 16711622809)) (lf 8707908163813707907236) (lf 3539301)) (node (node (lf 10551816850382935736334) (lf 8707800026287440527368) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114325167) (lf 127556503011396) (lf 17114325167) (lf 17114325167)) (lf 140203773452463) (lf 9150359765465805717532)) (node (node (lf 11342766215) (lf 8191291194421656813580) (lf 11342766215) (lf 11342766215)) (node (lf 1810641) (lf 129755526299716) (lf 1810641) (lf 1810641)) (lf 1139548161054572732) (lf 8264952085320225423400)))) (node (node (node (node (lf 872488965) (lf 9297969755648862617644) (lf 872488965) (lf 872488965)) (node (lf 97318121824421) (lf 6493947546356924235790) (lf 97318121824421) (lf 97318121824421)) (node (lf 1513262256791076936) (lf 8560280156475442823248) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8389599329)) (node (node (lf 1450125) (lf 9150485886046581620800) (lf 1450125) (lf 1450125)) (node (lf 132504104607913) (lf 108861583835156) (lf 132504104607913) (lf 132504104607913)) (lf 105785658228184424395685918) (lf 3506491)) (node (node (lf 101715094446217) (lf 8117233999950018412552) (lf 101715094446217) (lf 101715094446217)) (node (lf 33539064504365) (lf 114360215797796) (lf 33539064504365) (lf 33539064504365)) (lf 66527500738633) (lf 3482023)) (node (node (lf 12953297049) (lf 5682263784414951669772) (lf 12953297049) (lf 12953297049)) (node (lf 11953940565910847266882) (lf 130857722298476) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 2007251) (lf 9297996768450533867548))) (node (node (node (lf 1006706695) (lf 1080987067414741036) (lf 1006706695) (lf 1006706695)) (node (lf 33538393350181) (lf 114358739402766) (lf 33538393350181) (lf 33538393350181)) (node (lf 12544308438262509879316) (lf 8560289170271767347292) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3195149)) (node (node (lf 1220629) (lf 9372062987713613070400) (lf 1220629) (lf 1220629)) (node (lf 466967) (lf 8707745989688981749780) (lf 466967) (lf 466967)) (lf 6778806307) (lf 3195211)) (node (node (lf 1286173) (lf 107761266884616) (lf 1286173) (lf 1286173)) (node (lf 95509714830349899919687724) (lf 8117504231320823922724) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 7315742819) (lf 3309953)) (node (node (lf 55528357437477) (lf 90169349013516) (lf 55528357437477) (lf 55528357437477)) (node (lf 117661167575174) (lf 122057602613296) (lf 117661167575174) (lf 117661167575174)) (lf 16443547829) (lf 1080981568782778396))) (node (node (node (lf 1122313) (lf 9150485876150976970798) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488437388) (lf 8117414147233648443406) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 118211594469526) (lf 3162395)) (node (node (lf 6641530511650192507012) (lf 9150612004428334268512) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825541145) (lf 6936714446720102334490) (lf 3825541145) (lf 3825541145)) (lf 130307497681061) (lf 3178845)) (node (node (lf 103914386186389) (lf 8707709954294892953608) (lf 103914386186389) (lf 103914386186389)) (node (lf 4228341807) (lf 129754184122416) (lf 4228341807) (lf 4228341807)) (lf 16980484269) (lf 8412471988117571960860)) (node (node (lf 6641602578041397330052) (lf 8117414146134136815628) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128107132035271) (lf 129754989428796) (lf 128107132035271) (lf 128107132035271)) (lf 17114816699) (lf 7895981169550786134046))) (node (node (node (lf 1206988891270258698) (lf 9150593965840568942644) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 855780697969049742) (lf 129751902421006) (lf 855780697969049742) (lf 855780697969049742)) (lf 12839492374438441861204) (lf 3457327)) (node (node (lf 14429642899) (lf 6936606350433440595976) (lf 14429642899) (lf 14429642899)) (node (lf 11585104751533025091610) (lf 8707709964190497603610) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 61029942616135) (lf 3457383)) (node (node (lf 10671579279) (lf 127552476479496) (lf 10671579279) (lf 10671579279)) (node (lf 35738356260913) (lf 120959567364166) (lf 35738356260913) (lf 35738356260913)) (lf 1144046262788341934) (lf 8264925057125391384604)) (node (node (lf 15503515783) (lf 120955675049996) (lf 15503515783) (lf 15503515783)) (node (lf 1613965) (lf 8707854102468317904964) (lf 1613965) (lf 1613965)) (lf 8523735135) (lf 9371810772940340330536)))) (node (node (node (node (lf 1409392645) (lf 9297996777246626889772) (lf 1409392645) (lf 1409392645)) (node (lf 101716705222821) (lf 8781343811501069385742) (lf 101716705222821) (lf 101716705222821)) (node (lf 1843409) (lf 8781650092559614853200) (lf 1843409) (lf 1843409)) (lf 1729451534465302592)) (node (node (lf 1712305) (lf 1080980471687053376) (lf 1712305) (lf 1712305)) (node (lf 11363716799950966136868) (lf 129752305074196) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 123160269340830) (lf 3350935)) (node (node (lf 32437673631771) (lf 7231817306008113594376) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570860077) (lf 7305703376888051138596) (lf 68723570860077) (lf 68723570860077)) (lf 13282196222757368004648) (lf 3473779)) (node (node (lf 1581209) (lf 8117234002149041668108) (lf 1581209) (lf 1581209)) (node (lf 14295834821) (lf 8191237171017337569328) (lf 14295834821) (lf 14295834821)) (lf 8121131093) (lf 8412580074508629049372))) (node (node (node (lf 2617368583) (lf 1080989266438029356) (lf 2617368583) (lf 2617368583)) (node (lf 59927477755949) (lf 127552879132686) (lf 59927477755949) (lf 59927477755949)) (lf 990909030104334484) (lf 3326221)) (node (node (lf 46731190542357) (lf 9298167929425630068808) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515671) (lf 114359142055956) (lf 1515671) (lf 1515671)) (lf 57731139264581) (lf 3260753)) (node (node (lf 33537051025421) (lf 122054918258696) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021045) (lf 122056797306916) (lf 139100906021045) (lf 139100906021045)) (lf 13355992209000642732130) (lf 1080956279746527256)) (node (node (lf 99517145063587) (lf 114358605185036) (lf 99517145063587) (lf 99517145063587)) (node (lf 44535120453701) (lf 8191345257408394657840) (lf 44535120453701) (lf 44535120453701)) (lf 1693419988130267192) (lf 9371954881531346681884))) (node (node (node (lf 9740205152083657170950) (lf 9298167915131978907694) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 34637904994319) (lf 8117450176030667472910) (lf 34637904994319) (lf 34637904994319)) (lf 8255152219) (lf 3440927)) (node (node (lf 7822230220957683957892) (lf 9298276029010826690656) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 103364428267546) (lf 12953526453) (lf 12953526453)) (lf 134705812644037) (lf 3342685)) (node (node (lf 14832345237) (lf 8560172030501967134728) (lf 14832345237) (lf 14832345237)) (node (lf 8523341855) (lf 1540156) (lf 8523341855) (lf 8523341855)) (lf 69826438324271) (lf 9297915703657241051164)) (node (node (lf 8412526040113556504708) (lf 8560172032700990390284) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044949476249731208) (lf 114362363281476) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 8389500989) (lf 1080959578684112926))) (node (node (node (lf 9961448981879698046982) (lf 8265006138411358617658) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1450033) (lf 8707908115977032499214) (lf 1450033) (lf 1450033)) (lf 12839492374438441811996) (lf 3211569)) (node (node (lf 7895918115861830975622) (lf 6051171642093026263048) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 138001394393243) (lf 8191291202118238208026) (lf 138001394393243) (lf 138001394393243)) (lf 13208337187768711561254) (lf 3309929)) (node (node (lf 14966579351) (lf 8560280116893024223240) (lf 14966579351) (lf 14966579351)) (node (lf 11806208975238779568176) (lf 127557308317776) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 132507192074449) (lf 6862999529118679597084)) (node (node (lf 26940786663433) (lf 130851279847436) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465223) (lf 114362497499206) (lf 5436465223) (lf 5436465223)) (lf 140204578824383) (lf 9298167911833444024360))))))
set_option maxRecDepth 524288 in
private def p20684 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x102c204804d0c7e29e413f809d02be264c486823d06f6193453f857f024a0fbc2f88a7d0bc21f320afcb750c7e102c11f815f13091a0e3418a01028626b2341c13f02962c2a340c17719c9195e2f185468c9b005c107807518ca0a3a31fc09300990f9e40587ff0c2220321f0cad3086a2ff21bccc6505150dde12a8842824b066c67c40c585d21722026cb7507fe2f3c5ba840b07fe29ac045804c80b31c9437a404d96ea101c1ff804d03062df2026cb7500b2101c1ff808d024a04dc062804d11f204fc0a2892319ca244a062c137018a27b40a18149134e33944cd40c5826e04fc0a2814b1a0d01361bd8137009a27bc09f814515fe3394561404d818a12c467a804c818b04dc4f9813f028a2c0c6728ac4809b03141f285df0a8e33a4386804d0d3e1a0a026c137018a09fc145828f04b207ec1018089136a003c0048011009e013409782c7134e095409d81d7054e266a092c08d16ea0ffc062812511f225bc0afc3e707ca177c668412596ea0dec0af83ff018a09fc1f38125183227cc03b863d0dca1a0434e828b051e09640fd820301122ce400480110bc2339a092cb7506f604920afc3ff018a09fc1f383e1024a27cc00b80770c7a18fc372869f0d021ab4145828f04b207ec10180891672002400883f317ce0f0c1cd84bd0d8d04961ff80c504fe0f942ef8ce90a8e1c14384872b0e2219fc34d828b051e09640fd8203011233ac4da40c5847e2e0202cc409080e0ffc4fa8c1f0306016409b813f028a340a02cc3e507fe1024611823f13ea101c60f8183011a25c400b80750c7a1b943858545097a18e4391864d0c6e1cac31786350e52195c3408ce907ce334c60d827f00b20a2c147825903f6080c0448cfb1675028e214859c80b3101c20483ff183e12c401d840b07ce0f8c1ba8379062a0ddc19380a3024a049c0ff80a500b22b1c080815f034d028e5828153025e069c68180a30202031238dc71b0b21341e57e8ce51581341600881da8cc31b9c3304d03960a33945634d018046130c3134cff8bfa167267ec4790db21aea030c7050e561aea02fc0610002017a367c7250d9d33de1e88cf699f7002400886c784aa076a329c6530d8d33e612a882299ef083c02e4cf58c021282679c36919e31754182429b895611ea0ddc29b037533be11f823d13d133b634f863e8db31cac36c468b8d160ae2675c0090022339a674c01719c1339e19c829b04aa075a672c0ab025d338e00b807499c30f9466a4cdf8aa215341a845c18b82167263bc61b051505ce00b805c824b049409380e918ee05ca66ec02d00d1336e02583d5077133661028c6a99af140c2b84cd5999e01d2669c5e3048e052c668c547188201da667cc410a8d33360be808898d3005c1078c689997140c1e983b899931b943404ca38046328a663c1f1077105f60be8181058d33160f38c3c99871b943854cc180660e9265fc0f708a932161b58c84997b0bb411842e385c60ad265dc05b0c831904394862c830f0afc15d818699731a9c35d4cb7804632d603a8cb3882e32c631f869f0d8532be1b48302995b0b942e346318e4618c2655c72b0e0932a61778c50994f119c0b48122994b328403a46a78e561a9a651c0730732328631f869f0d59191635987230c89327e37087290d711a861b6827686ff1a841bf44d189a2167264ec2ed190132660728c9899370dbc2b9429785ce0d9414b838a989b084c15c8c4d0ccd32660b88c77857231dc32f4c9782962ac24d5c149135532562e986028e4f0d0c16f866d8b660ad22d7c5af0bdd16fe2df866d0e2e1c9a649c2df056932465418141155d323e2d985ee991b16cc2e985ee99170d8418146d18da21bde38b86f68b8b16b417285c48ca71cb432947198ca2041a315c62b0e321642644c27b0ca1321e32986858e5a1a12642c5d70c0d1a1e3158687057119ae392866a9907041c15c8c4d0ca132062d385c498ff174c2ce4c7d81fe0b1a63dc5d70b3926e65888b57048a26e2477c247168d1bc6378872f0ca11b2e0db821284f71cbc365427984f20b0413d48ed835a07e2327c7110c9d17ce0bc8175058d17c62f985930be11fde2ea83088b2b03cc214845489e3164c2cc844089df13bc2ca84f08feb1fdc3f986110fe922be45788ed0c1e23ba37fc3650c0d0bae17582308c5318a437f47078e0e1aa639186a898f30b9c11882c1071531de392868a888b0bb42e5443f887e165c2224c758b26166421e47358e6a19de38b8676846703d40f8422f845e0af41194c7385da1722638c2ef0b9531be17785c88b5316a42e1449b81f6126c1b88c6d88aa16643034c6b804208e4634c07518cf0a24632c6370e5619fa1e4c3c918a5318e1c684c3003a0e6a313c0750c72189c354839a98c318ec62fc7110db531761c684cd004e0e6a62dc01b04120172332c6e50cc931660208c5784c6313a03ac06b00e9315601382030786314e01d805c98a3169c2e34c4f80da020a366c4490b221b34396871a8d5f1ca43574c4d8e5e1a1a625c0410105312631a8c478e521902088c111058d3116394865698871964395864298831c2c372863c987f108c22441f183e20b1a179c31105e523ae0e081cf0029149e4758513100d142e0f885270762142a14fc2c903720c8c14f422b81e6115210ec22b043a0b1a61ec4b509f907260de81c90029) (ReplayFast.packedGroup 6 0x1ca6c0c03b06ad35fe65c83989afb05046bdc02300e5150e1c68023086a051c03986350c7218ec32586a918be150c1ce46038c12180c15d85930b8d35e6004801103bd35de1ec804b0e1135d61df84168a8b008426285449ae703040834d71880235be20a8c9f092535b61f28d6b8d7a10626b4c40508321b0c6274d678ba6181a14dc45b053535960108d63848a01d26b0c4030831357e36189709abb12a420a4d5b80761b246acc6910dc91ade25784148b1f1abc318845e80b3016436784fd0b1e112222fc03b08b6117a1b4c36919c919a610984cf0d6e19a24cac43b1329355e6a88416960b2c14316469b829e1a6a0d4c1a9000d355658286b88d8719243614d538c961ae268cc01b1a321b9c6a8c6330d85350e6a183aa9a9f33c409a46918d221af26a6ccb100e515162a28c41988201d26a5ccb100e9352623083ea9a8f060c2504d45803e01d26a1c513079119f6623867c9a83003c0344d3f8c66017269ec6a7073534ee01384cd073934e6020840b0101117e22f845d003a0f0c1ab805b01ce0e641cd8357075610cc25a86cc9a6f098c0424cf3826633cc0974c578822315a302c5d706d618121b4c3690265306e0128c1a888310a42204d35899a34ce29a85449a6310343254d2f9a1201e2696c27304ea0b1a695c42b08ad34a631786370e5d349e056844f085934960e280148e6f06b416346c988121cda2c8c6c90b21348e00881dc9a43043c1634d1f80aa0b1a68ec3690609346e0408c4900e5346610483c89a2f00dc02d4d159a1201ca689c4ab08ed3446281852e924732844914d0f847201d2656c5ad1959341e68389709a1b035c2dc80d88753102427b83a89a17008c11c84c900ea3426650839a9a0f190c31b8074875f029409c83ae9a07075c0ed84e5056934061d5825909e615ca0ddc42f072a06ec06d4ceb881e1c8a395c57b0e5514060d785010975318e00981da81c308e41018c63044d036e070800b01b533a667186c702e5339e11a807497fb005c1048bfd0e2605ca668c1770111332e25a81e709fa1684653c6f30d6e133a651c03103b6004c06c4c6584723154631c6c719c531360a384350dd9312e353863117cf2f9c6714c238782307e264839a983710d41cc46e185c20ad226dc1890111134626d84d08cc7133c37086628def1bdc15c4a1f8822287a088c1190221306622980fe97fb13241e7839a97cf008c1e18227036e0e6a59dc5b10bdd2c2e052813d024503e607a80f900292c166238080960732ac57fc5dd0a912b4e26081aa8a87150c23e43b58a060ed2563c5dd0a8d2b16389839a943f00dc62b4a118d8a1bca4fac14f19c926b60d68014932b10e42ce4993828e007c03c471f829e1c7a4c7c16b0d1d248e21a839c91f300c4491480d88c20294093473789ee0eaa34cc69905e91cbe00b80728e5b05fc163472b8a0615ca394c03701011c961208ce2822b043408a82c68e4700dc627472180a2022238fc0ab01b11c7603a8001189d06ae0d582b88e37175c1b583048e2f098c4b8400582d20ebc00280808e23004c06b470b8a6a098c2b247098a060ee2380c05119951bf601b8635188e313a37ac01711f11bb60358ca28dd70ffc40646e787fe1c2a372c3ff0e111a8e11f86f48d3f0e346804627871a189a1d7c06f194d0e661c68398873b0e341ce4397871a0e5a1cdc38d07350eb61c783ae824f01bc09343a9871e0ea21d5c38f0759048e0378122810b01b4042407f80da01fa040c06d01010d5e1c783aa85e70d5c179407380d601ca03bc06b00ed01e603580788d03053c34046998d461a6233dc6a30cf5195635186548d131c94344468b8e4a1a2a324c69f0c910fae39583ea800f1cac00346d38dce1b4a364c6e70d9106ae38b81aa8dc31c5c37646738e2e19ca362c72d0e351ade39686ea8d271cb434940a78e5e029a16ec6e505b91ad637287368d3b1b9434e44278e22109a359c7230df91a4639186b28c971ca432546238e52188a346c7290dc1164639085908d131c742c846638e3e164229fc7010a7d109e362842687d71adc1f5464b8d6a0faa16ec69105b90ae634682b88c4b1a2415c41ab8cc606aa053c64b014d001e31280068c47188c0034971881601b4625496f885632fa2d1c3cf18c50a7e2d1829e8dc71c4437141f98a1207e2491c2c7022a0a9c06b47138d4e18ba26fc6e50e25134e26984df0b391ac62fb856481070104036838f0c5e190c358805b00ba020404183ab01ce0d6c0f288f88c4f008c12284cd0c4d01260238048901b01ac406404980920b1a489c5350ac923e60b9805b05ae3132479c4b1093d1c1e383854490170efc011880b0831203600b880c8c671a7c319480d8e12202e35d863700e51c2e1e284188e130f1c20c47058bc611ea113c03b02e5078611382c683b3078400681d88d1f0ae4351868e8cb31dc40cd88268c7f1cac32c4125824a2dd4205863f14a91bd612089ba8db7083c02f46c78c5e18de3958636880f09045b2412596ea18fc0928407081629ca092c04d01322dd420584090c7e0494363804d07ca02741f785f10db608fc2ef85470e0a1cac33f86f50afe0dec1478709029623cc10789908e13263c67489088deb09fc1bb46db9326052c53e46c7826e265409f8145143e284434dc17b19c9057e36d87110d550496026809916ea)) (q (ReplayFast.packedGroup 6 0x3a462f485589943328460d4e8f80463a366a584189d1710246c04e8987fe00ec6a14e8798220f3c4b44e858b0637b223fc21f1ce103d623d847f07c60e5420b40ef81ea03bc6cf4713879a00c40ec81df03f6004c6cf80df020210bc02f87131bf13a0e1df84189d030f2c20c4e7f877e369a73dc0ab02ae39ea73ec0ab1cf700c415580de9cf318dc73bc6bb0ce539d66c480729ce70f7c1dc4e7185460762159c5b7056539be1a48151061539b635e8d5c81f703ec1634e6b8992398a733c6230c591ac620686b09c0f008c1df8e671b4d36ee15581d88abf0f942af40f381ee03ca6c7c2471c0d1c76202871c85e70c4417943139b760c4a078c3cd01e1356e1e88d5a8a8b09142a24cd380d6334a6c2c40b1b1d223e1e2888e958b0c3456248ef848223ba626c0291b09308e0138c229833014c60c4427871a31321c8c391084d384e0148e129c2b00ac70a4d938816364a700c5131c01203609e880c998b144c66247078e0e0e6a721c3431c8539a620c8e6799720e6a732c069195214ca731c3cb0736398665c8d609a0b0f2c6b0455f88b612a42af8673193e1252079c0f308a2341272fc11501ad1c7e01481130e3d326e64d85709c3300c470c49238046248c6c14e5d895e106a660c4e31981396e1c686ec82b305646724db9807636e272cc3ff078e37ca69ac23b1a6904b60a882fb02f204b26cbc17b02a204ba62cc45b1b2d1916020840b0c8a3162650cca113250bbe17785c69caf386c1634e5584b21c8a729c6a50d5a311c3198d868deb0d6c0f280e50de935762008d5c8d3f090434f4d3f879e083c69f85a29ca3006c1018e0a9c9f16ac2e146bf88f2100462f86be9c9b08241e8801b1c49392e60d81069b1f0f0c6c74e49881e020269fcd3f0d5934c622d8d3089030f14364439f89020e7c21f44eb80aa26b2221c3a309d60fe42214685891a37aa069c5b901a60b8a19ec33d0fed0dfe342837e9c8f066c1a74e4586ce0a62721c2df0b660aca628c2e918a139062d385c29c7f0d9c2ba4d638046358c6508d3a9c7b09145c44d29802e00dc694805c9c772d3c71cc23d16bd38de1e58bb89c6b027c5a74e339b562de2718c36307151c261eb870885cb0b9415a4d0188163402717c68b0cea09a2716c13915c926a609e89a88c8b19143644e2b894e12826afcd5f0dcd0b4614482d1051538a611e814b00ed343e0108d0e9c4712bc7064dbd881e36f233ec67d0511382e01d83c71c461b926a9c0510d82382c26f83e90ac110566a984149a0b343421e80d8801300246824e2780960ee2712c405006e1064711cd5100b9388620c8d5102e5387e1e386e51aa2089a70ec26318ce01da70dc0af02ea04ba158c2e10561386615581d69c2f01443844e15843206b40eb4e138152043c06e4e1198c201da707c4e509ae1672706cd891b05382e36086b909be1a3424a849302ce111c04483bb04b213cc2b3469583220222339c4a90802106a179c28305e6092433986949c1300b41d24e078bc614d46674e058806380e60d8cb90d6d38060f384fe9bff004c0d688f889ff12d427f4d43803a1aec35c86bd0d4e1abc3188d43073537f6201841a8cc714d429e86629bf70f2c3fc8dae9a03010462386af1a02313a6fcc01d079a0e626fbc0230731284625a84c30a72284461e4df5806e361c0db817297fb0f3c01b8bfc9be700ec1d54df1848201d26f7c24119c137b626e85589ae70b346b94deb81d630fa6f4c0171bb9347e0298d1e9bcf32c46d34de5800a18d26f1ca1f186937861e68037080a18d431c8c470c62313c040805d1b72377e072835b03ca0b5c6414ddd806e10146abcd5700b5376e361841a9bb300ec1e1805a9baf10241ab4dd58026003406e45bf8b7e084a21bc423086d374e18281328d7f1afc20b4ce78c6e339a659ccb300e5373e6098dcf17dd374602883b69b9f0f344bc4dcd8f321e6c1ca879e9b970f3420b4dc98012348a6e3c3bd083134760998d1d025d371601880dd1b87004c0ee4dc18816363a6dfc405082d36f60b487289b770ca4197831d10c5203e40783130ec20c3c3b24313901e0c4c18c8810960b00dc582805c9037140c2b9827700a211541dd480f8ec6203c192881a958b08f44778b56903f2b144138817061e207a562cac510360c6c4084ac5862a0c9c40740f1803a2b146dc40ed81e203b400a4db9879a007402d4db7804601d26dac405189d32ee20280371976313a6d9c6b9083500166228c47081e00126d8c6370d7610626d7c4c307960e6a68ac0231a2936b607b801480ff00dc03f407b80f6095c01580a0810b10140424dab880a10623fcccb90831146e28d87f88f8f14543e34da9804632941cc4da787fe10626d2c03700b9368e02983b89b430f4401b8d689b3f00c406b48e98152035a447c3c712ed21ee6238970900f23a4447831b10f5146e6cf88070a36239a6cfc51d0a2e200a461c04900d11fe63fc88c30a3223126cec5350806192a6cdc167088e125a6ccc2410a8d048e0a084610245365e0a38d8318c211e26cac45b08020faa6c9c0410755333e66780789b23054c0974d8f80820d5a6c6c17b093d031e40680c7063611f26c5c5e308f92c2e2308b0a82bf057c23c4d899962106a6c3c017006e1c8c040817300b60d6c072828103ca1bd26c2c117054a035a6c1c01f028e) (q (ReplayFast.packedGroup 6 0x7ec14c41b9963a06dc5c68b811286050401b8ae900ba1a6c3188e6d1721056611a815d097a159452085830ab205640dc81b7146e28ec2578141142a02ac6728e1b025a04cc0c8821d0fdd056651788ff144e28ac50984af0d3602ac744812d144a359c66b414d897a08d42b28023071a01ac3688a4101d206d40db8b81128610140ac40e98aca2d0a053c03700ba18bc0038b05023a03a40a680a70cb5202611a815d097a1594011855b1cce28e42088b890b06156474881b5036e3bbc34d80ab19ca386c64a812d02ce2c1449f821d0bee2022777c023071a01ac777891d923a050449e4eef882204747128ae29d2310440ae802315aa02ac672813302ce063419f80db085e0e643528c47010200dc4944ad59636050456a4e67897a08d42b28023071a01ac3688a4108222c740da81b71286056608e8b0502b22ba2509ca13028228aa08ec037160a017408e8e668fdf0cfc3f746d18b063a42342cd931b8234e44b881e9187a1b443424eed86ca15d25eccbd91aee2f2a774c39b073212f42178ca284db09b4774415782ae3392775c30b06913ba613782c69dc7393c178450580463a9c1558e19097a004c1cd8d9f0d5a04043198d16809f013c28245658122159257ec14b027e2bf2760c14f1dc516fe2ef8ec088ff092c23f42d985b216fa601c9750786300a620cc410a9131b628183b51b4615c464d8c6c9dcf17747604e3384960a622dbc5b705c5159604f856518ed244e62f847c8acb244c51c8565013e008c261839b0d521af471945658aca2e1a76acd1f08a60eea64bc14517b52b4664b8ad088ef116c23b4961899a130c5a04565947225842b24e9585563b526fac013001a037a4b2c62f0c86361a4b0c09b0a1e008c4b08405127636ac35d86b90d7a1a9c62386311bea0e6a4b0c09f16f115962b289650aca008c03a86370d7625842428a791d2a16041c3824b1d1a10744118ee58c3633822b2cee50046159403a4ee58136027c0118daf12d134461f4847687af0f5c6884ee3815623e276ac24f1c313b3e5078ca114e1225e30588969d53338c3638d169d4f092c6dd4e958046295474785df19c1373e7538c1107830f045ff4daf880a3a32620c0231881367601b805d03f60a6412c8c4f081e2df26c7c24b1d3935fe12c8298999f35fc20c4c77813624ea4b3c14b1b1d25963138a2892c713842d981d892c3027c5354913879a2de22b2c09f0a1e159237ac167034d159601186390c6200dc02e805b0c4e18d4623827f16f2101404086f50e4514c61558ea8824b04945a7448588063a32231c4f30a6104960928b7884bb08e41208b42824b244c2878ed700460e4c1c68125077a0f341df848512c209042b2808d12f609744ba840300a20ee427984628acb008c6f88637011a060c4bd825d0e42100c12c856492c302346e744858a1e02344b041259dae008c5c482411be23a346d48d4b0c7a18dc2008def085e332435d841d08e2129c2ed8125170a060c390825918ed04966008485024924860f68cbc92273b5c0118b891be218e43548daf170d173e0a9813089ff051c2ee8cce89130f0c11340b98172016a236c1af0029119629e84650c9511a628c87c288c714d403580750c7a18d431b84df1b3a1aec2b08489083509760118df10c6e1aec31e84df198618d4120806b071a3a544b3841b0a6a367469984a70a8e173c26584c108da258c23489650912118c48985610d8a097437984fe88d314d40c185650942096412e85f51db2158400784ff1d9e1bcc49084690d89319e6338df09bf7100c76a4d4b9a96369a665c0231bf5312e35d86bd1896332a242c16109092cd611c8b348cc714ec3314ee18a46161a673c0231c0e369c25e86bb19ce076a76fccb11d013b76056843c9db712c467a4ed98306022276bc08b13813b5629a856292c325dc70b896088f3118421a813d08f13b4e11f85e30a913b46257841c8dab1b5432a8e4a999b09d466645c1858e07842e0852c8de333143788e4a9d8f00ec00e805d1b020eac6dc80e71d8d3b3e0bb8d909d9b01842a44ecb8bb612120acc16702b11b36214822b01ad10261c686af08be192a127c0131b3d058e29a840907d5017e21984310d9900be1558163005e036c06f81010026017c0fd824e8c130d943044ec9803a37ea744c3ff1996372a6f9c5090775332e01d83ff003a1aec35c86bd1d121a9c35786311bf20e6c6f98ccb00b93b1e61f86d119893ae60378eb89d8b140c1dd45918846164421b4ec3847e178c760c5350a8d3afe2fe85d89d7b037c75dc01303bd02e605c8622994f12d465384fc9d5b17d42bc4117822e3ab275cc4611b393ade05780149d6b00946fd4c1f804e307a759c51911b1308e3738cb918453ac61128219058d3abe0ab8132866f0dec2ef83368fd70a1c14187ea9d5b0a9c6cf4d6d821e02a407f470798ba009c266823b0d5235b43834eab8026075a476c2750e41195e11f8656849f093c70c41e1843607822b2c5350d761c3c6fe88ed0ac938ae057813491db17d471545058a0a23b2754c0ab02ae367a753c3bf18093a9674383cd1d470f2c4bb4ea1879627ea692c1d51a49318e0058c629d3f087c15381d8962f090c58b407998c201e274ec2ab02ba3a6e1c383509d3305dc098415f886a057c60d4e97885210f274ac40307fe259a749c14516c1) (ReplayFast.packedGroup 6 0x641078e0a92d30fa423e4965802e0f447464957803e32ca4a8c7a506361e2a495c3cd1255250e751895a927f12f421783a48b7f02ac17f8eae848f091c2df49318c0a1282495c3d117d9247665b8da908e6345247fc631044d202675c86b88fdf0efc4ad4227802e0aac018803b044e016c0fd81010e231c4470c47138446138c75346f5877e0f1c4ad458f8d761ae435e864b0d4e163a376c6bb0d7a18dc35386310e5e37e405f8db88da3023c49d46c99b4e1a443644497993e125a359c6b30d7919ee0138e6a8ceb398462e46699972307a09cc13915e51956648813f02962a1a329c135025e054418245f38f3a1ef430787be8bd317a4181880e8bd31d84099876519e20c9c3b844099b1201d21e0cdcf07960f02081c2ab0062040a0dbc21f042e0b1a081c39b073212f42178ebc800f001c5c3407f87fe35d2003c09b013e10244b481b70812008c00380750c721aa41cd8da900fe15941c6827f02062afa204c00703c606de003807f036a3b3a081c5a100ea18e4318863500d606da003c007014e17a41fc842716f5001e2f480a70be6001c21381b5127a109c2b2827f1d26008c1c68102867f004c09741b587f2029a003c5e9014e17cc1fc8427070e25cc21382350b06008c1c6806b006e102409b833f07360e6405f80bb1a2e32ec3178259000e0a640da8223163517ce21383f914e117a603f8a9a88131014694872f03f618d414c8c471ca906e61ff8dcb07fe008c03586bb0d721af431b86a70c622f9c625839b073210242d084310cc506de75480371b4a0b5c05c81b30371040e68a86ed00e618e431886350b4201ac01b8d291a2e02e40db810303710cfe01b86a50d5a1aa462386330d7a0cfa03fc09b00fd141637d867b04d112de0a5895080ff027c03f8b78829b0b5c01b8723010207940a64159834a0a6203fca3900fe02dc0ac893a88f712bc256897c853717cc097400d802600346ea819501bd01e6011814b00f20a6a212c655020d0a6e2f0829a83c7008c6d741b983c612dc334415999c6008c6f0414d81ca0d6c641411d8aca25e2078c653020d01fe5c3809b014e0fc411a807f014e03c408e8a391276008c03980b71bc22de208ec22309ba3a7c09b813f029600c426e81db035a0fe457380f58be63392078c09f00fe090c0538a39004603c40398637162e24a4202896481e3090c0a583f9163503a6055814f01ad01fe04f807e814f15945c4407f813601fc5b1807f014e29544a88223046a2f3c0748583080a008c07880f5026e01cc31a8c470e4609640cd829881eb08d40d88bcf00463ba42028e5281e304040cf8d7f197503a62b28b64814f01fc5e78a3301d224d420280b7004600dc053839b01e21a943568c470c661c8c0408ddf1b49029e2028023014e04dc0398d290c6e06dc4b240a7880a02dc011806b07f203d40da81b71a522c14053814102ce339456f40f5806e10140118b2912ca18dc35380731afa0e6456b847301ea3392074c4050aca008c13f8b2b12ae00dc074839b01e21a9435686a9188e18cc35e8723010236940f2835b01ca081c34586751ac209a2074c405016e008c1c6806b036a06dc6948da5023a029c3188af70d7a1a6c6ae8bdc80ff01fc07482ab046a1594011815d1d3a0e1c1a385d5029a17a40ac81b912da305c282847b03f618bc69486a702820e64580842f1cf906e60ae82ab0046109425e839b0d5a1aa431986bd1b7e06e423dc0230a0a07ec6d244258e2625da0acc90b14da29ec3898e0f097a02b468a8d9f028206346728a1c829b06c411a80231306308453f8713080a12f469e896481d308d401182ab0446076425e839b0d521af426e803103ae06b4009856502ba0e1c1a38d9f01d214144bc40e994de0534722811480ff01fc0118a3f01d20e6c0ac8b7e867f345c2028dbf0102040425386f481d303a45bf41b9895e25fa074c94100462d040db8e2480ff01fc011839b0d5a18cc3528c47046a34541c380e90372160c1fc833f16f6050457189390d36367219fc6a90d7a1ab43198235004636fc19f8259053207ec6d284af12790cfe20286a5188e1c8c49d41b98aca2e040acc6a90d7a36aa074cd1500460e6c35486bd01d228dc1fc8a3b0282357450a869b147905362c08d61150103d66df81671aa9029e1c68037014e017431786a7000e10941cc40e98aca290203fc38702ba12f411a80b70aca008c0a680730c6e1aec07480f502b2160c2ac85db00fe06dc694892a80ff008c03986370d761fbc01180730c6e1aec31d8c5f0c7218c431a8c471a52345c03f81fb0202059c14c81a704b2129c3918dbf07c611ec59b4159804601cc0ac89311bc22ce207ac02300e618dc35d863b18be12f411a8a410b0615642ed8a3b146e12bc07a40e9897a08d42b286d1148203a40acc1b71a52250a0a6c38702ba12f411a80b70aca008c404814d02b206e42c1855911fe06d40db891d015633940998167031a0cfc06d842f07321a9435686a9188e18cc35e807f125724e432d893c923b2474011838d00d600dc02e862f0c621a9c00386bd07321094495814108e636fc571492b96f6101405348ff804615940dc84bd0b0608d42ac838702ba2b540558ce50266059c0c6833f01b610bc1cc86a50d5a1aa462386330d7a01fc3f7c92b125e196e2578dbe80ff00dc03f805d04b2)))) (q (q (ReplayFast.packedGroup 6 0x362468748e3880212b4470cd891be122ae6f88c4918ad212e11c8e8c908f238447186191155209e56481411509209642388270c162092423c6130c1e211a424c84b10521864424464f84a226922d5c45b0bba344a063c203003616aa052c0a508c210d460d86a50d5631143278c5f018d255e16082bb04611a5e4ab8bc885ef0d6417b81710cc21a5a699c0011aa91c36254845b08291afe254845b0d7d1c0e1208d330e061c346238ced18ae00046f84d598bea15d269fc04b07b201a2364c3c50d9103861e380e08ff310141e687f890d30f346d347d39a721b0c37340c18f0a030439e47bf889e0eea34fc69f0fa618543dd469f8c2618743df4641806e21a22f6c0550a120ee22d6c3cb0d3d16ae01b8da50c82315a225c5e50b39108e2e985ef07f217b2177c5ab05dd0a861508c871ae5042e073810a85cb16b417240fd81fa36b2084c0e7084603042258c89021132ee2018e5c95af088c0ec47f598922b5a37ec0371975186e0288e7289131bf467143e78fea0f9c30786190c36238203ac017091201d2684c263082219f2363c60b0c1a2172244c6c7091133a61e68e249977311c6da4ca580c2106a62ec63d073a330c2178ecb0a911b2e1e6801d006e101420c8d690eb2389435c81e505ae311c36580810ccf199c62cc35b01ca1a1a5eec037080a01d45ee8ce898a70f343ac43a1874210fa28ec7cb0eb614743d549b9969209044de439d804632941ce49998f7226643e549a98eee1df430b877a933b270c5a882391635195601586548f8b17743b847c198ba26e23acc4051975097612e89b88cab086432a4757933a26a44fb4515879a3a3a289c5150a261f1228ac5150eae14443ac45158a2a14643e04c438f5a167c3dd47958f2a1f4418f876e85b30a0416c4bd18c2e18343e946838d062f4a58bcbd3095a2f3a582cb1716092c3630887d493b31eec3de860b0f7d26be02a8df28f9f1f3430587ce9333185c3e64441811e26442208a60900726bc4ec8143140519560d681da8273200c4cc8655028e04e24ccc80313310b660f282d8935704fc0a58b0c8f1f2ac44ec814717b51da63b4878f063e1ed2190c9ab066a0c8440e49ab90860c74448499f84362f944cbc21b1d0d1f1e3e587c70eb5239e08983de9007200c47389970286267a473c13b1355200e0a286548f9312bc5e845138f92144c3ae45279006149c47342b3802e3aa20f7cd25056507ae0f781ea97bb18e43188635188e005c5ee4811878a1b9c3488dc08dab050441e448180820f1440884808b370ffc00e83c3007601fc2cd86bb0d721af435386af0c620e646c0805d0862039c16b86d50891285e64d8d6692af001c4ec492b803a3424671448d880a1a943548c470d5e1af469c8dc1091a105a478cc470c6205340b941eb83d60052472c141142d201643c830f1151200e47288030a222012472c5190a2a239222cc96f002a0ecc07e845890d3007469f483d87fe202e035880a906b34e4361807e906705fc0c28eb090231a446d543af875e310c6de4543828e255a199c06b08b6103c2a1427584ea0222196cae702823792192c325065a0cd4197886e865b0c94413833310210c96194832d064a205a365c1e505021b2a3eec2e1058d1f5e3eb831706620cbc3cb47d78fae1dfc19a88688faf0c7c18e8788891f0cc418f88628917122c41987d9092220f2245c48f0fae122c3ee448f891a123c41a48b386220cac1918868915f24ac45788f1116530860288ed896cb006c1018c52965700b41ea8ac5809601a24a1cac516c924ae2fa8c588e17184c61045a584722caa10dc92b1285013e10d804e87af15fc1eb44d788221c2a25dc4d709750da60558368854316941504d57830a3b6a6a9c0471ad9350e2d58e969a57093474240f781ee34aa041c40b010528462658a108377009c0dd4cc79a3e331a69ec40d1aa534de1e78d42901f203c321404981560da402440d3805a138c11483a503b2034c66e4685988e1abc3424d298c020e0c1b94b6591de2d92691c69b15e1078e1df81e28cd3008c1df8d4a8a0f0f2c3348e80897706bc28384ba99af197c0b84cbb8832354468b4cb987a236aa659c5650249166e1ff83c71aad13b62cd84ec993f326c13b4c918a6a3662641c4111a6d1b6e1e786da966b090459a4c5d847626da62dc239163131664578c5911e3184c4784c598c1622c2478c61911e1312e30688a69843182c30888a8983f2e6c5da8435154d19f633e8c4e97cf05a45858c431a712f760a68d168173006405c4b918b1a15ca5a3c125014126b60bd8d90901f18dc573478b82821cba220c08f000d0b362d5844085430b3406082a0809310fc0558117005601243c5810f135a0b1a3c5c43f015631d42988dd28627203c189878b0efe0c443c0478b86460c5c3c54b2b84862d1a58ec4ad1609269601882ab03bd26664eb8999027a269258bc4ab095a3032582cc0f095e3092580c03b07fe0f346a18e8095ef00ac691806895d300ac0ed82e11d62012475b4ae7828201ca56fc42b01ee02d256bc0371c912b560108dae950f356472c4a8186ca0d842ec4a6f80a20ee2536c091000d2906126822309ba076251ec5c70a5928de1e68a2f9ac21b0c50f4a27840631aa512c08f0249287620980a094270f4462d498387a210624bec4a918b11c1e1df870692db) (ReplayFast.packedGroup 6 0x12920aac09707ee1bd40ff843707ee055433a8947173605542ad850f0b362d4c6ae84b90425166e24384af0b3519d649d855b01ce2daa32bc903024a2512267c1251491039e1ff84190d721abc6c08a870d7a18c435d86a7003a36e470580e70416133a21bc3f702aa34c41cd83bf078e25721cdc55b1a810e661e3893a83ff022c51c415582aa07fc04a83fd12f105560ff8155012a25ea0aac09703fe0fdc1cc8155077e025449b415582c6022c1fb81550736291433a8a22873728d43838a2082ab055404a890282ab358435d8cab071e1a641fb8ec302aa24021ccc1ff07ee35242a0841307360e64092808d12b90e6e6b086b9188e1c5c5a84399812a24220ffc09707ee28bc1fe850f082600bc0ff812516e507fe2878a2f07ee00bc0ff8b588427007401d83c707fe10646b48e69199e084c35c8685106907fe1e38a4303fe2dca017c08b071e0f1c05b80f10d32358435c8c47005e292469c8c5902ce27d4575402f878e358435c8c470d7632ac29a86570e2e29541e38d610d72311c38b8e510d7a18c435d86a7145200bc2178df9146903c61e383ff1ac21ae43578d810d7a18c435d86a7186a292c52f801d07320e6c6dc8e0b0b4210dc073820b01e130d61e38d610d72311c50f8c5917392ef67288bbc945f0ff40458097186a2eec1e38a2f14ed080e00e8a871c16080c66b40d387ea09540694dbb84a236ea0abc0ab026a055c38d4db186e215d26a8c3bf16d505565198155142935261df8be89a832db45a881ff127934c65b685410826049451d4bf7824a2fda0aac155009239ea66bc01d078e0ffc70581e70dd132ce209812514ed09ee00e827b1c1531662ae83bf0cea007462c4b31945a28945984c598082358435c8d69188e084c69c462d9bf20e6c5b286850c5907fe00e81fe942f002c6a0406f80de352222ec66307d5112601183cb1d190d5e2578e7482c714d4020806d07fe0e3c6b086991ad21c3435d86b904ce058c62386af08ba34e41ab80eb089205c2030cee700c232ea404c0b11c1d1bee35384d48d87090c6974699901235822aec4050ab91a3e1318d688a7f1a6429f468b800a1ae2325c4c31d9a3a022aec7170d863a0a0d9ca171091006e00d86bb0d721af4353863107360e6402e81b30171081e036801b07fe0f1c1c786bb0d72311c35789711a7239646c08e0b04ca157413380eb040e0fac6988c5887c701b41ff838f0d761ae435e86a7188e1abc31889711cb20f8c2ae864a897301b400d803b07fe0f1c1c786bb0d721af462386af0c6225c469c8e591b0201740f4835b01d6081c345868f0cbe1bec27e84b907d63654230817098b31a2c2308cd68de3316432846ef86ca359a2c8c4a90a85084e54381e9078e382c3ac82d70425112632f86cf0891109600e842488cb11942c846e99cd2333c2d08ca68b1f0ffc1e3838f1ac214d42c744cf8de239a2212c3ff1cfe263c1ff83c71cfe382c7348ccf150e1ae435e85a1086a12d43578631099e360465986ef01ce0b5c212427b87fe0f1c73f8e69199e2a1c35c86bd0b4212d40f386af0c62133c6538e8b19661ba4073827a9a3735446ae470582961c12639c169081e050468d45b58b6a028a38cc42f1c1114961e6800683ef149463941f383e607dc00a435585a60d5438c4b65878e2d92490c3d108390eae1ff83ab0dcd1f4e3e988111abe03ac1ad8e2e8d230a4c49043ab8d220eaa629c01d18a534ce20c8d33199d36b60f685728b3f167c16c41ff83fe382a548ca91167a109c4db4d9d979e32dc4ea4d07847a278a1bfc0231a0d0a7e141837f053d30fe2e985a70bdd09ee13d8c3e9a5f008c6974d99857e0b1411841d181520742659c01d1bb114062098cb2891f0cac24744d580460e6a22fc4d50a01013e139804e87c70f8c22f41b9877e06e2041c017010517a618685e899cf0efc6734a118a6a284227fc01f09fd34de15f8ed49967150465940d387b6034a58ec41316391196206846482c70e3c0b144438b6a110a33cc36105be0cec1c546618cc219e2662c3631dd9312607282a0937326e45f747c1946a1f045a4498f807634da4a8c6f709f907fe0ff820b003a1fe41cc839b008210143728a871ad21ae435e8cc504be311c35786311d8e1bec4c7872890170efc2058023199d115e205880a8277287c1208c4919c5029609d8025014907460878c188387070c0e88014820b039408240478096011c22b479792a20c3c19387969aff05440bd81309a3b2f7c68e4d1181b63b7406b471180620aac128815d0e21342626e89fa98cf17fc2ba4bdf8166383a59dc2bd056a3852561c1751c5524662558ac291fb25fc47e895f124624624cbc21b132e2f7a563c4ad11792116526800714c1210642088450c2220da464c2411a12098c0008c668d0f0f4c1da466799561b6425785dd1a222b1a241c48316750d5607283550d0d084e333821291832324460861d11350ac60e382b0852b0b9c14a838a9aeb36c403b48279a3e0eea3abc7571c5a209a17bc11f05ed35ce05f8ac885ef039417b4027804e333a0fac57103ea15d2463c895118e0c544424d138bba12bc68948498af615c23e0c26316e51d8618d876084bb09743e04825904a2122652c4af194a2bfa6b6c0231be135561558df50c9d102620284089a2737bc4704c4591b2236c30c88a4950b)) (q (ReplayFast.packedGroup 6 0x333c35d842f0c6e28ec6be842714121c7c50a4397898e10cc1cb415b82b623d21acc4a908ed09860058dc284131cfc0338748824709842fc8566804f009c0734003878a0ffc0a08003047a35d2013cb19004e082463b812284d32f4c506869b143105c6134866102e1049e04889068247009c1e283ff07922d3a037ca8d15b21a6c59740038dce1aec31f8637078a0ffc1c7814108c201bc573800100060eac091812709ea17441ac853e8413082470f4415895232d21e4c02110950eb6218845c804f009c0734207822231f2013c207077e29b4013420796320f241d68b6b004e0ffc20a8c77078e081c35b4415882a091421b4415882a25cc1e38424886f0fd45c64207840e12e21e4c3f9004e0f2471e84258042352a20ac09b004d0f261e38c768487090c51943ad804e080e0488a38804f009c5a7415b811a2632013c0e707920eb40ad83ff004e0efc0118025040624a21d6c15b004e0eb420a83ff077e008c01283e2882b009c1d6808d14510eb61ff83ac87c70efc1ff8e7f0d72311c35789711b26096c37443c987fe009c1d6c3bf0046212a0adc3ff004e0efc011802500d615747418e8d107a381c66786bd047218c40ad83ad07f20f8c2d083bf07fe0e3c1e443e38d721abc1ff83bf0046333c70385a100d60e3c49786ed150e3a2c13d84fb08c90eb62098125086d056e1ff8027077e008c74682391c0e20f4035815b004e0ffc1df8ccf0b420e3c1d683c9886211cc237866308290eb600c899c82b7104c2ae83ff077e008c01283931d1a08e41fc8b3081c3365473b402f8bc625a46694027969e009c0178b6b02b60384046893a82b70234496815507ea2d0a017c02f1471009e01780191392056c04680270032394447d415b803226320aac3ff078e005c012402f82b62e0c01780e717360fd45dd83ff1642359431b86bb1cb900be073802f07362d02017c0e7005e2dac1fa815517110e6e11c8021073312bc204415587fe09041ed811a827b118c1d6411b895e106c35d8ca50cce03c625e871881cf00644e0408b802e0f1c1ff8e1f0dca3a3435c828110f500be209801900fa0282013c019136d00961208e8c80330fec00c401b97ee29f200ccb83012a025c012801907ee006c0d8808b07fa298c212890c804b0fdc37a801907ee00bc1ff83fd004a2dc47018b011235009609e83fd00320fdc017802716ae046c020868f004a2fba013cab712362aac2ae802680330fdc3428019005e0ffc0738eb5169225b449b40e787fe2a54764890e80330fdc09e808b003203c41ff84190d761a9c60d8a348033022c1ff804101ce35a400c8e030f8100660208d690236156c00c8ed10d761a9c60d8b488033010403683ff071e097c12d84190d761ae435e86a7188e1abc3188c1b0102364c6e0893701d6006402c8da502aa1c32073c041005e2a4c347802f152a039c48742f5811a29720b1c08d14e9006e04a83990036025404589010116025c5108e511461031e33b82688037025c00d402787fe009a012cc1b0d4a123402c401b8036031c01284fc818f01041d584f90dce1af431886c9005e34640638a8b00320f2410887d2803700941f1801b05ea2ed40b18bbd040e35820b1c16316490bd601283e3176a156c59084b91da1009601283e282ab082c17a40259ca22c6200dc01b004a2d3a02ccc470d5e0162012c0410d1e2e2a00dc01b004a031c7268b10818f00bc02b896d0b3500961fb815500370fdc012855b003600942ad83ff07fa2e8c5e180278cb61ada00dc02716da0e6c58d804100da0e3c00d402780ae031a012c3f700fa025401383ff0c5e00946678435127918be063895c804f00bc013891689fb025449940f1805e282200dc01b01e1055604a850f02aa24da1f1c095127507fe3188d6a827b025c5a783fd027a0f8c0ff84fd0a6f023451c44fd8dce1ae43578c470a1e104c32289711b2609642798b91171507fe4b6893a827b0f8c5a78ae507fa04f40ff42f58a6e254209ecb89027a2f9c23080410d1e0ffc1c784191ad21aec35c825b04be1b6431f806f0d5e2c2c40685390a6e364c6e084fd0de61be434986d305ea37ac6c5462d8d1635722cdc90f1c9a2a221f1c02f1535016669c89711b2637041ad81e901d605c402c865e87bb2a7c60d86a90d7a19d21cdcac9005f0fec017415b87e62daa0aac941184624a2063c02f0116009e0138a5d120e2924063862f0d4e306c50740c798aa28a2013c027162624dc5a480c70b35009e1ff8155121e24a421a802682ab0ffc00e8155086a333a0aaca931512157425c80f18c5a01fa017c155005e0254447402f805e03c41fb808b146903c604b80f107fa00bc0aa83f70dce1ae402086c908262dcc2c68d0081e305545c3402f812a0ff401780f1012e2c04209812507262524484855d07362602078c09702aa00bc1fe8c3912fe0e4c05b8413024a03c453d839b187500be0178b01127500be04b83fd07260554209812502b629fc4858a4d005e039a0adc15b07fa104c0aa8393074e0f741ff838f00da250400e86990b0e1eac73f8e25150e39a4667846f03ce10c4239841514220f8c32d469982aa2ee42ad80e68c5b00743fc862c8d0b0f1c1fb87ee8ceb12bc03f465b897210922cdc65b09722c4a0aac3fd02aa2e2221bca4f121a2d945164155812a0552109c601030a) (q (ReplayFast.packedGroup 6 0xc4878255126901fe1df80e70d4a1ae46fb847300fd006e0918a5d0122006a091c01b0246024451d41238036039c2b281ab0036000c093401b835e2fa40d780e70036048c0d78be901ce0b341e383ff0e5e18dc35d86b6859b06bc13ec00312b506be00d80e707fe0efc011848d035e00942808b990296292a0d7c1af035608320d7c48d003606ba13dc0250cad06be0738003096e25ca047c12512190116001893a8037000c073801b008a06bc13e814702820b34047827a859b24440aa8aa284fb039c00d8045011e000c07383ff128a1bd402141af973a05544ae408f82aa2e6a022c01b0a82000c07383ff08260efc0118125004a195c5258427008a0954505401b811e006c0d78b6d026e000c073801907fe050413d83c7002e09f41ee8bfb1372105213ec3c701ce009c1ff8251044e18c435e86b684f72414340891e835f2db407381471529006e047813701ce009c20983bf004606bc12a801b04a2040c35486bd1cfd09560738023077e04dc001802707fe050409e823502061ab435486330d7a089c6ae89250d3625d20d7c1af0372083601d80e700460efc035802703620ffc1c78419199e381c5438b010d721bb42d08cd7096a1abc13d84651bad06e6001893c835f039c00183bf084e243c0d5c4af01ce0ffc03f898f037104f66d48473196d023e001848d12b6017e37580e6808b039c6bd86370d7621a2001c09b169e01140018541004e00ac00c805f0452044c04783db09c601a450b800901760952091c14b178d02ee155815d1b3d017e04783f300bd023e0738003048219a45b5405f9706039c0228113017605040a58b5f004e14c45724045811e011407383f300be2a6a047c045011e0fcc0918bb501ce007c1ff835682472a9c047c0450006009c07383ff0482010c03b83bd0c6a18dc62386af0d76106c2538537008234e40b380bb07e608a42718e09011e127c5c180e70006090403b86370d7619cc5c240bb81ce000c1ff8043078a2e1a047c447059a04f2022cb6b011e01040228003004e00ac07383ff077e008c665802516aa08a405d83ff077e000c0738023004a2a4a047c2f50006150407383ff08260efc0118125004a2922022c0e7008a115c5b540459aa2000c07383ff00862e6c1ff80e70006010c2a08413099d010e1208d7480072e2404d83f907ea011400180431aa2009c073808f0246009c26e82291b76143c07381ab08ba2e620d5c0e7004601ac01381b107fe0e3c7418e8d199e381c35d80c3086605be23783ac811f009c26e82291b76039c1ff848d169206ac6ba404380860efc23b4043811e010c022802701ce048e5b6814102962b841f18b5a8087011401380e70246010c5e081410296109457640438006010c5a8412381ce008c09b80450006009c1ff8ccf1c0e10bc25e8d5501ce0ffc0118e8d047a2d8c07383ff00463a3402180c2811f000c25c848d16dd01161fc809b0089017e0a38b82808b0fd404780e71536051c5f48003176a15740468a3a8087039c0a5814107fe0f146b086b90d5e0ea4360862909be332435d86a70d9200047468043008a120427b806b004e06c41c78ccf09aa0e5c2378431097e0fac29e805f0d8a18ac32e866f0492048c0b786250abe083414682d50a41023e001855b097213d41fa83a7004e023c07380190882115c5b7408f849a023c110802b09ba160c5208d2b03b619544b18727035e0a64286827d0a5a0aec2e344f587ea039c24684f5003e01cc31a8c471692000c38b82f489eb123454a44b981ce0f143648d6100023532246c83d01cd000e04d80028883023c22083bf14c111de1e28bec81a7138c1148cfb01a5000e001846387ea2e22230c5bf132a39ea22ec14b176910de5688147192d09a60a58a57028209a21f0c15d0c9e0aac089824e80072e241fc800287bb051c0a08ab70d362bea001c00316d50eae0a5814702822f4c6918aac835708f45ad400381ce008c1df80270006143c0d883ff0a6e06ac1d58c470d5e25c46c981e90dd10eae0738457077e1a9435c8df700fe11cc5a841ab8a1e06aa0d4c23d16cd030e11e8b6080072dac00183f91726000c06183f902c62eea05dc0e700460efc035802707fe0e3c6d38ccf19ce1aec05d81a882c7039c22b81370082008c1df802707fe104c3738449047a20446af83ab0d761ae411a8bd7088e096427986a7188e040c69c81670b1a2e5c4798577190a173c7168a9e8187000c1fc8cb28007030c0b18b6f1692039c37386bb0d7218dc6238d3916da059c0018d8315c227d454a40c382c6039c061843710160f742178c390daa0f8438f8b0e886f039c22b83bf004e2f0c36a842702962bbc2128aaa87bb039c22b813700460efc01383ff0dce112411e86bb046a2f5c3538103171a0efc1ee40c38186039c22b83bf004e06ac5e086d5084e052c5768aa9084b2e641f1c1130a6106ae0738023004e06c41f140c3818606ac5a842dd891a13520d5c0e708ae052c5cc83bf084e04dc011802707fe381c66784bd085e355454940c381ce115c09b8023077e0104035802703620ffc1c7880b0dce11244088d5f1c0e0eac35d86c10d7208d411e82810506097c0f484bf0a221a9c35a8c471a7203ac2128b6102062a7405f80bb0186188c16e81aa884b11cc23a862082c7058c17a83c5011a039c01183ff1b4e) (ReplayFast.packedGroup 6 0xae61ef83b684fb1ffc3fe86190fe509c62b5861a845f00641628455135d07f65e48bf502922ad209ec05119a101fe5bc83f916322e0c03f813d127501fe0fe8e4d00fe28e20fec9c100fe08340fe84010952116c138872b07ea140c12c88490bea0ae413e822f0e46311c35c8dcb169108be1178a4484fb10040108d0f047218d413e8cb4845f00841e6822f19690ae6254845b0e56096428188490bea00841fa84010a4a28d401b872318e6190c3238ae10c6e1b8c6c18495152a059c4fa427d877a1a3416a83b484e3270403f813d014214941fa8bec83fb01fc09e81fd014108be11c8a3083fb12bc106857d00fe27042ad8b870e560fd4281826f109207f41de83cd076a368c10e852f17d617f422784d083fb09fc0038a350042101401b8ddd1b7e1aec35c86bd0c6e311c3188ae70102313c6d280e506b607f40b8407f938204f4117807f0da209f44a3407f845e116c2548401041a27040108271170e0b341e8807f0b22105c35d863715ce2a4c3408adc84e3100402885031c2e21241dd83bd0bea111c6b7422f9382083409e822f04e2024425789771c2e0ef44a38d0f0c6e1aec20e4271841a27040488b85184209645138b4e845f2704106813d0a1e09c4048822f05ae024415c8c2108f50ae615c8c2105af096466c89328573252c1028cd904b21c840c8818902ee1d540a0892684e312bc4e0820d04e20ae45a7427187ea09c42be85750e42143c09e83df0936374216ac44709250b361e883c88573343c044ccb1124101fe22d84a9080209c42be82b907a200d46ae808900fe1ae215cca1307a2346a152c14115c504f6046813c84fb39e4687424387962e1a0b9c427152d04f604a813c80f3305c03c8c1c827b2de41fc813c827f05fc60c413d841a0fd413e813d027e026c5388d7714ea29741e58427048605cc51484c91a16239468a42439416342c503413f827a09f410683f5027e026c121426995da2f140a08de51af9090e6bb824304d2309c202899d089109a617a840504062b6c76f8d7c848735dc0b98243184e080c59e424385aa0bd20b9c1510052044c4fa80e90e3e02ac686817902ea0a9474b8155935e0b1a09fc3f516d504f613e820d07ea05cc13482b91aee29d409e83cb1456286c52b84c9027e1b0a09ec1551aee29d41e58a29048604f215cc3f5041a09f452e82699aee09a404d840505720b742248c26857310145c382b916422c9c11e844885730f2c2d284c9123909a604d82b882e7083413e82cd05ae35dc04d8a7114ea0f2c0b980b70e3e10bc6fb86a90d7a396c6ae826882e70f2c0b984270b4a281a0b9cca1140e05cc5064359829639d216bcd7701360b5c16e8c2706af008c1e58dae85af0b5c17acb4107362ee216ec5a5164608f459442d7880a0f2c16a89f50e3e059c2178d3285ab0f2c202850715210b3613e83f50136297415ccbe917360e6c596427d841a35dc1fa89dd136e2614202850713f509ee69b817f08a615bc2524255880a2632116c4f30a41089e20284ad000a36ca0ddc0d9037607ec50b420d80b62dd2101c4050a0d07fe11c840883d32cac11682bf08a9078e254845b19fa19ca0dccbab12fa2a920d7c401080a299a086c0310556057408688e882bf12ac22d815e83571aec36c835882e7052c09e41639cde3a6a0aac14b0282286207cc0f9058d04f62648d2e824f094473841239a9e1562024c71f029e012208ec05f0269039e010801f151d031e0a189a6811f02544f5408b89ba094405d80131349020e0c28cf480ff1a340b380871ab2125202fc71b0ae9016e0018b78808b209414388b5189622da013c0ab0029006664f8572800700641f98002803300645c140258966069a00cc045078e0ffc013802500321062013c05b008a039c0aa805f026e052c0a3807f0406039c02281551732039c0228017078e009c1ff84191d1a1af411a88fe80ff2a4c0488a0880b7016c00183f501ce011400b83c7004e0ffc37584191d1a04dc0a586bd046a23fc5eb405b808a0f1c1ff80e700b6000c1fa8a9e80b712bc2a1405998c200ba019c0ab0066092c155846108da13646bc403b8282249200dc01b126500961e38de68033039c671801700760f1c01381b107fe1ae435e8c470c6225c469c817300b60a040f280e506b6361c16b82b91ab6031a001cb6b01ce000c1e3802703620ffc00c8ccb02aa020c07380190aca000c28081551491006600c800308d60832001c27d00fe016404780e7014e01041df800301160092047c07f0902023a012c0e700460efc01381b107fe39fc6678e070d72168462386af12e234e46c9835b03d2329c61e80250a09023e073807f00b2029c00c800307fe143c66581631299022e347893280ff039c1df800307fe016403f8003023a039a03fc023082609ec047405987f2006200dc23d1269006600d812300322fa403f80e700b2029c1e3802703620ffc5e18ccb0107078c04186cb0df501fe04580e680b315041064019804e01fc00c824b01ce048c02f8137078e0ffc02c81ff044d0166073801b0246017c0a38059152901fe073801b0246017c0a38059078e0ffc02083ab095235746f486b911e21af200cc01b00fa000c00c8a1c80b30f1c1ff80e700d6115c36a813d00fe06ac665858f0d960b7402c41238372006c001895b01ce0efc22b814b084e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f842558be2827f345409f896b079e305a09fc923123103064738292801b00345bc405393da12ac4f7400d80fe0934029813f0182059400680cb039a0a9c1d48d1f03dd003603f80c1027e15f4126800d04de0e0c2ba819d0bfe18042d78b0506622d7a006c07f00a603040b28031027e026c12683f5097607e40068389032e347c0c3400d80fe09342be8053018205940fc803107ea04fc272809b0976003410f82171a3e04540c3c0dd18ea055e2da82b8801b00c414c81d703120654008800d01da0bc4136812b9d2e03fa076cd430571030603f857d02ae03041378383082a15d438d812a8183014c0ab813900fe0fd409f84bd013602442be80c1039a0b940768d0911fa14945b740ed87be1472060c05300fe0c0c0608157027204fc272809b01220fd40958389018a347c10d836901d904ae0298157027201fc04d857d049a0fd418981cf064103060298157027201fc1fa813f09ca12f404d8091049a15f406081cd19260b8c15a8299030e09640d384a704360f7c095878d0ece0c443cc415780fe00c409f8157038a09340e683a903f20a9c68f801482af01fc04d857d049a0fd41f182cf04de18042ba40c1827e12f403f809b00a6024412683f50afa0f8c09c80c104de0e0c2ba871b06262f4c0ab8423036e073e232838f0796253a0dbc62d0d7e2bc421a8a828183014c09f83e3027201fc272809b012215f412683f5060603041c480c51a3e086c07681c1039e10cc0db40ed849a0fd42be855301da0f263eb87710ec21d8a076c69713321f1c0ac87cb0ade1f3a060c139097a0c4c5e983c9043e07040e781b71a3e03f407683b7077a055c211862d0d7e030454143c982720a6412c815708460f24339443381fa0ae2211c953155e275c1d78af287c701fc04d857d049a0fd401882cf04de15d41c1871b0bfe0c4c7078bd3015a12b406b83df0342086c45e42cf806207e406b83df052717b408a413f80a615f403f824d0ab21fdc14982cf02ca00c474f83e303f213ac09f82c687c709bc0c28d28827f045409f42cf8526014c03f857d049a156404d83f5059e16cc219846902720b94649821b08461eac1df819107c511a60188e9f03f213ac192817f11f10b3e029807f0afa09342ac809b07ea086c167813906410da60db845305710c861ef87aa859f35e401881df1bea0f7c2d880848527014c03f857d049a15643fb809b01220fd41b4816502720c84149835304de0e0c2ba8313187e1db43bc87cb0f0a1f0c3d082cf053d0c8609c816504fe0b942d98c930cda087c1e3829904b211a40af80070642257a0afc9a1140a280c0af89de88d325041e68b6e88cb0e3c4aa429380fe15f4126855903b215f414984619ace15d21b4c3690afa026c1fa821b07be2c1422ec19d1179115e2d88e968883237446c861311490da603f824d0afa15641fa822106d210ce2be826f191a15d21b4c07f07ea093474f8031013607e419284eb06d10f1e1e3875a87c71a7c3d043c788d21f2a1e2c7910ed60c443ce422180623aec11043bf8ae20ec425241f98062003c00980a9036e075c15382c704da07e2192c03109d60b1c68f80f3076e354c1ef42218062367c6bc81d901be08842ca82b880a715f403f80530d360c942728553078a0efc5ef82e5192617f445743c582f604bc09a871b033a1282192c57d049a15641e38415064a0f1463141db86561ed208ec3a7103e123c43783171105021674b83b680a715f403f824d07ea026c029811d05ca10541f1800b001e004c05781b703b6340c25e8bdf07120a642a98085026e067409485d90ade0ee41de8425884a3112190c72f108a1bf431a412b82ae0f246df408580fe026c029811d082a15f41f180af036e093400580131a060e2414c825903b6154c2db84bd05ca02441fa84b3034e059c09580850642266220ac24d0afa0aec1d4866d039a15621f1c2e50afa0c942728c930aa60f8c0c483dd02690f8e2a9857d02660f7638d88ae864b09341d68189024504762be807f077e047403f83c7077e0c9410f8d1f11d50c9603f857d078e12f41df83250136014c048824d07ea0f7403f83c70aa612f41df8325026e026c12683f5033a086c1f14331882a0cc443c832311510f8e1f18425895a12bc5008d1517e50f8e1ef83e286630cc4195886a882b204c41d832710410f8e438882b066222fa1eecbd3080204dc0cd815705320964256841b07931aec35c8637188e36d4000803700e623da1e3c3bf0afa09342ac81d9078a0476137817902390f160db8cf115850efe2be824d0016004c05780b303ae077c707821f036e09b4633432580fe026c02980910afa09341fa83ad097a154c68e8e1b026604bc38d830102ce07d42ba82c704b20e240c88085064a17a458e87bd06621e0a042cbd3080212b40ab8ddb0109055e52b8a51141a248c4c440538afa01fc1fa814f00a609bc0bc81570ae90eb66798558875315f413783a8874f0dd4459881e86d30f7c1d34053815600c4126836901be035c1ef8595076e004402981b703ad0ea62ba836505310e9e2be80fb04de36c207dc0fb072f347c1db436981560a9c1b48cf31a3e34942ac438f879a0f445e4407f87fa01fa0d5c1ab1ab90bd638d8e3f06090b762578bb485af061430084a280ab015400c42cd90021ffc30587fc858b1d7c3a886190eb9) (ReplayFast.packedGroup 6 0x19c0cd8189033a389c1db856b0ad20dcc18484a10b321152187c4ad095e28040618bbe85c701fc01880ef022600146cf801305c50c161e58bc683bb2f4458687d0835b01fc00280d78aa20762012c07f01de00341fa800501ae00941128eb10716384c02580670312067471383b703a215a46a1845701a1009606b8137022600c40ee8dc51c9e066c0c4819d035a0bc401281d1058d03be0778005001a028402884db032f15ac0cb42f7895a12bc23d8a01177e31a461b41ef983212ca0cbc3f50c3503be00680ef032e01fc018800505c600c40f740ef801a03bc0c080a081df01fc0778031000a37fc171c55103bd0b062568682853300c405584eb1d81034658280c9908e1c2c46f860f114d0096217803100960fd40ec806918ea2c1411a854f077a0c140de81aa800b01fc0648005009607e413a8c9b004a00c4089814f033a0344065829900d217141d882d7160a05a43fd8eb311a905a65838a75185a05a43f340d1804a0324025800503f2067416180d100ce0edc160842919ea1152160c0c90096034403383b7004a0034002819d05760a4c089807f07ea00c406e896f0c02172c16082e306d22de2171c8c1117a184446242c1833a0b04142cc11050a0b8c5ea837b11490b0622e82bd98220a162578c2681e703cc0f181bd00f2201c142839510ea227c19388d0850b12b45fc41e3979e2f4c52c822715e903ce4638bcf158e2f4a068c025001a03240258005033a0aec149811300fe326c1fa8137006201a40ec8dc5077a0ec411a842f18ea0b5c17a81ab160a120c0de40058192012c03f80250062003400282a70196034414c8069011a0624275804b00320ec4103400581e601fc0648113004a066c00281d11d6200c40ee8dc5035a3b8c163400580fe00c4064808d0226012c1fa800d000a08640338277076e15d44b780dd18ea181a002c025033603cc03f8031019202340a783030226012c1fa8137001a01a40ec81dd1b8a0ef411a8013035a10bc0d58277003215d41d8820705e230fc14281e3057a01dc72d8635173e2bac0028a44857b27e435f89ca852b2e645e986bf05810a165d681e383c62244142830f11610a1643787f1050a213a0f1c1e306360c5443641e383c60c9c44041e390c61fb4142884c837b06f4402888a837b06f4193831b10fd06f6432831510d506ae5e78bd30802078c6ba89d68193003406481f9032f23b405040cd86020bd2064c07f001a00941fa80c9054e347c08785c5019904ae0e18558819b028426d82b91a5a114c1ef851b160a267c22e40c980fe00341fa80310182065c0668cbd01923712066c07f006200940a7830307ea03040798295019a04aa0cbc2bd035a043c0ee412b885e01fc00680a10336067402884db002a186c2b7812b037a12840cb412b8c3615bc02882f11a5a04ac2d888ae832f15642ed8197179e2d34420823d137d065e0d582f7032e21b418b888085ef205440e830f104506ae5cc81cf17a606ac42082c18186275a14ac07f006200940a783f5018203cc06e8dc5001e003408782e7060601fc25d81b10142136c15c82090ae2142c14a8bcf169a0dec3a387e310da312444f429584362d7c4398885061e2252104c56f0c35065e191831110cd061e0768bce81e70624012407993e201e45f240ed832e2f4a064ccbd1b9203b2012c00d00fe12ec07982af030e07e414a83f5004a02ac05680cf019216742e685ff0aea0d8c1b381a7058207ec0e38067064a093c12684b3090e08241e58be907562772104c82d112a22143f2820906520bda192c7ab064a2f3c5b48b4d06f63732192c32506d30f2c5b5432585c62dbc6e6837b17a90b8e71b8ba08583326c50b83b1042612ca012c07f01e60a540258187054e00c40068299022601a410b829303f20092134cbc1139a2e841348a4c853306fc00a4295830e07e4476800d0141061e03f80f3054e0abc25d8187015202b4163859d135e07d42fe896e830f03cc03f8031054e00341fa81870226347c04682af01b231d474b89af040e23e413b817f0c0e15d2127c80313562f52126c0c7179d087e16381b787be17b20c3c00d01e601fc15380a102fb01fc08b80a9058e34b42848572822f00c4275817d0649043e6cc81b7046103ce03f8031001a061c07983f5049a00c44ab821e81e70fd403f80d701e6061c5e78031018203a46cf80db018e003c00980ed0606077c14a8557021d03ce03f803103ba0fd4060824e81af0fd406b8eb1009600c407940d78062077400981ad01ae045c690421f83b237240ee82351bea0f7c21780ed0a3627c45f2899f1b51061e03f8031001a0fd40c381f9043e09360898d9f00260774033824c852738c4776424d8226036c0258c9b076e350c22b84590c0215d41b188ae843f0aec16082311b9209d4050421783f218041df41f986e20db42ba418780fe0fd4018818703be07be00981ad1cbd061e03f8031001a03040748d9f01b6003c00980a9015a077475880ed052a061c050872107be0ee41db856f08ae22ba0c3c0ed030d06de0f88dac830f003403f84bb0142063c0c88087030615d40c389990d06065e2568c44830f16c463f410f8f2e1e1c3c086190f1103ce05480f3021e03bc07f4145828a27b40a4899a828b052c0a28ac0818f2bf406389ec827f04dc5e7819b033a0cc4029c053027e)) (q (ReplayFast.packedGroup 6 0x71c60f823d1381071e0ed879a822f1d941bd8116835b04e45e78b9905521f2420e86bb0db2050c2b5851315ea2f245ed84791561050e0a1877305021d420c0c005077a04e400682350552045c1bd879f0f4a1e8c3a885e10a32309a08bc43f183e2ee43d787b30a321d4a07dc0d5001a082400280d505ca02bc03c83f5001a03ec15882e100ce0ad471385b90ad615a44128181022e0cd419488ad038e22d208bcbcf1732089c0d681171131071e44c88a10a2e0e540fe4117912e045a0d6c283022e184c42b41818302050c5cc832b0fa2184c3ea41818f4e1e9430587a282870a0c3bd86190ef903ee00280d505ca02bc03c80fb034e050c064817b160903ee03f8191025e154463140d5815e01e4025807f07ea001404681c7027203540d2818f01f6019c14b8c8b076e2b7c0e484a107922c5c0d687a881f701fc06b80ae81df2c141d884a281ab00140e3813900f201fc057804b07ea00340c081fb044a019c10c8e27076e13cc2b5856915be03540d384a7087e07bc75883730612164c0fb81c901de20940f18b4e81ab064465780fb01aa061458b85f285532f3c3e4841d0d7618dc03b89d4838f01e403f80af030208940338219038e05e407d41c78056154419f81de8303035c03f40af80f2012c03f802b000a00342ac808d030205940cd8189033a09c405782e5038e01a46228b05093e0ec429382bc815f0594057804b04c2019c75883b704eb33d44b7427189d604d438d82f50aea0c0413b418180fe156403c804b00560014006818105ca071c034827102720f1c4cc81a517aa2ee41bd87a084e30b940ee8209831e19e409841dd83ba069c09884b30e360efa0eec19102f606f65828c44830301e4046807f0ab2012c002800d019a06f403f8559001a01e4015804b011a03340c18005027208d41fa805700b601a413083bd09d610fc00c83b1021206940c7849f160a0602084c7850f421cf43d887b705920422066c02b1c36017c1308eb103f20334098405f825e04cc27586a100bd070e0fc88ec837b07240338adf076d06063de87830f220c6c0c041838e3638fc1814181979e2f4c20084170d7618dc03b8d9d13a101e61fa800d014201e402881c30306033c0c0418385be063c718872083030014172800d014201e406381a702ce060c0c0808702ee04e4657855103a226a40ee8607037a164c37041dd83ba17ca0dec0510bea15a453783bb0a260ef422382c5037a0a041878bb283a31dc43b786190ec9070e00680a100f20144067800d014201e406380050386063c13887208387069c0c1808702ee04e465780d517322c5c3bb879d050615443b540c780a2065c34a40b387ea0f7a03cc07f001a02840288005097615641fa8235018e0b940e181c703a208240b2819b09b602bc09480b304b234b4154859d0bb23afc2b78527188a2c5c17b807884130b944cc813902ee3a6433c81a683a301440ce81a503221a54457871b0ade04c456f83ba818f0fd400680a100a2031c0cd818909b607443488209115d07460288275000a059403f8261026a194c38d85930b8622ba08acb1711b503d658b88a50c1e2372063c07f001a028400280c701ea063c63c872104c238c409782e90272266207ac00d0142069c0c18177027232bc07a8b170f71031e1fa855900fe00340508051000a06940c8869504ea031c0e48691022a2b7c1dd856f115d04561ee8e98818f0984097813906060f7c06380f58f2e1e1206ac7970efe1e2418a8780818f2f3c0e787aa800b0034002811307ea0f7c2f6811502260096050818d11d90016002854d000a00942e2807f055e00c400684bb018e032c06a814f033606240ce83f501ea012c0e18015037e01a41de81d11a4e33fc25041d1960a03242fa85690e360eec22381d105820b0c454831111150b0e18f832b10fd0b0641d88390c3220820e8cbcf17a635c422d846715e503d60508051019f09c426d40c7800a00942e2807f054e0abc00684bb018e033c160865501ea074416181a719ea0e2a0e8c07f054e012c32a80f5055e00c425d82e3034e322c1c58e3106ca2a042ce80ad01b2005421481bf160a2764341848b03a20c745cc82cd0502217c363886085c7063c06881438096050a161ccaf030a05fc75f82c70b3a113c4d742c18aa200120e8c88d0fc2124444341438ad2126c1dd40cf80fe0014063804b07ea00942e282a7055e003425d84a7034a064467285510caa12cc0e880cf058e10f42ce85ff19463afc0fd806706ce389c27980ef104a2d3c11e81e31346050c4e140ef979e2e6441280ef044f0c145ea40ef883a1acc07741e386f608f46e689bc835b2f4c5e781e3079629441138af081df03bc1278521022e184c3058898822f2164141889a81df1dd41418798819f113c1dd85690949031e1fa800d0142014403f8025054e001401880ef018e033c2758ccd022d031e0068025035a1a0403f80510b8a0a9c15780310976036415c8ca3015202b4223895718f21f74696859d0606069c2f68c210bb2059c1de85f5037a2c5c16080c70f2a187430b87a485830b043ca830f0c2e1dc20dec2c3078a09340de868285872f3c5e981bd883a100424b41ad80a201fc15381c3015202b469682b918421152077c05104e21a52074cb050379009617181ad004a0b0c03f803101de044c074804b000a) (q (ReplayFast.packedGroup 6 0xb1c0188193034607ba018c99707be2c1445e402784363a945598a5b13b625645f183af15f10096002807f04a20d440ce82510022156200dc38706920dac2eb838702c50066002807f04a215641c38e9b033a004658285a918890036002815d00fe0014155825100220d3c1a88361001a15f42a58dbb134a36641738736801b00441fa800c8023001403f82ab07ea09442f38553134a08840098010801b001403f82ab04a215641a884e5001a021c018400d800a01fc12882ab06a20d3c1b082ce800b0ff4002854b003201fc00284e5018a009c03f800d000a00942728019192633140cf808d031e006c09c81a50336154c4cc401b805615540298067003500660138025000a003400c854b00fe012c172805b02ca0674692855317be04a475f81bc80b7023403f81cd009600ac2db80690742139415a82bb057e074c59d82e509ce349402d8139016a16642f7830703a209dc0a18b99183e1da202dc55303b90066002854b004a01fc00284e500320654637806300ca06840c685ed0aaa002c2a98111025e33d40c18084803300940468027009601fc0158005001a00640b28189033a155400d806711d60edc13a80528037002c138401980fe139c21f804b0aaa0064112806711d6389c1db80530856006c56f8e0f060204c200cc07f1c2a012c015805700b601a400580190762017c09c810880a7012c0158069076e070407e8eb0804f009c03f8005001a014c2a582a7022d014e013802500fe001427284e7033e066c0158d10804f00142a5800500fe009402580530056071401381830aa60a9c69280ad0152383c75f85d912de17fc0aa4053800a152c0578053000a053c0ce8553000a060c08e8bcf0b521f24622408581d2061a029c005004a01fc01584e509ce044c6884025800a152c01240318016004601880df07be367c2f682eb03ae00440424025804a066c02940a588a203fa029c025026e01fc00284e7097a0034050819d00a2136c05281650aa602cc1728d2502522f7c75f85d90ade29bc1de842500a63112059c005001a01fc25d80a5004a154c0ca819d031202bc27384bd036202cc19880c10e360bd42508599027e110c18780fa81830e9c40f848f116102ce002800d014201fc052802502ca154c02884db033a06240578bcf01661c6c25080f5022902ce09a8ac317be002c6968ebf05da03b2052c00d01420144012800500fe02940658d24814b00940a78183015e00142a9811d179e01fc00680a1004a053c0c180af0062070c0ca819d000a02946ea80dd03ae02b408782ed1c1e3afc07640a580fe001427380d5001a0284012814f0306014409b84bb085e055c75f80a48017002c755408792ae0b9c0874025815e01fc00284e7001a028402880b3004a03040438d24818302cc03f800d000a02bc05080250272060c2a983c916bd009627281771d32154c70d812f0e360094005801301820b9464988ae8183075c17682e7115d02ce00680a1038601fc00284e509ce00c40be80c1054e3442057c5550009021e56f82b880f305145e7402585ea175c18081f5058d006e0fc8232800b006c002802500f2012c03283b70342389c2b4807f00c6063408c80d7056a165c250822a80f30034050818d032e1c82012c00500360654006807f00f200941fa806300ca02bc09c8ca903420f1c0cf82850f55009603c80050036065400680a1004a0634678872104e60bac74c8c7102720f1c05980d080f3001400d819500fe15641fa8235010e012c03180650bda0edc0d0819f031a0464046811118e210fc67a851b045625bc03c859902560a6c17a80f2810f0fd4002801b032a003405081a1031a1c8413982eb18e20f7c28d899900f305243c7401b80f21534002801b02ca062403c800d00fe0334015808d010e155c112866d03be004c138408780fe00140b280870cda155c15d8c6302450336002801b0312059403c800d00fe028409e81c304e633c40668d990fba155c091800b1d75033603f855718c604d2043c08700fd006e03c854d003601e4006807f01de0894033808d019a045e149838a819b01fc00282250cda003408b80cd0271052621b89a10292280a08bc07f000a089433683f5001a155c06687f706262f3c11387aa81df01e400d8005001a02844ab8c7919e203bc09c855707ea043c170831301aa0c82077c00d12ae33c474c40d5839e2f3a052cbcf052a06aa00dc0790a9a01e4720800500fe01e400d802b015e04e41fa804b00d20ef41e38b071596309c5ea80a517d902be2ab8c630759021e2ab81d8803701e4002800d00fe02840e18cf11d3204e41fa855703b20b9439383c7191e174c2ba8087034e129c05783bd077e057c3b6801b002e01cc31b86bb01aa08f45aa40d5883a2f3a057c139078e02ba068c3f5015f267c3d5407980fe01e405780d5033606240ce80ef044a019c71385690942172c06840fb822e03ec58b874110261f64624882e81f70cc407d860d1051045e40b8743106231243ed40fb864e183440c40ef800a01fc07782e501ad03be002816500fe154463181350e36128406840d5815e01e4025807f0056001400680d505ca03ec09c818100d2045c0d2818f05be0e2c71883650af203bc4ec4181809600ac0df8067076e2b7c00a4117800a04e4025807f00560fd40068069077a10fc0c081ad022e) (ReplayFast.packedGroup 6 0x3ac400c802702a2386a00cc04b005606fc07e8018804f004c008807f00160034002825107ea0f8432a8381160a12cc75880e3012a06c421f811103361d5c39d87ad05421e0a009c4b30025005615685e70b75004e03f800500160034008801307c22c1400a401384a2054400981bf15d20bec0bc813080270544015825103be0d1c00982fb025e05d47584015802201fc00581810022002c031800b00fe0014128800d0caa026c025808d0022009c0228225061a12ec0338e27076e014c2f385e50b3a1144663854d06a607e4018801502d2145c46a40538ab215a4064404584ee0dbc03384410ad6389a013c4450021005645d887111262154164829f1055004603f800b0056012c046809b000a094404a800d0caa0fd40d8812703b236ec63185c509662c1421f801107020cec1a0801b04ee04cc0c7820707621d5c3aa8c430ed61eec28982d90eed004603f800d000a094463181270016195400881510089004603f800b07ea00340028dbb087e2c14259825103b217141568c63011a026c04a84bb00a600542f2854d0b3a326c21683b10a360044134401580a601fc00583f5001a00146dd8b05096609440ec85c5013606c400a836f004d005625985c50029014e03f800b001a0014046809b04a2195413b80530a9a1182029c00b00fe0014128800d011a195404d8277160a12cc0ec85c51b760fd40d88027858209f421f80270fd6307c46786191199009e45188a7113a214428c859e8037012c2f6811100d1003603f800b000a152c2a9800d0036139412884bb0b5200940d28027039a06741a84027809600ac0ce81a103220d441a68069077e349463d8217093202c40aa4025844a0a8c1c2811905e1006e005800d00fe001404d8083003616a42fe8e0f089e26bc24f811100b605fc75882c7070a0bc2006c4b300fe13940128005001617242a5800d198a154c1fa8b05033e009c0338052804f1c440cd843f1196266446d874b08ea35ca012c0a5001b12cc03f84e5001a17242a585530379006603383b6801b154c03f800504a20a8c1a8819d001900464528837050e1fea006c5530a960042005c07f000a0064006805f00150036042800b80fe12ec0028251003200341fe800b004e009404380c70141021e2ac85e708950096128844f135e08c46dd8024810b01fc00282a3010a337c0ce8026810b006403f800504a20a8c6bc83f5001612ec2ac85e70bca167422782b8803301fc27380270016152c2a98087198a02940428018814b0e1400240878a9601fc2a984e7004e002c0438085003207e430084a4810b01fc2738499089e02142ba8e0f06ce3afa043c0050aa601fc12882a306a20d242a584e509ce009c00584bb02a206640c5815d0b520f7c178843f010e12941db8c7b001e10b2043c49915be15c41d988ea80bf0b9c0934027801a0ff4005802700be0282042c453043d01962e2844503b1017e6a3856d1841009e03f8005004e002c1fa8251097615642f385e50b3a113c4d7849f05ae05fc16382a31af20ae202dc2a3038a075407c402780fe0014006800b003618042fe8e0f089e26bc24f817f058e0e14002807f0016003400d86010bfa383c22789af093e05fc16382a31b1a154c1288eea8037152c0fa84a10aea351c350400d80fe002c2be83f5000a094425d800d0ab211fc2f385e50b3a113c109801987be0e5a006c00b001a00142a9807f0afa094400c857502b2073400d4019870e0944137819d06a209ec151826c801b01fc002800b0afa094425d800d0ab211fc2f385e50b3a113c4d7849f05ae1cb2006c57d04a212ec2728553001a35fc6cb82ff17bd00366c78387001a0e1c30085fd061616741a6844f0312127a006c4a1093a15c40c48adf076634941a8400b80fe0014128800b0bca154c2a6800d06861bfc0ec81f50aea0b9c1488230801b002c2a683fd0032359c0e180a109662c1403f800504a2002c00c8d6707fa0dbc2a684bb038607e464d8c850aa600341fa81b10a82009c1a287b9114a22243f3883710b6047c17940279c6635e41a38151004e0ae2018c8390e9a217446b88a710ee0b4c14f40278a16009c45e401989660062012cc63001210b41cf83b68033002c2a6802519020062012c00b0aa601fc002854d024e327400ccb050881002e1fa807f000a0944005857d0a9600641518031004a15a41b286ff00b6209c2cc8d9908a90096005857d00fe001400c803106760a8c156854b07fa094425d80250bb2318c004859d033e02840c78721014a34b2018c00b0032001403f82a30a9615f400683f504a200c42b48c85069a016c0e589570462209c0f5815115bd016e0048e72806312cc0184045825a395a018c07f000a0944005857d003217141518025002b209406483e7002a0114143870b0c2e22e200cc00b0a9615f41fa807f000a09440ec801905ce06dc118402592ae366411881f103da15e200cc00500fe09441a8800b0afa152c6bc83f507fa033c050401580b612ac2578bb080170fd403f800504a2156400582a3038a075400c833b198a347c00a80310049016e5df84ad175d00c66628d1f0dfe166465f82b8804b07d42ec8809058d006600585c5096606f2005c07f000a094400c800b010e255c087834905da3214457400b80fe0014128800b07ea00941c0838500623214723403183ea)))) (q (q (ReplayFast.packedGroup 6 0x13c42f540458006011403fc4af170500861ed8020808b236c09284b3032206940d087e911621d3c072837d00fe32b443e80bd053a321c022407f890e02b424c88d30216322422640618be21a8c1bb40218452138c6608533195a0bbc57b4019812a002c1f9808300fe02c416e8021139602344c384051362106c35d8cab003217740308549139e131407d4021810601fc16e8b21011a091401084091496177401082451aca33846c440b1810601fc063808300fe0424041807f05ba09140108409000602345234083975a01fe00583f300fe26dc03f8b790016020c046823b13ee0f5412a811a810708ec03f8b790016020c1de83db0476000c4f289e71da2131458186ba810701fc5bc800b00f7000c4f2808d00f501fe00583f300162de403f8b1b0016020c1ea808d16f2090403f811b080a28a2041c00b16f2044403fc3f30042344c0018c01011a020c1ea8d7700fd020e6878635188e18f426f8cc90042344c06b407f8042344c71384f31a1e18f43148cc9019a309a03dc003023610144c5400b812a2d3c0058b8880bf389c66484df09e60a2c30a8566809f2d0c1018c30802b100c542400b96d62704512800b16f20904011813111c60054067804b07b235dc059804f005608a40718195034206340cf811501fa128425e86051cca14cc656834a809f09046db863d198603b40118241081202c409184a7168a05840934015823e2de2005cb6b16f2002c3518a25009e27540018a25009e0dec2ef801500be00ac06580e3033e33e202fc5df06f6095c02f8843104603dc62886ef034a210200ac5f11162210c0cf81a504ae01ec46d80e30029013e0278a551b6e18dc35d80230bbe01fc6708dc6809f000c01180571b5e10241de84ad0162013c5ec400b944a2de4005823f11de2752005c0df0056002c4c689bb080a177c074401b880a03a2005c5ad004604c46db863d1986332408c8a75000636bc2048bd5180a0ef4005837b048e0a3c03481fb0035017e12b88431046390c19e819b00bd01fe6db863d0d6a3324661802306f6177c123828f051637bc6208cd503f6079447084bd0a7212b429985bd0c3e0d7413587350bf5013e6db863d0d6a1a74664863b0046143c1bd85df01060a3c6208cd503ca097c0fd84bd09821334265839507d214e429985bd0c3e17ec39887330d2619ac3678215056e0b2c362844d009e01fc1c8812105f104c60118d12825f051c2ee899309fe18ec1f489128037355c00d412b8556004a094cdb70c721aa431e86650052189c69d83bd085e06ea07bc4b102a605ec09880f71aee24c207bc4b101ed049e26680fc824b1f340ce88da810f0f2c53a4069810e2fc201ac2631a1e31ac31a81fb188e01a401a8c56822b046408a83d91aee29c4091c0b11855047e2d68b86823b0e141c082c681e3178c714814b19a618f431d83e507d2330c62f804308fa3b4c1de80f081bf258406f41198b5a309a08bc9fd18620d5c53b40f782f626b407b849e822b000c600411180062c52087ca791866080c5a2410980062c7a082c6a702ba040a063c003138d030602583d5005a030415580c7076d03fe0018ba681fb31746db40fb9aee273207cc3bd09e629ba01eccc909be311c01e40f584823512079c01d19d103be0928a3881db28a469a8a7881d3192c4fd40e3845234fa06fc4ef04ae20fa06ec00118ad035e538803d1855035654a804915c103460018c06819f000c5ba40cd9a1e18f46618241040a131414785490c32147a065c00313c503265428b1481830f54025802d0181031e4b786cd01bd03160a580c481830edc66d896f03e6031c21480c11c11031e11581e8818b384438240c18b2e13b205dc241137d02d611d8241136902260448724816730bc53980b1919207ec13182410e0612f429784f31bf61c3c38a86370c921c7201ec2410a6a098c20887031192315c26b871719060b442b181e71c0200f41af86f6815f11c41ce40ad834a22ba052c01d079a39a2028c0510bee100425686b9014a34f4346825909e61c846cd83ba8153100c0314067970a019c5bc40a580a212b420685f70d821ae469e84df0d1a13cc35883bb07d20b52033c3f9010a12b42fb80050966019c46e8375192a180c622408787962e52041c23d010502160028b8a81070de46db407f8c2a183419c406791ba182445240658fea338a031c4af06b1017e02f876d102a0c6440e405f80be0cbc18e886680bf1e4c18b878480b70ef456283c080a702a405d404f847e0cda022c2d3020900c61f88004804f0ffc0d74025802e2f7200cc54104b900564f084af13c9004e1308d9e800b00141064011974a271c0dc8ba8801b2d746838b4a800b01fc002800d0a0621242e9857b1936137425d80111a6e07842968cad0b4e37243df859c802315ec28181b2801b00142bd807f09ba140c4248d2b19360ff46bb84bb001a34dc2fe81e10a5a32b46e483bb089e170402780a0801b00142bd807f09ba37b428188491a56140c64d86070b32164c11785031936014402783bb103625bc15f81c91479002e25689f914e62fac1ab8c2c800b0fe403f800b000a094400683f509760f84008843f00ca009400a80130c02061400c859d089e129200cc5e505fa3afa009c2510caa012c08882c702fe114c60c83b700ce318a008c07f000a002c00880130702) (ReplayFast.packedGroup 6 0x1ce4070401b812e270200cc58107a61a1c2818453089e15c464d85fd043a134c29740158b020f4c636401383f63a52008ca3300662822005c01712ce2d7a000c00b07e600040098023012a032c0478001802200045a640118002004c01180fe8003004c01180cf0002004c0118bfe8003002c00c809500260fd4000822909c600a45bd83db198210bc00d8a99025e2e02000c00b07ea0004010863d1986025400a8b7b00160fd45c0801300160f6c0168aff097a0e94217812f153100060468a6b002200045bd40118056002a000c00b07ea2e04000801300320574089800b07b600b40088529142e0e8c06c40118016004c1ed802d074a10ec21c80010022102c020869b003205741fa8095002a009c0fd85230cfa09642bc85fd0bd6094c15287c4804f0574089802d19ba285c0238c4d0426230a008c013004602545bc80cb16f2006401780130452002c271801b07b633042178023012a0044009800b07ea008c1ed802f198210bc27180190452006c5bc808d004e000c582841b0d7618dc36c803d157203d4605403d8006383455e85ab1575006e0ae801a805f025401789c9005e2de4009800b00460f6c1fa8095007900be009808d00462de40138b05005e03fa01ec00313d226cc11d80428023000c008402f8006032200cc0190026008e00583f51aee008a00cc01901fe2eb400cc00b003200ae1fa802280330064015801300160fd4026800307b60fd404a83f3009600f41ed83f307ea0254001804b008600bc6058e5d196238a2017c3db07e60fd404a800300960114021402b80160fcc02780130056025400583f513da034c01f402b8016013c5e7804900260f6c1fa802d005600ba027c08f0016004c1fa83f3005602545e783db005a013c126802f80ee18ec62f863d198630340178c12809f1a6c5828c0d1826303c22d80c4809302540a2404581e22dda017c14b1da624fc0174043800601ec4f4403f979e01142f889f300f2095c2f1837b0cb100f65e6811b17ad002e0058b4e805708f4203402981762e0200dc1130255002e00d83f90015006e00d80238b12000200dc20d003300046bb803c802b02d401589f2801702540468b6b170627040058b79002a001400c8a79141e100c7114019880a388c54d4015802a00041068d770b1100565bc800b170e0f2c2138a9a80172e0c5bc80010016032c0298013807a0002005cb790006005408980010016004c00c805314ca0e6c59940198002044c00980050052316c02c4013811600f2005c01502ba044c0148b790002002c2c38019055608a468884e10025006600085870226006401f83d91dc2389a00cc00301a20064599400b96f200540ae81130036002c53a85ad14ed002e011840500160aac06d842f0486333a00dcd7702620342005c4050046013c120800a80332cd40944015802a27dc00a8a7116f2000c00a801b000a044c01480190092010c0718c0080870014061805a80332cf400c8c2a802b2de4000805f002a014c06540158036017c002811300522de4021806114f200545144043800a038c0214061880a008c1cd8063164d017e4e08b790036001471d8113005236dc31b86bb00b2012402d8a751a0a29e202dc023080a36bc224806900b6093c0fd8e1c80b336dc31b86bb0046043c2428d05010e00645a04043895e000c0118043001a1022021c00314a602a4534401b96f20004001801b0086014c600404380360004021805387b200fc2918e2680872de40018bcb01a2000c02580cb0296178c714804300b1012e6778bd70482274a00dcb79003630a408c89c28037017c5bc80570036014c5eb401b822e178c025801b02b5012e0a58cd307d2012a02fc6a312862712029cbd50b5a2752025c5e3009611f436e86df198633b47698e290986006c4c8404b8086006c4c64043804631046f783950085002e00588e0808b08dc11f8b38807f00a40898d3e807b1634002858a806b18f401e8634805702d411c8b38801725840578c4080032d3c00583f500160fe404a8b79041a002c033808d000a00d40228279000226f44c689f704c600ac2578cbb10b61ae40d281910342311c42987df01c61d1462b8ea101ca00fc70283548003002c0028067011a08345bc8045006a012c51a8b6d080612bc7068cbb0d761ae431b8c4718ae000457380d480972de40058005041a019c022803508062e0c01184af1c1a39d40a08a9b00922b92022c0351382100c046804514e212bc5428a28808b121c0228be9080612bc1cd8cbb1c1a1aec35c806f0c6e311c06e8ae6808b0114011826308062cf4101823903fe343c613863d07b2017a022c39b163100d60468a79011a00d44ff8bf1080a00ac02280e3022630ac7118ace808b008c2028069199e3a346d58e69085e1aec25e86371af604dc0d48d551542051c5c7403594f227fc5a2839b185500860738d0f00e62cdc0a38a8e802b12bc00a401984722b541de803480172e2404a800b07e62d3c00c85dd17050066030830d001600640108b790362015c10683d5008a390403f804b022606840cf8083088238242e984e90bd5012e59581fb0432012c155805302ba030406d85b10bd63ac408e88330baa174c1b9834704b208d4144867f199232ac360854707ca106a025c3d50096020c70484e911d60edc2f5896f15be17546bf40838b62)) (q (ReplayFast.packedGroup 6 0xfe40014001801e027c0028001006e007c008c00b11562d3a002c3ef170600046c18635188e027c1f883ed177600146f1400b971600141f6800e800b2dac002802707e22e24002c07d0016003c01c8005013a0042002c00b001e001404e80150aca02dc03e894700722ee42d183cf17fa1ab40098b20802b002c03e8045001e026404e88fb0c8200e44fd4011927619045c3400b96d6002c5ba800d005e001405b840b002209046b686351276311c1e18075029a0aca008c02f0aca2d3a006c09d001d002e0188b88800f027c007400580622dac5c48a9b000200140038565170e19045a74007800a0004003800b0c82010a005c09913f5001e0028001000e006c3208010800b0014000802f001615fc00680151246109c25e83bd0032140c1eb85ed0a560bb401f8032803310d400c8565174d005600583ef170500361e1801d07de109c0538bb480170004017807100ae15945a3400595360014000800d002a002c0108923098630b2010cc370aca19045df400b80020054006800b004210d40118019176d008e2138923097a10d46b18057180600f459f4021801a00146124015801a002c04c89f8801b003419980051705003600a800b8052002c0028565001a00ac012843500330904097400d86660032005c0290042001400080410c82006c005800d086a306c3558c5f0b55002e01b83c3001a0ef421a845b003212ac2d58503076a1b5c223800a800b0fbc0148001005e011c0028020803b00746f886390c6218d43578c47048200dc036837f1a72361412f825b01d60122002c01d1be218e43188635188e090401b805700da0ebc0328ceb02ce05b40b5825b009200640028d91004501261c682410786319403a892b1b5202e41058ad2808f159400440458082010e04f8099139101060038011812e0022000c93b013a31dc00080108073027c0204013803a00dc676863319c600e46bd8d1700ba08d409b8013152501062bf850300aa1c2201fc6010842107c0fc84a0807b088c1eb40138202004a005c40f001500e64778ce2806734dc163402f938200b604c800e8007000c609402b80063052014c003157d00960018bb08047000c571402180062df200dc00316fd00660018bfe802b02644e04011800624e2007c00316f100360018c0c8013000c5d6400793d6000e00384130002000a003c09b000724ec0078003001200340038241002e19344b28ee50111003e0078b86800f001c4e0400f800e003c4e0400787ee001a007c071019e000c004827f08260284008800f000e1c0400680030012005c4718c2e8023001c1e98a6f09e6003400180090e4a18dc35d863d09be330c2018535192237f43068560801f001c380800d00060024610825917160044392400d97120fd4003cb6b0007000c49d4005801e25bc1db8ec507bd000e0038003082609fc0068005000e0f3401b8d6901e6082c12d87f918a610141e684190d72311c39480e517061bc4725400d87f62d1a002c0070006104c13f80ee800724ec0118007146e28e476b83f9000e0054006800308260014604400d800609fc00e83cd0806358424280a5199e1aec11c84bd085e18dc3978137001a2c545bb8d5502e50036038800c802b0fe4003801b0042104c2a08015082600140128239046a00a400e83cd095e107435d8019020a2d12014ce39004b30ac1e68427004a29e2010c01d079a100c6b08a37090a029466786bb047a08e425e86370e5e04dc1e68b5f085e28ec2138a291aaa283a00dc0230042006c1e68d6100a2309200dc3cd000e358435d86370e5e1af431886c10c52100c052801d199e1684242823900d60e4c1c68413084e10c423783eb0a7614f400d862b0a1e083c67b86db0ca20f7c01c810714de0b6c11640218042008e20980848043104c0038c2104b200741e683930806358424280a5199e1aec36082390c6e332426f86290e5e0084287820f0c360a3427985670c261482010c06b1706006e2d0838d02dd00666158427159d001e5a78097000e00240da89c0802b2e340028b8e800f025c2098009000e270400280a6800f02445c58403002a002400e83cd071a270403580071a0a19ec73184bf098e1aec28a8ccf0c6e35ec00c814b086211bc1f5853d04921a243384019879a001c68286bb0c6e35ec201801d199e398c25e867b14e204dc21784030a2a08d40798c5303f6040405f8b1b19462a7200ac0090aca2702004c00916d5004631e863709be1aec6fd80f91ac1002600483f3170500260048b4e8017311c3468c4f09260964756400992762dac00a8091012e0024008800b138100464e08009002e100c03183f517ad00262318009138214d41868403003228fc2a289830d7618dc3c58d83142a00445104019802e100c01b8019170e0f4465c8da11c421d6435d86b904ca099c1088637188e1e2c64c8080803301ac29a85410ab6121c23584130b0a12cc010400988c6033c4e0846b001228e458c8017048a0e6200ac09116d628e400a8b8a8013117c271822307a63304125871315ae002427883b70b72028a00ac01b0006008c5ba8b8700320052011c017006e10140114027800a2e22011c3d11972368401186b91c4a311c1008211010205b40b58e2e8047005c01b840507a232e46d086bb0d721d647128637188e08043c5808106b603940b840218952) (q (ReplayFast.packedGroup 3 0x29c5b54003971200041f9800b0822098c120848904fe00344ad80051ad90006007809f001a000c0008007001224544bc8947000a1a6c120803b00ed0026003800d0016000c000801700122b345dd869b143e203c5844009802e00dc0084007801600344b98c2902762ed2002c00b001a00d44a340039276000c0058b89006e005c455800880070fd45b580011536000c0038b85002e0012003c007002e002c20880ab0012287c1318643091218dc3538235047235ec09b8e3b1632040c086812d07860a645ba4009800e2d3a002cb83065a2b92001c00b0006005c01b88ab0009000e71a80090aca000a002c3ef0007) (ReplayFast.packedGroup 0 0x2024c0074001947200b44e0800f07e200041f98003169e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20684 : (runProg 6 (evenMask 217) (s20684,get4 s20684 0) p20684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h44 h56 h72 h80 h85 h102 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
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
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u64 := (R (R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108) u128 128)
  have good : Claims4 f s20684 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5402,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z999,Z7022,Z999,Z999⟩,⟨(R u37 Z1960 37),(R (R Z7776 u44 44) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z3257⟩,⟨⟨(R Z322 u8 8),(R Z5659 u56 56),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1202,Z7170,Z1202,Z1202⟩,(R u102 Z2366 102),Z3550⟩,⟨⟨Z565,(R (R Z6735 u21 21) u85 85),Z565,Z565⟩,⟨Z1489,Z7373,Z1489,Z1489⟩,Z2623,Z3809⟩,⟨⟨(R u80 Z758 80),Z6872,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1635 80),(R (R Z7609 u21 21) u85 85),(R u80 Z1635 80),(R u80 Z1635 80)⟩,Z2892,Z5116⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5457,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1027,(R (R Z7082 u21 21) u85 85),Z1027,Z1027⟩,⟨(R u102 (R u72 Z2053 72) 102),Z7812,(R u102 (R u72 Z2053 72) 102),(R u102 (R u72 Z2053 72) 102)⟩,(R u64 (R Z3290 u56 56) 64)⟩,⟨⟨(R u72 Z402 72),Z5723,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R Z1331 u25 25),(R (R Z7225 u21 21) u85 85),(R Z1331 u25 25),(R Z1331 u25 25)⟩,(R (R Z2432 u103 103) u109 109),Z3615⟩,⟨⟨Z624,Z6770,Z624,Z624⟩,⟨Z1510,(R (R Z7505 u44 44) u108 108),Z1510,Z1510⟩,(R Z2672 u56 56),Z3840⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z6913,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1752,Z7648,Z1752,Z1752⟩,(R u57 Z2954 57),(R Z5144 u56 56)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5503 u56 56),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1111,(R (R Z7104 u21 21) u85 85),Z1111,Z1111⟩,(R Z2166 u108 108),Z3382⟩,⟨⟨Z475,Z5773,Z475,Z475⟩,⟨(R u91 Z1387 91),Z7266,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2547,Z3694⟩,⟨⟨Z680,(R (R Z6814 u21 21) u85 85),Z680,Z680⟩,⟨Z1538,(R (R Z7548 u44 44) u108 108),Z1538,Z1538⟩,Z2753,Z4959⟩,⟨⟨Z913,(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),Z913,Z913⟩,⟨Z1821,Z7674,Z1821,Z1821⟩,Z3093,Z5178⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5571,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1157,Z7133,Z1157,Z1157⟩,(R u37 Z2285 37),Z3465⟩,⟨⟨Z511,Z5851,Z511,Z511⟩,⟨(R u91 Z1422 91),(R (R Z7322 u21 21) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2582,Z3750⟩,⟨⟨(R u80 Z713 80),(R (R Z6849 u44 44) u108 108),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u91 Z1580 91),(R (R Z7582 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2827 u56 56),Z5089⟩,⟨⟨Z935,Z7001,Z935,Z935⟩,⟨(R u37 Z1878 37),Z7742,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u64 Z3174 64),Z5251⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5414 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,(R (R Z7040 u21 21) u85 85),Z1005,Z1005⟩,⟨(R u37 Z1970 37),(R (R Z7780 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R Z5689 u56 56),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z7202 u21 21) u85 85),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2385,Z3574⟩,⟨⟨(R Z589 u44 44),Z6742,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7380 u44 44) u108 108),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,Z2639,Z3814⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z6890,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u80 Z1649 80),(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R Z2909 u128 128),Z5125⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5463,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1031,(R (R Z7088 u44 44) u108 108),Z1031,Z1031⟩,⟨(R u121 Z2093 121),(R (R Z7820 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3326⟩,⟨⟨(R u65 Z434 65),Z5736,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,Z7234,Z1348,Z1348⟩,Z2437,Z3635⟩,⟨⟨Z650,(R (R Z6793 u21 21) u85 85),Z650,Z650⟩,⟨Z1514,Z7516,Z1514,Z1514⟩,Z2686,Z3866⟩,⟨⟨Z830,(R (R Z6925 u44 44) u108 108),Z830,Z830⟩,⟨Z1786,Z7654,Z1786,Z1786⟩,(R u121 Z2974 121),Z5150⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5507,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1117 u21 21),(R (R Z7111 u44 44) u108 108),(R Z1117 u21 21),(R Z1117 u21 21)⟩,(R (R Z2193 u44 44) u59 59),Z3390⟩,⟨⟨Z488,Z5787,Z488,Z488⟩,⟨(R u27 Z1395 27),(R (R Z7272 u44 44) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2557,Z3713⟩,⟨⟨Z690,Z6823,Z690,Z690⟩,⟨Z1548,(R (R Z7568 u21 21) u85 85),Z1548,Z1548⟩,(R (R Z2779 u38 38) u56 56),(R Z5017 u56 56)⟩,⟨⟨Z921,(R (R Z6975 u44 44) u108 108),Z921,Z921⟩,⟨Z1828,Z7693,Z1828,Z1828⟩,(R (R Z3102 u108 108) u123 123),Z5184⟩⟩,⟨⟨⟨Z191,Z5596,Z191,Z191⟩,⟨(R Z1170 u21 21),Z7143,(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u37 Z2294 37),Z3509⟩,⟨⟨(R u27 Z524 27),(R Z5858 u56 56),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1427 91),(R (R Z7329 u21 21) u85 85),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2587,Z3775⟩,⟨⟨Z739,(R (R Z6856 u44 44) u108 108),Z739,Z739⟩,⟨(R u91 Z1591 91),(R (R Z7589 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2837,Z5093⟩,⟨⟨(R u27 Z954 27),Z7006,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1885 37),(R (R Z7748 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z3204,(R Z5308 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5432,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1009,Z7051,Z1009,Z1009⟩,⟨(R u37 Z1974 37),(R (R Z7799 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u64 Z3270 64)⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z5703 u56 56),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨Z1232,(R (R Z7208 u44 44) u108 108),Z1232,Z1232⟩,Z2401,Z3586⟩,⟨⟨(R u80 Z596 80),Z6754,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1502,(R (R Z7489 u21 21) u85 85),Z1502,Z1502⟩,Z2649,Z3823⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z6897,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7624 u21 21) u85 85),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z5131⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5479,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1040,(R (R Z7095 u21 21) u85 85),Z1040,Z1040⟩,⟨Z2122,(R (R Z7827 u44 44) u108 108),Z2122,Z2122⟩,Z3353⟩,⟨⟨(R u65 Z447 65),(R Z5748 u56 56),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1354 u89 89),Z7244,(R Z1354 u89 89),(R Z1354 u89 89)⟩,(R u80 Z2465 80),Z3644⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z6803,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1518,Z7528,Z1518,Z1518⟩,Z2697,Z3882⟩,⟨⟨Z883,Z6947,Z883,Z883⟩,⟨Z1799,Z7662,Z1799,Z1799⟩,(R u121 Z2978 121),(R Z5161 u56 56)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5535,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1139,Z7118,Z1139,Z1139⟩,Z2211,Z3432⟩,⟨⟨Z497,(R Z5812 u56 56),Z497,Z497⟩,⟨(R u27 Z1399 27),Z7279,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2568,Z3721⟩,⟨⟨(R u80 Z700 80),(R (R Z6832 u44 44) u108 108),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1552,(R (R Z7572 u21 21) u85 85),Z1552,Z1552⟩,(R u102 Z2795 102),Z5077⟩,⟨⟨Z926,Z6982,Z926,Z926⟩,⟨Z1837,(R (R Z7712 u44 44) u108 108),Z1837,Z1837⟩,(R u57 Z3123 57),Z5190⟩⟩,⟨⟨⟨Z247,Z5610,Z247,Z247⟩,⟨Z1184,(R (R Z7152 u44 44) u108 108),Z1184,Z1184⟩,Z2341,Z3530⟩,⟨⟨(R u91 Z546 91),(R Z5871 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1446,Z7343,Z1446,Z1446⟩,Z2593,Z3784⟩,⟨⟨(R Z747 u16 16),Z6861,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1598 91),(R (R Z7594 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R Z2853 u103 103) u117 117),Z5100⟩,⟨⟨(R u91 Z971 91),Z7012,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u102 (R u101 Z1934 101) 102),(R (R Z7752 u44 44) u108 108),(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩,(R Z3208 u128 128),Z5350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5442,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1018,Z7057,Z1018,Z1018⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z7805,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u64 Z3277 64)⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z5715,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1249,(R (R Z7219 u21 21) u85 85),Z1249,Z1249⟩,Z2414,Z3596⟩,⟨⟨(R u80 Z608 80),Z6760,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1506,(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),Z1506,Z1506⟩,Z2662,Z3833⟩,⟨⟨(R u80 Z816 80),Z6906,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R Z1734 u38 38),(R (R Z7636 u44 44) u108 108),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u121 Z2940 121),Z5138⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5491,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1107,(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),Z1107,Z1107⟩,⟨Z2152,Z7837,Z2152,Z2152⟩,Z3375⟩,⟨⟨Z463,Z5752,Z463,Z463⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7259,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R u57 Z2499 57),Z3689⟩,⟨⟨Z676,(R (R Z6810 u21 21) u85 85),Z676,Z676⟩,⟨Z1526,Z7543,Z1526,Z1526⟩,(R u37 Z2708 37),(R Z4659 u56 56)⟩,⟨⟨Z901,(R (R Z6959 u21 21) u85 85),Z901,Z901⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7669 u44 44) u108 108),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u121 Z2982 121),(R Z5174 u56 56)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5550,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1148,Z7124,Z1148,Z1148⟩,(R (R Z2221 u108 108) u123 123),Z3443⟩,⟨⟨Z507,(R Z5847 u56 56),Z507,Z507⟩,⟨(R u27 Z1403 27),Z7310,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2577,Z3743⟩,⟨⟨Z704,Z6840,Z704,Z704⟩,⟨(R u27 Z1565 27),(R (R Z7576 u21 21) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R Z2801 u117 117),Z5083⟩,⟨⟨Z931,Z6988,Z931,Z931⟩,⟨Z1854,(R (R Z7716 u44 44) u108 108),Z1854,Z1854⟩,(R (R Z3155 u109 109) u117 117),Z5215⟩⟩,⟨⟨⟨(R Z272 u38 38),Z5636,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1197 u85 85),(R (R Z7156 u44 44) u108 108),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R Z2351 u38 38),Z3542⟩,⟨⟨(R u91 Z555 91),Z6723,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1473 u21 21) u25 25),Z7354,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,Z2604,Z3791⟩,⟨⟨(R u80 Z753 80),(R (R Z6866 u44 44) u108 108),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1617,(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),Z1617,Z1617⟩,(R (R Z2858 u103 103) u117 117),(R Z5111 u56 56)⟩,⟨⟨Z985,(R (R Z7017 u44 44) u108 108),Z985,Z985⟩,⟨(R u102 (R u101 Z1939 101) 102),Z7759,(R u102 (R u101 Z1939 101) 102),(R u102 (R u101 Z1939 101) 102)⟩,Z3231,(R Z5378 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5404 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1001,Z7023,Z1001,Z1001⟩,⟨(R u37 Z1961 37),(R (R Z7777 u44 44) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R Z323 u8 8),Z5661,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1203,Z7177,Z1203,Z1203⟩,Z2374,Z3551⟩,⟨⟨Z579,Z6736,Z579,Z579⟩,⟨(R (R Z1494 u85 85) u89 89),Z7374,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2626,Z3810⟩,⟨⟨(R u80 Z759 80),Z6878,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u80 Z1640 80),(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2898,Z5120⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5460 u56 56),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1028,Z7083,Z1028,Z1028⟩,⟨(R u57 Z2067 57),Z7815,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3317⟩,⟨⟨Z406,Z5732,Z406,Z406⟩,⟨Z1344,Z7228,Z1344,Z1344⟩,(R Z2433 u103 103),Z3620⟩,⟨⟨Z640,Z6771,Z640,Z640⟩,⟨Z1511,Z7506,Z1511,Z1511⟩,Z2680,Z3854⟩,⟨⟨(R u80 Z822 80),(R (R Z6919 u21 21) u85 85),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u102 Z1755 102),Z7649,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u57 Z2955 57),Z5145⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5504 u56 56),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1112,(R (R Z7105 u21 21) u85 85),Z1112,Z1112⟩,Z2168,Z3384⟩,⟨⟨Z478,(R Z5775 u56 56),Z478,Z478⟩,⟨(R u91 Z1388 91),Z7267,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2553,Z3696⟩,⟨⟨Z681,(R (R Z6815 u21 21) u85 85),Z681,Z681⟩,⟨Z1539,(R (R Z7549 u44 44) u108 108),Z1539,Z1539⟩,Z2758,Z4964⟩,⟨⟨Z914,(R (R Z6965 u21 21) u85 85),Z914,Z914⟩,⟨Z1822,Z7675,Z1822,Z1822⟩,(R (R (R Z3099 u108 108) u123 123) u128 128),(R Z5179 u56 56)⟩⟩,⟨⟨⟨(R u72 Z184 72),Z5587,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1158,Z7134,Z1158,Z1158⟩,(R u37 Z2287 37),Z3483⟩,⟨⟨Z512,Z5852,Z512,Z512⟩,⟨(R u91 Z1423 91),(R (R Z7324 u21 21) u85 85),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2583,Z3754⟩,⟨⟨Z714,Z6850,Z714,Z714⟩,⟨(R u91 Z1584 91),(R (R Z7584 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2829 u56 56),Z5090⟩,⟨⟨(R u27 Z938 27),(R (R Z7002 u44 44) u108 108),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u37 Z1879 37),Z7743,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z3178,(R Z5264 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5415,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1006,Z7041,Z1006,Z1006⟩,⟨(R u37 Z1971 37),Z7784,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u64 Z3265 64)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5691,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R (R Z1225 u8 8) u56 56),Z7203,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2388,Z3575⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z6744,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R (R Z1499 u85 85) u89 89),Z7383,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R Z2644 u123 123),Z3816⟩,⟨⟨(R u80 Z807 80),Z6892,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1654 u128 128),(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R Z2910 u128 128),Z5127⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5466,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1033,Z7089,Z1033,Z1033⟩,⟨(R u121 Z2106 121),(R (R Z7821 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3341⟩,⟨⟨(R u65 Z437 65),Z5737,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1350,Z7235,Z1350,Z1350⟩,(R u64 Z2438 64),Z3637⟩,⟨⟨Z656,Z6798,Z656,Z656⟩,⟨Z1515,Z7519,Z1515,Z1515⟩,Z2694,Z3868⟩,⟨⟨(R (R Z852 u21 21) u25 25),Z6926,(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨Z1787,Z7655,Z1787,Z1787⟩,(R u121 Z2975 121),(R Z5153 u56 56)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5508,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1132,Z7112,Z1132,Z1132⟩,(R (R Z2194 u44 44) u59 59),Z3401⟩,⟨⟨Z491,(R Z5798 u56 56),Z491,Z491⟩,⟨(R u27 Z1396 27),(R (R Z7274 u44 44) u108 108),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2558,Z3716⟩,⟨⟨Z691,Z6824,Z691,Z691⟩,⟨Z1549,(R (R Z7569 u21 21) u85 85),Z1549,Z1549⟩,(R u102 Z2791 102),(R Z5038 u56 56)⟩,⟨⟨Z923,Z6976,Z923,Z923⟩,⟨Z1830,(R (R Z7698 u44 44) u108 108),Z1830,Z1830⟩,(R (R (R Z3103 u108 108) u123 123) u128 128),(R Z5187 u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5601,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1174 u21 21),(R (R Z7145 u44 44) u108 108),(R Z1174 u21 21),(R Z1174 u21 21)⟩,Z2329,Z3510⟩,⟨⟨(R u27 Z531 27),(R Z5863 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1428 91),Z7333,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2588,Z3776⟩,⟨⟨Z742,Z6857,Z742,Z742⟩,⟨(R u91 Z1592 91),(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2839,Z5095⟩,⟨⟨(R u91 Z964 91),(R (R Z7009 u44 44) u108 108),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7749 u44 44) u108 108),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R Z3205 u128 128),Z5333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5436,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1011,Z7054,Z1011,Z1011⟩,⟨Z2011,(R (R Z7800 u44 44) u108 108),Z2011,Z2011⟩,(R u64 Z3271 64)⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z5710,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u72 Z1233 72),(R (R Z7215 u21 21) u85 85),(R u72 Z1233 72),(R u72 Z1233 72)⟩,Z2403,Z3591⟩,⟨⟨(R u80 Z602 80),Z6756,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1503,(R (R Z7491 u21 21) u85 85),Z1503,Z1503⟩,Z2651,Z3824⟩,⟨⟨(R u80 Z813 80),Z6898,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1712,(R (R Z7627 u21 21) u85 85),Z1712,Z1712⟩,(R u121 Z2931 121),(R Z5134 u56 56)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5481,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1041,(R (R Z7096 u21 21) u85 85),Z1041,Z1041⟩,⟨Z2134,(R (R Z7828 u44 44) u108 108),Z2134,Z2134⟩,Z3359⟩,⟨⟨(R u65 Z450 65),(R Z5749 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1355 u89 89),Z7249,(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R (R Z2482 u108 108) u128 128),Z3645⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z6806 u21 21) u85 85),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1519,(R (R Z7532 u44 44) u108 108),Z1519,Z1519⟩,Z2699,Z3883⟩,⟨⟨Z887,Z6950,Z887,Z887⟩,⟨Z1811,Z7663,Z1811,Z1811⟩,(R u121 Z2979 121),Z5162⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5538 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1144 u85 85),Z7119,(R Z1144 u85 85),(R Z1144 u85 85)⟩,Z2214,Z3433⟩,⟨⟨Z501,(R Z5833 u56 56),Z501,Z501⟩,⟨(R u27 Z1400 27),Z7287,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2570,Z3722⟩,⟨⟨(R u80 Z701 80),Z6833,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1553,(R (R Z7573 u21 21) u85 85),Z1553,Z1553⟩,(R u102 Z2796 102),Z5079⟩,⟨⟨Z927,Z6983,Z927,Z927⟩,⟨Z1847,(R (R Z7713 u44 44) u108 108),Z1847,Z1847⟩,(R u121 Z3132 121),Z5191⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z5613 u56 56),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1193,(R (R Z7153 u44 44) u108 108),Z1193,Z1193⟩,Z2342,Z3531⟩,⟨⟨(R u91 Z548 91),Z6713,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1468 u21 21) u25 25),Z7347,(R (R Z1468 u21 21) u25 25),(R (R Z1468 u21 21) u25 25)⟩,Z2594,Z3786⟩,⟨⟨(R Z749 u16 16),(R (R Z6863 u44 44) u108 108),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1603,(R (R Z7595 u21 21) u85 85),Z1603,Z1603⟩,(R (R Z2855 u103 103) u117 117),Z5104⟩,⟨⟨(R u91 Z977 91),Z7013,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u102 (R u101 Z1936 101) 102),Z7754,(R u102 (R u101 Z1936 101) 102),(R u102 (R u101 Z1936 101) 102)⟩,(R Z3210 u128 128),Z5366⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5443,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1019,Z7062,Z1019,Z1019⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7806,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z5716,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1307,(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),Z1307,Z1307⟩,Z2427,Z3602⟩,⟨⟨Z618,Z6761,Z618,Z618⟩,⟨Z1507,(R (R Z7495 u21 21) u85 85),Z1507,Z1507⟩,Z2663,Z3835⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z6909,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R Z1735 u38 38),(R (R Z7645 u44 44) u108 108),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u121 Z2942 121),Z5139⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5492,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1108,(R (R Z7101 u21 21) u85 85),Z1108,Z1108⟩,⟨Z2163,Z7838,Z2163,Z2163⟩,Z3376⟩,⟨⟨Z466,Z5768,Z466,Z466⟩,⟨(R u91 Z1379 91),Z7260,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R Z2537 u97 97) u117 117),Z3690⟩,⟨⟨Z677,(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),Z677,Z677⟩,⟨Z1527,Z7544,Z1527,Z1527⟩,(R u37 Z2712 37),Z4914⟩,⟨⟨Z909,(R (R Z6960 u21 21) u85 85),Z909,Z909⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7670 u44 44) u108 108),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2998,Z5175⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5568 u56 56),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1154,Z7129,Z1154,Z1154⟩,(R u37 Z2278 37),Z3451⟩,⟨⟨Z508,(R Z5848 u56 56),Z508,Z508⟩,⟨(R u27 Z1404 27),(R (R Z7313 u44 44) u108 108),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2578,Z3746⟩,⟨⟨(R u80 Z708 80),(R (R Z6841 u44 44) u108 108),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u27 Z1570 27),(R (R Z7578 u21 21) u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2806,(R Z5084 u56 56)⟩,⟨⟨Z932,Z6993,Z932,Z932⟩,⟨Z1860,Z7719,Z1860,Z1860⟩,Z3158,Z5220⟩⟩,⟨⟨⟨(R u72 Z285 72),(R Z5639 u56 56),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1198 u85 85),Z7159,(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R Z2353 u38 38),Z3543⟩,⟨⟨(R u91 Z557 91),(R (R Z6724 u44 44) u108 108),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1476,Z7359,Z1476,Z1476⟩,Z2606,Z3792⟩,⟨⟨(R u80 Z754 80),(R (R Z6867 u44 44) u108 108),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u64 Z1621 64),(R (R Z7606 u21 21) u85 85),(R u64 Z1621 64),(R u64 Z1621 64)⟩,Z2886,Z5112⟩,⟨⟨Z989,(R (R Z7018 u44 44) u108 108),Z989,Z989⟩,⟨(R u102 (R u101 Z1940 101) 102),Z7760,(R u102 (R u101 Z1940 101) 102),(R u102 (R u101 Z1940 101) 102)⟩,(R Z3237 u59 59),(R Z5399 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5408 u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1002,Z7027,Z1002,Z1002⟩,⟨(R u37 Z1962 37),(R (R Z7778 u44 44) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R Z324 u8 8),(R Z5668 u56 56),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1206,(R (R Z7181 u44 44) u108 108),Z1206,Z1206⟩,(R Z2378 u109 109),Z3564⟩,⟨⟨(R Z586 u16 16),Z6738,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1495 u85 85) u89 89),Z7375,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2627,Z3811⟩,⟨⟨(R u80 Z760 80),(R (R Z6888 u21 21) u85 85),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u80 Z1644 80),(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R Z2906 u128 128),(R Z5123 u56 56)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5461,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1029,Z7086,Z1029,Z1029⟩,⟨(R u57 Z2074 57),(R (R Z7818 u44 44) u108 108),(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3319⟩,⟨⟨(R u1 Z411 1),(R Z5734 u56 56),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1345,Z7229,Z1345,Z1345⟩,(R (R Z2434 u103 103) u109 109),Z3632⟩,⟨⟨Z642,(R (R Z6772 u44 44) u108 108),Z642,Z642⟩,⟨Z1512,Z7510,Z1512,Z1512⟩,Z2682,Z3861⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z6921,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1762 u97 97),Z7652,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u57 Z2956 57),Z5146⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5505 u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1114,Z7108,Z1114,Z1114⟩,(R Z2169 u108 108),Z3385⟩,⟨⟨Z480,(R Z5783 u56 56),Z480,Z480⟩,⟨(R u91 Z1390 91),Z7269,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2554,Z3703⟩,⟨⟨Z688,Z6819,Z688,Z688⟩,⟨Z1545,(R (R Z7550 u44 44) u108 108),Z1545,Z1545⟩,(R (R Z2776 u38 38) u56 56),(R Z4975 u56 56)⟩,⟨⟨Z918,(R (R Z6968 u21 21) u85 85),Z918,Z918⟩,⟨Z1824,Z7678,Z1824,Z1824⟩,(R (R Z3100 u123 123) u128 128),Z5180⟩⟩,⟨⟨⟨(R u72 Z185 72),Z5591,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1167,(R (R Z7138 u44 44) u108 108),Z1167,Z1167⟩,(R u37 Z2290 37),Z3495⟩,⟨⟨(R u27 Z518 27),(R Z5853 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1424 91),(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2585,Z3756⟩,⟨⟨Z722,Z6851,Z722,Z722⟩,⟨(R u91 Z1586 91),(R (R Z7585 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2830 u56 56),Z5091⟩,⟨⟨(R u27 Z941 27),Z7003,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1880 37),Z7744,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z3193,(R Z5273 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5417,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1007,Z7042,Z1007,Z1007⟩,⟨(R u37 Z1972 37),(R (R Z7797 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5692,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R (R Z1226 u8 8) u56 56),Z7205,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,Z2389,Z3577⟩,⟨⟨(R u80 Z592 80),Z6745,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1500,Z7384,Z1500,Z1500⟩,(R Z2646 u123 123),Z3817⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R (R Z6894 u44 44) u108 108),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7620 u21 21) u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R Z2911 u128 128),Z5128⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5469 u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1037,Z7092,Z1037,Z1037⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z7823 u44 44) u108 108),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3351⟩,⟨⟨(R u65 Z441 65),Z5741,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1351,Z7238,Z1351,Z1351⟩,(R u64 Z2443 64),Z3641⟩,⟨⟨(R Z665 u69 69),(R (R Z6799 u44 44) u108 108),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1516,(R (R Z7524 u44 44) u108 108),Z1516,Z1516⟩,Z2695,Z3875⟩,⟨⟨(R u65 Z859 65),Z6927,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1788,(R (R Z7660 u44 44) u108 108),Z1788,Z1788⟩,(R u121 Z2976 121),Z5158⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5509,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1134,Z7114,Z1134,Z1134⟩,(R (R Z2195 u44 44) u59 59),Z3415⟩,⟨⟨Z492,Z5799,Z492,Z492⟩,⟨(R u27 Z1397 27),(R (R Z7275 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2560,Z3718⟩,⟨⟨(R Z694 u16 16),Z6826,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1550,(R (R Z7570 u21 21) u85 85),Z1550,Z1550⟩,(R u102 Z2793 102),Z5039⟩,⟨⟨Z924,Z6978,Z924,Z924⟩,⟨Z1831,Z7699,Z1831,Z1831⟩,Z3105,(R Z5188 u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z5604 u56 56),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1181,Z7148,Z1181,Z1181⟩,Z2332,Z3512⟩,⟨⟨(R u91 Z541 91),(R Z5869 u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1429 91),Z7339,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2589,Z3780⟩,⟨⟨Z744,Z6859,Z744,Z744⟩,⟨(R u91 Z1596 91),(R (R Z7591 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2841,(R Z5098 u56 56)⟩,⟨⟨(R u91 Z967 91),Z7010,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u102 (R u101 Z1932 101) 102),(R (R Z7750 u44 44) u108 108),(R u102 (R u101 Z1932 101) 102),(R u102 (R u101 Z1932 101) 102)⟩,(R Z3206 u128 128),Z5340⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z5439 u56 56),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1013,(R (R Z7055 u21 21) u85 85),Z1013,Z1013⟩,⟨(R (R Z2032 u38 38) u56 56),Z7803,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u64 Z3274 64)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5713 u56 56),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1238,(R (R Z7217 u21 21) u85 85),Z1238,Z1238⟩,Z2406,Z3594⟩,⟨⟨(R u80 Z603 80),(R (R Z6757 u44 44) u108 108),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1504,(R (R Z7492 u21 21) u85 85),Z1504,Z1504⟩,Z2656,Z3825⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z6899,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1726,(R (R Z7628 u21 21) u85 85),Z1726,Z1726⟩,(R u121 Z2932 121),Z5135⟩⟩,⟨⟨⟨Z88,Z5487,Z88,Z88⟩,⟨Z1095,(R (R Z7097 u21 21) u85 85),Z1095,Z1095⟩,⟨Z2135,(R (R Z7830 u44 44) u108 108),Z2135,Z2135⟩,Z3372⟩,⟨⟨(R Z455 u89 89),Z5750,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R Z1356 u89 89),Z7253,(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R u57 Z2490 57),Z3661⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z6807 u21 21) u85 85),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1520,Z7536,Z1520,Z1520⟩,(R u37 Z2703 37),Z3884⟩,⟨⟨Z890,Z6951,Z890,Z890⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7667 u44 44) u108 108),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u121 Z2980 121),Z5163⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5544,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1145 u85 85),(R (R Z7121 u44 44) u108 108),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R (R Z2219 u108 108) u123 123),Z3439⟩,⟨⟨Z504,(R Z5839 u56 56),Z504,Z504⟩,⟨(R u27 Z1401 27),(R (R Z7307 u21 21) u85 85),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2571,Z3724⟩,⟨⟨Z702,Z6835,Z702,Z702⟩,⟨(R u27 Z1559 27),(R (R Z7574 u21 21) u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u102 Z2798 102),Z5081⟩,⟨⟨Z929,(R (R Z6985 u44 44) u108 108),Z929,Z929⟩,⟨Z1848,(R (R Z7714 u44 44) u108 108),Z1848,Z1848⟩,(R u121 Z3138 121),Z5192⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z5621 u56 56),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1194,(R (R Z7154 u44 44) u108 108),Z1194,Z1194⟩,Z2348,Z3539⟩,⟨⟨(R u91 Z550 91),(R (R Z6718 u21 21) u85 85),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1469 u21 21) u25 25),Z7349,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,Z2597,Z3787⟩,⟨⟨(R u80 Z751 80),(R (R Z6864 u44 44) u108 108),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1606,(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),Z1606,Z1606⟩,(R (R Z2856 u103 103) u117 117),Z5105⟩,⟨⟨(R u91 Z980 91),Z7014,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u102 (R u101 Z1937 101) 102),Z7755,(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩,Z3211,Z5370⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5450 u56 56),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1022,Z7064,Z1022,Z1022⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z7808,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u64 Z3283 64)⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z5718,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R Z1328 u25 25),(R (R Z7221 u21 21) u85 85),(R Z1328 u25 25),(R Z1328 u25 25)⟩,(R (R Z2429 u103 103) u109 109),Z3603⟩,⟨⟨Z619,(R (R Z6766 u21 21) u85 85),Z619,Z619⟩,⟨Z1508,(R (R Z7498 u21 21) u85 85),Z1508,Z1508⟩,Z2667,Z3837⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z6910 u44 44) u108 108),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R Z1737 u38 38),Z7646,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z5141⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5493,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1109,(R (R Z7102 u21 21) u85 85),Z1109,Z1109⟩,(R Z2164 u108 108),Z3378⟩,⟨⟨Z471,(R Z5770 u56 56),Z471,Z471⟩,⟨(R u91 Z1380 91),Z7262,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2541,Z3691⟩,⟨⟨Z678,(R (R Z6812 u21 21) u85 85),Z678,Z678⟩,⟨Z1530,(R (R Z7546 u44 44) u108 108),Z1530,Z1530⟩,(R u37 Z2714 37),(R Z4917 u56 56)⟩,⟨⟨Z910,(R (R Z6961 u21 21) u85 85),Z910,Z910⟩,⟨Z1818,(R (R Z7671 u44 44) u108 108),Z1818,Z1818⟩,Z3052,Z5176⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5569,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1155,(R (R Z7130 u44 44) u108 108),Z1155,Z1155⟩,(R u37 Z2281 37),Z3462⟩,⟨⟨Z509,(R Z5849 u56 56),Z509,Z509⟩,⟨Z1420,(R (R Z7320 u21 21) u85 85),Z1420,Z1420⟩,Z2580,Z3747⟩,⟨⟨(R u80 Z709 80),Z6842,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u27 Z1571 27),(R (R Z7579 u21 21) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2819,Z5085⟩,⟨⟨Z933,(R (R Z6994 u44 44) u108 108),Z933,Z933⟩,⟨Z1867,Z7724,Z1867,Z1867⟩,(R u64 Z3172 64),Z5221⟩⟩,⟨⟨⟨Z300,(R Z5648 u56 56),Z300,Z300⟩,⟨(R Z1200 u85 85),Z7160,(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R Z2354 u38 38),Z3545⟩,⟨⟨(R u91 Z558 91),Z6727,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1477,Z7371,Z1477,Z1477⟩,(R Z2616 u59 59),Z3795⟩,⟨⟨(R u80 Z755 80),Z6869,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u64 Z1624 64),(R (R Z7607 u21 21) u85 85),(R u64 Z1624 64),(R u64 Z1624 64)⟩,Z2889,Z5113⟩,⟨⟨Z992,(R (R Z7019 u44 44) u108 108),Z992,Z992⟩,⟨(R u102 (R u101 Z1941 101) 102),Z7763,(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,Z3251,Z5400⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5412 u56 56),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1003,Z7039,Z1003,Z1003⟩,⟨(R u37 Z1969 37),(R (R Z7779 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u72 Z334 72),Z5680,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1212,Z7182,Z1212,Z1212⟩,Z2382,Z3572⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z6741 u44 44) u108 108),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1496 u89 89),(R (R Z7379 u44 44) u108 108),(R Z1496 u89 89),(R Z1496 u89 89)⟩,Z2632,Z3813⟩,⟨⟨Z776,Z6889,Z776,Z776⟩,⟨(R u80 Z1646 80),(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2908,Z5124⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5462,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1030,Z7087,Z1030,Z1030⟩,⟨Z2086,(R (R Z7819 u44 44) u108 108),Z2086,Z2086⟩,Z3322⟩,⟨⟨(R Z429 u25 25),Z5735,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨Z1347,(R (R Z7231 u44 44) u108 108),Z1347,Z1347⟩,Z2435,Z3633⟩,⟨⟨Z643,Z6774,Z643,Z643⟩,⟨Z1513,(R (R Z7515 u44 44) u108 108),Z1513,Z1513⟩,Z2683,Z3862⟩,⟨⟨(R u80 Z826 80),Z6924,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1765,(R (R Z7653 u44 44) u108 108),Z1765,Z1765⟩,(R u121 Z2973 121),Z5147⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5506,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1115,Z7109,Z1115,Z1115⟩,Z2170,Z3386⟩,⟨⟨Z484,(R Z5784 u56 56),Z484,Z484⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z7270,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2555,Z3708⟩,⟨⟨Z689,(R (R Z6822 u44 44) u108 108),Z689,Z689⟩,⟨Z1547,(R (R Z7567 u21 21) u85 85),Z1547,Z1547⟩,(R (R Z2777 u38 38) u56 56),(R Z5008 u56 56)⟩,⟨⟨Z920,Z6973,Z920,Z920⟩,⟨Z1825,(R (R Z7690 u44 44) u108 108),Z1825,Z1825⟩,(R (R (R Z3101 u108 108) u123 123) u128 128),(R Z5183 u56 56)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z5594 u56 56),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1168,Z7140,Z1168,Z1168⟩,(R u37 Z2291 37),Z3508⟩,⟨⟨(R u27 Z522 27),(R Z5857 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1425 91),(R (R Z7326 u21 21) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2586,Z3763⟩,⟨⟨Z724,Z6854,Z724,Z724⟩,⟨(R u91 Z1590 91),(R (R Z7586 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2831 u56 56),Z5092⟩,⟨⟨(R u27 Z945 27),Z7005,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1881 37),Z7745,(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z3202,(R Z5294 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5431,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1008,(R (R Z7046 u44 44) u108 108),Z1008,Z1008⟩,⟨(R u37 Z1973 37),(R (R Z7798 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u64 Z3268 64)⟩,⟨⟨(R u72 Z385 72),(R Z5694 u56 56),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R (R Z1227 u8 8) u56 56),Z7207,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2392,Z3579⟩,⟨⟨Z593,(R (R Z6751 u21 21) u85 85),Z593,Z593⟩,⟨Z1501,Z7392,Z1501,Z1501⟩,Z2647,Z3820⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z6895,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7621 u21 21) u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u57 Z2926 57),Z5129⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5474,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1038,Z7093,Z1038,Z1038⟩,⟨Z2117,(R (R Z7825 u44 44) u108 108),Z2117,Z2117⟩,Z3352⟩,⟨⟨(R u65 Z443 65),(R Z5747 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1353,Z7242,Z1353,Z1353⟩,(R u64 Z2449 64),Z3642⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z6800,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1517,Z7526,Z1517,Z1517⟩,Z2696,Z3881⟩,⟨⟨(R u65 Z866 65),Z6928,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1791,Z7661,Z1791,Z1791⟩,(R u121 Z2977 121),Z5159⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5519,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1138,Z7115,Z1138,Z1138⟩,Z2207,Z3417⟩,⟨⟨Z495,Z5800,Z495,Z495⟩,⟨(R u27 Z1398 27),(R (R Z7276 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2563,Z3719⟩,⟨⟨(R u80 Z698 80),Z6829,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1551,(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),Z1551,Z1551⟩,Z2794,(R Z5052 u56 56)⟩,⟨⟨Z925,Z6980,Z925,Z925⟩,⟨Z1834,(R (R Z7705 u44 44) u108 108),Z1834,Z1834⟩,(R u57 Z3111 57),(R Z5189 u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5606,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1183,Z7149,Z1183,Z1183⟩,Z2336,Z3527⟩,⟨⟨(R u91 Z544 91),(R Z5870 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1430 91),Z7340,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2590,Z3783⟩,⟨⟨(R Z745 u16 16),Z6860,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u91 Z1597 91),(R (R Z7593 u21 21) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2850,Z5099⟩,⟨⟨(R u91 Z970 91),Z7011,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u102 (R u101 Z1933 101) 102),(R (R Z7751 u44 44) u108 108),(R u102 (R u101 Z1933 101) 102),(R u102 (R u101 Z1933 101) 102)⟩,(R Z3207 u128 128),Z5345⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5441,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1016,Z7056,Z1016,Z1016⟩,⟨(R (R Z2033 u8 8) u38 38),Z7804,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z5714,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1245,(R (R Z7218 u21 21) u85 85),Z1245,Z1245⟩,Z2407,Z3595⟩,⟨⟨Z605,Z6758,Z605,Z605⟩,⟨Z1505,(R (R Z7493 u21 21) u85 85),Z1505,Z1505⟩,Z2661,Z3830⟩,⟨⟨(R u80 Z815 80),Z6901,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R Z1733 u38 38),(R (R Z7630 u21 21) u85 85),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u121 Z2933 121),Z5136⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5490 u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1106,(R (R Z7099 u21 21) u85 85),Z1106,Z1106⟩,⟨(R Z2140 u44 44),Z7833,(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3373⟩,⟨⟨Z459,Z5751,Z459,Z459⟩,⟨(R u27 Z1365 27),Z7254,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u57 Z2497 57),Z3663⟩,⟨⟨Z671,(R (R Z6808 u21 21) u85 85),Z671,Z671⟩,⟨Z1522,Z7540,Z1522,Z1522⟩,(R u37 Z2706 37),Z3891⟩,⟨⟨Z896,(R (R Z6952 u44 44) u108 108),Z896,Z896⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7668 u44 44) u108 108),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u121 Z2981 121),(R Z5168 u56 56)⟩⟩,⟨⟨⟨Z141,Z5548,Z141,Z141⟩,⟨Z1147,Z7122,Z1147,Z1147⟩,(R (R Z2220 u108 108) u123 123),Z3441⟩,⟨⟨Z506,Z5840,Z506,Z506⟩,⟨(R u27 Z1402 27),Z7309,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2574,Z3742⟩,⟨⟨Z703,Z6836,Z703,Z703⟩,⟨(R u27 Z1564 27),(R (R Z7575 u21 21) u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u102 Z2799 102),Z5082⟩,⟨⟨Z930,Z6986,Z930,Z930⟩,⟨Z1850,(R (R Z7715 u44 44) u108 108),Z1850,Z1850⟩,(R u121 Z3144 121),Z5214⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z5635,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1195 u85 85),(R (R Z7155 u44 44) u108 108),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R Z2350 u38 38),Z3540⟩,⟨⟨(R u91 Z554 91),Z6720,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1470 u25 25),Z7350,(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2600,Z3789⟩,⟨⟨(R u80 Z752 80),(R (R Z6865 u44 44) u108 108),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1608,(R (R Z7599 u21 21) u85 85),Z1608,Z1608⟩,(R Z2857 u103 103),Z5108⟩,⟨⟨(R u91 Z982 91),(R (R Z7016 u44 44) u108 108),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u102 (R u101 Z1938 101) 102),Z7756,(R u102 (R u101 Z1938 101) 102),(R u102 (R u101 Z1938 101) 102)⟩,(R u64 Z3219 64),Z5372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5452,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1026,Z7066,Z1026,Z1026⟩,⟨(R u102 (R u72 Z2052 72) 102),Z7810,(R u102 (R u72 Z2052 72) 102),(R u102 (R u72 Z2052 72) 102)⟩,(R u64 (R Z3286 u56 56) 64)⟩,⟨⟨(R u80 (R u72 Z399 72) 80),(R Z5721 u56 56),(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨(R Z1329 u25 25),(R (R Z7224 u21 21) u85 85),(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R (R Z2430 u103 103) u109 109),Z3613⟩,⟨⟨Z621,Z6769,Z621,Z621⟩,⟨Z1509,Z7503,Z1509,Z1509⟩,(R Z2669 u56 56),Z3839⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z6911,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u102 Z1749 102),Z7647,(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u57 Z2949 57),Z5142⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5495 u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1110,(R (R Z7103 u21 21) u85 85),Z1110,Z1110⟩,(R Z2165 u108 108),Z3380⟩,⟨⟨Z472,Z5772,Z472,Z472⟩,⟨(R u91 Z1381 91),(R (R Z7265 u44 44) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2544,Z3692⟩,⟨⟨Z679,(R (R Z6813 u21 21) u85 85),Z679,Z679⟩,⟨Z1533,(R (R Z7547 u44 44) u108 108),Z1533,Z1533⟩,(R Z2722 u21 21),(R Z4948 u56 56)⟩,⟨⟨Z911,(R (R Z6963 u21 21) u85 85),Z911,Z911⟩,⟨Z1819,Z7673,Z1819,Z1819⟩,(R (R Z3076 u44 44) u59 59),Z5177⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5570,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1156,Z7131,Z1156,Z1156⟩,(R u37 Z2284 37),Z3463⟩,⟨⟨Z510,Z5850,Z510,Z510⟩,⟨(R u91 Z1421 91),(R (R Z7321 u21 21) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2581,Z3749⟩,⟨⟨(R u80 Z710 80),Z6844,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u27 Z1572 27),(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2821,Z5086⟩,⟨⟨Z934,Z6997,Z934,Z934⟩,⟨(R Z1870 u108 108),(R (R Z7741 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u64 Z3173 64),(R Z5231 u56 56)⟩⟩,⟨⟨⟨(R Z321 u8 8),Z5656,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1201,Z7167,Z1201,Z1201⟩,(R Z2355 u38 38),Z3546⟩,⟨⟨Z560,Z6734,Z560,Z560⟩,⟨Z1483,Z7372,Z1483,Z1483⟩,(R Z2618 u59 59),Z3799⟩,⟨⟨(R u80 Z757 80),Z6870,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1627 u16 16),(R (R Z7608 u21 21) u85 85),(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2891,Z5115⟩,⟨⟨Z995,(R (R Z7020 u44 44) u108 108),Z995,Z995⟩,⟨(R u37 Z1959 37),(R (R Z7769 u44 44) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z3252,Z5401⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20684 ok20684)
