import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s32359 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 11811553316) (lf 57349)) (node (lf 122606218076303) (lf 98966515908636) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472885) (lf 78068748419086) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332690051105) (lf 8560081960708442816524) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 756688309476966532) (lf 3522871) (lf 891820483728162884) (lf 756688309476966532)) (node (lf 11745419399) (lf 136354743648356) (lf 11745419399) (lf 11745419399)) (node (lf 565315) (lf 1112510066051481648) (lf 565315) (lf 565315)) (node (lf 8121032777) (lf 9529753614) (lf 8121032777) (lf 8121032777))) (node (node (lf 7822230220957683957892) (lf 3391859) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702671) (lf 9150620974244193681436) (lf 11879702671) (lf 11879702671)) (node (lf 1794255) (lf 8559928836122088685576) (lf 1794255) (lf 1794255)) (node (lf 9224480056518695862450) (lf 990873288056274964) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537051025421) (lf 1135014319756378152) (lf 33537051025421) (lf 33537051025421)) (node (lf 2023591) (lf 9150539925943575281722) (lf 2023591) (lf 2023591)) (node (lf 8255152219) (lf 8560181037701221892104) (lf 8255152219) (lf 8255152219)) (node (lf 139105067049149) (lf 107762474844186) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1335443) (lf 3293455) (lf 655396) (lf 1335443)) (node (lf 53330676293661) (lf 138549069316126) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592287) (lf 1112496870032703508) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564941984) (lf 9395896332) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 112161729912964) (lf 3342661) (lf 9445732872617296904260) (lf 112161729912964)) (node (lf 128104984289447) (lf 7895918118056491204636) (lf 128104984289447) (lf 128104984289447)) (node (lf 7822338331541218279556) (lf 13154803780) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9150634525732254580904) (lf 7305793436785970806798) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1253401) (lf 3359103) (lf 1253401) (lf 1253401)) (node (lf 4362477609) (lf 7822257249148155150376) (lf 4362477609) (lf 4362477609)) (node (lf 1827023) (lf 7231817306008113594376) (lf 1827023) (lf 1827023)) (node (lf 16980549845) (lf 107762072190996) (lf 16980549845) (lf 16980549845))) (node (node (lf 103914654638235) (lf 878307492936286266) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416622745) (lf 9298185950421209350228) (lf 12416622745) (lf 12416622745)) (node (lf 53332555767837) (lf 6493893502061884063756) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249067231) (lf 8560280126788628873242) (lf 17249067231) (lf 17249067231)))) (node (node (node (lf 13221568645) (lf 3244315) (lf 7305793455477668479024) (lf 13221568645)) (node (lf 8265006124671624773784) (lf 126455380754476) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114325151) (lf 1112510064575086618) (lf 17114325151) (lf 17114325151)) (node (lf 6778560549) (lf 6493920524759159963662) (lf 6778560549) (lf 6778560549))) (node (node (lf 1812127763) (lf 3391829) (lf 17180917840) (lf 1812127763)) (node (lf 11678351522) (lf 9150359765465805717532) (lf 11678351522) (lf 11678351522)) (node (lf 1646665) (lf 16577691740) (lf 1646665) (lf 1646665)) (node (lf 17047535822) (lf 122055320911886) (lf 17047535822) (lf 17047535822))) (node (node (lf 6789122479188201341064) (lf 15033983072) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1482931) (lf 9371810775139363586092) (lf 1482931) (lf 1482931)) (node (lf 12544200348022960848916) (lf 8191075019440519381000) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 113643749955258445950943288) (lf 140747421515796) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121508719730837) (lf 1135017070347386952) (lf 121508719730837) (lf 121508719730837)) (node (lf 16845889723) (lf 882803942382665736) (lf 16845889723) (lf 16845889723)) (node (lf 139103053717661) (lf 6493947545257412608012) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658083905) (lf 8117360113933724549152) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 13355835527) (lf 3375401) (lf 8191345257408394657840) (lf 13355835527)) (node (lf 55528894341157) (lf 116561655005256) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197744817) (lf 96765009592356) (lf 141300197744817) (lf 141300197744817)) (node (lf 15503777959) (lf 8559982882616152113166) (lf 15503777959) (lf 15503777959))) (node (node (lf 83418980732527781374738436) (lf 3318163) (lf 9445777922907221852254) (lf 83418980732527781374738436)) (node (lf 11879686285) (lf 8412616103305648078876) (lf 11879686285) (lf 11879686285)) (node (lf 127556839325892) (lf 8117197971152999383048) (lf 127556839325892) (lf 127556839325892)) (node (lf 811091) (lf 720657306655916052) (lf 811091) (lf 811091))) (node (node (lf 120409073885339) (lf 954870333855924252) (lf 120409073885339) (lf 120409073885339)) (node (lf 1098981675319574676) (lf 9150620983040286703660) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1098999269653250196) (lf 7305757404690416893960) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980599003) (lf 999883785980117018) (lf 16980599003) (lf 16980599003))) (node (node (lf 52228882915343) (lf 1135043458626453624) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723839311901) (lf 1112473779751305228) (lf 68723839311901) (lf 68723839311901)) (node (lf 105785658228184424664121374) (lf 8560009903114404757516) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358772929) (lf 1044923081460154400) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 286727) (lf 3227913) (lf 891816085010481188) (lf 286727)) (node (lf 8191075032088930599054) (lf 123155772080156) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 103915996946589) (lf 806241099852414990) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010313297) (lf 8117414146134136815628) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 900812294652502150) (lf 3309885) (lf 8560181070686570725444) (lf 900812294652502150)) (node (lf 1384489) (lf 8486258962213521129496) (lf 1384489) (lf 1384489)) (node (lf 1614019) (lf 12616958003) (lf 1614019) (lf 1614019)) (node (lf 128108608659657) (lf 1152999578522648590) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 2080579607) (lf 3424633) (lf 2080579607) (lf 2080579607)) (node (lf 1564847) (lf 7822176178857304195102) (lf 1564847) (lf 1564847)) (node (lf 13758931085) (lf 6493920521460625080328) (lf 13758931085) (lf 13758931085)) (node (lf 8121131093) (lf 7231916391796985692180) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537319477269) (lf 1026927928967725100) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362543157) (lf 9298276008120105762874) (lf 4362543157) (lf 4362543157)) (node (lf 14832853203) (lf 999873890375827464) (lf 14832853203) (lf 14832853203)) (node (lf 139104664395965) (lf 108861986488346) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 872488965) (lf 3178773) (lf 14764703780) (lf 872488965)) (node (lf 10625756967207516225560) (lf 102265856147496) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4228243487) (lf 1112510064172433428) (lf 4228243487) (lf 4228243487)) (node (lf 7181492323) (lf 1152998479011381260) (lf 7181492323) (lf 7181492323))) (node (node (lf 25840603750407) (lf 3342663) (lf 999907975236288582) (lf 25840603750407)) (node (lf 128104984289417) (lf 9297870667660967264284) (lf 128104984289417) (lf 128104984289417)) (node (lf 1630279) (lf 108863664291910) (lf 1630279) (lf 1630279)) (node (lf 1007723) (lf 8191237152325639897102) (lf 1007723) (lf 1007723))) (node (node (lf 31337759285257) (lf 13087473688) (lf 31337759285257) (lf 31337759285257)) (node (lf 106114751783081) (lf 9150485872852442087464) (lf 106114751783081) (lf 106114751783081)) (node (lf 1513262256791076936) (lf 8117261021547782684680) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16443416757) (lf 891794095449096212) (lf 16443416757) (lf 16443416757))) (node (node (lf 121506572230805) (lf 1135014320964337722) (lf 121506572230805) (lf 121506572230805)) (node (lf 16711688377) (lf 9150621013826612281444) (lf 16711688377) (lf 16711688377)) (node (lf 12839366271999406669852) (lf 8559928838321111941132) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114816703) (lf 846764694902702112) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 1105927) (lf 3440927) (lf 8560172052492199690288) (lf 1105927)) (node (lf 1335331) (lf 105564793733166) (lf 1335331) (lf 1335331)) (node (lf 35738221944865) (lf 846764698862321696) (lf 35738221944865) (lf 35738221944865)) (node (lf 127558718603460) (lf 81373390077966) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 10403094675) (lf 3424599) (lf 1044957166320730192) (lf 10403094675)) (node (lf 1417261) (lf 6862999529118679597084) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 1112516666208354398) (lf 57729796874311) (lf 57729796874311)) (node (lf 139653413453998) (lf 8560289127390813863950) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 828750302635278472) (lf 16913031292) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1482805) (lf 8412670155297269645356) (lf 1482805) (lf 1482805)) (node (lf 121510330785989) (lf 882780298319003656) (lf 121510330785989) (lf 121510330785989)) (node (lf 141303956185273) (lf 6936696432321592819738) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8117414157133615939732) (lf 1135023667417153620) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738222026805) (lf 1112497968739041288) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976811278492) (lf 84671790792716) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70926889590849) (lf 8117414157129253093408) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1122313) (lf 3440943) (lf 107764756545596) (lf 1122313)) (node (lf 88255274414894044026257412) (lf 138551887888456) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197728433) (lf 16576544804) (lf 141300197728433) (lf 141300197728433)) (node (lf 66527500755045) (lf 7231844330904412749838) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 99516071190675) (lf 3490145) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 9150539909450900865052) (lf 1433647) (lf 1433647)) (node (lf 127556839325832) (lf 5460875831733246869512) (lf 127556839325832) (lf 127556839325832)) (node (lf 2007267) (lf 720657309608706068) (lf 2007267) (lf 2007267))) (node (node (lf 981871590655615122) (lf 1116999920441557020) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515699) (lf 9297996778346138517550) (lf 1515699) (lf 1515699)) (node (lf 12618104422856248672278) (lf 8560136001704948105224) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846119099) (lf 7305703371390492999706) (lf 16846119099) (lf 16846119099))) (node (node (lf 86441664369572614550798358) (lf 86871619387416) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 95509714816837451367415836) (lf 882803942651101196) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 123710025162911) (lf 76971182948364) (lf 123710025162911) (lf 123710025162911)) (node (lf 141303956119745) (lf 127554087092256) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 107757508788260) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 139648446742556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7084401006900703232156) (lf 9529876494) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 12987084341976450695200) (lf 8560172032700990390284) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 221195) (lf 3440961) (lf 1044942872669454404) (lf 221195)) (node (lf 57727649128485) (lf 9150359763266782461976) (lf 57727649128485) (lf 57727649128485)) (node (lf 1613893) (lf 990895284127760444) (lf 1613893) (lf 1613893)) (node (lf 128108608430249) (lf 96766553096206) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10671562903) (lf 3539321) (lf 10671562903) (lf 10671562903)) (node (lf 1450033) (lf 7895981169550786134046) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 666607517010395144) (lf 6376005711) (lf 6376005711)) (node (lf 8389566517) (lf 8191147083631627206676) (lf 8389566517) (lf 8389566517))) (node (node (lf 51131384602653) (lf 1135014320159031342) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362543145) (lf 8412670170690432434248) (lf 4362543145) (lf 4362543145)) (node (lf 16846151899) (lf 122054918258696) (lf 16846151899) (lf 16846151899)) (node (lf 1139548161054572732) (lf 999883785980477466) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1409392645) (lf 3326229) (lf 1153042459476590628) (lf 1409392645)) (node (lf 106113677910169) (lf 125355600674856) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575599) (lf 882790193923776538) (lf 12953575599) (lf 12953575599)) (node (lf 1035953273856082082) (lf 140746884644876) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 9961593105864873598986) (lf 3260747) (lf 127556637229126) (lf 9961593105864873598986)) (node (lf 1044931881915957384) (lf 8412471988117571960860) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 98531217785703672605851654) (lf 999907980940656710) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389484645) (lf 8117459183229922230286) (lf 8389484645) (lf 8389484645))) (node (node (lf 10330428900450345598984) (lf 13087637548) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 97318457409704) (lf 9372080988917983051816) (lf 97318457409704) (lf 97318457409704)) (node (lf 14698586323) (lf 720650709586149384) (lf 14698586323) (lf 14698586323)) (node (lf 974951) (lf 9932767252) (lf 974951) (lf 974951))) (node (node (lf 88521223348365) (lf 963877535526600768) (lf 88521223348365) (lf 88521223348365)) (node (lf 1531963) (lf 630578722608611336) (lf 1531963) (lf 1531963)) (node (lf 139103053766869) (lf 6936642381429482881036) (lf 139103053766869) (lf 139103053766869)) (node (lf 70927023841401) (lf 10737713184) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 2617368583) (lf 3326241) (lf 11811815472) (lf 2617368583)) (node (lf 1368227) (lf 116560715481146) (lf 1368227) (lf 1368227)) (node (lf 96718788228421268288241712) (lf 87966299349024) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892455) (lf 693632410356760590) (lf 1892455) (lf 1892455))) (node (node (lf 7748434236364146507923) (lf 3178845) (lf 127558113624156) (lf 7748434236364146507923)) (node (lf 33538393350157) (lf 7822257242551085383708) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535120437257) (lf 5239505895649074839560) (lf 44535120437257) (lf 44535120437257)) (node (lf 860209) (lf 6493947549655459119124) (lf 860209) (lf 860209))) (node (node (lf 32437673615379) (lf 878307490654584856) (lf 32437673615379) (lf 32437673615379)) (node (lf 93091568025198314593337364) (lf 8265105209906579554348) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 7231916385199915925512) (lf 121510330671253) (lf 121510330671253)) (node (lf 1121531563521933496) (lf 8117288053041151606810) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1302559) (lf 1135030264486920288) (lf 1302559) (lf 1302559)) (node (lf 33539064504349) (lf 16577003528) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690034775) (lf 6493974566855176880140) (lf 53332690034775) (lf 53332690034775)) (node (lf 8658034785) (lf 8191237162221244547104) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9740205152082650513412) (lf 3391797) (lf 108864268189756) (lf 9740205152082650513412)) (node (lf 6912548903) (lf 138552693194836) (lf 6912548903) (lf 6912548903)) (node (lf 141300197695649) (lf 135804450734116) (lf 141300197695649) (lf 141300197695649)) (node (lf 7047274537) (lf 8191075022739054264334) (lf 7047274537) (lf 7047274537))) (node (node (lf 99516071190661) (lf 3424615) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879702695) (lf 8412724189696705167388) (lf 11879702695) (lf 11879702695)) (node (lf 647179) (lf 6493893499862860808200) (lf 647179) (lf 647179)) (node (lf 2023651) (lf 8560009907512451268628) (lf 2023651) (lf 2023651))) (node (node (lf 1286173) (lf 878300893987373086) (lf 1286173) (lf 1286173)) (node (lf 2023609) (lf 8412616116499787612212) (lf 2023609) (lf 2023609)) (node (lf 1108007568553951430) (lf 8117450172732132589576) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8658067549) (lf 8191147086930162090010) (lf 8658067549) (lf 8658067549))) (node (node (lf 122606352326811) (lf 116558433779736) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557187741) (lf 891789700019830796) (lf 106115557187741) (lf 106115557187741)) (node (lf 8265145767599913156766) (lf 1044912086343516172) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1157564759124213952) (lf 9445723845626832846880) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 108857020432420) (lf 1597573)) (node (lf 53328528793625) (lf 117658348077086) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808193998979228) (lf 1112473780288176148) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 141302345490593) (lf 8117459182130410602508) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1206988891270258698) (lf 3195205) (lf 140750642741316) (lf 1206988891270258698)) (node (lf 57727649128457) (lf 6862900449926877265948) (lf 57727649128457) (lf 57727649128457)) (node (lf 11953940559313576148996) (lf 891820483057057843) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835670185) (lf 7305757407988951777294) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14429642899) (lf 3391869) (lf 14429642899) (lf 14429642899)) (node (lf 3288719401) (lf 9371720695450234617886) (lf 3288719401) (lf 3288719401)) (node (lf 6375989263) (lf 8559955857719852957704) (lf 6375989263) (lf 6375989263)) (node (lf 16712114405) (lf 8117414150532183326740) (lf 16712114405) (lf 16712114405))) (node (node (lf 51131384569869) (lf 1026927929504596020) (lf 51131384569869) (lf 51131384569869)) (node (lf 8120639529) (lf 9150620998433449492552) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 8560280116893024223240) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634616894) (lf 122056126218266) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630683653) (lf 3490073) (lf 7231970450385677025328) (lf 4630683653)) (node (lf 123708011454621) (lf 109962706092076) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325087) (lf 891811142845382682) (lf 12819325087) (lf 12819325087)) (node (lf 7047258149) (lf 9445732841830971326476) (lf 7047258149) (lf 7047258149))) (node (node (lf 113261375897743) (lf 3244369) (lf 9445777909713082318918) (lf 113261375897743)) (node (lf 12550791341) (lf 6862963500321660567580) (lf 12550791341) (lf 12550791341)) (node (lf 7896134315035445444742) (lf 2023504) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389435437) (lf 9530114062) (lf 8389435437) (lf 8389435437))) (node (node (lf 88520954912905) (lf 13087801408) (lf 88520954912905) (lf 88520954912905)) (node (lf 434227) (lf 9297996777246626889772) (lf 434227) (lf 434227)) (node (lf 51132995625029) (lf 7305631303900850290696) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023655) (lf 1153002877057892372) (lf 2023655) (lf 2023655))) (node (node (lf 121506840682637) (lf 1116999922857476160) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819341499) (lf 806229004821676040) (lf 12819341499) (lf 12819341499)) (node (lf 123709890928797) (lf 8117234002149041668108) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658083961) (lf 1153009474127298592) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 11208302727) (lf 3195173) (lf 120958090969136) (lf 11208302727)) (node (lf 55528088969251) (lf 138550948364346) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115691421873) (lf 16577200160) (lf 106115691421873) (lf 106115691421873)) (node (lf 15638257863) (lf 7305604285601620901902) (lf 15638257863) (lf 15638257863))) (node (node (lf 46731190542357) (lf 3293533) (lf 140753058660456) (lf 46731190542357)) (node (lf 4094009381) (lf 9150422815860589019164) (lf 4094009381) (lf 4094009381)) (node (lf 128106595147973) (lf 6936606350433440595976) (lf 128106595147973) (lf 128106595147973)) (node (lf 1007733) (lf 693635711844433940) (lf 1007733) (lf 1007733))) (node (node (lf 85232590957988797898440714) (lf 1135014318682636312) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 846777897163571348) (lf 9371954890327439704108) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 990909030104334484) (lf 8117360100739585015816) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389615675) (lf 891797393312612378) (lf 8389615675) (lf 8389615675))) (node (node (lf 34636831121423) (lf 1135032463510175844) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738221977645) (lf 1044933528968298504) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825498701855) (lf 720652911562194956) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304359002361) (lf 108862389141536) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 110511187370119) (lf 3359031) (lf 122058407919676) (lf 110511187370119)) (node (lf 11342766215) (lf 125359358771296) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933595545760) (lf 98418102501424) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047258185) (lf 846754799298052110) (lf 7047258185) (lf 7047258185))) (node (node (lf 6641530511650192507012) (lf 3195245) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 97318524477583) (lf 8486529180390187106332) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695949) (lf 639585919246123016) (lf 1695949) (lf 1695949)) (node (lf 2056371) (lf 882786895388770324) (lf 2056371) (lf 2056371))) (node (node (lf 51129505521691) (lf 878307491728326696) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564839) (lf 9298059835337991585850) (lf 1564839) (lf 1564839)) (node (lf 9076798001593970114710) (lf 891787498379329544) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389369917) (lf 8117414153830718210074) (lf 8389369917) (lf 8389369917))) (node (node (lf 122606352326799) (lf 86871887822876) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100906021037) (lf 16577036300) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371950412022486253726) (lf 792710505600253964) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3195139) (lf 846773490995822628) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 990888681219162148) (lf 155653)) (node (lf 122606218043535) (lf 102265050841116) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557073053) (lf 98415820439566) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010329681) (lf 7231970430594467725324) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 900803497552822404) (lf 3359035) (lf 108864805060676) (lf 900803497552822404)) (node (lf 15503581351) (lf 138553766936676) (lf 15503581351) (lf 15503581351)) (node (lf 581699) (lf 999895880608145456) (lf 581699) (lf 581699)) (node (lf 8121032745) (lf 990869989521391630) (lf 8121032745) (lf 8121032745))) (node (node (lf 7822230220957885309060) (lf 3252619) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11745419407) (lf 9298275991627431346204) (lf 11745419407) (lf 11745419407)) (node (lf 1794243) (lf 5682263782215928414216) (lf 1794243) (lf 1794243)) (node (lf 2007157) (lf 999880487445233684) (lf 2007157) (lf 2007157))) (node (node (lf 51129237069837) (lf 878300894926897196) (lf 51129237069837) (lf 51129237069837)) (node (lf 2023575) (lf 9298113878533520130106) (lf 2023575) (lf 2023575)) (node (lf 6241869851) (lf 9445624753240890982408) (lf 6241869851) (lf 6241869851)) (node (lf 141304224719069) (lf 8191237158922709663770) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1597587) (lf 3326223) (lf 120952453726244) (lf 1597587)) (node (lf 53330676293657) (lf 139648580960286) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523358271) (lf 891811142442729492) (lf 8523358271) (lf 8523358271)) (node (lf 140752589668512) (lf 990868890010124300) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 112161730035853) (lf 3162439) (lf 9445777908613570691140) (lf 112161730035853)) (node (lf 128104447402121) (lf 8264852999531353325596) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412634141899923931268) (lf 16577495108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117020816129196200) (lf 882783597659455502) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 13745439023113) (lf 3383707) (lf 13745439023113) (lf 13745439023113)) (node (lf 11215908654132681343016) (lf 9297996775047603634216) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14966972559) (lf 7305604282303086018568) (lf 14966972559) (lf 14966972559)) (node (lf 16980549813) (lf 8117450179329202356244) (lf 16980549813) (lf 16980549813))) (node (node (lf 121506840682651) (lf 954870335869190202) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622837) (lf 9372081013107238862932) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057693) (lf 7305550241306580729868) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249067199) (lf 8560289133987883630618) (lf 17249067199) (lf 17249067199)))) (node (node (node (lf 10000375941) (lf 3277083) (lf 107763951239216) (lf 10000375941)) (node (lf 1008911880453079196) (lf 136350985551916) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9371810785588751483038) (lf 1112511164086730778) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 128108474425541) (lf 7231790287708884205582) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 5570256915) (lf 3539285) (lf 999920069864292432) (lf 5570256915)) (node (lf 12483674284) (lf 9297933718055750565916) (lf 12483674284) (lf 12483674284)) (node (lf 44535120453701) (lf 16577708126) (lf 44535120453701) (lf 44535120453701)) (node (lf 17047535790) (lf 127552879132686) (lf 17047535790) (lf 17047535790))) (node (node (lf 720660063086346376) (lf 15302418532) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1532083) (lf 8412616112101741101100) (lf 1532083) (lf 1532083)) (node (lf 12544308438262509879316) (lf 8560009900915381501960) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13872528070710259515448) (lf 8191345242015231868948) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121508719730829) (lf 963886881576763476) (lf 121508719730829) (lf 121508719730829)) (node (lf 16845856923) (lf 1112496869227397128) (lf 16845856923) (lf 16845856923)) (node (lf 9298167940976811344076) (lf 6936669403027247153164) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70927023611969) (lf 8191147090228696973344) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13355901063) (lf 3457321) (lf 8560280138883256778800) (lf 13355901063)) (node (lf 88253503491431971867082756) (lf 123158724870216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197744801) (lf 107764152565796) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076843046387410583718) (lf 720654008121032718) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 83418980840616371656237074) (lf 3342687) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12684992653) (lf 8486403079600620503068) (lf 12684992653) (lf 12684992653)) (node (lf 110514207752328) (lf 8190984947447971807240) (lf 110514207752328) (lf 110514207752328)) (node (lf 111830139851395718072385586) (lf 6936696429023057936404) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102815008776339) (lf 963877533110681628) (lf 102815008776339) (lf 102815008776339)) (node (lf 516153) (lf 9298276000423524368428) (lf 516153) (lf 516153)) (node (lf 1761367) (lf 103363220307976) (lf 1761367) (lf 1761367)) (node (lf 16980598971) (lf 1044919782924910618) (lf 16980598971) (lf 16980598971))) (node (node (lf 52231030431771) (lf 1144050657881211000) (lf 52231030431771) (lf 52231030431771)) (node (lf 68723570810925) (lf 1112477078286237708) (lf 68723570810925) (lf 68723570810925)) (node (lf 105785658228184424395685918) (lf 846753699786424332) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224751841) (lf 1153009474127659040) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 548871) (lf 3326217) (lf 12616957988) (lf 548871)) (node (lf 8191210140627843104918) (lf 125354795368476) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100905971885) (lf 846775145766289422) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332555735073) (lf 8560136003903971360780) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 900812294652502148) (lf 3350935) (lf 9445624786226239815748) (lf 900812294652502148)) (node (lf 22542605918217) (lf 9150341748868272947224) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630403) (lf 12617932860) (lf 1630403) (lf 1630403)) (node (lf 128108608659625) (lf 6936768483318561112078) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5838675991) (lf 3449251) (lf 5838675991) (lf 5838675991)) (node (lf 1433743) (lf 8412471989217083588638) (lf 1433743) (lf 1433743)) (node (lf 14832738445) (lf 6936642379230459625480) (lf 14832738445) (lf 14832738445)) (node (lf 8121131061) (lf 7305703368091958116372) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129505521685) (lf 1116999921515298860) (lf 51129505521685) (lf 51129505521685)) (node (lf 3825639465) (lf 9372080998813587701818) (lf 3825639465) (lf 3825639465)) (node (lf 16846135515) (lf 1044909887320621064) (lf 16846135515) (lf 16846135515)) (node (lf 1153060609606975708) (lf 8560181047596826542106) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1409359877) (lf 3195157) (lf 14898937892) (lf 1409359877)) (node (lf 10625756967207516209176) (lf 105564391079976) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523341871) (lf 806241100657721370) (lf 8523341871) (lf 8523341871)) (node (lf 15504023779) (lf 120955675049996) (lf 15504023779) (lf 15504023779))) (node (node (lf 9961448981879698046982) (lf 3424585) (lf 1044943972181082182) (lf 9961448981879698046982)) (node (lf 128105521160329) (lf 9371657643955939688476) (lf 128105521160329) (lf 128105521160329)) (node (lf 56630687899719) (lf 135802974240838) (lf 56630687899719) (lf 56630687899719)) (node (lf 876645) (lf 8560172033800502018062) (lf 876645) (lf 876645))) (node (node (lf 31338296188937) (lf 13087506460) (lf 31338296188937) (lf 31338296188937)) (node (lf 106114751766697) (lf 8486529186987256873000) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839167571) (lf 8191047997842755108872) (lf 5839167571) (lf 5839167571)) (node (lf 9298276040562678857908) (lf 108861583835156) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 103914386186381) (lf 1144021520219095098) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416524441) (lf 9372081023002843512934) (lf 12416524441) (lf 12416524441)) (node (lf 12839492374438441861148) (lf 5682263784414951669772) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114587327) (lf 882793492458536992) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 1006706695) (lf 3178785) (lf 108863462883376) (lf 1006706695)) (node (lf 2617548835) (lf 125356003328046) (lf 2617548835) (lf 2617548835)) (node (lf 70922862567473) (lf 1112492472791433248) (lf 70922862567473) (lf 70922862567473)) (node (lf 1099005867797004484) (lf 8117234003248553295886) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 14161191059) (lf 3473751) (lf 1153043558988234832) (lf 14161191059)) (node (lf 33538393350181) (lf 7084360458003596869660) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535120453641) (lf 1153057309192093790) (lf 44535120453641) (lf 44535120453641)) (node (lf 139653413453998) (lf 9445777878926756741134) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 828750302635262088) (lf 17047249022) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 33538930286629) (lf 9150539918246993887276) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510330785941) (lf 74772159692808) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153058410315284712) (lf 7305631313796454940698) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8117414157133615939724) (lf 1135024766928781398) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738222026797) (lf 98415418146824) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298154428528259072156) (lf 8117261023746805940236) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8658067553) (lf 8560136014899087638560) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 40134926082057) (lf 3522863) (lf 8117450201319434911804) (lf 40134926082057)) (node (lf 88255274414894044227608580) (lf 123159530176596) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 141300197728417) (lf 417828) (lf 141300197728417) (lf 141300197728417)) (node (lf 57731273498665) (lf 720654011073822734) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 117108257235091) (lf 3514795) (lf 117108257235091) (lf 117108257235091)) (node (lf 26941189316623) (lf 9298113862040845713436) (lf 26941189316623) (lf 26941189316623)) (node (lf 127556839309448) (lf 5682236760618164142088) (lf 127556839309448) (lf 127556839309448)) (node (lf 2007251) (lf 87970862596116) (lf 2007251) (lf 2007251))) (node (node (lf 981886983952629915) (lf 1135014318951071772) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564857) (lf 8412616113201252728878) (lf 1564857) (lf 1564857)) (node (lf 12618104419007622332438) (lf 7305793433487435923464) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1144052860663316666) (lf 792718202181648410) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 88521357615255) (lf 94568200896536) (lf 88521357615255) (lf 88521357615255)) (node (lf 95509714830349899516968988) (lf 1112496869495832588) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202833862815) (lf 9395535884) (lf 140202833862815) (lf 140202833862815)) (node (lf 1157564759124410592) (lf 140748226822176) (lf 1157564759124410592) (lf 1157564759124410592))))) (node (node (node (node (lf 1106053) (lf 3260685) (lf 13153894436) (lf 1106053)) (node (lf 1318945) (lf 92369580261406) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401697948) (lf 12013649934) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 12987084341976316379168) (lf 9445615748240659480588) (lf 12987084341976316379168) (lf 12987084341976316379168))) (node (node (lf 1155085) (lf 3522881) (lf 120959433146436) (lf 1155085)) (node (lf 31338833158153) (lf 9297933715856727310360) (lf 31338833158153) (lf 31338833158153)) (node (lf 55531042054213) (lf 1112510066856788028) (lf 55531042054213) (lf 55531042054213)) (node (lf 136904835899593) (lf 8117360104038119899150) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10268893319) (lf 3187075) (lf 10268893319) (lf 10268893319)) (node (lf 26941189365801) (lf 8264916051025648255006) (lf 26941189365801) (lf 26941189365801)) (node (lf 5436465167) (lf 81372987424776) (lf 5436465167) (lf 5436465167)) (node (lf 7852564565) (lf 8560081965106489327636) (lf 7852564565) (lf 7852564565))) (node (node (lf 33537050976269) (lf 878307492533633076) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362543129) (lf 9298113886230101524552) (lf 4362543129) (lf 4362543129)) (node (lf 14967070875) (lf 127552476479496) (lf 14967070875) (lf 14967070875)) (node (lf 1153060609204125884) (lf 1044919782925271066) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 2483134469) (lf 3375385) (lf 1044957166320730148) (lf 2483134469)) (node (lf 123708011454623) (lf 98967589650476) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575583) (lf 882803943590625306) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 8191345237617185357836) (lf 1876069) (lf 1876069))) (node (node (lf 95668115988614) (lf 3342667) (lf 140750776959046) (lf 95668115988614)) (node (lf 1044936279962468488) (lf 8486258964412544385052) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 98531217821735768159698950) (lf 655411) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1024101) (lf 8191246159524894654478) (lf 1024101) (lf 1024101))) (node (node (lf 88520954929301) (lf 13087653934) (lf 88520954929301) (lf 88520954929301)) (node (lf 105564995961004) (lf 8412526040109193527340) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430134419) (lf 6493974564656153624584) (lf 14430134419) (lf 14430134419)) (node (lf 974935) (lf 990873288056635412) (lf 974935) (lf 974935))) (node (node (lf 103914654638229) (lf 1008913531800387648) (lf 103914654638229) (lf 103914654638229)) (node (lf 11585104751533025091634) (lf 806222407751811080) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 121510733455517) (lf 7231790286609372577804) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658083965) (lf 990879885126041632) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 4764852231) (lf 3391779) (lf 990888681219424304) (lf 4764852231)) (node (lf 15235080355) (lf 123157785346106) (lf 15235080355) (lf 15235080355)) (node (lf 96718788228421268288176160) (lf 98417028759584) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 13208400238713586335782) (lf 6493947546356924235790) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 1220629) (lf 3195229) (lf 140752253354076) (lf 1220629)) (node (lf 4094042157) (lf 7896044218846057807900) (lf 4094042157) (lf 4094042157)) (node (lf 57729259970569) (lf 5903588682303826657288) (lf 57729259970569) (lf 57729259970569)) (node (lf 1056849) (lf 6936669407425293664276) (lf 1056849) (lf 1056849))) (node (node (lf 85231410240267290920763402) (lf 954870333587488792) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 93091568007182266614972436) (lf 9371909854331165917228) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134705007206549) (lf 7305703361494888349704) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153058410315186360) (lf 8560009910810986151962) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 18144022454287) (lf 1144037463741677664) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860085) (lf 1112510063367127048) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690034719) (lf 6936696424625011425292) (lf 53332690034719) (lf 53332690034719)) (node (lf 8658034753) (lf 8560172043696106668064) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9740205152083657170950) (lf 3473717) (lf 8560181066288524214332) (lf 9740205152083657170950)) (node (lf 6912598055) (lf 139652204838996) (lf 6912598055) (lf 6912598055)) (node (lf 141300197630113) (lf 882803945067020336) (lf 141300197630113) (lf 141300197630113)) (node (lf 66527500755017) (lf 8560009904213916385294) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 117108257235077) (lf 3457383) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819243183) (lf 9150593952646429409308) (lf 12819243183) (lf 12819243183)) (node (lf 876635) (lf 6936615357632695353352) (lf 876635) (lf 876635)) (node (lf 2023635) (lf 9445453623052120358932) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236565) (lf 954870333990141982) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564851) (lf 9298113875234985246772) (lf 1564851) (lf 1564851)) (node (lf 1108007568553951382) (lf 8191237149027105013768) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8658067517) (lf 8560081968405024210970) (lf 8658067517) (lf 8658067517))) (node (node (lf 88521357582479) (lf 123155503644696) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472891) (lf 9395658764) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918371161194654) (lf 6936768482219049484300) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1157564758855778496) (lf 8560289137286418513952) (lf 1157564758855778496) (lf 1157564758855778496))))) (node (node (node (node (lf 1204359) (lf 3211535) (lf 13288128548) (lf 1204359)) (node (lf 53330676293663) (lf 123155906297886) (lf 53330676293663) (lf 53330676293663)) (node (lf 1564735) (lf 792714901700608020) (lf 1564735) (lf 1564735)) (node (lf 141302345474209) (lf 8191246158425383026700) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 9887652997285959254020) (lf 3227973) (lf 8560280149878373056580) (lf 9887652997285959254020)) (node (lf 89464347826477860678582308) (lf 7084261378811794538524) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 11953940565910645915652) (lf 891820486345408580) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117020816129425608) (lf 103363622961166) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10671546503) (lf 3416479) (lf 10671546503) (lf 10671546503)) (node (lf 4362477615) (lf 9150539910550412492830) (lf 4362477615) (lf 4362477615)) (node (lf 14966972615) (lf 9445399573259522048008) (lf 14966972615) (lf 14966972615)) (node (lf 16712114389) (lf 8560136008302017871892) (lf 16712114389) (lf 16712114389))) (node (node (lf 85837127663781805736280084) (lf 1116999922052169780) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8120639513) (lf 9372081006510169096264) (lf 8120639513) (lf 8120639513)) (node (lf 53332555817045) (lf 8560289124092278980616) (lf 53332555817045) (lf 53332555817045)) (node (lf 14093889002893308837950) (lf 127553684439066) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 4630814725) (lf 3522841) (lf 7305757426680649449520) (lf 4630814725)) (node (lf 123708011454617) (lf 116559775957036) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325179) (lf 98416626106394) (lf 17114325179) (lf 17114325179)) (node (lf 57731139018789) (lf 9445777877827245113356) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 927837191354310790) (lf 3260753) (lf 14764703824) (lf 927837191354310790)) (node (lf 12550774947) (lf 7822194192156302082076) (lf 12550774947) (lf 12550774947)) (node (lf 8486430125394151096454) (lf 120958292295760) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1639378441198141484) (lf 990869989521752078) (lf 1639378441198141484) (lf 1639378441198141484))) (node (node (lf 101715631349909) (lf 13423370312) (lf 101715631349909) (lf 101715631349909)) (node (lf 483379) (lf 8412580083304722071596) (lf 483379) (lf 483379)) (node (lf 64327672045637) (lf 720650712538939400) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023639) (lf 120956211920916) (lf 2023639) (lf 2023639))) (node (node (lf 121508719763613) (lf 1135014321366990912) (lf 121508719763613) (lf 121508719763613)) (node (lf 12685107355) (lf 693629117391912968) (lf 12685107355) (lf 12685107355)) (node (lf 139103322218701) (lf 8559955859918876213260) (lf 139103322218701) (lf 139103322218701)) (node (lf 70927023808609) (lf 7231916398394055458848) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 13355786375) (lf 3227941) (lf 122057602613296) (lf 13355786375)) (node (lf 29140078370853) (lf 123158187999296) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115691421857) (lf 1112510064977739808) (lf 106115691421857) (lf 106115691421857)) (node (lf 15638257831) (lf 693632413309550606) (lf 15638257831) (lf 15638257831))) (node (node (lf 46732801155093) (lf 3342685) (lf 8560289170271767347292) (lf 46732801155093)) (node (lf 3020201997) (lf 9297996768450533867548) (lf 3020201997) (lf 3020201997)) (node (lf 110514274869385) (lf 7305541231908302716936) (lf 110514274869385) (lf 110514274869385)) (node (lf 958547) (lf 84672327663636) (lf 958547) (lf 958547))) (node (node (lf 85232590957989897410068490) (lf 878288799225069596) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1098981675520925874) (lf 8486529189186280128556) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1098999269653364884) (lf 8191147077034557440008) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8523833403) (lf 84667764342810) (lf 8523833403) (lf 8523833403))) (node (node (lf 52229017165839) (lf 1144039662764933220) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221977629) (lf 1044909888327450632) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825364418591) (lf 87970325725196) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304359002337) (lf 10738073632) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 92919001325701) (lf 3408183) (lf 127555966140476) (lf 92919001325701)) (node (lf 15503532199) (lf 126458870415456) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933595480224) (lf 96765009854512) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7047258153) (lf 882783596853886990) (lf 7047258153) (lf 7047258153))) (node (node (lf 7822122132367603810436) (lf 3309933) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702695) (lf 9150611967044938924060) (lf 11879702695) (lf 11879702695)) (node (lf 1679555) (lf 78074452492296) (lf 1679555) (lf 1679555)) (node (lf 1859795) (lf 891794094777729044) (lf 1859795) (lf 1859795))) (node (node (lf 15944730714125) (lf 1008913530189774888) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564823) (lf 7896161328929044070458) (lf 1564823) (lf 1564823)) (node (lf 1794139) (lf 108860778528776) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 8560136011600552755226) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122608365609119) (lf 92369446043676) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100906021021) (lf 1112510063635562508) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843297) (lf 96766418878476) (lf 1843297) (lf 1843297)) (node (lf 3227907) (lf 882802288551657508) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 286725) (lf 3178761) (lf 999895880608120868) (lf 286725)) (node (lf 122608365592719) (lf 109961632350236) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472877) (lf 78073311821838) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332689952801) (lf 7305757406889440149516) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 900812293645844612) (lf 3440955) (lf 8117459212916736180292) (lf 900812293645844612)) (node (lf 15503515783) (lf 6641530511643681980440) (lf 15503515783) (lf 15503515783)) (node (lf 680003) (lf 999897535378866224) (lf 680003) (lf 680003)) (node (lf 7047028777) (lf 999877188910350350) (lf 7047028777) (lf 7047028777))) (node (node (lf 1237015) (lf 3375481) (lf 1237015) (lf 1237015)) (node (lf 1433767) (lf 9372062967922403770396) (lf 1433767) (lf 1433767)) (node (lf 119860593524930) (lf 5903624711100845686792) (lf 119860593524930) (lf 119860593524930)) (node (lf 8389599349) (lf 1044916484390027284) (lf 8389599349) (lf 8389599349))) (node (node (lf 51131384569883) (lf 878304193461829676) (lf 51131384569883) (lf 51131384569883)) (node (lf 9076653869361316282518) (lf 9298122885732774887482) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6376087579) (lf 9127460872) (lf 6376087579) (lf 6376087579)) (node (lf 141304224719037) (lf 8560172040397571784730) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1597603) (lf 3358995) (lf 122052099571748) (lf 1597603)) (node (lf 10625756950164884652056) (lf 94569274638376) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4228341791) (lf 98416223453204) (lf 4228341791) (lf 4228341791)) (node (lf 140752589652128) (lf 999876089399083020) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 918828892453707908) (lf 3211591) (lf 13288210502) (lf 918828892453707908)) (node (lf 101716705222793) (lf 8412426952121298173980) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412670170696942895236) (lf 1044942877702815812) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1117020815994978472) (lf 107761669537806) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 18143619768329) (lf 3441023) (lf 18143619768329) (lf 18143619768329)) (node (lf 97318524526761) (lf 8412616109902717845544) (lf 97318524526761) (lf 97318524526761)) (node (lf 1695887) (lf 693629114774667272) (lf 1695887) (lf 1695887)) (node (lf 16443547861) (lf 8191237155624174780436) (lf 16443547861) (lf 16443547861))) (node (node (lf 86322065875085) (lf 1008913531397734458) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526441) (lf 9372081014206750490710) (lf 12953526441) (lf 12953526441)) (node (lf 68725718556701) (lf 78074720927756) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304358756543) (lf 9445777885523826507802) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 13221601413) (lf 3326235) (lf 8117450194722365145136) (lf 13221601413)) (node (lf 1008911880453079192) (lf 138550008840236) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1581121) (lf 1112516661644951578) (lf 1581121) (lf 1581121)) (node (lf 134705812644037) (lf 7305577264003856629774) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 82814444134824463330082835) (lf 3359063) (lf 1044956066809086032) (lf 82814444134824463330082835)) (node (lf 12483657890) (lf 9371720694350722990108) (lf 12483657890) (lf 12483657890)) (node (lf 57729259987013) (lf 16577790056) (lf 57729259987013) (lf 57729259987013)) (node (lf 15436726446) (lf 140747018862606) (lf 15436726446) (lf 15436726446))) (node (node (lf 828750302635278484) (lf 15436636262) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1466531) (lf 9150485875051465343020) (lf 1466531) (lf 1466531)) (node (lf 12544308434414017740820) (lf 792708304429416456) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13872496543863466164280) (lf 8560280123490093989908) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6936696433977169445004) (lf 1008922877850550356) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9224227824150620029082) (lf 891787497708085256) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8265136760400524181660) (lf 7231817308207136849932) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8658067577) (lf 7231970441589584003104) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13356032135) (lf 3506473) (lf 8560289146082511536176) (lf 13356032135)) (node (lf 88255274414894044227608610) (lf 125357748158536) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115557171377) (lf 108863664209956) (lf 106115557171377) (lf 106115557171377)) (node (lf 1908841) (lf 6493974567954688507918) (lf 1908841) (lf 1908841))) (node (node (lf 83418980840616371454885892) (lf 3375457) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103915728511117) (lf 9150485866255372320796) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044945627757707400) (lf 8559919828922833928200) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2023669) (lf 7231844334202947633172) (lf 2023669) (lf 2023669))) (node (node (lf 120409073901723) (lf 1008913529384468508) (lf 120409073901723) (lf 120409073901723)) (node (lf 516135) (lf 9372062976718496792620) (lf 516135) (lf 516135)) (node (lf 52232641470535) (lf 8117414143935113560072) (lf 52232641470535) (lf 52232641470535)) (node (lf 17114816731) (lf 1153006175592415258) (lf 17114816731) (lf 17114816731))) (node (node (lf 52228882882575) (lf 1144052856904466556) (lf 52228882882575) (lf 52228882882575)) (node (lf 95507501207548606221221916) (lf 135799081566220) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 105785658223678075989245982) (lf 882782497342259212) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 141304224751809) (lf 120957017227296) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 286739) (lf 3178765) (lf 990895278289027108) (lf 286739)) (node (lf 8191210140627843104910) (lf 136349911810076) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100905971869) (lf 98415820800014) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010313249) (lf 107761535320076) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 106507) (lf 3375425) (lf 13153992772) (lf 106507)) (node (lf 26940786663433) (lf 6641602569237720039448) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728707) (lf 12617441340) (lf 1728707) (lf 1728707)) (node (lf 136904835915977) (lf 7231916388498450808846) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5838725143) (lf 3473785) (lf 5838725143) (lf 5838725143)) (node (lf 11745419407) (lf 6641602572536254922782) (lf 11745419407) (lf 11745419407)) (node (lf 120960037978252) (lf 7231790284410349322248) (lf 120960037978252) (lf 120960037978252)) (node (lf 8389566565) (lf 792714903646765076) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537319477261) (lf 1135014320024813612) (lf 33537319477261) (lf 33537319477261)) (node (lf 3825639449) (lf 8412616123096857378880) (lf 3825639449) (lf 3825639449)) (node (lf 14832853147) (lf 1152996279988125704) (lf 14832853147) (lf 14832853147)) (node (lf 1153060609606975676) (lf 10335420442) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 2483101701) (lf 3227925) (lf 15570108452) (lf 2483101701)) (node (lf 88521357631641) (lf 109962437656616) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523341855) (lf 846775146571595802) (lf 8523341855) (lf 8523341855)) (node (lf 15369789603) (lf 122055186694156) (lf 15369789603) (lf 15369789603))) (node (node (lf 9961593097067773902854) (lf 3162443) (lf 120959567364166) (lf 9961593097067773902854)) (node (lf 828759099802173576) (lf 6346436651858344083484) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 98531217821735768226848834) (lf 13288529990) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1024107) (lf 891790796914212878) (lf 1024107) (lf 1024107))) (node (node (lf 10330428900450345598996) (lf 13087522846) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 864788446912544936) (lf 9150611973642008690728) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5704933395) (lf 8559982879317617229832) (lf 5704933395) (lf 5704933395)) (node (lf 991351) (lf 8560181044298291658772) (lf 991351) (lf 991351))) (node (node (lf 121506572230797) (lf 900827140743299136) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711622825) (lf 630578718045208584) (lf 16711622825) (lf 16711622825)) (node (lf 12839492372788973043740) (lf 5903624713299868942348) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445881521099733975230) (lf 891800691847495712) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4764803079) (lf 3211553) (lf 8117459201921619902512) (lf 4764803079)) (node (lf 6644080675) (lf 123157382692916) (lf 6644080675) (lf 6644080675)) (node (lf 70922862567457) (lf 882793492458659872) (lf 70922862567457) (lf 70922862567457)) (node (lf 134155788370116) (lf 8191020979543525720078) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 10403111059) (lf 3490135) (lf 1153049056546455632) (lf 10403111059)) (node (lf 26941055082509) (lf 9297969746852769595420) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259986953) (lf 1153049059969204328) (lf 57729259986953) (lf 57729259986953)) (node (lf 1056873) (lf 5903651739295679725588) (lf 1056873) (lf 1056873))) (node (node (lf 1269787) (lf 878287699444989976) (lf 1269787) (lf 1269787)) (node (lf 33538661720085) (lf 9298113870836938735660) (lf 33538661720085) (lf 33538661720085)) (node (lf 117112149942421) (lf 9127100424) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445854497302812360888) (lf 720660608143589402) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8117414155484147122316) (lf 1026943873429831776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738222026781) (lf 135798813491208) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976408625308) (lf 8559982881516640485388) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8658067521) (lf 107762877497376) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9740061028098481635332) (lf 3309873) (lf 8560172059089269456956) (lf 9740061028098481635332)) (node (lf 1368103) (lf 125358553464916) (lf 1368103) (lf 1368103)) (node (lf 106115288670369) (lf 974884) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121032807) (lf 87970459942926) (lf 8121032807) (lf 8121032807))) (node (node (lf 99516339658901) (lf 3359079) (lf 99516339658901) (lf 99516339658901)) (node (lf 34637904994319) (lf 8265105201110486532124) (lf 34637904994319) (lf 34637904994319)) (node (lf 745551) (lf 5903597689503081414664) (lf 745551) (lf 745551)) (node (lf 2007219) (lf 8117288049742616723476) (lf 2007219) (lf 2007219))) (node (node (lf 981886983818403986) (lf 774706001822973982) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515687) (lf 8412553066105004310580) (lf 1515687) (lf 1515687)) (node (lf 122609976631495) (lf 882780299124572168) (lf 122609976631495) (lf 122609976631495)) (node (lf 2072701) (lf 96767358402586) (lf 2072701) (lf 2072701))) (node (node (lf 88521357615247) (lf 98966247473176) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557187765) (lf 891789696731340812) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202699579551) (lf 990868890009763852) (lf 140202699579551) (lf 140202699579551)) (node (lf 1157564759124410560) (lf 8191345248612301635616) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 990899676335603748) (lf 1204357)) (node (lf 18144022470681) (lf 94568603549726) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298023808194401632412) (lf 16577052686) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 141302345490653) (lf 891789697402585100) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 1206980094170578948) (lf 3547567) (lf 122058944790596) (lf 1206980094170578948)) (node (lf 57727112224777) (lf 8412616101106624823320) (lf 57727112224777) (lf 57727112224777)) (node (lf 11953940565910847266882) (lf 999902483382517820) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 136904835899561) (lf 8191147080333092323342) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14429659287) (lf 3219847) (lf 14429659287) (lf 14429659287)) (node (lf 3288719405) (lf 8486276979910565527582) (lf 3288719405) (lf 3288719405)) (node (lf 6375989319) (lf 8117233999950018412552) (lf 6375989319) (lf 6375989319)) (node (lf 7852564533) (lf 7231970434992514236436) (lf 7852564533) (lf 7852564533))) (node (node (lf 51129237020685) (lf 954870335466537012) (lf 51129237020685) (lf 51129237020685)) (node (lf 8120705081) (lf 8486529204579442917448) (lf 8120705081) (lf 8120705081)) (node (lf 14698569883) (lf 140746616209416) (lf 14698569883) (lf 14698569883)) (node (lf 2089087) (lf 1153006175592775706) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630618117) (lf 3408153) (lf 1153043558988234788) (lf 4630618117)) (node (lf 106113677893785) (lf 102266124582956) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114341567) (lf 882790197346467866) (lf 17114341567) (lf 17114341567)) (node (lf 6778806341) (lf 8560280119092047478796) (lf 6778806341) (lf 6778806341))) (node (node (lf 113260302033030) (lf 3178833) (lf 8560280150977884684358) (lf 113260302033030)) (node (lf 1044936280432255112) (lf 9150341751067296202780) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 127008023060679) (lf 1466448) (lf 127008023060679) (lf 127008023060679)) (node (lf 827437) (lf 8560181040999756775438) (lf 827437) (lf 827437))) (node (node (lf 84122774184073) (lf 13087703092) (lf 84122774184073) (lf 84122774184073)) (node (lf 105564995961000) (lf 9150395803058917769260) (lf 105564995961000) (lf 105564995961000)) (node (lf 8043744303020015894674) (lf 6936696422425988169736) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2040055) (lf 999880487445594132) (lf 2040055) (lf 2040055))) (node (node (lf 121506840682645) (lf 1026927930309902400) (lf 121506840682645) (lf 121506840682645)) (node (lf 94905178124558541550665754) (lf 806225706286743560) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766813) (lf 666609716033650700) (lf 139103053766813) (lf 139103053766813)) (node (lf 70927023841377) (lf 999887084515000352) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 9597689991) (lf 3457315) (lf 999895880608383024) (lf 9597689991)) (node (lf 1859747) (lf 125356808634426) (lf 1859747) (lf 1859747)) (node (lf 96718788228421268019740704) (lf 87968916832288) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15638257891) (lf 6936669404126758780942) (lf 15638257891) (lf 15638257891))) (node (node (lf 46730922074131) (lf 3244381) (lf 127558247841886) (lf 46730922074131)) (node (lf 3288702989) (lf 8264979100320919928860) (lf 3288702989) (lf 3288702989)) (node (lf 57729796874249) (lf 630578717038575624) (lf 57729796874249) (lf 57729796874249)) (node (lf 1056817) (lf 7231817312605183361044) (lf 1056817) (lf 1056817))) (node (node (lf 85232590831888008332066826) (lf 1008913529116033048) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103916265447573) (lf 8412724198492798189612) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470204565) (lf 792708306576998408) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056315) (lf 792718200034066458) (lf 2056315) (lf 2056315))) (node (node (lf 52229017165851) (lf 1035953271707844708) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570860077) (lf 999897532694511624) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701911) (lf 7231844329804901122060) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926620958785) (lf 9445615759235775758368) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 9740205152083657170948) (lf 3506485) (lf 12617121852) (lf 9740205152083657170948)) (node (lf 11342766243) (lf 123159664394326) (lf 11342766243) (lf 11342766243)) (node (lf 7121298999747529801888) (lf 1112496871911751728) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 66527500754985) (lf 9445453619753585475598) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 117110136316053) (lf 3506535) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702671) (lf 9298167905236374257692) (lf 11879702671) (lf 11879702671)) (node (lf 745483) (lf 7231763262812585050120) (lf 745483) (lf 745483)) (node (lf 2056419) (lf 792714901499183124) (lf 2056419) (lf 2056419))) (node (node (lf 18143888236557) (lf 1008913529518686238) (lf 18143888236557) (lf 18143888236557)) (node (lf 1466535) (lf 9298185932829023305780) (lf 1466535) (lf 1466535)) (node (lf 1108003719927611542) (lf 8560172030501967134728) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 70926889361469) (lf 7231970438291049119770) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 122606352326807) (lf 125354526933016) (lf 122606352326807) (lf 122606352326807)) (node (lf 103916399665309) (lf 12013633548) (lf 103916399665309) (lf 103916399665309)) (node (lf 9371954918371161129118) (lf 7231916387398939181068) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1157563659344150720) (lf 9445732852826087604256) (lf 1157563659344150720) (lf 1157563659344150720))))) (node (node (node (node (lf 1335431) (lf 3244303) (lf 999907975236206628) (lf 1335431)) (node (lf 35736342732825) (lf 125354929586206) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592315) (lf 792714906264010772) (lf 4362592315) (lf 4362592315)) (node (lf 140752589668572) (lf 8560181039900245147660) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 94568470126724) (lf 3260741) (lf 9445723865418042146884) (lf 94568470126724)) (node (lf 89464347826477860678582280) (lf 7379409283991684235292) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 125908377182341) (lf 1112497972765573188) (lf 125908377182341) (lf 125908377182341)) (node (lf 1117020816129425576) (lf 8117414147233648443406) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14429708439) (lf 3441021) (lf 14429708439) (lf 14429708439)) (node (lf 3288703017) (lf 9298185920734395400222) (lf 3288703017) (lf 3288703017)) (node (lf 1695943) (lf 693629111821877256) (lf 1695943) (lf 1695943)) (node (lf 16712114357) (lf 7305793440084505690132) (lf 16712114357) (lf 16712114357))) (node (node (lf 88521223397525) (lf 1135014320561684532) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526453) (lf 8412724220483030745172) (lf 12953526453) (lf 12953526453)) (node (lf 68725718605853) (lf 9445777875628221857800) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249067259) (lf 140747824168986) (lf 17249067259) (lf 17249067259)))) (node (node (node (lf 9463472261) (lf 3162395) (lf 103365904662576) (lf 9463472261)) (node (lf 864779649745649816) (lf 123156845821996) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12819226783) (lf 16577151002) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 5682263785514463297550) (lf 7852564549) (lf 7852564549))) (node (node (lf 1204243) (lf 3342673) (lf 14898937936) (lf 1204243)) (node (lf 12550791331) (lf 8264916049926136627228) (lf 12550791331) (lf 12550791331)) (node (lf 8486466154191170060422) (lf 122057803939920) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17114652847) (lf 1044913185855504398) (lf 17114652847) (lf 17114652847))) (node (node (lf 101715094446217) (lf 14228676692) (lf 101715094446217) (lf 101715094446217)) (node (lf 417827) (lf 9150449846254446313516) (lf 417827) (lf 417827)) (node (lf 51132995510293) (lf 87970057289736) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039929) (lf 122055723565076) (lf 2039929) (lf 2039929))) (node (node (lf 103914386137229) (lf 1144021520621748288) (lf 103914386137229) (lf 103914386137229)) (node (lf 138001394393243) (lf 806241099449761800) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890863261) (lf 5903651734897633214476) (lf 123709890863261) (lf 123709890863261)) (node (lf 70927023808577) (lf 792721500716531744) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 10134610055) (lf 3309861) (lf 127555160834096) (lf 10134610055)) (node (lf 55528357437477) (lf 125357211287616) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197744829) (lf 1112511164489383968) (lf 141300197744829) (lf 141300197744829)) (node (lf 128108608413863) (lf 84671925010446) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 46732801187861) (lf 3162463) (lf 9445732885811436437596) (lf 46732801187861)) (node (lf 4094009357) (lf 9371783744745506291740) (lf 4094009357) (lf 4094009357)) (node (lf 128106595147913) (lf 630578719991365640) (lf 128106595147913) (lf 128106595147913)) (node (lf 1007715) (lf 8117261028144852451348) (lf 1007715) (lf 1007715))) (node (node (lf 87421711769747) (lf 878296495806578716) (lf 87421711769747) (lf 87421711769747)) (node (lf 9002857885867424759956) (lf 9150611975841031946284) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098995421161226388) (lf 8560081958509419560968) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8255266875) (lf 10335059994) (lf 8255266875) (lf 8255266875))) (node (node (lf 52228882915351) (lf 1117019164512288870) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723839311925) (lf 806222408020246540) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658228184424664186958) (lf 8117288045344570212364) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304359002305) (lf 990879885126402080) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 110511187370117) (lf 3424567) (lf 140750105870396) (lf 110511187370117)) (node (lf 11745419427) (lf 138553498501216) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933327044768) (lf 12013928496) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66527500738633) (lf 891790796242845710) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7822230220957885309074) (lf 3285391) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015240155279) (lf 9298185919634883772444) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794253) (lf 8117206978352254140424) (lf 1794253) (lf 1794253)) (node (lf 1859763) (lf 81369229459476) (lf 1859763) (lf 1859763))) (node (node (lf 33537051025429) (lf 1026927928699289640) (lf 33537051025429) (lf 33537051025429)) (node (lf 2023615) (lf 8412670162993851039802) (lf 2023615) (lf 2023615)) (node (lf 6376104027) (lf 8117459179931387346952) (lf 6376104027) (lf 6376104027)) (node (lf 141304224768221) (lf 7305793443383040573466) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 87421577519247) (lf 94568469331996) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557138605) (lf 999897532962947084) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332690051153) (lf 8117360102938608271372) (lf 53332690051153) (lf 53332690051153)) (node (lf 3252619) (lf 891809487940616228) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155655) (lf 3211529) (lf 882808885621522468) (lf 155655)) (node (lf 7010483411371519295630) (lf 116558702215196) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472861) (lf 135799215783950) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010329633) (lf 103363488743436) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 7379454317793297612932) (lf 3522875) (lf 8191246189211708604484) (lf 7379454317793297612932)) (node (lf 8486285992611741450374) (lf 6346391613663047041048) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 811075) (lf 882808893070671932) (lf 811075) (lf 811075)) (node (lf 136904835916005) (lf 1044913185855143950) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1677910035) (lf 3408249) (lf 1677910035) (lf 1677910035)) (node (lf 12819226767) (lf 9372080982320913285148) (lf 12819226767) (lf 12819226767)) (node (lf 14832738501) (lf 666607514057605128) (lf 14832738501) (lf 14832738501)) (node (lf 8121131109) (lf 1153002877057531924) (lf 8121131109) (lf 8121131109))) (node (node (lf 18143888187405) (lf 878307491996762156) (lf 18143888187405) (lf 18143888187405)) (node (lf 1515577) (lf 9298194943326812946490) (lf 1515577) (lf 1515577)) (node (lf 14967087323) (lf 990866690986868744) (lf 14967087323) (lf 14967087323)) (node (lf 141304224522429) (lf 891797393983979546) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 873787397950718084) (lf 3391763) (lf 127550328799268) (lf 873787397950718084)) (node (lf 10625756967207516225564) (lf 95668786282536) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523341883) (lf 16577101844) (lf 8523341883) (lf 8523341883)) (node (lf 6913040483) (lf 1044912086343876620) (lf 6913040483) (lf 6913040483))) (node (node (lf 1171471) (lf 3227975) (lf 990900775847329862) (lf 1171471)) (node (lf 128105521225897) (lf 9150296715071022415900) (lf 128105521225897) (lf 128105521225897)) (node (lf 8412670172895966150788) (lf 1112516664463523908) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876643) (lf 8117450176030667472910) (lf 876643) (lf 876643))) (node (node (lf 18143619751945) (lf 3539327) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751783085) (lf 8486403086197690269736) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510223433) (lf 84671522357256) (lf 6510223433) (lf 6510223433)) (node (lf 16443547829) (lf 8560172037099036901396) (lf 16443547829) (lf 16443547829))) (node (node (lf 103914386186389) (lf 1116999922454822970) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953526425) (lf 9298185957018279116896) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441861204) (lf 8190993956846249820172) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114816735) (lf 792721498568949792) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 13221666949) (lf 3490077) (lf 8191237171017337569328) (lf 13221666949)) (node (lf 1008911880453062808) (lf 139649520484396) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 35738222010401) (lf 846764694902824992) (lf 35738222010401) (lf 35738222010401)) (node (lf 134155989721314) (lf 666610815545278478) (lf 134155989721314) (lf 134155989721314))) (node (node (lf 10134659219) (lf 3408215) (lf 1153042459476590672) (lf 10134659219)) (node (lf 12483674274) (lf 8412499009715336232988) (lf 12483674274) (lf 12483674274)) (node (lf 40136939708425) (lf 1112511168515915868) (lf 40136939708425) (lf 40136939708425)) (node (lf 17047339182) (lf 8560280120191559106574) (lf 17047339182) (lf 17047339182))) (node (node (lf 828746454143238280) (lf 16644595832) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466515) (lf 8265096202707324796972) (lf 1466515) (lf 1466515)) (node (lf 12544308438262509764628) (lf 846751500763168776) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 141303956283625) (lf 720660605190799386) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8117288054694580748428) (lf 1117009268907638868) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1548349) (lf 891787500996575240) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811344028) (lf 693631313797922828) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70926889590881) (lf 103364830920736) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 7305658333200028598407) (lf 3359023) (lf 7305793462074738245692) (lf 7305658333200028598407)) (node (lf 88255274378863047984037892) (lf 126457259802696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557105825) (lf 12013142052) (lf 106115557105825) (lf 106115557105825)) (node (lf 7047274597) (lf 6936696425724523053070) (lf 7047274597) (lf 7047274597))) (node (node (lf 83418980840616371656237060) (lf 3440993) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103365905588364) (lf 8412670146501176623132) (lf 103365905588364) (lf 103365905588364)) (node (lf 1044945627757707400) (lf 9445363544462503018504) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2056437) (lf 7305631310497920057364) (lf 2056437) (lf 2056437))) (node (node (lf 837756402579759250) (lf 1026927927893983260) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 93696104730989123072213014) (lf 9372080991117006307372) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 52232641372183) (lf 8191201120230085984264) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114816699) (lf 7231916395095520575514) (lf 17114816699) (lf 17114816699))) (node (node (lf 52231030431759) (lf 85772107743256) (lf 52231030431759) (lf 52231030431759)) (node (lf 95509714830349899919622172) (lf 1112492471449255948) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140202833862871) (lf 891789696731217932) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224555201) (lf 122056528871456) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 548883) (lf 3195149) (lf 891820483057057828) (lf 548883)) (node (lf 8191210140627843072142) (lf 138548935098396) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100905906333) (lf 135799216144398) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010214945) (lf 8117450174931155845132) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 122891) (lf 3408193) (lf 999906875724660804) (lf 122891)) (node (lf 26940786647049) (lf 6862963498122637312024) (lf 26940786647049) (lf 26940786647049)) (node (lf 1859779) (lf 16577429564) (lf 1859779) (lf 1859779)) (node (lf 136904835915945) (lf 792711605111881742) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10268893331) (lf 3506553) (lf 10268893331) (lf 10268893331)) (node (lf 12819226767) (lf 7822194193255813709854) (lf 12819226767) (lf 12819226767)) (node (lf 5436465223) (lf 7305577260705321746440) (lf 5436465223) (lf 5436465223)) (node (lf 8389566549) (lf 96766955749396) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129505521677) (lf 1116999921649516590) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120639541) (lf 9298185939426093072448) (lf 8120639541) (lf 8120639541)) (node (lf 14967070931) (lf 120955406614536) (lf 14967070931) (lf 14967070931)) (node (lf 1153060609606779068) (lf 990876586591518746) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 17180917796) (lf 4630585349)) (node (lf 106113677910173) (lf 123156577386536) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575611) (lf 1112492472388780058) (lf 12953575611) (lf 12953575611)) (node (lf 15504007331) (lf 127552744914956) (lf 15504007331) (lf 15504007331))) (node (node (lf 9961593105863866925062) (lf 3195211) (lf 122059079008326) (lf 9961593105863866925062)) (node (lf 1044936280432255142) (lf 7379454319987958022172) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 98530627489893313900199942) (lf 16577511494) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 876589) (lf 108861181181966) (lf 876589) (lf 876589))) (node (node (lf 10330428896601853558792) (lf 13087604776) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 864788446912544936) (lf 9150620980841263448104) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430150867) (lf 9445426594857286320136) (lf 14430150867) (lf 14430150867)) (node (lf 1040503) (lf 9445624759837960749076) (lf 1040503) (lf 1040503))) (node (node (lf 121508719730843) (lf 954870336271843392) (lf 121508719730843) (lf 121508719730843)) (node (lf 16711622809) (lf 806221308240166920) (lf 16711622809) (lf 16711622809)) (node (lf 12839492374438441811996) (lf 6493920523659648335884) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2105473) (lf 87966299226144) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1543626759) (lf 3277089) (lf 8560181059691454447664) (lf 1543626759)) (node (lf 10699552943005363372067) (lf 138550545711156) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 70922862469153) (lf 882793495881351200) (lf 70922862469153) (lf 70922862469153)) (node (lf 134155989721284) (lf 8559955861018387841038) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 14161240211) (lf 3539287) (lf 122060555403356) (lf 14161240211)) (node (lf 3288703013) (lf 7084387479601361141788) (lf 3288703013) (lf 3288703013)) (node (lf 57729796874309) (lf 1153057309863182440) (lf 57729796874309) (lf 57729796874309)) (node (lf 860241) (lf 693635708891643924) (lf 860241) (lf 860241))) (node (node (lf 32437673631771) (lf 878300893584719896) (lf 32437673631771) (lf 32437673631771)) (node (lf 93091568025198314593337380) (lf 9371900847131911159852) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007206597) (lf 999873890375467016) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153058410315284664) (lf 87971265249306) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8117414157133615890572) (lf 1117015865977405536) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723839311931) (lf 12013600776) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 720652908609404940) (lf 1826911) (lf 1826911)) (node (lf 70926889394241) (lf 8117450185926272122912) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 9740205143286557491204) (lf 3375413) (lf 9445615774628938547260) (lf 9740205143286557491204)) (node (lf 3154452519) (lf 126458065109076) (lf 3154452519) (lf 3154452519)) (node (lf 141300197695665) (lf 2023460) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047274569) (lf 8117288046444081840142) (lf 7047274569) (lf 7047274569))) (node (node (lf 117108525703317) (lf 3408231) (lf 117108525703317) (lf 117108525703317)) (node (lf 1360121175547961382) (lf 9371909845535072895004) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 876623) (lf 639585916293333000) (lf 876623) (lf 876623)) (node (lf 2056439) (lf 8191075026037589147668) (lf 2056439) (lf 2056439))) (node (node (lf 981886983952621714) (lf 878296495940796446) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515671) (lf 8412580087702768582708) (lf 1515671) (lf 1515671)) (node (lf 122609976533143) (lf 107761266884616) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389615709) (lf 8117360110635189665818) (lf 8389615709) (lf 8389615709))) (node (node (lf 105014166282395) (lf 109961363914776) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557187757) (lf 891811141905858572) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371954918371161194702) (lf 999876089398722572) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9482770506747171569856) (lf 8560280130087163756576) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 1335429) (lf 3326221) (lf 999906875724562468) (lf 1335429)) (node (lf 53328528793629) (lf 105563719991326) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298010295745849426076) (lf 806229005626982420) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 123710025212065) (lf 108861046964236) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1206988890263601156) (lf 3178821) (lf 127556503011396) (lf 1206988890263601156)) (node (lf 31339370061833) (lf 6420178592157042720796) (lf 31339370061833) (lf 31339370061833)) (node (lf 11953868501719538221060) (lf 1112516663926652988) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 128108474212521) (lf 8560081961807954444302) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671546515) (lf 3375485) (lf 10671546515) (lf 10671546515)) (node (lf 35737416622121) (lf 9150359766565317345310) (lf 35737416622121) (lf 35737416622121)) (node (lf 5302181903) (lf 8191020976244990836744) (lf 5302181903) (lf 5302181903)) (node (lf 16980582645) (lf 103364025614356) (lf 16980582645) (lf 16980582645))) (node (node (lf 51131384569877) (lf 1008913530995081268) (lf 51131384569877) (lf 51131384569877)) (node (lf 3825541145) (lf 9150611991234194735176) (lf 3825541145) (lf 3825541145)) (node (lf 16846119067) (lf 8191345235418162102280) (lf 16846119067) (lf 16846119067)) (node (lf 14093889002893577470014) (lf 120956614574106) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 2483200005) (lf 3424537) (lf 1153049056546455588) (lf 2483200005)) (node (lf 123705863938201) (lf 105564659515436) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819325103) (lf 891797393312735258) (lf 12819325103) (lf 12819325103)) (node (lf 7047258181) (lf 8560289126291302236172) (lf 7047258181) (lf 7047258181))) (node (node (lf 113261375774854) (lf 3211601) (lf 8560289158177139441734) (lf 113261375774854)) (node (lf 11745468579) (lf 9297915703657241051164) (lf 11745468579) (lf 11745468579)) (node (lf 8486466157489772093634) (lf 974928) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1024045) (lf 9445624756539425865742) (lf 1024045) (lf 1024045))) (node (node (lf 88520954929289) (lf 13087752250) (lf 88520954929289) (lf 88520954929289)) (node (lf 105564995944616) (lf 7822257251347178405932) (lf 105564995944616) (lf 105564995944616)) (node (lf 1744981) (lf 7231844327605877866504) (lf 1744981) (lf 1744981)) (node (lf 2089207) (lf 1044916484390387732) (lf 2089207) (lf 2089207))) (node (node (lf 103914654638221) (lf 1035935129564659776) (lf 103914654638221) (lf 103914654638221)) (node (lf 11585104751532957909018) (lf 693629112828510216) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103322218709) (lf 81373255860236) (lf 139103322218709) (lf 139103322218709)) (node (lf 70927023841345) (lf 1044923081459793952) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 10134560903) (lf 3178789) (lf 1044931877553176624) (lf 10134560903)) (node (lf 24741763391523) (lf 136351925076026) (lf 24741763391523) (lf 24741763391523)) (node (lf 96718788228420168508112928) (lf 135800424103968) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 128108608643239) (lf 7231817309306648477710) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 29139004497941) (lf 3277149) (lf 140752387571806) (lf 29139004497941)) (node (lf 33538124849165) (lf 8412553052910864777244) (lf 33538124849165) (lf 33538124849165)) (node (lf 12101532530700077023240) (lf 6493884492663606050824) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 663601) (lf 7305604288900155785236) (lf 663601) (lf 663601))) (node (node (lf 85232590957989897477251082) (lf 1116999920173121560) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 134702859460757) (lf 9298167914032467279916) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098999269653364932) (lf 96766150443016) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8523849851) (lf 882790193923653658) (lf 8523849851) (lf 8523849851))) (node (node (lf 18144022421519) (lf 1117018065000661092) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860061) (lf 1044909887320383496) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690001951) (lf 7305631306099873546252) (lf 53332690001951) (lf 53332690001951)) (node (lf 8657838145) (lf 891800692518862880) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 92919001325703) (lf 3522869) (lf 120958896275516) (lf 92919001325703)) (node (lf 11745435815) (lf 139652339056726) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595545776) (lf 96762392371248) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121032805) (lf 792711602964299790) (lf 8121032805) (lf 8121032805))) (node (node (lf 117110136283269) (lf 3539303) (lf 117110136283269) (lf 117110136283269)) (node (lf 1450159) (lf 9371954881531346681884) (lf 1450159) (lf 1450159)) (node (lf 12175328519692063621130) (lf 7305550239107557474312) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2056403) (lf 846758097832935444) (lf 2056403) (lf 2056403))) (node (node (lf 33537319477275) (lf 1116999920575774750) (lf 33537319477275) (lf 33537319477275)) (node (lf 1466519) (lf 7822320309438543102010) (lf 1466519) (lf 1466519)) (node (lf 1108007568553853078) (lf 9445615746041636225032) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566557) (lf 103364428267546) (lf 8389566557) (lf 8389566557))) (node (node (lf 105014166282383) (lf 138548666662936) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021045) (lf 9396215820) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918370892693662) (lf 7305703363693911605260) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3162371) (lf 9445777888822361391136) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597575) (lf 3260687) (lf 1153030364848504868) (lf 1597575)) (node (lf 53328528777241) (lf 136350046027806) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592303) (lf 882803943187972116) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095008) (lf 9445624755439914237964) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 112160656171140) (lf 3293509) (lf 8560289157077627813956) (lf 112160656171140)) (node (lf 97318121824393) (lf 7822131141761518780444) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670172896167502018) (lf 107764152664132) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1049465172316979368) (lf 8560136005003482988558) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7895918115861830975622) (lf 3539325) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362477613) (lf 7822194198753371848744) (lf 4362477613) (lf 4362477613)) (node (lf 13893165199) (lf 6936669400828223897608) (lf 13893165199) (lf 13893165199)) (node (lf 16980549861) (lf 882786896194338836) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521223397517) (lf 1144021519816441908) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416622761) (lf 9298167936022699835476) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057749) (lf 639588115316588556) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304358985951) (lf 8191345245313766752282) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 10000343173) (lf 3195163) (lf 8560136023695180660784) (lf 10000343173)) (node (lf 1008894837821505688) (lf 125355869110316) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114325167) (lf 990890334647713818) (lf 17114325167) (lf 17114325167)) (node (lf 7852564517) (lf 666610812592488462) (lf 7852564517) (lf 7852564517))) (node (node (lf 1812111379) (lf 3375445) (lf 15570108496) (lf 1812111379)) (node (lf 102266259734690) (lf 8412490002516081475612) (lf 102266259734690) (lf 102266259734690)) (node (lf 8486466157489704943750) (lf 14765416540) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503843503) (lf 120955809267726) (lf 15503843503) (lf 15503843503))) (node (node (lf 101715631349897) (lf 14362894422) (lf 101715631349897) (lf 101715631349897)) (node (lf 417811) (lf 9298023798844391161900) (lf 417811) (lf 417811)) (node (lf 12544308438262509879364) (lf 8117288043145546956808) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13872528070710259515496) (lf 127553281785876) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 121506572181645) (lf 954873077803057219) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325083) (lf 846775145363636232) (lf 12819325083) (lf 12819325083)) (node (lf 139103322218653) (lf 693631310845132812) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658083937) (lf 96767761055776) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 11208351879) (lf 3326245) (lf 140749300564016) (lf 11208351879)) (node (lf 55528894308389) (lf 138551351017536) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691323553) (lf 96760446189604) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007367) (lf 8117261024846317568014) (lf 15504007367) (lf 15504007367))) (node (node (lf 83417800140907063963435012) (lf 3277151) (lf 9445777921807710224476) (lf 83417800140907063963435012)) (node (lf 12685025453) (lf 9298023790048298139676) (lf 12685025453) (lf 12685025453)) (node (lf 128106595131529) (lf 76974940848136) (lf 128106595131529) (lf 128106595131529)) (node (lf 1007699) (lf 8559982885914686996500) (lf 1007699) (lf 1007699))) (node (node (lf 102815008792731) (lf 878300893853155356) (lf 102815008792731) (lf 102815008792731)) (node (lf 1098979476296319124) (lf 9298185928430976794668) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9003002017000365523092) (lf 7231970428395444469768) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114833147) (lf 990876586591158298) (lf 17114833147) (lf 17114833147))) (node (node (lf 34636696870927) (lf 1135033563021803622) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723839311917) (lf 806229005090111500) (lf 68723839311917) (lf 68723839311917)) (node (lf 105784551419033653416149022) (lf 8191075021639542636556) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358969537) (lf 999887084515360800) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 110512261243017) (lf 3473719) (lf 8560280145480326545468) (lf 110512261243017)) (node (lf 15503515811) (lf 139653010145376) (lf 15503515811) (lf 15503515811)) (node (lf 9445602263833815416992) (lf 16577331248) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 66527500738601) (lf 78070694576142) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7822230218758660702340) (lf 3482023) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819243183) (lf 9371972895929856196636) (lf 12819243183) (lf 12819243183)) (node (lf 1695939) (lf 8190993954647226564616) (lf 1695939) (lf 1695939)) (node (lf 1728691) (lf 9932406804) (lf 1728691) (lf 1728691))) (node (node (lf 51129237069845) (lf 1116999921246863400) (lf 51129237069845) (lf 51129237069845)) (node (lf 1368215) (lf 8486457139288823463994) (lf 1368215) (lf 1368215)) (node (lf 6241869907) (lf 8191246156226359771144) (lf 6241869907) (lf 6241869907)) (node (lf 141304224768189) (lf 882790194729222170) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 105014032031887) (lf 95667980976156) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557138589) (lf 1112516660705427468) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010329693) (lf 8191147079233580695564) (lf 70925010329693) (lf 70925010329693)) (node (lf 3514795) (lf 96762392346660) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p32359 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11d2934d0af0a323aba8e1c4890a09239e409884f045522ae39d91c289af135c473890b115520b6481882ca4cf24244735265907a244c44b48c992162322931c255004d212e41e8913109549861d78384a4bf015405b525d86161b1a8efc58723bd496e02a803d010921464458850a3831cec8e052598892089a92bc2c7003a02ea8c7c6411bcd23068c788c0a4ab190480c525383e2485a928c0bf01bd493e0118504a49b048407d524b8b2605aa924c255058d481630c9204a48f1eac2fa52458dd21bd43c852438f421b1a920c7170f2145a62839168a47f123c380523d8b0e14128e6c19f239a027a91dc3a708e948e62ff85aaa39b13f40b444f189e213b48e652378272020a91ac01d058d48ce00a816ca46314dc2d648179116205a917c79d0d8d213e47e884ea45b01548fa522b85ce0b0a914c91511a5489e18580b8a44b485400980b4a447161c3d086150be94886390878ca43f06442d5521d81921e4a90dc055016948661d882c6a42f164c0b452158a1606e404f52138052025a908c73b0e6e17e2907c4fd09f2483639d87370bdd482e32c86c4a41300a40385207877605aa421c8fd108548163d085f4a4070104043477f8efe1e14380520180b6136c25d51ff8cb21b028fec46308e20e128fdc347068a009a8fcd0cf0c163f9a8fbc65909b212ea8fac30b016d21b6470886ca37f00d48df51f3898642ca8f8c2ab027a021a8f7c0470a0e154425051ed811a00c40c38094a3d7021404183ab028947a60f981f70709479e13890e491f7238447d45f78a1202922f9c5f70a0217ca43cc1190ae510ee39b843b10f11eb639b87aca3cb1d5c39787b30f2d478e1a080ed07420d7240cc819122620128f0c36f06d608428efc6170b9122ce45984f6a3bb226445b51db806a476604b91d78a52475640b888b1179158639a8560a343025c40880711013240c40447538e6a1d4a490d1a1124123e648a88f8a24f1cd4893488f911e0d421dac33b029e0ed28e9c33b076947464918920a39f16140f08154a39b02fc0aa51cba37a025a8e4c81b1133245444c51c782aa4716883880ca37f46fc04a45618d3215828e1c11d238314bc2ba51bf892e46f640b888b114146ee4538903103946e606d83509107248c44151b783063b52827d057209e130c82451b584f6198a8d9c10d0a5615aa8d8c20d06a11d3639a86950e9946be21f86c4a35b03d42e251ab8e5a1c248808745118b4684462511785360d9c88b8860a353066478d4877832e372a400c80110ed0d4619c8350a34f241c8d2c91b1181375e6eb8dd5098637628d1c34108020e74391835ca343248c482486391fe218a8cfc8911213242c48447ff8ffe243a1b0c34106c146763af878ca337218c47f890c9da705d4769420d90e2241a104c20906f608328ccc17f1b79465e407884d922a21328caced303063c62449c8011125464e7d08e3502ea3fba41bc90b106d232e46588f391fe23ca8c8c7350e3246241b6874ca31f246c41a518d906604b28c5d173106546263158662911f223c438c91b10e121e63b387ac9007200c43c836691db248c4765187825a46161b3911710653b360c78ecca3071be41c251818cb60e128bfc72706bd45f617d83849073060c0ba8eec8fff1ffc41c517b86861cdc3b3870086b70d041ad435f86820d7a8bcc771208945de3ac83b386760eca8bac8ed124621828b9c923118945c6070889d105f23f441747938b1a05a21acc34106b11e3e3c986e70f1d45be39d81150a5e15ca8b6c71f0f221bd4323516b8e421e428a3c41f0c9f11541b391171119192639a914688ff1b9c37b855a82971924374864e8287052c1b7814288f711fc1b5847aa2d306d42a885c4a2cf07c48b2c0c902d1458e0dc9161808a027a8afc7e1086a1eb28aec149028e456e0d89156a2b303bc8abc043013d455623784610709226e481889aa2a7142c02181bf013d45461d48752a1ef011487b514f86ce21a4485887c8977122c25d514d808a14240504561875a1d4a2acc5590dd615828a5c6e70dee155a15ac11502910ac6158836d056945261d68750a28f0ebc3a851458e321d2a8a1c0b5016e0214041811d087a0eac87e514185ee1b1289fc4810c6e00bc24c47fd812e20443fe889b093144f6409913b91fa235a89cc4810c82126289bc4810c8200ec24c45318a621c0289ac02d052a01c2899c13901f144c601d8481093209a4897c89f10bb238442e512d8b261412881c0332206025e0468096a25700ec14784c72253013403851278e2e1d3a892c08f015d448e17a80b6a243007400b911f8552021288ec0850106446e1d582aea23315a437188c712362402451c913114521be1b3886f222f248c43c5115898e42ca889c025003a196425d5111824e0892887c053015d43fe220875f21fd4436406910b92262062884c1370709441e489883ca20b20fc48a881aa207099c42dc8111206216a474c8eb11d144062958568a1ff1cdc2f587db0f591b2629086c8a1fb1ce413d8384a1f710ec3b383c4a1f3149405d50f78a12128a87ac3ab022a15d487681470a36016c03f84baa1e7108410d8454a1e309cc1774b2f8cce19ec59750ef87120ce413083d9069d43b608a8572a1d70a9c1508384a1d3018c25f50e787120f2422850e58c4e194a39fc72d0e7d438e396873116c1) (ReplayFast.packedGroup 6 0x9a995d16f09711fee16082c304920ec43fd884102b14ca69688498a64f1c9c992c3a106b54c8e09080e0a64313e404f531f91a216a298ed2b101014c6e170809ca2c314248b0531985c2453298bc2f706694c56239823ca62711cc12253118dc623ba987c19d22c94c3696384a2a61715f4918530985520cd2983c6cb0be61944982c56309654c0e17a80b8a603160c0ab52ff8a9a1c0297ec4730669249e4438926a5f70654018809aa5f3011c25352f78582092413352f589e616aa902c19d24094bce00b82c0a5e3164c48552ef8a7a126a976c7190d0e18ac32352eb8f421fc2974c7a325cf04dc8e752e58ca212ca971c04100b6136c04252e190a6249296fc583017e056295fc45f257d4b760148094a4fb04e493e52db8a0e011c2a884a6a5b313648f7520b8a3a482a96bc04b01594af616a9212a50304cc09d8384a4f7147425c52718cb61a72935c30124bb149405c524780964492911c51f00c202ea902c0c901f50a1e32d8286849f093c1b351f783c223ac8f8c0070159479e32c84ba912b018444a51cf853e0a941c251c78a3e018405a51bf809620348859124a367141c96a51438762149492b51178052445a880c055228543d6377927aa1cf02348df50e58a5e43d23fec0350ff9248e01891c692371204938491989024af248ac52524d5244e01f91f09217148490249038a42491a47fc733236523ae04891ce91c31cc48f3483982f620e246ec73121c9194e3988652892f120424b449b8902126a24ac481092912662408498876f0cec1db45698e6615a23a1c73322011cb639687428e831cb43a047458e5a1d122b5c7330ad51e6639787988f371cbc3cd47978e5e1e5a259c4830965056e048815a82a702440a94159812205620abc09102ad12b624184ac8963120c258415581220552058c08f01610d3e19c834e86a70ce41a940ab811e02aa056c08f015912be24184ae919b10748734095811a025204cc08d0131026e046809a9163149492e48af8a464a0244ac51d23ed222e2909222910f2254443486b912a21aa41dc8951075214e485885290bf222c42f484591162112418c88b1061208e445882290f7245443d4011922a004242cc91510b122b647588cc908f23ac423424f91fe093a371c91b0dc5209648d88248ff3246c3fc48a792362462062c9230189219e49188669113238444447fb92061fea43fc903114d215648988548fef244c3fb487d9226237227bc8b109ed21ee45784f690ab22b427b436790fe0d9a429c87d06cd209e43d8366849f2154127482590a6093a062c82501891fe641380c480231fe400847fb8ff600423fbc7f70021443e28b808f221d4b5602084a2a3cb10ac8f251b58e7246d243cc53310f11d361d6874ca3231a1c8c851898e7246228afc73722bd451639a9144a2a31cd48a851498e6a452289fc4d3227d12fe24584be896f122c25b50e9891643a229ac48d0a691d4639a87508e971cd43a544a189121282068c34701a11d3e39a874e86bb0d041ae46638e72198a877c71521dd12f624584bc8973122c25c4631891e18c224fc489093d129e24484a6894b122425244a38912128a889c51d222543b639d90ec8ae31cec2b845798e7615e22b9c73b0ae515de39d8576861b149418651ef891247ba87bc48921ed23f6030851f2245237e47e88dea38f02340bd80bf238e026a969c021057605b2968c899100d4b3e28e8504a51b162c94652cd854a0a7c0f781eb07094b2e27c85010b894b2617c8384a58f190c3228700a58b0c0436252c38a4a448a960c50b25654aae09c92aaa57f11b495840af80a6023c2418807103622940378071015a02bc257810b085209bc88b52bd806a0b6c32087fca577023c403881b00de02b409081d1047d4ac602b92b0a573117c17f8334a56f142c95ac1b925670b8405152b180b20e12955d2ab01f5445e904806f072e445a957c36710fa242c43482eea55b14842c386170be14aae00d8080a2eb45d414d52a98a1606e4953c03d013d202e445880aa2c7141c8b152a583461e4a951c03100663bda045c2a901130224009808aa5431c7c3c6529f85ee0b0294ec4ed25371de42d55299809a4822186c05f061a02da94bc71f0f214a5623a839d074e03e2949c39f01f14a460fe8384a51f069407c528d8b121c0287dd0fb24b94a2e1558384a4830d34072488186ce22544404f4d8fe249043f9483f922a20fa469c8d3030a06447a648d39fba05dc7c7484d909a234a944c7470fe94a062c9820125013d267a48dd31b8605e47044f499e9205d40c78f789e933f240c18f48a50f201c407c915101d32466488c9307094a16227907ca0df41ac3b8906ea5070d0c87d48d791ae23f444e528182d2006c05a47658eca1eb293fc36b028d0c1e1838384a4fb00fc040526b8f460c3c363483d886620f41074141874e49ac0a043c5868610e41e24dbd9b7a06340bb81911b9543e618590f89b7b49f40cc81851b7949f66ee81811ea149ee37a86630d9549e630685aa92030d0c1e2483d86de11d22bac73b0ae9112e41e80e1122620a21f3c44b07cd23c648588f08dc724043715277808606940648100a4eb0ec492bc30b24ad49ce24484df23dd49c601a86370ff949be08891eaa4db48a445b51c38a0e470a415c80700eb2454415407380ea0004039526b86f6)) (q (ReplayFast.packedGroup 6 0x424189826f222d52ae261943086ab04f41aa80f8a95313f41dd816d294f008416254a58062065404a54a3809a12baa50c0350129527e24080350a7a065404a880d1022204c42a889b227620a6358849a89e3049c0b980bf01c220a4885910709e14c8601e932124bd5276064949b877605b28a4c69922915266383873ea92f130c2638d84a92b1d7c2f3915ea927042c1c6812d106620d48b988710ad21b6c1a85491804e47ec13e8384a91f042410c81308ec31d84282548d88561e5a187c30f03ee02e2a45c4dd00b6479aa44c4c30a51521e28581b90b8952163f987f10e2e4522a41c48109a21ff2a40c75f0fb61e2a3a2c70b0e8951fe3ad91d2a8fb10bc480547b80c2147c05b54798eae1e5aa3bc709025a478e3ff872c881b10348f1547581b604b2a39c15f07892c9ea398b29164e19a45925473a8e619fc33a8b94a8e72e643358b96a8e31d7c3d652398afa48e29e5c08f03c21614a0980aca2732044407889b22724f2c24c546f8b0e1484282546d806651ae16d8096a8d3000404a54678c72440aa32c2f50a4a4b0c9358505003a07b4a3146c98f421b22a31c769058d50ae0c7942b2861518647888c90dc3194c3708568a797013440388a500de01c425883972795517e404924ca7d74fac8b2545d83f20912a2dc1a328b316342e2545785d2443aa2ac05d22a9514e3a0919f08a1514630a85eea89f010c0df80a4a74f00ac9d3544d8aaa4bfaa25c593289306948b251d5a88a4754a1854478ac617baa22c0292887063c04a5441904e14a2a1fc58d02d917be29085eea87b4d1c40244f789ee44ec2d35167833a459aa1dc7350d3950e69a388b4a86f182c0e98513286a14a245ec823117950d645a910b25ad4d0605f9340a867074c05654318c1614a2413c80b11791fe600887f9104d50a62879428a85f01349b9c02926e550b643f88b8a857475404a5429809a025440688111146202425886712531509e2c1887aa6bb02fc9ae542583f249aaa11d3970e015086245862d0c56009c25e84bb0a3621e2967c48b259d507e32e8384a83b146c25d541ba2164feaa0cc01b010d505e2c9820ea82b226424b5413904622caa08c02f0a2e131c96b940fa3921262a06c72706b5502e0048070a257131c017912aa8131d8c480512fa25e099aa03c2890661500e1709402a80b202c0384203840602d2a01c2f5016e0074160512ba256190499454018b2214129ffc88112214ff601d864109354fee029851701594936017849700de14dc92653f991060eca9fbc49b0a6e4f4a9fac5df0ac612e2880c51f00b612ec88084b8a7e700f49f053f18a1606b404f53ef871e1d029f6c0bf27a14fae21c816ca6c700e49b14a7b94c629d42558a7aa7d34d649da93e79046236a278c04b09e14f96015804b274e201c402883f221613c2937d26f01054f8e17080a4a7c30b8405053418122120c02981d300224d029efc11d0aed4a2e151928aa7bb160c9e88601220e4c7a964c0b5259202da9edc3a106b920c641888da860f0ec40a9430386060c1a102c203040a0e12964c43d25914f662998574a6b318049ac53d7835203240b653d5900e203c96e53d3817a0034080834904d14f460ea93cf8b0a05529b9c18726e64e9a9e6c05d00be0e12948c1ff25214f2e13893c9a2ea23828d2c52b0ad2150c8d288c6a78f220446785690e8615fc2d4484b909608929e2c58303a64d140aa53c3827a4ac29e0c25107094efe401886105394ef60958881119d4eee427881ea77301941c253b58a324ed2278c1d309e202b29dbc0bf01c14ed60ed80aca767014c28b81d302ea4ec6056910d01294ebe1d08148a75b012c03753ab806a18dc9d4d38f01294e9e093806ea3cf14748f353a58582005c05253a3a37a4bba9d0c82f10254e7e16680968c630954318537d8e3a4df29cec1e112454e6e9c6910ea73314640f080b0a72f03e439480faa72b1d8c1e2539383f2148c90d539180aa47d629291f4a71f46f424c538d9036203c04b538b81f203ec394835aa71302fc0bd88eaa70f12c417493858ca21b129c1c30b058d4e062cb83c302d94dfe28c9246a6db14649b6537d87461d3a9bdc0cb0a694dbe166828f26de4a62968c4b12376443a081d2d100dd03f6081801501f94de6909928724114dde9358301061a07dc0f991e921d611b419a537583da4c3a9a1c17b26854dce9438094a6e30b34895936fa50e484a873c1950a7a439a9b6c1e101594dae886910ea6d3203c04d534f80824d3a9b3d1cf01014d9631d8498a6c714f424b436791e60d9a9b0c0b500ba0e129afc52f0ae54b469688496a6bb1614459884502a94d6e2c18158a6b315f42d45109827e44229abc817012902a604682e905860b041d882490152203404a40a9a20e1fdc0548152a6ab18ec2698498a6a7228c258533fa67e4d2a9a8c04302014d3e26d805b01054d363d086c08bdf1e842f7534b817e05fc0aa47698ed20f129a4c1170236009a9a3d10b01594d16421881f01594d0e05f8154a683206c056463585c24cec00b809c849f18d412748418a7a00e442091071136234497786b18d6216b299fd26525dd4cf600d8082a6770b8494f53398cb212da99bc8970b062152913c525244d4cd612482c6a25b1484896533389424cc63928646a65f00dc13580e50c6614dc253532d80b6) (ReplayFast.packedGroup 6 0x46e28087390e6e1b2a07bc58d0b0e08fc8f0811b092a1da42358787083203dc93144958236161c2c6823f23c20b141618f1f0042005c1a2825505d20bdc184926304224e2c1c1928d0f06537c24a8a450d6628fa24ac4951bc628b616e82db1ff112566f18d528237163411f8a2d092a046c3c1904f0b8d12562c3858d047e125451691e109fa005c163830505ee0ab4953824724eb11ac1734a2d8ed20fbc1234495847e16342c38503092a28b493a843905764d241085275945a125411f811b0f06539c2e3411b8b1a161c281927504220e0c08d811719620adc01354e7892a28b42d8904fa09e13f42358473013e0b9a516c495145a08fc2c685870a02498c3b482c5058600741a28255061208441c1811d251a1e0ca6f85c70a9e1c6c61c90e90102138c35082f71651498e2c685870a0611ac3c38419082a171c1a08729087208441c1811b022e498c94644958b0e163411f91e1002e1254162876908d61e1c20c80f78b8e03dca31c72906bd125600b823f0b1a125416f82f728c5125624a94e188d6091aa6dc6411be1413e38d87f4892b0b9c24a904f047e161c2c680172686084408e8a2d0a024aa431a82e3008a091c3b487dd0fbe0b1c61c90e90d3a2ca224ad04f047e161c2c680172686084408e838306ee47842bd85010c66537c94694db0c56538432186c505d20bdc15c94e505ce4aa402182470fba53742e386a30a6e130424a54e588d61e1c20985c701ee0d7aa70c14b048e11ac239916305cd537e3c187250b8d413e11f85870b1a005c9a1821107060ddc51685010d8e1b0417b904f0f064a3432a94de8157012c05554dfa17e534e36b905ca09f140436085870b1a47842e387eb0e36413c9465343887a10e41634a2d8b0e163411f91e10a0614043328a2d0b8e1e1c3c18769268649d4108837706fe0e0c08d8117251a32c412a94db05ee009c15794d30cca537a472d1d111c9537e274804109c1534e33285010ea2091c3ee86c10c562c9293ac37d24e928b611f866529a628b4a6f5147862e09bc8a354df8b62161c2c687f50fe21d443d1836f042128b6a69823f0b1616342c3850308d6118c239947d268608441bb83830236045c9468cb104aa0b140138a2d008a0b9a516c5010b0e1634231821108e611c42d885891459536e32f90e8899b134c26690809733133c26484d51ad528b633287510aba30e401f90e9056213aca748b991459534e2d8823f0b1a161c28086e90a9e1c9438d92410ed21fd4238846308e608441bf811d0236534c9158c39023a0dfc33290e909c20abc0448b26a9a7199428092a9055e13ac25c8663164d4fbe2758b26a48311ac3fa4b25a9a62c92789d4df017e3c4a8e4c6b3158540fe7b3903f017e3c226f1c2d5059e0b4c6f1508f8e164fba6e0c883122d2e6634186711731354e6e08da11b5e02fc6a94f279f0a3aac708909f273a3c9a81dc0352396125a81cc5011ffb1ce439b86c0964f53a45934f7f805a3da602580709e3f13f40528f0b802e0b12751c181013137ce03184ba8ffb12043fe4d539bfe36bca728df2892b12546a980bf1e3e1b5c7858ef51e124ff444b910b221e362636b8e40892b12546a9cd530dae3da47aa8e531ece4ff48e4910e9aa73e1c7b58f7f1a4a44ac7ad44959b121b5c6a98ea31ffa443c40d8899092a3c240be90389ffb39040be8e8a9d4740ec0be8f0a9aa740fc24a889d105e3a8c81d8f0b1ffa354c01592409d473a8c029804d19e140fe82394d91d193a8e28788971136442c88388a31172443c0aa84af0a52175c74a4d89a0ea3c7c0be8d8929b23ab47478e7f1d4644ac67c4d89a11e41548548d892256409278fcd111e3e3ca477e912b1e193c4e78994db0d9e5384a7194d902fa41d2789d4e70dae3a5c832903f29ca3c4aa75c4cb1b2553a6a7494eb099a3612a75d0a529d3132426a8d7aa9bb14043ef86c0a09f19543a84a9d8b1a161ca6e94df29ce1b5c74b904f20ca40fc78981e102fa2a72a73d0751d7a3cdc86480bf29cb05f4a6c54df9ee61b5c7c954dd8b1a537ca6e94e38d9e1b4474754df8d9e1b447b554dd8b0e537ca6e94e18d9e1b4478654df8d9e41d2a6ec0bf02fa5364a6dc6cf0da24152a6cd399249344144754cb1858e49241a2928c98731af43f54c23a21e308c65893891871535e17382c4a9ab133c2649082a9a71a043428679165953468c4849f165151969588086965340b482e90971b2644ac8584b25964a19ec3418b96964b2ca433b8b24a6871cec2c68587023a08443b4927586e610f4924928ca067162c2c684fd0a061404185946520661da491582c7002e4852819c24128fa495a782c58d1ec6161c819857b0a0205c40da81b91e0a37c401880bf012a20348839343271205640e892751d0d4d1e02593471019533e2b185e2a99b07442f854cb807a020aa64d13d0b51531ea5584c3298b22dc44c9362886f0b141608437060a0e12a61c57d0a2221ea2e6c0530961171e2e384fd0b994f960b993e4a983046c0888082a97f00d4a21511b8106021413b911aa97b070c17280a2a977014c25754b98b2607c42f854b7a2124d9aa5ad2df01ca0f4c2d654b38ef216b29a5c583269552c646b85ac908b211446d54af892e235c2d454ad827200fc22f846708da4e2c95880c726cd0c4e014804b248e02b4904806f0852))) (q (q (ReplayFast.packedGroup 6 0x191c12a862b05a12a3605485890b1a13f42818139026e01040688a8d094e128403c84df004e095458587830c8d2c2e03380a90b8e08d43fa4a8d8b1a16240548139026e0344020813f01e6019c2d8854f0fd6140c39b87a3209e4ac401340f3815216342c384fd0a060d1c1a18377068a0dcc376811b058a0bdc185821101e62a349548041004e01e425085b324ea090a546c347068203cc546836906ee051c0544a8d836a1544023810081e71bb41a1811b06160ba4054812101e632d460985130096449440e880919420416268802f00dd03de171907481e71bb41a28343058a1bf4079864b0592046c18582e9015216242c685870af6041407b92a9291615743958b0d162e2c2c5468b0d17ba2c3c6054b0b990e2fa45858c1e962f2c345fe8c95161f06046114b0d97be30b460b8b0b8326308a546d3991036203c5fa8a41806a025a07bc2c917aa2ecc5dc8bb5273a02fc5d794d905c605f45df40f38dda0d0c08d82f7068a0b141ba8369015203cc156858901ed041609c8bce8207144c89240f38b0e0ddc2c683730dda0d0c08d830b04220bdc1a282c500ce02a42c480f7161603cc26086a50206133c26a8bc082072f642688ca481e713f4054834506860b14376811b05ee0ddc2c480f706d2140c079804923f6040c8ae82e682071bb41b483430376539207bd2a902720b9c2ae872a81e702a41a186ed02360bdc18582e90b0e163409080f306ee0dcc10886d7161503ce5de8c09190a30ac587806f10324e62075c341068e4d42033c0a9024216242c685870a06140439a83af01ee413c08281b5027204cc3a890ed1482171c29b855101e603ac0138049151a2c34033865926721b1426091490d260bdc184874704222c2c58b81030dae2ef2081cb0f02052c5e36b8c72961f00bc0168c6296172f2c64f8c0d197a30ec6338c79051e07843208b0a961b0c2c48a8cb106860e12546c5010cb60c143624a418a021f943ec88b10d8e0c241088242899b2e642668d6c8e8f0c1418483848e5706ec3c385c6820b03dc05483af0e6a16243a88105037611ac3c387f10b8e1574098928d22f60d0420941318c8604c2082c0f701520ebc3a88735020a06e4954814706ee0444946865529ba090a082c3af0ea21cd4827858d0a02041434382d18d8a1b0417b928329ad04168278131251a0d0c082811a8263195431840f781520ebc2c685870a021e0c38d87470e32171c0b881bb036a06e47fc82d1148215ec395813105aa03da543c30506124422520c0a90f061c6c2e382350e8e1bb41d787350a020bdc97e87f10d8a09ec3d19109056503de54380f71e423e04752939d212903de04c88111136203401a8a8f01ee3e6a168c58b0b1a13f424f84a7002e01f40a3837b12020b1c082c2c505ee0b9a07bd0d512463b0a054c58d0b1603dc0dd81b901520c440828a8d2455041658b80f7037616342c58309120205c458780a905aa026440a886d06220b4438186ed0dca14040dc8ff90b6a0b9c1628249020a1d1c5864105860a0ba43d78c270fea30e422291fd21c629041918a15146a27ac521810504e20e5c19d842527fe1cb258bc0f7037616342c5830912022c3c05482d506220b440dc85b50b6613f417382c5002e129c3938a35148a28cc36b83d320e92c3e05480f7037204c636b8e2081530b4428084fd0b1a03dc0dd81b503723fe42da85b30b0e15ec05481310e8e1c74395847305ee1fc494182c3058e0b241248017094e2c345878db50d9e36ea587c1b90b6a05c42c68587166a2c3c6f48d9f1b7e37946f78df1124600e444b8a8e961f2c3c58b4b35837206ec7034b17869a2db45b783cf16e92c3e32086391c212c360b8858d0b0e026440a885d150e1b3c0dc81b5037616342c3857b1e0a3c9c019864104d23cfc1a6907a950f3ae404c880d1f1a42f4491d107221614648fb472b9d2237ec516905b1e1e4e747b6413181520b4407b81bb036a16d42d9872b0fea11c41ac40a985a214042c6858b01ee06ec0da81b91ff216d40b885870e322a4c4b6922b05d2354c05490751d1e41547b582dd124502a62c3858d0a02162c07b81bb036a06e47fc85b505a21c64549896d24560ba46a9808d184e16cc0b8857b04261ebc0548031012a20348858a870a26491c892800b10aa1abc1738130950f1c64549896d24560ba46a9863302e23a2ca7182dd1e26191481f82e7290604c24b6d28328fa1fba054c58d0b0e39047888ed11b5e1c6439381e11dea0b9c516892300662a1c4b68b0d020e02a2549c4730fe92a462678ec2951f18dc2678498951b51cca3e824482631c0c37686e504261ebc3938719184e0914a3e922b060a47f40828b0d151e2a3459a839b02612a3e547838d01b62d2c098d1e302612a3e5498a91151e0e3c39683d30eb210949fc8904961b2c3458b8b0f150e0e6c06d9476984f08bc3fa42d18a02163407b81bb036a06e47fc85872066046c17b82d123c1248e9cc94d91036000c9b442d18af630f460a8c8f18fe2fe46138cc303c20b4449151e181ee06ec819811b05ee06e482794d6a1f700d49d44c23984600d40188c1e9847026c406910b220e308c609504f868a0954946411b823632c2819c58d0b1603dc0dd85b5250651f43f84ff9861602dc00e82c7068643ea07bc0f729c240ca6f1c65f097d125642188130135) (ReplayFast.packedGroup 6 0x4aee02592baaa2f03a401355158a2217f429455018a225402a89c04b276954462be85aaaa1f0b5448d523f891a48faa86c4d30532501489f550b8e464c929f6c17327d94ede0b993b68e971c6c3a5540785d2501aa84c4830afa145442a51678b26459aa83c57d0b592ef62d4851122762ef2a82c519190950d602084db09412f76289943528611da62858bdc82cb05943b4512fa25e1262a81d363025954063028528a977131ca5d48e383b61464300857d11c553fe2899430a9fb14640565405a80a2282a7dc52f0ae153e602a92c2a1eb43d448054f784622e621a7c4270eb60ecc4938796841b0d3c106908ea9eb03240b34f49822a05123bdc7590ef536f66de8f48a9e7175c61153db8e5203d49ed54f184e62372a77c3990e8153b6085812ca9d3220c8bb545387221a0c38587d328a5539e8e891e4a9cb1c143418740a9c71c441a8434f8e160d3aa70c39d29bf1c8c1ad54dd8fca0ea489354d981da071260bc70b182d535e3ab8798a6cf07d40fd9366a68f144c9a392dca9a347443cb546b914e241a8e2c03528d646f49fe485b90b609a2782c5831e0a471404c54cd91921d0aa64c7870b9153063ad8798a93b076c7cc53d58052012c9ea8070a9370e7c8bf54778cf643ea3a8c71d0ea15166a2c8154a8eb10cc23c475187461d42a31c5171b3d516627680aca88351047a781831fc951060ba818f1f2d50f6a1e817502f63baaa1ecedb030e3d3aa0ec80900d9500ea018e6d03aa3b02a01c1e103a63f9a9ffc48b091a2db29fcc941004d4fd63ec9126a77307b40cf91cd013e006c27c80b4a75310f40418085298249bc09e827707094e7e04294c125154e6638d8648a70f1e940fd85f491c7238c2ef536987560e129abc40308f54d460c780989e4f00f4793533985c616c2988c1ad01494bce019939ea58b1634a4d52898f121c02903c58d035e481a93fc1a7293949d60d29156953b146454e523d891648f2936c2e30145498e17180a4a223062c88852578efa1c02912c52303f24892927c3a106b147de02d8084a3c70154990822d0165478693685aa9aa70b846a9404f809e075c05651d7a87a01ba8d2c1d1024209028b7c05b0975238e471882301590afe15f802102d9457609085fb0489293e1a68a4ea1d3160c0e98156a1c707bc11e5055836e0b9404e504f8a1606b4953503f819a07ac0b45033873e0d627fcc2e31e4f06dc04e4f1380c2479a782c18302a93a2e89e80989d0f01042524df18a4a4b126f7c3bb05852cd62cb83bd166931e628b8c789b3f014c88588a3270e44926a9c2f51aa64bcc0504d5389f2500a65ec58302f20552658c1910c0215f494d4ca5805e134424b4c9589be4b52643c6270c6e1aa498888dc990b15f443e910b0c024ed40ed804927e931e6451910b00a652ec0568563299931ce02684b098770b5404b4c398b564d5c46d4c2d819e14d2615d1c50129151e0c794c9013115062a386db0a81309e1c69474984704343a14c17871e1cb2609c021019a302e9a1820e80c7018c9dc4c098e3a2ff61d1835a97d314242504bdd835a51625ecc4d10096144c40688112216202489280ad00e20414084842904de0e5c8c34bd58302248a253c045094d2f2e0258513178351040374bbf8042005c07f4bbd917614a25dcd1d701292ed61a68a849033012c28992d7103204125d9c17529412ebe28e933897330e9c23c4b6d822a15d25a2c37b06d6052259ad24f02d92ca6268852886a708341a94b278a0e129a592c507162f01042534b0f8a2e52ea586c9e71402036c5034b0b8a2614a254ec1e125ad2a4e16b809a893f141c24f4a87940a281c2498a0a94c7298c535849314f125b6384872c8cab16dc390878a8b6b16d473d86371d0d16d632086391d5516c628581c3014912762ba941d0ae51256025943d00e110565a186771689056605f8031092a0562168c7832511046e0dd841481e703cc85284d1210503ce26384cb211902a62eb91a480cf12743c3878301e6019c2c5858d05ce02a481c904e81e7163428082f7162e046a054cb0f0581019e8a992a9093a1e1c054858b0b1a019c480837b24fd019e24e85b50c6a4aa43c185b105a203cc033811b060a25b439c928d0caa18ac32f82b109ca2c9427284fd29a125b62c3858d015212743c1811b06160c2431885b50a021b043ee82428c63044410845b3805e4ca4082449d85a2162427e8b0b150e456c2ae84fd150e2c2c2d980a9013e004c2c3916f0a02019c2c6858b093a2a34318896d002e0b1c61c84bf15264aa418282ad05a21c942718b270d4a2ca2318c46b0c612a3607a9462950f019c92080a900ce2a4c2c6858b12da1fd4280823124ae118c2c38b0b22de16cc16880f30b1248ac1748305187240e454391fd250243a42ae84e30e4a1a6c54e463185c6106224ec0a900ce18c2168c06701520b442d8849d0c630e9c3fa449d85a22c3424e80670b6215442a785b3151a03cc054858b0b1a051c1c18111251a18c461c8cb112da11ac1214b0d85a215442a785b1151a019c05487f508e2051c1c1904f161921ae43588f685a32c2c8b182d0961b140c087c113021e009a168c0f30f062cd4395858d09fa14041688b0d094d2cd6098903925190b463c1858b0b1a140400b82d10e722c3c6588b17a5061b1a587c2f706120b9c48082c4961b)) (q (ReplayFast.packedGroup 6 0x1b5c8258d5718fa00f48804845ab6a21149a555bd82ba4c8436b95b12b5e416c90a93b9061a0c3c248905918fa31fc7b685fd2b6e3c3c0d89281061647d47fc801b003a03ec163914b120156ee29780faab7306c404e55b7a6c6235cada5519802600540f6819f2a3156d62c1853d02fe16a2ad9c73b0e6e17caad8c01323e956be185954cab5b4a2c8848088ab570c2c36248cf919e20eca8155a98ef206142d555a7a7b60d7439185c6ab4710c423b415d82ba4e44ad195a681bf00bc093834d0312037c898525182ee049c1a69250ab4f569c82840df801a037aad3cd8528174464810512f824e3cc288cc02f226e1904167828f114244bc405940a8a7714ec29c9118a28707448a155a3a722057436b8fbf0dae4ea4ad1802f20b65614aaf5175805e22dc44c84991172202445a88a3009a31cca95807111c32384138812b22e9568e36b95a2ab4b0ba436155a38da6564482f54478af6511aad0c4b9097e196427542b590f2040407d83a10569567e2fe8d40ab3b196425f559b8a1606fc2e5559981aa1fda479c8f312195576048955c91df1b8c47788e0ab2f149439b873906161b2a0adc021017a056aacad3631dc14d76048935cab2710cc2018474ab1b44dc80040cd819a009aac2c6412001507e3059060a43706f404e5219807e04d406380fa915b069c0b64743915a1d0a8eec135018e047a0b1c0b709fe148c01382c70166045c0b14eed8d9e4172632d1dd226d2f3630291f897931374489941f097505760ae8c651af22f245e684c719552f2626884c3179135e628f8eec98cb057465c873b0e72130402a84bd098632ba5fac4911af1056e90c815a97df160cac64bcf899e1bf62688d9282bb057465a84d109862f3c37e86ed092201545fa8bef007a47ec632864d0c82250a5fac055091647ec01e8bf482bb12440ae9585243635e607994971af156463d088b0a66b0ec499a53a58a16070c17193a4a7a720fc42c93d327a1563e00680e4ab1b05e42d453118a164c4290dc4c12b1a149490d558dab0a3882ac5c251050d4c7e2be8601031614f498f5589835a561e2c685caab0b130c0ae94a98dae412a0aec15d09823c4a225c12727da05cc05f844aa46723ec35d45df83aa16142ef4f1f85c60eec0d594a91e3e48cc052558183165602ac1c0c9034a03eaac0c53d26b155fe2c6816aaab70244aad554b8b26552a9d4c6d71aad4c8636b8dfaa4bf0f0c3be876a82bb13049d484ff0a3e148cabe925f215600f492d932100aa020c1d5911b055e02cc1bf837904a2082c0ae8026aafb133cabdc4c321614ea69d4957b2afa134c3688d54aafb0ac4248814b20ae362c8138641051e28c2abdd3a90982486c71055798776082a9d4c4c109a2133c6c9921b1c5d058e21c8163041542ae85584c509a635e2855d0ab098e362a92fce27098a385290dc055007a486c9d4925ea4b306443008cb1109a4962a9dc50b2a7555de0c68226a7af16349eb4f51889a089a766c18d03263ba217ec2fd017210cc199483990723b340c381951ea13b3641c8ecd1db93b4e0c681871da5080e02e8202aaeb160c0c185aaaae7122c272893aaae3119c20c556f80be4b22776c7390e76018425f4ee39dda06640ca8ee29ddb3f240c98eecaadb160c2be8d2aaad74d8c932934aaad3119c239907caacf17f43048ff4aacb1ce425f556389c20212ab0c18f26b1557ea9c9500aabb1444aadc58510a9556685f84d31b09555e2c1857d1f21055e2c281d502ad55561a3834302d9554e7d981831e8d4376302860f21b955462c6927eaa9f00840b3554d8a4607e405c554b819205ba9b0d1e926c1552639d811d070950ee39c943aaa8f1c7c32555458932550e8ee9514a25f00ec89751478722451aa10c6f128414f2e28c93caa683145c9a053c582f24f1299fc039267d514e19094529e0b060c7824c1398260822a55c50f295516ce26885b2a73b16149ce415982f60562a14c02928514f760bc93dca69b14849a6484189e62102872c73b21c952ee28b94ba841b0e3c10650e982f243a29c3c619270d53963e294e4a9d71324a7544f1805613c2751c2dd1d4528b616a8a2c86ab00fc1aa40678c36019a9aac02d26a9439e24090e6818b0cfc0624825867a2092977c03925dd53de21994f6a9e3199ca7845cd8a2e1732a60c4272981378e28e8de28e57186c39555418a1652f23a2c38f0e8951fe213947e861f149418752f183e24bc296fc17f25bd238633588e0a89f142ca2754e1880253825f4c04517d1129e28484a6951b0e84546440d8e4610328e0c115238121e639d88788e9b1c643a6553fa20a056aa9ec7f7100a01c2a9dc58d259d54e68ee8498aa6f07bc90355358afa177a19cc2db067154ce29b9204a747060c9d1553185ee0cca871c03f246e04e40ce92e7257e438aa97c2f71bdd481601f813924094e8e19f833b26b546be8d786c0a43b00d49d194a486730cf419c803304d117de02285f6835306a490e552d89b64b529d0d3a101bd54ae0268104a98b5314a1855298a1e132c63955278b1a06bc2e552e7aa4e020c9738084aa4f016402b9109239e0222a92c1f10b2606840b45237807e48daa91c3af0e9d447e02084df223d548601f92aaaa3f0a24133532180aa00f404f932109f24ea490d551d898644daa8dc03d263554660b485010169) (q (ReplayFast.packedGroup 6 0xf161648e79078a11a4199446d8ee611341f543c592321b4c74441f3806a144c60191bf012d02ae05581f32c0a51ecafe96032b850e1e239930883e702aca7c80ab2586007493581ed060207cc239833303ef0c0416388b105be1d9c1e241f3815642ac8de81f3060251ec24884e52586004c00d830d24d6084c1888035029640dc24c8b6b1142205c04d81f7066a2e3415983ab073e0eb420f8387152a2dc45cb84550e16035c1ed888e83ef05c423395f903ee1b3caf241f381564b0c00e830128f60c34935849108da4bf415395fb03e511b605585252a9907ce27181f283ef11cc2368ccd199e47a20f9c1f703e647a487e86e50de21cd4326869aac0b0bd405550ab815653e4afe86d32c0a02ac180947b2155581636982dd20ea119c16480ab05ea0ccab01c4cf09a25806a7c8d92abff42f426190aea92f525c24895f381e635eaaa6c3012a9a0c3c7fe95f30d8d57f605592c3003a0c04acb93772bf70d0c16355f988ce11b4118938aabe74ddc37c87aca37b0b24961801d253d40de3208637206d445688a8d94a2fb4bec8de92ee898b45f4af984c51af557ce6c9917d89a6131c85846f78cb22ebc6f986c1235e15cc37b87ac97eb0bdc16f832e815757cc0558bf521821b3485f4cf985be4a7a5fad5f319f213045fa808b224204dc09f82a9257232e465a8385256245f41434bf599f257ccae98bf4abef574c67b55f399f2133c05595f32beb1b4c86c55f399f2130c05595d32be31b4c85955ef803a005c04155ed80b612f2af5c6f70f1557a600d84b8abcf1dc483b5337a66e4d8aaf2d07503261b3479c55e3832641fa8d4d1a91e89475e02591d6abc31cdc36155df8c8218dc81655d98d9e40b273cc2db05ba39e2ae5c2dd2b8f1b4c83e4313916a22e4885880906251d0e3a188f4ab7f0b7416d900a9acf15f46b3557b8a42161c63c52ab836a4aaa88bc467222d552609c808a99f302acae4882992321676369902e854b484c94393ac8237197434e40ab823633e405582db205a133c81040ab99f202ac08d95bf1052133c31b84730982570c8108cb51972016c91b859d054a04dc09f9549290a1e8c8e75549997232d4239917d0669167679880350902186430d90bd2176576428c92fb032a14f42ce48298922052c41481392b96552430d823714163cfc0ca90d0aa93572c248814b217e149c53c4829905255ecae148298982572c04482890922052c02d92372a92186c2ac95c68b3b20a42ce55c7806a025c40a89f514da40b479f885d2b8d552626082a580b60224152829f08e65214aa49312ab9719048165549888214743d084b9023a15cc37f9548ab8742fc26290a4ab7f046c67c8ec3099e3ae2813c7350e6e1fca67cc11b08e61bf416495308dfb576cadf40ab82361bf467c95592b9600d4ae184991142202c40b8897221611cc0259213123201c41649027051202ac197861905d24dfc81255dd83e206841dd924a8483577412340ab8c6e00d424c88a11016225c885804b00de4eac038812102e20a2412080ab065d45f695c917ca22f0bdc88b4cf982361bf467c89191cfd5776088824299f33af42698cf88dfb046c36786fd2bb71b3c48c902cabb34ff498bd0bb0a7a3cc208dc11b08e60aa498b411b8236576c6c2459d811a227c44b88a111f6215440b86bb0b3a026aaebc51d0cb257646f995d721d5576e08d95db0986574c6bd55db8236575648c8d4ca81f3ae42618eaea3ef13e42f8490b89ba47da08dd5db023611ccaea89191216301c810490b9232012c24092130ffa40ec406880f116e242c810511785be0cca485d10b011a144c58580ad0d56074442a857b0b36174c48590ce8237445c16d811b09a2408208dd11705ba0b2430d84730236301c83a806703761e1c17b85c90fea0cbc27c868f2281301e02582c9006a300c174832f051201c435a9328980700d428992470d6a503a08dd11705ba0b6c164861b08e60b446018c071cf206ec3c3872b023655c494f87f50fe21d9c12a87490e02152c1af54158a6e505288bd1172bb71244ae980f2abb3147432c91e70d4637cc0328749070a575e17f87a30d8518ae35286a30c56193288bc035012e0c4448c95d5006a2044404804b00e201bc406910b0cca408428980ad248e0424214826f18da31ac88b40ab83a20ba405555d592323a0289cc0352271574e28e8659228157461409490a67f063c93c482989e6204c89d8811113620a293cc77124f1057699f815d20a2400432082db2906355c48c84cf0986573e82e95cda916412aaddd5bb0ae54cfe9c886d71b0a408499f9118ab9724646a5533f89824cfaae4c919204154463009510aaff068cabf54b38a7a15f4a5955c781b609aaae2c4c725315666acc806ea15742acadfd5c30ff930ae0ba8c2b2b7d08a6303844f0451570e3208637204d57062c6816eab7f05d49e855b18e3e1932472c9210f2d1e663cc88e50c2144e62879138aa330e741c253b9913244da880c343068a0b1a0aec15d098244049c8933f97ea01848f39558a44f160c99f415da44e44040ae95bf1f1a48c6a8c93b8a44f56c4913815d03ee0744adf9101061a485465c9021196a42ec89b85832ad6225c44e8f31220e44ec0d892811ff20c2c83a815b030a1de491880faab7f440471055bd8c2e161c4815101a64256f426084d10986) (ReplayFast.packedGroup 6 0x23260148513101a204488588092061030e2c281d50c0a14440148c2b02ea003c06180c125ba2034409880f220e21f4aad884f116e055c2ef85e10eba089ca80841d0f821e5c2658925119215aa5dcc03117714cb61a2834709164cb2075c1bf01d547ee02a91fa959f2b7c1e98aceac3f1c443bd43b386c60eca526ca53149a0f2452d561d829203e2b0dc0bf278958262689608ac3335bc2678d929acf359c6b256179ae6133c6cd48ad89a207ca1dec0c9077a22b22d7c1910b5d58563fa87f10e921e941c2561385b63bfab06d60d2179584665a8700ac1f431c30090caac1b180485d560b8d9e364ab04c4d5212d581ea4b81f2ac0b062c707560385ea0afe16f82beabfb06246da55fb898635baafcc047038247bc2a892db0a0e190c3228697251a0cbc2e584010f02032c08055e58a02172a90dc0432435576e172914cabab14dc5f455a78742569aae5d28d0a0e18542e187f10a921e7c380542f899650baae4c4c7285d570e519924f13d556fea7c8d4cab4b032445652798b0605e493c55a187320a6aabec1970b5f1de42d740dfa26e2274417864105b2037a15fc58d035e0afa236c34d08d94b863918360888f111c970557b834a45828fdc489008247eaaa9d161007e020c0778be89bdf0bd46f74a9380662a4aaa6c98304be262208ac1150aed54661a6826890b7064c1a6885b0135486e172921a97c3413c7ae42038a46080a5efcbe117be0e12a79d57d2b85377e30585fd1bbd52fe9278088a913382c0bb8de0a51305ec7bc5195831e554a8c1c11127154376239861b048d430e8ca818103323b72063c0c727151e063c092889e97182c86e4ee78c1a430a76bcee7030e05d476b4ee79e9605ec7734ae585be0b02377c6ef23052b8e571866d15c9508e02593a6955f19ec5575407a82e05b28f8c40901fd32f60e991f1197945769b1889d227620bc29e956b017e56d40e8915d01c14f562879488a78752441408384857f0eec15f53c1877605ba962c18312454aae30790b2a2eb0e5c0259247015a09bc8ba52398366119c12351e98eea48e28ebd51519fd46f60ea8e5aa34300d404b88111136126440788b7101a228c885903b11962c2a8c3c03f255545d60848429230d230612882c68a87150c460812ca27314648eb50fb8192439e0ce80f8a15709540889422a06f074c65e503587ee040210fc217043e475a818cf69280e491a37ec04b1ed2144ca0391248ba7076c9fd41f38ba607cc37e4fb9807e02149e18088827b00fc245805b0102009c09a813d27813ede32895a49197173458793fb221e09cc46e88cb29e53d8e1c28829066a219621a86c683e707cca7c88652b913b36766907490cb174c0f9803510ca246404b880d101e22dca80948b1ec617ec3058e812052406cabd902a9ec700d404b880f116e476c585850f1cf9367e28b85211b3d3d1e604869c90530bec41445d38ba656fa6c3c6ed0e9d344639c87350d45174e2e986fd2b9224640f982a905be1b4c17b83c5205d2dae88782e907892a560d481d127f5174e2e9866505b62dac9d58d87152a34426c3c2db275605d401a86370932228440b94bf01a61b3c6c34b6b85b602ac5b58fae90530bfc1c245d390520b6c7a38a951a22174a54ac2db0592174c0b8818702ea2a547674f4785b60b240558ee121ce174c7d9817102f63d1c54ac58d077605b4010929e90530b6c05588291f6e174c0ba8a952aa23d8a7d6c2f7066120a605582db10523ec42e98a9585b60b240ba818f2a5e3d7a414c8290ba605d416d8a9490530b6c0558faf03e602ac1548bf508d220a27d4c1af25893d9687583309d130b7c6f74e79a24e1d3c38d85ca9cc7455419a4d11831e061c7804ccf868254625b8c2f7058d2a56aa88f5c83e702ac0f98b71199e34ec6c580350c6e12644508817275652fc8f6818d02ea2a52667cccf227e228440b8b7112324eac48d8d11288a47b40ba8d8785ba41d48118efd2aa23d6a688c0ab1f5d333e5b881f3217d33363d08b8c980f025c40788b7101a442c28982a518074b5c10c8b0a971b0bdc3634b7183e6576a5b5c91901561b3c7db4a95a0ea34946c395511a2107ce0f995c88b37228c406451fa32e02520f9c1f32ba907de0fb929e83e7166c48c80350622199404b9139203600d42cd8097101e22dc432950103e6018428f891909220bd491186592b421b0c2f6902a90cb24640558fb08b370b7448c81f30cca0c44ae9859b152a21948044a959232143c026917522722ca496e86b5043e16ca432c2c9123254bc7ac81750ba71ad487d459b85ba0b2448c866501560c447d68fa9009a44e496e852522824a7c0b886512a5e008400b95291e8e2294454817b1132202c9268ee0878b11a419741f3ab9257543328311006a02342408919078a144c02581f3152a520c152921320761b4c8ed91a1072e203440b86ab04de0a6c88588b310ca02b42cd88e90ba608643084a95878a0bdcae982dd0592144c48c80ab006a2a54603833108d20a247d493d5092a223c10b8b0a952b012c28995cb105247549b9888f0da6540480f90311e0e40d49d9858724fe3d92447c513116e22d445c880f2216202496e92d7042a4eb2414c6d31f710f1648c82f70cca0c4401a83c5012e44e473e83c5006a025c40788b7123202ac73195010cb23a1436187a11051))))) (q (q (q (ReplayFast.packedGroup 6 0x9d4013568f8e0e19dc3a0479b8f7210ac3a089210f355a3626981f2a2bb05fc8ae5403a8063d3ca4e8e5c880f0ea473c426b8b7e101c3c74265805a01b2002c26b000a0992b45c6410c72426a8acd15917d14f7e245848909cd23e62aa84a68bd317a49ef46bba45223e435d46f58dce1bd432656898df61ba42ab5687a90a0cd2596c67116595a160ed81d31f452cae341866d0cee2caab41c68f236959ee2629096ace30de41b582acaa1b00bca864ccd8a263334a7f5657837a595ab2fd3fb117a4f5291ec51b2479517e44c945e976705d4491880d176544169c4910515392ee60ca8bb8ac3f1e3c53e5619809a2f02a4fc08d0afa1464a4f55e7858e00840b7553d8b2e165496353559ed2201c44c9354aa4f007421d82c69b8337048e95177873e537a327c731072209c43274457884a45da229c45706c6114a8d8c7732bcd2d661e182c696a714043b54b518e1646c48474b1988a2467c8474b1196222d4458985db16b12c465a98b110baa2c625a9c5d70bb22d4aa81c053276a442c45a84c12a0149b6a8088bd27693dfe02095269153120c02684cb2a7912be265850f009a3234644926d1c0e587c40e88b9095e443c9fd8529114a22a421481d10bf622644058f7f2c3241a401781051ed204840848219072e09bc7e38803106608fca8181b920ed3dfeb0f84af1152202c2658f7eac3f132c404961f1eff3dfc805526d899649b440696832cbd49b601484cb191a3224909926d103a12bc454967b101659c2936c4cb1012587c18e9298895f0134265850f095e54a4328881d1172443c9fd852905d2175c9369078ac3f132c287804d10fe12bcb0f8e07201651b4b41c4cb0a1e2034407910b116e4fec29485d71b3e41e2b0fc87f2a52194444d8809099612a4034961909c641a40178f6909320a24319866b0d3e41eab0cd3192079582629b85a6a25300b41479128ab7b010426d805b010d0a66147829920593c660c781871e31212e0ea884aab270f4cb0f558bac125862ab3c3052b1553961179592889700ac2254bcd84262f32a43c60b2acd50a626a9428a8d3185ca4353eb81924faaa0ec1fb2b79477602b91dca7b3004c9f853078732539208cc11927b1314eb148c52815f145c05747fb81221fea643c521260d18f631e8c86a5e70a3c01492f322062044004941ca32f465ca504c85990a238c4069468a90f161ca4354398a26012ca1c8b28ad0306c4021931aacff014c3d0852125a31b1c36082e90ca24b42b3ec2e9241559ee02588a91016208c03883190205002e28c808f2216215400593b4acf34cf49c553618a4a0c34187936090974fb43028173024e212a5e4c05b179159de26191a0a65754b474384f92655333645b8ccd116959d641f934aace700b41478070ace3012c9048513248e09bc014806f072e02b40848429255d3dfe1478f7eacdf1364aeb4f65a586017418082fd1ec959b6456815c980f00a460341658a4a0592a2ad2c3061a51525e0c50f09962f02b35c6fb0c8d59a6167826682cb47d4185801d003e141405c8165058d599e6f9935eaa5f0b7ca9756658ee21de483e515d8072457299ec0152679289651b83211449598e09c81b3047959860cc8a92acbf228c58754db87e20b129b5c43d0c612e3e00e801701092dd69b592f296df036c7904b5da1a214f479f4b5ba086416429e8f0e87c70ddc37f857287bf0f7c5c783d916e90f7e1ef83e316dd2d0e31b94da8ce72d6c5a1867316b959760f0934b220a4feab2dc04b00e259668ba93acacaf0b8c2fb43bd8b2e0ef2a93d52d09b6016ca10933090eb21d4a9354b3832e52cab2acd5302b956660159598aca70c0497e526d8a421b12666c83f221632f2457c1ab115d070e0e1926c8fdf148466646498c921fba975c61925d54cc6a96933128694bd60c192dca30f09fc3178662a06b074c9fd48fb8132205440988fb22761aee97a86ba90eb0704064903527ad211e2a8918683370d440cd884710e93d261d487190fd21d3a477c23b173211ec21883308c4f08ec1d38f4882271cc431388ee816b044408980b49b8738246d8817f1b855946b2890d30bfa4302b28c5ff0c0642ea86bd0d7217a1824867564f86fe0db40a3564d8dae40f2b25c6cf20f522ae2c385ef1156222ab24c4890a0e51bab23c0b7087a02d2b22c1b1254d590e0c18094843f00a4265821f0592301ab20c4cb0a1e4752299c53302320342a7ec04b29f928ae38d874e944f28ac18d8a26ac7f58a464f563d886a10bc3b5563b907e0552873c03f21cd58e60219153036258d2b1bc50922b5439e1a083470272439ab1ac6ed0dfe0d041a38557020158ce2899246a26700fc89952438a42490ab18d4f902b953162849383833e4a9a89ac4d5226944061749100868b0d141a19382a95f01ec03b802689db182c01c94c50a7a13b4a57562f8b0e172aa63c50f298d58b61a28343058958ae26593a6ac531b5cb13cb7118f9232601484cb180d223e26181f2843f144c01484cb111e2324294821f25b958961a183472b81546601b9518ac470b940e456218a164fcaaadc03d2659506e9148513011e182c0bc858310f61ab42d554178a26074c96b881b2452012c047860b02f2160c9e285ab001e1ab443d4b71868a0d0c5b8503186e60ddc1a1834702ce505caaa4c2ba8362032527c779149d) (ReplayFast.packedGroup 6 0xcac1ea83a106822ea40a29517281a50ec1288f6291cf05c49ed950b11ce47246de91a70b9547268ab924ea34f140ca8588e7065605c415993db07420d042e3858712fe05149538f53281a50ec6048623234e1a72473c17127b6561c1d0814502e2058c1d0834101d2455c5338aef11ce333a8d3cb2f22a9239ea7a816d04624fbc55a45419e36382c0ca907e87ab0acc0b193db07424c94391871d0e4e493c07880ed094a239c9eb9153274647242a0832b13fa280c1ea8a0e8a83166406989fb140e2a1c5068a0f260e469c2a051c9a3920cac3528a8720d94e8e2e3823b1ea61a9415481489c23176c6114b43968638428e4ca05157e1adc57e4a058d6a4722473d3250e4e4f6c92780f1094a03b438e86e50566058c1a088e708be08c4a5694f52ab24e8c50295c7ab16312c8485559a1d61a929d1d0d11f36061483d4c4bab165562473c8e7249e03b407480f1264a1c9c38e87230dca0acc0b193db07420d04625846114ff29fc0a44c4b894a2e64625832b0d4a0b845cc8435088a048453394072146571c9d14c4b886a129404e8c4a91cf4c9439393db249e03c425280ed0e3a1b940b1834111ce1a9419590eb013a10d42308c4b94ce2a1c62548e7a49e03b4078931b056640b411d85fb264a1c9c9ed924f01e2129422281212d22426c8368e111fa606644738a92ad230acc11d93250e4e4f6c92780ed01d2058c1d081492b8f53e455a94f51ea62a1a53fd1cf1f7129d653f8a750bb6286aa44d5c720e93dee3a794dd0fd2171a7a9cf53291237327a9d6911ef606347a95691830205d47e54c4b8f1e312c84e95c18ee641ba84ecb030f722c1a625c78f20fa42746258e12a80f501c3e587b315ed501e58187d115e94e8e7fb90df1b3a38ec9d1860b21994fbe280956e956b10cc55a4ba980f225fa5cbc5cb0c492e5629a876b0e012d8639b8435199d2c0621887390506333a55ac167040d299e219845f29ea36f24bfc23b029121de26d81488cf718cc33b867a8dd30e840a241c5839e57040e246738ce61ba46d581851b711ba60be88768ce7064c86140d186ba1bac068466f827213aa159c3a106b61b940b1897f199e0acc1649692882b1054339866f0d022ea2339cb970cda2e5220ac6670cf2299a159c43507420d6c3748c09281a1994580832b056601fc20a8ab50ce6199c33e8b60960310d41d0835b0dd23024a06866516562ad6331851d171925fe1d0924f01d203c4604940d02c625fcb368b2f165519ae580866b15692b5656a8ad90f762b720b3d40702cd473657e8ad707aa2afa597c27f2d3d25fe012897f165b0ca4163497f96560a0c01282c68cf725fc33d89d682c70e84217924f281a0d6c60480f101da1b943738ccf28fa09448e693ef05e22cb4281916529ee08c40b19243041d2cb612880e901e2545cb36828516572cac5978b2d17514fbe332924f07420d6c37296a101da3024a0693db08ea08c409c91650562140c27e951725f20a149f751cd885e493c1d0835b0dca333c37382512d4251f407680e901e25a4423a8231239a4594281951705020b9c16056a187420d0424580632a2d5a4621783a106b61b9466786e705e251f49278c09281a4f6cb48916724862e62b48cccf04a20bc407680e901e204841a096a1046252b48e691652d22140c27e95172cda4be4160828505921a74b3d8d931c5e324cb51c1f31d555a8607683a10682052495894f92a2e083c2819164ad3f0a14a8b416384a2017c0b14c9380520a9262dc5a50b4629aa625c2dd0ef22b0a577caef17c62fec0c88be695df2bbc649818d18b52bbe0c7819918952bb6a8b850322ca3e5a550caa115de2bb42ed8af695df17642eb8aee95432a8c55085d515550be602f82f9016512be74d9071095e358ab4ec0e901e24f6ca8b93f9127a24acb4dc5a120ed5a66b4b8a090b3e281ab4bca0f14e2168453e569180be02ca25ac4b50ae946ae1cc91aa957b1de40cb853d15d52aee55e8ac30b3e2aeab3cce071ac641d44569068ac9f0e841a08385239e593c13c82752a2f03c4a8b566d84f25a42aeac4c12ba959664088809101a442c0149658a527022499e92932cf1591e2be85fd0a7a4d8c44b889d2a1244ec35685a6a2b314248ac5581ab02062c46d8851044954463569510990b146464255758096238a89cc1db2271506e88693b4a71b00d49c693b4919f143c01784c7009a4f545e088b7116a22e444c88a31012125ca5180710a72042c1cb88cf0ad14e3e017938f24254b46029851725a14e8ea22818f11cd003e28981d3278a02b4007941b10354da601e80a0816b149402a830d01060214b2380b526d12f660c18bd929424bd4aba91b1a0d2137c6b14bd98c162034408910711364e8c64691b11ac600a4b4b90692cda329429e8bd91d355a5eb4b850f0a2641c444a8e9aad2f182c7e3860920fa17f483c8c8f1916149c36b903d2cde5094838967f1d3546c63058fc7191e322c409913b101a182483e85fd20f2060c2c193931d36144c8d885ad0a6e5a5c834804109be128427c84fd270e4b9cb2656978c163f1c055964caaeb182c0c1809925ea529416a8fc71ac63c5caa4903ca363160c04886cf0d5a2154241907b0bfa41e483885990cb24d3483e8609236255d2b4ac513112e226c88588a311724fec58785d70a515a4e17b82c2ad23)) (q (ReplayFast.packedGroup 6 0x4841a4814508c624824ffcba115ea239c58149219f3a38c47a090d3017e00c49d092fa88372ad407686e927b6171c53b813d07420524231969921a50a0655a80ed0dd229dc09e828116c203440b1823b08f61ebc3f489ff07424f6c20d940d1242281457f8ae715f647943978ad2940b0e8420d940d0d66248656d8b0715fa2c0c3ad8797124a2424a4c4315956a03b43748a77140a0c52473c7bb12410c5655a80ed0dd229dc14080d111ce40f41d0940d158e0c5455f48e7956a03b43748a7702c60e84a0691cc8f6b1a4c3a8472f8e121c3c58146e9846a5362076cbdf01da1ba411d91532b4d1ba607691530dd1176e1cc896c81db0e84a6f80ec876f1a0ca7740ed94ee2d8406880ed08f608d49ed8a0708f608d411d8a0f26fa28242cf90d303bb1f1c3da8b0481db2ad453b813d08660df41408b6127b60d043d791fd01da2e740ee8a9f152e2aa438783b70e7e302455343b79556539c48241dd956a0d0409e837d23fa03b41408a7713fe2d8453b8ab5068204f41be91fd01da2e746178163083610cc3d785db07424f6c473940d03ba01fc5438a0f21261de483441dd867603b43d783a106b630243818a0f13f62844506875904de1cbc1cc94ef120a220c8e88803076e0774a6b45db95322b6c9ed8ad10e1e2b741d0835b18121bac56c85db29ae2b4e49289090e7d176e2e785db21da2b4a617c341027a0df48fe93ae974f41d46af84cb20cd2e8657a8aa90bb22c1a570cab10d0a2b825cec66507422ad41a0813d06fa47f40768a7701a21d44a0682af0393282c506867f13f503b607681c8968b0084163467d9472290c33e8a3e956b2f7c55a4b2d8c0217f47de4aef941227e42ec8a1092431cfc49094c0956b058c09e8433234d29de0b180d116c20a04915924f0d8e05c427c915694eb13e4af24a23979a3f9250cca190b42168c5d04a19973a16945d348e7a81a129a2ddc17118b65a5a273d075032e061476c44b582e22964b4b83d5829e3e5a17cc7c721a50bc627c84fd0be90ace53a82b31446175450c42b38bae176453b413d874204f2140c3a1086204f617c8cce823710c41408cce81a3058c068801d165a0f5415980d1074201e40a4847326fa117c1a0940d06b61b946678063050a139a068c3a106b62f7c06882e111cd034637283a102c6034455a814881a3493c0b18bdf15de03441d084b509f20f541a086e5259223bc2dd87230e3a1bac15984fd0236130403f813d21da0bc45b09155280e324209ec5f10bea15d421a813c85672bbc0688b45056503461d080e901a12d1625a83d517be16ec08d81630742007403c814908be11cc5a28ccf05020b1a5a2c507241e19bc50442b387420be41ea816307420acc55a88768567058c1598ab588be2a861788cce8cdf594486b42b3896a13f41ea866f0b7613e40b18bdf07420d0496488ef0be2141c08d82b30292137c3a882f116c24554550878f280e4382477c231156919be1d085750dd60d6a2ddc5bb0742058c1a0835b0dca19ba2ddc4b509f60e841ea823b028a50345ef897f00fe13e408d84c105664df45cc8625086a454c96d85bb11de3d8c64b8c4514192bde3d88af6896b0e841ad86e502c60d0425a866fa2aa0bc617888c0896b53dc1d0835b0dd6493c9ed940d25f2538460480f117be472408d83d509820acc617866f188a12d422f8b4500fe325c4858b6d1922188cb178624992f428c0f98e3a896b046c5ef8c0929c230bc1ea866f188a53dc1d0835b0dd61b9492793db281a4be407480f1239213045cc8ccf047604e464893ff096a13acb36869c99232a842f98e3903e64282337c3a106b61b9492793db281a4be460483d5068210d45b08b990cde43ac9384c458f8a4272617cc0917be046c50644e78d3a139a5f3d43b19892f7e076924e95df058c1d0924f01d203b4a7a8231156a53e40a442a5a9f25a8c6d4411ba49e046c5ef82a502e20f540b193db07420d0407494f527ae05b41188ab50a02140c27e85930b2a2bbca7c929121da2cbc02f940d097e4be4272411b823605c44734bdf823605c447382a502360f541598f530476117c5ef80f101d204e49ef8be7192e31140c08bfe97cf0e84667964f2ba20cc25efc1712b4e19ca533c23b0289239e04e80f1249d0be6372835a854b0be41d0940d0549197627d85030b890be608d817102c64f6c1d0834122ee0aa4927835b12fe03c437285c7013a299c87542a59e8e046c5808330823705c41ea93db07420cac473823b08be503417c82a52b4e171c96d866f02725374a1d811a85f3117c1ea83a122c2493c1ad8c0902721b94337811b89c6046c66742a5874250340b182b307aa239c22f823108e64c94195867302724df41528be705f206145fd865d1c690be61d08dcd05f22f7a5f3c3d505662f9c705865d999e0be634e8b2f0cba122427142a591ce058c1ea84c108be08c4992867302720b240908c910332060c6178d1f199e00a417c82a51ca93246473816307aa130422f8231264a19cc09c82c9074204846488181188234a4667802905f20a9472f4c91898232446b282f900520a9474e46738ce6370c86181952511370e3398dc2a64b05c48d3d4f5249d239e0b881630742239c27e91a702da03a40a251a7a34e0b846de51a791ce13ec27c817105664f6c1d0850b1ea63d8ca6f85c69ec7) (ReplayFast.packedGroup 6 0xed45228a43148e285451e87b107ad085e1888275027a02a41fe83ff08020e840a2847d01e210cc04e82170cde19ae16a866a842f085c337c6250769085e3128fe5147a27f410b8a1484eb130405483fd07da0e84235814900fe01e413a86578cae18bc5b0466b859e37b232bc4010fd518be12882c4870316845a64357948a28d452187050ef509d605483fd07fe0e84235814501e20274074814908ba04f41f687e107020d5c595902d0c5e140428184fd162e09d4a488bff1232329a13ad02d016e059c13a462f81520ff41d0814507020d5c595902d07fe03c404e813d07da569413a435781520d5c07480f107da10041a08739199e09fc103876b247e2cba1c0c0a906ae03a407883ed08020d0434e943b199e195c13f8207172a4ffc59742078a06009a09ec0a907fe0fb420083a1068219ac11d80f50e1e04f410385030b12162c2c390ed22be0e0407880e906ae3dec422845d0d3601fc5d4869d2876009c317866e8d371a9487e869a908b19ac11d82070b0e188a350ca711506124c53443818742299c33542078cd608ec05483ed0742081cad28144840f02a4200866b047603d41ff85cb09f61c3c53a83fd07da0e844228615028a03c4074820724220e0403b892087030e84335823b0e1e211430a86a1040f10cc1c082068d4302a41d0866b047621140a280e901e218549be840101ea0ffc2e584fb027a0ff453a83ed2422221c3508ba912430b0c2189490910f02a41fe83ed16020b0a422c0a9080219ac11d80f507fe04f43878a750742051431187e108ba1fa43138739287601fc34d462781520d5c07480f107da10041d0834104a62f2408a8b94827b02a41fe83ed294e04f21c0d4f908f904f61d080a90cd608ec1c0873b27fe189c07883ed07fa1c3c4228887022a188c02d845d0279221e11d8615123d211605483810e760fb422c8aa0870302a4387840107fe19ac11d80f514ea0fb44228737134613f41c094f9110e23bc2fc438187421cd41c087391241268e1d080a9080219ac11d80f507fe211439a83810e72172c2c3888712430abc5958be6910f08ec2348622908b02a4335823b108a10d41ff870f07421f8423e8341239e2d8420080f5164a29d41d08341256205147dc84e109162cbc25f4845815219ac11d83a1110e211248fc79908f9243e01e85b0910f0d5c0a2484581521004335823b01ea1c3c1fe83ed07420d04337835f01e2094c3ccc4310585094e2478341199e4ac412980268e1f19ac33ac23b275d19be9468b948cd702a41ff84010b772a342e34279ab6609e213ac42d04e903d61d080f502890d8e0f0884484f31cd439d82b31886332c1b182788b3f0e04ab744b58c025602216d1931f3605e40c18de08393017c0e443b58b765a621b1c363076a053c50487c7141d0ed652c87c714a50d8e50d87c7144109e65068a57029e287a13ac9fb141609744fe41c986f20e04a4880b681db19bc15980ed141104f6a4882c281db16ec86740d195fa2b9c2cf8af0815303441d080ed06f211d411d8231046a04f4a85924f27b6171c13a827901a603c40748c09015216ec01384fb22ae38ac57681812d3902a6b3693ff12c2256c4b5896512c61cbc2cf810d015104f61d094df0279058e4998319125d04f660483a101a203b41bc8475046a08ec9ed85c702c607241b18a5902c6295c09e8163076a28a21ebc7570bb210b43cc43b587420344076837908ea08ec0b18a5301a20e84076837908ee11d410985a50f5e19ac2ed436383920e8406880ed06f211d409e84770f5e08c425a85a50e1e0f5c3ac86e9123a245c4848883076a0d8c06883a101da0de423a8231143d0ed621283b486c7176c4b6836323a6053c50944b587420344076837908ea08c4510813d02c603441d080ed06f211d4118823504764f6c2e3924f29ea12d20e4d3db14e20e8406880ed06f211d411a823b27b6171c535813d07420344076837908ee1ebc23a82350462058c9ed85a303922c6c5c08425029e0f5c3ac91d31ef2221ca7a891f06ba1c0c37441c9827a168c1d080d101da0de423b87af08ea08c40b193db0e0a07241cc890f0cfe19d449086e9123a24243964921a7b60e844d18b7d16fe1c9c597835c921f1ebc2d1870529de241c4538a510dd30f5c3bd41c996122c84212814f07ae1d646e0877a827b0e8406880ed06f211d411a93db140e0e8406880ed06f211d411a823b27b607243b685c7181204f423b87af04261cbc5048a0d0b3e1cfc335c90f11d2184c20dc6d720b1077693386108393302409e80d101da058c1d0837908ea08c423b823504764f6c50787dd1412077420d413d8cca1d4499383a101a203b41bc8475046a0722076c13d0cca1d4409e80d101da19941d082ae862b259c01340ed827a2ad407686e914ee4c9c0e44281850219ac57d428185022ac43348ab2850319d433f8af8827b0e84a6f813c83bb281c3848a0c81670154059413da7b6058c5b0813d086629dc55a80ed0dd20e84a0682811812077456b8aa515fe2b9c57d8af10bb21cbc47341dd98120a0455a80ed0dd229dc09e843316c2058c9ed89ff062a2b5449081dd15ee2bca4ffc7070e262ba220dca0315de28344738a10862b30245b0828101a2106c18a81390fd611ea490c9ff160d0c5655a80ed0dd24f6c14085c7062a0b2453b813d0742))) (q (q (ReplayFast.packedGroup 6 0x13ec013847d0c5a448432343b786f20a7c23e43b580fa01e4a4d80e901e20e84129823b01ea1c9c054850309fa59b4250864d0de218b466794af08b259c203cc3a1047605140e4823b01ea01f439380a907fe10041d083b512fe01e4312862314ea161c8e1864d091e18b4a8b43b58476072403e8727027a18948f7862b029507261eb81c9076e0ed42d287e101521ebc11d80f5027a0ff41f686b7163e2d3c5a58b37260e1d5c21388e487af08ec1d08149074202a422e834121fa07241db83b50b4a08ec07a8a6f01520ffc1fe807d293603a407883a104a611741a090fd03920edc1da87e10f5e08ec07a872707da0f1c1eb8ccf070259b21ebc2f90b4a1cecaf683d714e613345bd85db16ed1336213947f124e51e21ebc17903062f8a1dac7e101521ebc11d80f507da10041e383b517060d3c5d143b58fc202a43d7813d07fa0fb420083a107ae2ce45c48b8b099a0ed459144cd815210041f683d713521174234807d07420d0487e949b04a62e1c07880e916f259b466782ad0e7657b42ed8b8487af1f84054845d08d20ff420083a107ae2d9c2668ccf0e761ce45d28bab0b46094c1568b9b2bda176e2558cae8b472cc418e8c7e899b02a41fe83ed0c5d0f5e05487af078e0d3a1dbc341074202a420083ed07fe0ff409e87af08ba1f841eb85a315822b0c56287050eb2109c4728ac1076e133455645a386820e84054840107da0ffc1fe813d047603d43d7845d0fc20f5c35b8b0315d62c1c39785db120a168c55b84cda1fa094c26645db8eb6109ca6845a381521ebc11d80f5027a0ffc2008b030bb62baa266c73f0d022b8a1ebcab90d6e2b6a1dac31d0d060e642ed8905121a219c43183b516d22c045c38271053a01a44bf43b5863a09bc21582ee84a701fc4bf41c9839202a422e846904760ff41ff83ed074205140a483d705f218bc6678c7119020b345fd41c984760e840a280a908ba01f439383fd07fe0e8407880e903920ed4378825312fd07260e483d781521f8422e823b01ea01f439383a10c2a05241eb86f10c8e49cc32643d7815210041ff8a7501d203c403e872707420d04129928d0c4e191a0e4c0a901d203c41fe83ff07da0e841a0823b1c5633040e4944113f90ed62fb864c876710d43d6411b8862046ca4843818912123c3264357886a1f7c23e428185023754b028db284eb20e41d98dcb1b7205cc6ee42179b8a383c0bf8db2827b01f43da821680fb2a3403e40d18de6156a05bd67b098a133203ec38101e202a41fe83ff013a0d5c03e84a504ea100405b80d1027a08ec1da413d9baa19046e740d184ea02a41c0807d01e212941fe83ff013a02dc068835708020e841a08213076a04f422e87e90d36333c0a48b431f7209ec20a413d874202a420083ed07fe0ff403e8275070203c42528357013a02dc0688213068203a40e4813d08b229fa09ec13d1bca37147098df502f20b3c3b88ac2827b2a1c0bc86411b7d03465f2864117d502de054840107fe0d5c068823b070203c41fe809d00fa03a413a813d07da0e841a08217029202dc47794f51bb637240bc8aa503a636920e4d4f52b4a23bc94885010a0607221eace0f0c8237b21c0c3a1070205121d9c3b3233236b21d9c18b02f236aa1c0c0a907fe100411d83b506af02a413a813d07fa0ffc1f68e2b1e16027217cc03d01390a061408f23030e3f3a140c18f032a3b9213ac3a1050208ec0a480a908020ffc1fe82f906ae0a0411d82750766063c0ca82db1dc109d603e80a908020ffc1fe82f906ae0a0411d8275027a0fb41d0834101e203a405b88ef29ea0e041d9ca0f0d72282a1c0c2db23290d5e52289fd0b4a28ea05bd4f900aa0214312845d0d36446c15780b709fe59b217cc27500fa02a41fe83ed08020f1c17c82db027a40a217cc67d148628fc52287c505f2290a140c27500fa02a41fe83ff07da10041e38281070219f45218a3f148a28f43e382f985f20d5a140c0a907fe10041da828085f351aca4c428180fa04f414082db05f2129480a42f9815204f416d82d5074203c40a2846720050a0613a807d01520ffc1f68401078e298c54386a10d722a045368a550f8e1c143ac86e9123a245c4848883076625b213ac07d042f1c7439a80a907420d043a8874f08d611740a28149199e0a8c7dc407d81520ff41f683a100fa1cd438e874f08ba18bc667407d80fa09d409e80a907fa0ffc20083d705f101f610b82750b460f5403e813d01520ff41ff83a1028e05240788467013a19ba03ec275042e168c1ea813d01520ff41ff807d013a0a04337cdfd0cd70b6c801428181520ff41ff807d013a01e413a85a307aa130409e82810cd6447c3378e2a850302a41ff83fd027a09d42d183d500fa02747158665074202a41ff813d04ea168c1ea807f00f2119c22c814501d20fb4a7c8167098219bc24488772a2e461ca2082808cdf07cc849466ba05a0b6c71a45a3827a0f5e11d862487ab02a41ff84010769034650c80d0842f09d409e80a907fa0ffc20083a1042e08ec1ea814701e202741eb43819576168c1c08b568b4716942d18b4684f32d8413c8cce87ab02a41fe82171e4e04e422d82310476084c13a813d07fe0fb420083a106be1b9c1ea43d78cd60be65228a43076a0be451e43d58cd60f5c3d6924b076a28d44fe83d5142919ae1da866a87af) (ReplayFast.packedGroup 6 0x6340fc45bb806a30ea0bdc83902f616ec69345c78c3653222ddc8c510ee061c0bd8f4f01563e040c9887703f205ec61e88770622589c2dd8193104a05c42e3864902f618c2324c0410a0e137c47785b7094118c636986cf1f49171e3c381f88b7705c40c9817b030e3d3c412887701562484441861b21ba171c7ba85bb123d171e30d82430b8e4374a7c85070a9e477c9b58631070e1104324488382f6220a490c46703f1247e16f9570923b4ac4ab349178a0e50d42a4854f2a5a016c26d80410a02162c443932d28421c023a5d1450e962c9a477c5070082137c64a84a10c8619142a4928d0f02172241cc839118b05ec7c648bda51a1412443c73b0e7212da41cc8250326031441c818702f63d3c0b888870a0e1b4c7ce878700ce1722443c61b11071b4c7ce42cd859a4bca41cc83910ef05ec433c6d71ed920e60bd8838908b46940564839907207cc7c0483989a23e0241ad28d238520960bd81951f2d208e1b7836b041d1ede06e8350833703742d0819a8f631edc59f87b116791ede3de87b716c51fa65b38b410f922d923efd1f101f51ed602385070aa221d23d6d4db01491e6621882c687eb0fd4162477b871e2d423b2c7210aad0d76391835c8eb302fc2c1853d26c6225c44e9107105e44eca5a47578a1e132ca18475183560b942fb473f8ec24882397c26f0632568236fc433041d15ae8e891730f2e1b7c2b5471d8a2602b445e94fe8dfb2284405889722161bf2387c5fd0afa2ef237dc5091efd07e683a964b20ea03146b181f91c0e1bc615486e985c23eb22edd0790acf148415ed463112d07e683a80c51ac653e474d8c8f19161b3c83d82bd20d246c42448041291641c40fc90770a0e47bc951900b28da203488584af1f8e4ecc2e98f77225a41e2257c2a925720fb215ed075018a358ca7c8e9b0d9e0af483d41f9895e159c0fc8e9a8acf41d40628d6329f25932257c4af2c9641d2257cfc720ea03146b18665095e02ac0ae8e9b057b0af4a459070895f3f1c0628d6320d201048d886e883f341d4257907903f22034885910f05d21b4c921907c895f063c0298517090602349da857d1036208c459880f0d5e026215ec4c3057a07cc81e42bd89861bec8d042578a0e3dfa062d64d0de241a406293191c0d0316062964a83f351b480540c583f20af47e386f120d203140349071095e095ca178f170acb4b6c8f785250d12450215ec069191e322c0fc84af26ee095e838903d2016132c9b741f98de241a480584d904ae51b2062c0c50982132c26a907120f607e412bc80d22163c4c74d8513040f012cb3e912483f3188c80540c5818a144c2878e9b20e20c2ca3d40c5a0ee024c8ea8fc7057a17ec304907d0dae40f40628f7725ea20340fc91071e2e07349a581d1040d03168ea8fc7018a41e415e860925e241f2103c473048507e64088809101a442c062907923aa3f1c0148c8d1912034c2ed8e9b03f2471c8ea8fc7018a41e40fc8523057a17ec10382570be10af6062907923aa3f1c0148bb90a523c5c45b9167101e590c7bb4257a0e200a42b181192946229440780952c8605c40b48f76840f41c406290790b263ddc97a8183101e50a445b907b17b214a2062d1d51f8e00a404686f120d2323464485fd2a2a2ee48ec88b7116a22e478b880f2216228c4048047012a590c2ed81711eee3a6c06481ed26ea53d41039071090601345e094a32532542463983970aca159c1388629025a20cc41a80c50022095c412420783da018491182bd040d1bee166900a8de3593437886cf2ba641ea378c49100d212bc0ae96552cf11ba6b268c8f1916447c352d2e7257e0bcc98446a1874a09dc156469b880611e2340c1e1153a1614a9f467da4922a7233aca9d03c2161405f963b103519be2618897113631e445c85fb27a9198696f926525dd12ee01784ba8caf012ca8644bba6523da2032c0650cc212ea323c4cf2a1d18be29091408c5b043c0a2462b8a4a3d92313d14d2c464582311c2db2425176e289965a8b471de461c44f18e123844462872c899b0ea43f48a2a893b10d43b2416b88f251d4217816a89371c6ca9144018fba100423b445d8e3a0e8c1af445988021f9423b412f821614ac06d856b231604ba213c3fb28110ffe154890a87db0fb402c80572b590fb60418085054644221ebc76d18710ede2638c72876b158caba433183da49aa13ec57d0bfa30e213cd10d29f9094eb148cb483934f94aea84f0829346fc909413d8052025c94395c482370d041a3913281eb58c48fd8c9e81e306dc8b040a988520424401407d8096144c04b8c072cb24de203dc04b0b6501e603d83a1029202a4235845b046201ec03c83fd07fe0fb420083a1028e53d4317827880f701f41d0807b027245fa076cfc3165a3f0203dc079015201ec09e83fd07da195a074c0352396126a03dc0a907da0e8420083ff07fa01f403c807b22fe2a3407880e9123e53e44778331058a171c012827d02362d8439d95b301d901fe1f682c480f701f439380a907fa0fb41d0949b00f601fc03b83b7151a03a407a84a102961a2c154847d0c9a10cc05483ff080201e454685c716c21bec24e85f301d903d603b807b09f6009c3cc862d08fa0aa4323407980fa1c9c05483fd07fe0fb420083a1047603d40e480792936094c07880e9076a19d403b8b970f32)) (q (ReplayFast.packedGroup 6 0xa8203cc16b00f208d4117807f042625f43328a7f158a1e3c0da85c123460bec4e7899712aa25d409989c485f71f444a3413382120e3c06d8132846301fc51a83a909f629fc28184891456170cae0894880f301fc0b58019004608c417d839d00f24e2a17dc23102d601fc00c802301f2040423e83a70e421e343af807f06560bec23b423180fe140c27d8489091a08c43c785c50e42157217dc4ff17190a8603f84ff06560ea45c68476846301fc0b5897d14fe140c27d80250032007c56287350752027c1189555207e0cac1c2847705420bec143407f82d629fc281802308ce01fc1fe840307de10140b6847d15420fce28184fb04620fcc20bc5cb099a2aca1f9c489042e25ac36a91788463140c27d84890b92085c4b587cb12c901fe01294db00fe05ac22d8a7f0a06006427f802309160fcc07c810108fa08ec118849b238217c4a3887ce87e700941f9807f02d62bac2338a7f1262105c24486d50d6e37d4784896b077605ea03fc02500fd11f653f8019004603e4080823b09362b1218ac02515ad05ae23e8025065605ac1d4855282d711f40128cf909120cac27f8ffd2c7e05ac23e897d0032007c245847917320dbc1538315064e0204363875f0f1a1c7c27195588aa733e423c416b82d64df455a416b94fe05ac559432b89fe10c4432416b82d611f41d4831509fe1a6c1938864862b11f4012929e82d70064011831506562ad40b5849b02010cae18a847d12fa199453f848f0912006401186b901a6040424d87990aa60cac3e2864d0d66275a195ca7f091e1224246899d13c20e3c3dc870b13ca10d48bd8b99082e0f1c195832706a226044c7864d10e62764431825f0e5d1e6623e879914fe0c5400c80230d72040424d8ac714ae2b1235cc79914fe140c27d8489156a23bc24d896b0b961f2c3128964862b1e6453f850309f6122400c802301f22ad40b588ef12d6257c4a687cb12ca13342e5896101b61dc4791416b87521cd43cc850309f612240128019003e13fc011955502da05ac59a83ef247e1c64203828112d6257435c83148f3313ec00c809e88fb29fc28184890032008c23d87ad26ae0ff41f7840502da1e6423e83a9074e2b1c07c86d51f763d9c0b98f088f3300943cc47ad804a1eb423e843105811eb623d87ad004a0fca3d6c47b003200941ce83a7075229fc27d87ad0912009400c8023058a0fc41dd8ae895d713ec00c80a08bd717ac21d497d94fe1224412c6cd0da6424233dc67b12f9085e412821687e70fcc1624a8d8912006400f848b2ac62a32574c0f911de2b1a573c7210abd2b9655c8a7e84b7553412d825d13312b8e4dd8a7f091a122c55c91910f961ecc4db89b3137a12ac2f389b095772aec4e047c98f9227843ea89d095bb12ac8414adb875a449a56cc47715af0fcc20282c48f9f251c3dc894a8f8f1f1c4d947c98f921f3c4e749dd804a568c23b842f058d2756247848b136e46d44bc45e78bce15c233bc9dd0cee275256ac7d314fd2b4e39b8aa78ebe48fa4c8c48f09122a9a4c7c98f0f8a2642568c0290996484c40780ae959f140c1d4963d08f12b1656289cf0f8a2742563c96b0f8a25a2562c7cb0fa227824cfc9970f86267a55fcabf0f821f4c4f14ac18f821f344f24abf937a1ee44dc4abb80d6256255ccab913761f144dc4ab98fa61f344f04ab78fa6273a55aca7f1567251c3e289489563076c9d84aad8d5a5422555d5b5276e08649a54aa980a64e32553c7190c951a16342947682af0ec40ab43fb87f60b12552c81b28be20724bec97d0d06275a4c1c3cb0792260a550c4fb00320284201809e953f24d41e48936953300341314a7f953e417c27d801927c22a7c82f90c11532122453f46618c82198254fc6d721812a66244848b23e6426254bc48b09121382546c0b72ae51d660be80390eb1284e0068009220e442c5094a87852a134c9aa4a81807e069404e4a7fa13207cc7184a77979a5832539c795299d29c66e38db502fe388a537cacf07920f7456d4a6ba05a0b6c16c8e0a94d3064c549464985ee1922509c1d328b1209641291b71e45231650988c5031a06440c48db894cf52c49774a63a62e423252cd58b189642323efc0ff0fbe302252bc62508d236f252acb4502d9294618482c705820ee41734a47a83647b2521c4d9175d28ee0f98cd4946b1d7c38b87d90f1928a6219822f08e9287e06d89a2943311141908a2694273b8c4628dad032e3772508c7630f2117a628385490b8a14d4a1a85e8941b0dac1b6836906e20dbca5b48c5941a3c644628e08941b3b8c6e940cd80ae0332504d05d140f58047614a0587e251ca501c1090842200a350c3290d4120eea74890487570eac08794af028d10e60af8439084d1cb620591768db700fc9494569846a48ea106c67704c2083222ac39508aa467cb47439b87361eec08594ed106620ec8b989110ad21b6c39649ff9dba05ec6e549fba79a02ea4d1c38d29c525fe2d28edc924f037406c894e92433e047c484c31f19247ea078ea491e740a47d88f5d2042003c74048efa87a3832054c73104e602a23ffc8f30ca504ce3a287ff025901e6099807885071b0414186c6918b062c0c88db0910700cc16b809690ef461c331848f004d107e20f826f07224efa41cd14326b51fa6b4590148f631ec43f44649858e2b9494190f48c63) (q (ReplayFast.packedGroup 6 0x13fc3c7878b166a1d8c20882e3042d040612d823102d605c400c80230201070612d823102d605c400c802303820406080849b01f1070603c8281043a264c4dd823102d605c453f848f0912123419395c1082645ec38d89af0b4a0702140c23102d605c428184fb0e2e1d7c569878b06d239e210ec23102d605c428184fb0032008c12d821d0936172c080828102d605c400c825b004608c410e849b020213ec28185cb091226744e483db01ba3c5479185a113a211f41d0421d843a05ac0b8823104b6006401180f905020c9e28184fb091212342e5871b0ab90a0653f877102d60f8412d817100f2122483783f308320a047e782e5089e45e210ec16b02e2096c00c802301f201e427d848912b2267410e80d707b63c547728413087654948ef83a084bb1f34204425ba6fa08c603c8a7f15720f440b5832707ea269c1e683f7004605c4281816d14fe1224118835b21fe25dc0a78c3315a60974391825a87eb2b541e8c07914fe2ae403c89b907ee133453f83f515a61c7c39189b507a219fc33489d487ef01e455f8a7e84b71224246876504b509760b58171091e122400c848d004609742db8781133604044e380dd18410d6e0b5817109120064011878f04ba16dc4cd8101138e037478a432780f229fc55f807914fe123c246917b08760c9c1ad87c913721f1c4dd435b82d605c428184fb09120064011835b0e4204042e2878f07f2029410b952505010c9e246848f22f61d9c0b5817109f6122400c802308fa4a0c19383f70caa1e241fc8101014a085a266c07914fe0d7c55c447d8a06008c0b685eb02d10d7e332807914fe0d7c1e883410e462b4c55f43d182d605c403c8a7f0032008c1e881010e4211f42db87d3091226cc3dd8ca119462a9c4de447d82d605c400c80230202117639083fb891212342ab43d182d601e4244848d15aa264c1c7870b07a21e3c1e38745120e21c43db8ae7135d0f4653f807902d60fd41e889bd0f7626cc2db89af01ba122479043f58daa589a1e8c75f0e6e05c428184fb091e122424680230f0248fc39089af0b8a037487f8f1502d20f4494189a087e705ac0b8850300460e840b6952508750e86244817109f60064931821686bf05ac0b8807914fe123c2448019091a008c4dc823107e616dc4e3825d133604041ed80dd1842307c1d0425d94fe05ac03c89b9046216dc4e3848f091212341a0835b134e0f3412e835f12ae036461083a18f023c521afc72307420d7a12ec1710032008c12e80fa86b71c8c3b183f70f1909761d0872306b6009412e43f3891212343b2878f14fe05ac03c89b9046205c428184fb091200640118abf290243fc39181690202096c10b83f90149097620582c484b705c400c8023020212240b8850309f60064011816d013e085a118c7d7139d070606e8f2282d705ac495825b046230240e0845c8463096c118816b125629fc1f983270b7e1c8c8ce825c87e700941fa425b80f229fc12d8ab904b608c40b5892b14fe16fc3eb8ab684bb09744e987bd139d09763ea87c313c5096e1f9825b125605ac2df823114fe2b6c3eb897a84b70fcc38b892b02d616fc12e8633046229fc24483fb0df2318c3c6840f04b50fee38b8735091e12242468781247e28d43b1899f04be401c1e489a50f8626aa1f9c25d14fe0fec4ce83f30912260412f86d320210fce38a8231071205ac2cc892b14fe123c246847d0b7227245608417139614ac29f88c3100243bc4c683f32a4645ec4ac89a9079246e223eca7f08131f5c4e843fb880e08c212ec23102d624ac03c8a7f07f62ae4150825c87f7123c24485bf07f656c44e687d513ad0fee15087d7139909763e689d8846301e453f848f091208c432682a10e3e2ae2118c079136a05ac495807914fe08c435989ba8463123c012848d0b7e26cc3df87d1137a26e438b8a3522f604ca0b5c92b02d601e411883fb137508c603c8a7f091208c40a589b50ee21fa2118c48914fe133423e95c100f208c415089b50aa625e412f825d0811154e3478699136e26b43e587b3095626cc4de8417136110264c3840913250fd620483f482d7101c0b5423194fe1db411844cd8ee2405223ec48909161dc48424417891a122c2f344078f9a29fa0b5c16b12560fee3c7840f004a0fea0b5c16b064f29fc118c079157105ae495816b04620c9c2048c08864f267419383ad0e9e0fce244801900461c6c4e483f312b21f7c5b743f3875a1224246848b0ea62db42b0868f1396270456e89de864f267415089d90912260412f901285f71c6c2ab42a1891e12241504231891e122411882a18e321932118c16b13b21ad44c6416b925600943c787170f161d8c099c40f058901fe07c855c80f329fc28184fb02d601e411c8133086a08c403f8617080e51c4563407f846205ac03c823900fe29fc244878f2b8225aa118c07f02d601e411982390046140c0b48133086a13ec00c809f047629fc244823108ee0e7407c83f3042e185ca38423182d601e411c80230a0608cc0b4807f02664a0c01282c702d601e411c80230a0608cc0b4807f02664a0c0128327058904ce0b58079047213ec03f850302661e3c20387cf14fd04ce0b580790472008c281823302d213ec00c809f047601fc53f8489026657044b589e50ce61ee407d84cd13c104ce11c84fb0a06105a03cc0790462) (ReplayFast.packedGroup 6 0xa24247848d063a1c0438f87170cf646ac4a3431d80d60da4b138311063a11dc2028930865303640b1ca7f00d6252c3dc94dd128d036603c806b091e009400c848d003e008c3ee87e70fca252c9fc89470d060e64384807f0f36239c499893706861d8c15c893101b21c0438f86b51285036627f8ffc80ff058c1d04079925e14dc0358489004a006400f84ff004601e414186c100fe1a2c34880d912760d7c3f393f90a4e423203cc32b00f20e9403580250fba2b6203cc06b091e13fc24583290d8e1b143ee91b50d161a4403c429d86e611d213ad585208509beb188e80838f35a43bc8d9882c7173c2ea83f7127d01ae14e826f038e24bc4a4806b038e0c841ce831d12620ff4a0683a280d70f444a4806b0f5e0a741fa81c706420d943328503004624bc4a3893529de0c744838931114e058c3bd80d307c22a84235840307de24ac0b6893704ea1664ac943e187a2058c1e9c6d720e9058e1e881c7125e0c744988163126a25241e982b9126d0f4614e826f838e24bc137894884bf24bc49a825f12850e862ec892c8507006400f84ff0046122c14188770d810c86497832112710a760e384890032007c2458391010a13843498458838f252403583f904ee0a7427d801907c21a8415683ad07421fb435e81c7084a02820e3c949053a071c1e843e1838e252414e83e107a30b9c1e843e192920fe414e84fb0912006400f80a105721164200814b0d2e0e84332808307c210c41f941c79292123c24481c70dda19341d141c788320fe43508aa1129201ac2358277053a0e9415784310a0613ec24784890032007c27f802308b2193434586970e4a1b94041939f251604d436087e10b864f040e3841088b30e8c4a444199292106420083a2883311644a4806b07f21fb435e83a1083111661fc894905720f4221bc39f2819109615c8419928e251433683e180d61ebc1f08938882f1cd439b87ec882719dc333866d13ad104613a892a88131d6c203c8e5211d0e06393838088031a544c843f99292123c27f848b0d8a09ec331868b07450476281848d09fe122c2b88575023a17d21a9c38f06a6305a1fbc48d091604742bc43f58e221c144cd43f389f6006404f8aa10ad1088e0128019003e008c49c93f9044624a21f0c947126e0e543a0841d079e20ea14ec29d06ca0aa41c8436586ca25221e8c6b712610d96244814b07450a76188892f12920f44137c947260e1a0c48291d104de0a74034839084df01ac3d7836504de51e44a543d1951a0f441c8c4890916138c49d80f307210f4600c801f010a1a4c1d1c6b3128509be137827112661af44a243a1891e1224381870d0e0a19344eb429d87320a748cd93068723525c6b7416b806e05aa1c5c11b29590d6e0ba8a1286af06ec2e3433b8d061cba193c43508010bee1d1845885af12446254281806a12620e1c50b038509b6021958284d71f9c135425dac6e58e211dc1f92079019628e806480d71db403540af805202ba119d0272c29087628b967e8383147437b416b85ae216a097c6151155047e0c584ec820300b492840d7a1ce438a03fc48f09165a0a035c06b156901e606c807880d701ac1d4873501ae05ac03f8acf08f20dcc21a923f0e32040203fc06b0752035c0b5802500fe2a5c349810119f20d5a080c6b313b501fe12e807900fe0a8406cc9431276124c49e406b820229fc06c8ae50202047c4c9806b135a2a5c34986b3136901ae080816b137a105c4d8807f135e01e424989b50e9a1c6457189792a460e2c4a8806b025d053e0f08f4e823f4df457240d98f9626ca06bc0d7020224e206bc21d0a0613ec1d4825d00fe08e42e581c101b2361c06b40d982d6252a06bc45b078e08e4011807f047608cc1d48735003e105c08f838504da036449b937d01ad036601283ef086d035e011801901f6140c0b480d712e2253c4af8995029e03644bf40d78676008c00c80fb09f6027c281816905f6035c19385a512a625cc4e1838d0212268c2128280864f27fc0a7892c85f70cec4b0895b129a258c212838d0212287c140c73310dd070611c8023003208ec07d84fb013e140c11981690bf619cc0e0425d94fe087415087cb0d66273212dc77320ea1dc4261823189a235f210ec9470f8a29fa10bc273126507060e08239125507060128019003e008c9fc416b94fe05ac3dc87b313c105ae03c8a7f02d6070403f821d046245447a489d90926085c4e042318f6629fa10bc68d042d08763d989c8842f1e5427f86c083831ecc3df89d082d7040453f87b31375040653f81010f2a2b02080c44514fe2ae420389e514fe123c246848b02021d3438c9191130245ec4ef825d07220c8413889a90e6219c420b9523067610744e589590216200c430829d15761a4c54b4101880e01e453f89d904ba01fc4e4849313822a5c2b086650d1a26049be89df07220c84138899d04be4f2203fc48900321234011849b0e3628ac08083a300fd0406244848d0b720bea06bc927132a035c4a9407994fe070410b8ac102d605c4118821702020c9c12d807914fe12244dd89930ee23c8c06b80dd12a2126c4d74217842e08c438b81010e6a05ac0b8850309f6123c2448019091a008c73c809f06d248fc3c0876302da08740bd8e0302fa371210ecf151daa06046d9421784621c5c080825b02d605c403c84fb0912)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6403587e30f5e24d41ca848f09120f2458c86652a8e104a011c01900d61f8c4a3401f803201ac3f18947003e008c4a28739004a03bc17d801900d61f6c3d7848f091a252c49a892f0846423ca29890d07b22a7c431893106861d8c15c870112661c7c12f833a81df0094077873905f6006403587db0f5e123c24684ff0d161b1cb13877f023a24d44a1893107b2083208ec2fb05720c9454f903c81df0bec00c806b0fb61ebc0e780d9129624d420e840880ff0c8439681ce804b006403587db05f61ce4391848f091a0d043808763023a1d543d78025120a47443cb894a804b01ac39c8723091e12341a087010efa0bec1ca87af09121d04384914b1279008e00c806b0fb60a0a00fc01900d61f6c3328282803301e449c80250032007c01193f9033601fc03580ef0b8224f4247848d14fe1e0c3be8133126a0e240b683c9126e0d0c21c917b0e0224b44a5873b0e6a24fc278894682db01ac03f877d0f061e1c0b640ef80fe01ac28184fb1256171439080ef14fe1e1c3be8133126a0f6c0b6c1dd07a6589a099c06b00fe1df43c1878700f2123c24683410e020dc41ae8133044605b42e0824718b105b632e81b518b104ce28184fb081a46b203fc07f026600940118019003e4fe403c893909f6028404f806b0fae29fc813816d126a10343968081072105b603c893900d6006427d80a1013e103c130821b0e2e05b2130c06b003213ec050809f081e03641e483d282db01e449c806b091e1234b13903d0e020f243b18936826701e449c806b003213ec03f80a1013e103c188816d18121e3c51a8717126a1ebc4a58a110f22108c49b8755026501fe03c806b091e123403f8311127205b439a871701de29fc3ec894b2c4e108c380877f0eaa1d8c49b813317fa24d2110c381128505b601280230032007c9fc807912720c4403589470faa29fc10d893506821c8c0b6421b80f224e44a383950faa01ac60b8911112643cc466892d126e10e4495822107b6114a099c8cd29a2223203fc07900fe24e206cc93705720c6c499407f80d601fc06c840f05cd036603c80ef14fe409c035848f091a073cb13877f01b21c8c508813281b3073c246807901de29fc813806b091e589c3bf903d01b2084c03f898304361c5c1508a11053a261210dc1cf091a01e453f902700d6123cb13877f207a260c3f98ad30e3e086c14e898904c2108422a429d87b21ad44cc4261930a10e44b7421b93360f644c5411d884610744d540d981b203be0cd894081b301fc03c806b091e123453f80d9081e409c3bf9627039e24e206cc0d9023a01ac247848d04360d0c3b180ef0e01086e17382fb0266073e18f8930826740f449883cb126d036608e807900d61cf40998a7f01b2314c0b6cad30fe504ce39e87d105390366035807f00f2088c06c840d128224e43d7806b004a0e5410d893d126a25b44968709120e10e4438893707920d440698133039d04760358717023a251c4a08a7f00f21f5449c411d80fe04740358723126904760358785039e1c5c4a380d300d61e143d7871f0e0601e460b8353071e241c43882e706a204744c483d913690476130893080ff01e403584890032008c08e8223048e0c543d7807f0e061c843c2871f0e2e1c8c9cb88c5129a25844b3896912be036c772864106a501fe18a8079023a088c1238c5300d6140c27f8ad3128224ac4a5816d00fe483462e416d891e12343bf816d0e010c564a0819b14fd0bee03c8938853b01e455b89b282c71c1c3348740823b04742818489003224ac0b196272aaa58d436b8a7102f630920b1c0250046006400f93f902c6066c53f806b0a06123c24684ff0efe2b4c906894b00fe330a0cdc0790fae24e20b1c079127201ac3c2871714fe1f544a3411d80f201ac28180250032007c011811d029a55549c0893912564fe41108163126a0e241ed81dd0e061c840cd893c83bb00940118019003e4fe40358503091e123427f8ad30e02252c906807f20f1058e01280230032007c9fc806b0a06123c24684ff27b61c8c49e8ad30e0216844a5920d00fe331a08ec11d00f201ac0128019003e008c1219395126e24e449593f9079a1174b4d893c823b36f4495407982c601e403580250032007c011893d053a084c18a81dd27b6468c1ce83271252034c4a5832b05f611dc4a387e727f201fc1cd811d127d077618a806b00f224f439081630032009400f802307f616dc9fc81dd06520dac4ee41dd804a008c00c801f00d601e449e8721053a0fec2db93f90b3224d410987af0fba252c03f81dd06390ca618a806b00f224f4390816314fe11dc1b483a915a6251c3dd894a862b0c54035429d80d601e449e8721065224ac0b184fb0032027c0128ad7091e123423d816d06be1c041b4829c86bf0dc41be847482c713ec00c8329013e01e4035848f091a13fc188816308e611a4b13893d12561c840b68ffd0e0105b628180230ec61df40b68dbc82c70c44035962706be1c84569816281df1cd44a340d981de03621afc0791279036639080d8865301ac03c8489091a24f439085c10aad0c760358a7f182e1f944a340d9891212342e0855e80f301e4035848f004a0064246801f0046036453f83290e6e1d7c21a835f27f20c743e887010e2e251a1afc06b065243fc4969495127e043421a80d928e2173c3af873700f2) (ReplayFast.packedGroup 6 0x51ba21cc019280110c600c912c884b0064872442180321412013c019004d10661fc841907f23f34261891908420b547d344218d9e0574b3b86d71cc910664478fcc8827521c7f8428191320a02203d033297d0ff6328935287f30adc6ed43898552137c8ac8088857b0ba492142b786e24c6415e83710a160adc1c483f927e634e21fcc50b27e633b42038d36871f49249b642bd857a4c641b842bd9fb20cd401e837107f2120c02982bd05ca486c17c80a102e206ac27c84fd1e9e0e3c2c184131dca02fc17b83fd0ff5104e04783f12d2610641d884210cc23bba15ec33506e20af417086cf1fa60aa47d642bd866a0fe41b8838f011e130c20982e127e62a0427c84fd0832108415e951c8843130c77096471f69106626184010cde5652209c33506e20b849f9969309f210469418b8c871f3f3c7d984c32a3a10041c7440d8a9e102632284a6880f34c4261951d08025a546a04405825e1712201c6cf1fd1100626185672a390ff601b8faa87f714f42d443f9856e39b21fbc92311690fd63ba860923c22c2a1f9c21d20bd0fc60f0813287df4d1498042b79aa60adc28483e1879a45321edc5370e1d0ade9c8838902ba34da059c01900aa020c8f5926f021e0adc05943b38afa17f42d54335871234f20fbc3010a4a02e4961801d26860b1c02e90eb171a07dc19a8767040251541d943d3a586007467c8164879b0b8c0b243899f6200b47ec850f09960e241e68ddb05b651b48ec880d101e1b4c88588a3116e528c1e98e6d1fd64fec1c885d71fcd0f4e2658fe51cda3faca8a83810f423f9a1e6cfd906e23ec429283d305b60f321e9c3891bb50e861d088b4879b0e7410643a5aa3a225c1d0c8a307410e267d883711fb20e241d2804507520dc41c48fd91f620e948a98045005a013424182e126760bdcb49931104924a0c7a786c301221944a9488a5002202fc77543a5aa8200b4026848305c24cec17b9693289e092400b93111e9e4a0c04886c30ca254a445288990022547405f8ee4872301342c3888b0c2a0e942f7438986e23ec40168fd9009a143c265838907220f3417287510bee3d3c0de80911cda4cecb49824907e22fd414486d300e222a424a8805017e07841c08ef30f423bba1e8c02d009a120c1e843cd87221424367802d009a143c26584831cda023c17096931fca0f341e983d1916a0cf41e843d38a5254548fc43d1916a0e4c45187312a510f3600c8351225a4a0a1d2c1d10ac602b48dd94a287230e441728e6d1f9a132ca8e83a50ace5a543698ff487231b3c26583cd05c24cec17b96930042092400b83d107a63f3c6278c4d07261b4ca8a839087a70b6402684cb2a3a19042d99131112e159cb4a812106920d341c08eef251e4a0a1e8ce6f1cd2547444d86d3117239d4a8a92431ce10f3636784cb1cce3f146248fc9188e0e4ca8e95150bb50f2e39c95e0840b0c04292922f2c520f2417292c300ba0c34102926a879314947fe862a87530b942d843a58996547432084bb112e0a248858b6a874704248c643a1aa520e763289140873700b445b88b5117222644048499092e01c412c9598873305f433a43958bae528a1c9c08f005a013428784cb090622dc45a88b92216228c404910f27f654a4a51807104e610a4086829310a6220442488f70ca618a443d94c30b0607a21c8cfd1043a3f521c7d6951fd90e266a983708703013488588a302063edca944373916a442c081827311722024038806f21e20e5c8a743718dae3efa1b5c58728a10d96ab58f4e86bf209ca8a42a783324a6a102d455066a0a9c87582050f46187c7a643538032142409885050b16162494692c70a9e129a1a8c52117190cfe0ce94f4867b0cf419f87f6868709ec3459188867735bca7c8ea4865720b4ac74329a6664b52193c053001d0c963618b8d0a3a461a190c1e10a32060c9d8431f818a358a18ec1bf289e1634141431585c6453217dc34d2b1e5462150c5371d0d0a76823828582ba3a52141c0190192010c0b493eb041e4b4c9a440e79f1a3cc475c90bd27123882071c0e70006038a13fc8232306083a130c01904fe0a14013425f803210fc9e142238726280c8c64221899644a210bc221042e364c1488d4c8443088416f905084431b3c16f905c84372034a3641a187760684aa782c6842f0b7c14c905d05be0a5414c9000841b54a42cd921283bb0874a8a9046839f0b8c162419b831a0b7404c416d831e2ac20b1c6d7208504ce2fe965e823b143c9ea942d096103be02988e281b3416436b90ba80ff589c36b8c2480f3234c83a406b806a4e6a012c3b92515008e2eb905a803f3fa430290be8033006453f807900d624e400f87d3128e1c5c569836927e9007e00c8a7f00f224e43e0894a80330064035848f091a1ebc3f187db05f6007c0118395004a0d04391807f01de252c21180d908a20f1c08e87010eaa1e5c492890902c6088208ec37129bd03be328848f09121994325841281b322348e8889112120bec2118023072a1ebc3a086d90f2d01fe01282fb00d601e403f4025803201ac3ed894b0046007c17d87af084600940e780d90eb624d43368406804b008c00f87af004a24d40778925121219b484740ef85f6108c0118395003e1ebc49b866d0f2e423c58c86dd120a0f6447689310ca60ae410b402585f6108c011801f0ca2)) (q (ReplayFast.packedGroup 6 0x74417495e683af02946d281d7014a53e499041d7814a36940e28113014a125466f852507421d5a089ce2b014b0714052811303ae1424101821704d61b5c9f98f1f207a155c218906484d7071421285090dae4fcc7b94217838a029408981d70406142410b86d727e63c7c81e85570862416a10bc4250712219a101c1d70226029410185090dae4fcc9c88e968407071430582030dae14249f98e9083af044c05281c503ae40b410b826b1f0a4e4475586d720920be48368557213e1b4c3f790a284d74e441938eaa83af071408980a504de1b5c19b81d709563c7c13584ac89eb1bd494b426b85b21de43059043055209aa256c6f1207912ae0e2826f00a6003c3788f66866f404c029800f0c16130ca6394ab2cbe49b445b81d124523d7419b82f903f212b42bd94491dfd0cde77a944b200909be36b84ab04dd09aea8d82e1148a28f4135833689574e4427f86f11d19126e73d94f91ff509be137901287130e24313445b83164d62212c60b199a575481a93e717dd0be617281ab05f1075e029860b0986126c01d94ab2cbe047493688b7116a075c44c910b1146125c8878b0f0e8653c2101c4df17d2142464a803d00aa496c04195530686109453d861f040647aa089c0a5038a044c22d90d089171b5c0ec445b88b614249f980d888eb148421084390a61116e36b845b03b21bc482241d980a6143c261951d24da225c88588a327f6443c02785cd161e076413990f128c221a222dc6f120050bee01b82cb05f5044e05281131d8e53e4204c6d720c5044eb1481130a12137c9f986d71d2653e4640845a8227044c75394f9042b1b5c8224113ac623afa052c1c5014a40b427d811300a6085410b800f1aea34b428480450abe35a416c86d71aba4f8c170805308624cecb498d9b230e057c0ed80ef24da12ac58a4113a05a044c6808d530dae357210bd5df0935044e0e28483099601343ab848b005a22dc45a88b91132228c404952900e2547420485092452182c10b847505b21de40c884ad0d7613d42c0857f0c7e0cf40894217842e453223ac1651d3d10268248d531d550a3624895df0296139453240a5838a0a3427d80a508ea353429f855d0abe14240e2860b0ac20b643bc86d70862187c6ab82e12d262d5c1e18a1122d610222b0c5090c1610c483c8d670ba6540c282881b17d21ab491496088abf06ac8b0455d80a6003c693453f838a1b5c6a88053001e348417b8f1f1abe14fc9218d730aaf174c9f38cb08a7f1b4c6bb4505811e143c241857d2826174a23ac05309961d5c5ee943724da22e40e88809274e0854282821500a6132c3ab88b910124e9c45a926d286e14fcabd8f030b26148423a83808a7f132c6cf8f608a0b3be47ab944b202d08563ab88b52216443c451952904e61cc4265850f294622e440488b724522f740eb81d900a649b4047860b090600b47b493ad067a0a4c10a93c6814b071427d828d014a1b5c67d8d531aad12b63bc921e840b1cc439984ac814b132c0268757116a22e445188092a524e9c3288205091600b40388289014a141429f85539aa6392229fc0450a120b8417b965727c65a4c36181a5250514163ab848b116a228ca9486510a0a3a42052c53f014a11a66a98e42814b010c17082f722825a4c19786c309f21404290843b0ece11a4a3e80a5140a512229fce8d0a0b1494ad542058a0a3a0463782050b39141636b900089f7071427d85051b1d14ae16c82fb83120bea282c053099649b436990cf043a434a281c127227113b696384ec89f713ec06c44ed894e23e497f428d8a1e071426184ed0c16531ca5588b7116a226488588a3051a023c029926d199a1c74887804f0b9a2c3c0e881d904e61cc4281951d0a090a360e284ed051a13fca5588b9101222d445188b71132182c188852b1aa633ba295c4c3009a00bcb0c952900e2238424c44ed838a0a3426184fb00a649b481484ed27aa1904a8e852b0ace365a295d411043201ea27dcd531d7d0a36261850f09f6182ca6394ab116e22d445c88992216228c40484ff051a023c029926d199a1c74887804f0b9a2c3c0e881d904e61cc428185059a0e353ca258d1c8a07120c0179619194a0cf49de8c22851b22640ae84c30a1e120c73b8cef180a300471f804d005e5864652952900e2126409085370a720a3431e826d06e2394227fc4ed295513ee26184f1099a014c93684fb0dae418227dc401099913c636b900289db22dc44c951c899b057436b8e9289630054a0c449b898652ac01d9538892b37ac6fd848b19bd124e2249284891f442c2e942c186160b02066c5250199122e3ab88270441116e01e80b4883306440bc8d1e87f309b4a85927686e30244a134335899e4d9215bd1b30c8a190c22d41c59fb2100c1b88419066a137c1548d1129f201041fc82b72c5204c4245850724e646ccb2484a10c8a152494692c71f6251b4406910b1cda4fec0e8940305ee54bc5ac83c30042071452a448b85ee3ec4019946d101a3f94245819928821236a9781f889171b4c23c8fe724863faa244c521012e518c4064479811a11e223ec77904f911e6556827c88ef283c9708a0088eb1e843128c7888bb07441748c86819b0d0cad540198032033222dc01911790eae00c83aa88b3006439f445580324d22229c0190c59043e00c810e88a300643b0443f8032) (ReplayFast.packedGroup 6 0x18440f193cf02e205f4ab4824687e30fc4249cec729f236621f8c6f117a64ddc67e4397815201fc082812d007202fc188902903bf014c36780910906547444b910b11461fdc9fd910f0b9a093412581df09e104b618896271e0230a4a8e86cf1e8a4ddc725969508023d0a082c4cd0dae124a03fc2130a1e120c25484ad00d21b3c03f9363112e226c88588a311721b4c36b852b27aa5454b1385fb0a6214fc7ce828d08e6409c9bb8e5c80ff12b43678213015201fc0828ecf18323b7c36b951d1da2225c44d93772216228c45c8e3d2a2a14fa082c50f005e1b3c026821301521b5c1f884e309fe201c45288b7020a01c4a5195292a2a0e5c138810b025a20cc2a9c8ed22e61b8227fc8992a3a354c71f44e38dae160c27f8efe87e3138c1f884aa895b084c2878483095212b49b186cf112e226c88588a311721b4c36b93d52a2a589c2fd852b0a6214fc7ce8473204e3974a7c9377051914fe9fd910f0b9a2c3c2148273021a07a4a3088488a63057472985671ee114ae29e80910b064cdc0bf86ad0d56299a256c0a9095a3b6c29580a90aa514ae2c1831101520fc427f8d071e0600f429590551ded14ae2c1818507ea1fbc78344ff8122143c241951d0d9e225c88588a310aa4fec88785cd0d4e077c27dc27309e343c44358652895b02a427184ad0dae3b42271c15d1b1112b605483f10dae12ae77a84011e21113640d88a511950e3e029838e886b1d64ab4915c815302a41f943fd812603ea1f9c093095203ea054c0a9008648521d2c19f24a50e8e16c8a3e86e71b5c82441dd85c22a02054c6cf012612a400781b100864c6c05494d2823706c4a8d40fb8d9e003a07cc3d12a29031e2fe8ec08153024c2548665001e06c4021850f015258dcb22813909f2031c90d82a92a923ff493e952109820e2c00d80492d12091c9cb80f90c9a17ec60485290d3a0ff445a40c7812612a4332800f0152591427c81390362046c021850f01f607742619463116a14a436b86d30bf63ff4968905f048e10d4238931d08d6031c94541dd812612a4332800f2c6e058a07dc0fb02ba0e8207dc0930952199400780a92c8a13e4b1b922d1d4902a604984a90cca003c0d88635074a12ac07d844d074a1b5c05481339aa204cc6ad96952a3a3512099c4011a89047636983f28153014c04780930952199400782130906077401784ad015217f4a8a8133023a2f2c45a81e702121cc419e83728153014c0698c83200a547432088970b6612ec88588a3072e4fec88785cd01520e8a256c5cf119e18241f941dd8426199425686d303ba417a256c08f07a23fea07dc44d0086024c2548665001e06c41d296350dae0f6c26580fa87b733c40ae8d5081f703ec09dc15d1d2103ee0d880431d1a31d491893612b5e3d9c8fa8ff90276411c00d903d01f606141ed44ab899657ea234c15d19f511361d2844d08d21b5c24ad045092713c4a8e84012d2a4182234c4c3099635c2226c6d7099a41121e6c4cb27510e9604984a90cca58dc00743a18dae3a4219bc5fb25750ade2868430850b130c8494221805e557a089c58702031494210400f820238bc0e2800f0202044cb148deb04422fe47068da50a0e014cb248e2d0ba649b440d84c109961b4c41f91ef19be38c46db8041192a4fb425086430c8a37242a4928d258e1e7492f4221838a58a42928bf91c1a141c0ec8e2d0442337c26f82b68443181436b802d2c3237ec09385651b6d07662928507066d044e08986051bd61b5c110828503b2369a142c4011b490886b188cdf02ba14941d24113a7aa22dc44c951d1bd5040600781c5050a09bc08081130442014c053850b079a113430281db24da13045f492a7209e16e41d0444d8a161b5c9f9905a879b011402983cd0ba649b440d84c109961b5c03a885921ee47bc5f48d570c66344c29b83a9006e14ac18f43cd808a43546c8840d09961b5c82d915307523cf40a1907906c24f940938189069a3e640d68a848443014c285909524da132c36b82208227404c029902b0ba649b440d84c1099620fc8f78d4d1dfe4fb45f04101838a0a1413784690202142c08983cd1d823b0c30284df17d24a9c82785b90412500c50d4113ac52044c6c98cfb17a21132089c1c5005a044c760860522a658640938e4882271b5c26584932a0222e440491531aa6044a249cd5320b50406b148100879b142c1e6448b8b1a1082080c50b1d4a425c08083cd1add04068a9810088d30a1481690132c523a04637844d8a4a0d4a212c4e923de3cfa1e6c3cd26d10c9eadf8e80850b0714142826f0916130c029926d20550a1626181c504de109401d86410dae557c14296211b22454c19344259d0258c48a984c30922071427181431dfe27bc0938d4c8743082450d41018dae00b421283a107921134172810087433aa41d08e42889b4f6496144259e12411c1d0c1270c0a5862080c02d074204043029619024e11a2080c04d1e4a3e0c83c962b105604021d0cf091ece212c82343898a160cde2c38420864f1b5c261803b0c82557c142951d1142202c026962b1aa63932137c50b087d08866b793f32085075e171890e822701342658221274e3c3a052c49320be113481e400f838a02940eb80530226003c99083111b9209bca978e2d0aae08ea137d32104d70bdc92182178da638c2101d3fb221e))) (q (q (ReplayFast.packedGroup 6 0x4ab482d40238046106a150c5f10ac64e1425940238dae417436b80a900460a848218c7d00a6143c800946d101a442c451912527f60ba40e88c7f20b60d5c1c8c5210f4248bc36180f90703194498285f886af1b4c82f42a18dae02a41508022866f06648f442a18bfa15f4029808f09524004019946d053a0c8440688131e1e3db4885950922761ab42e985a72a66071214ec5fd0afa00c40ca94a518722ab4406428589be3a1ca9e821d985a4b1a101c5970405085601b8dfa8267014c88588a3224a11749fd41058c660a8207cc4fd0b1e4b1c64a402b89123642011c02b275205c4029850f099602a401492dd0dae4ec4406880f0da6228c1c088b720be2c3c29487a1004500ae01593a880fb00dc66f402b8a1e12a4265802b0426003c8ea8c070dae19aa015c4cb0a1e12a40e2802b015200a436b81050996400c6308c5f1eaa04cc97a402b89520714015916709520714265850f00fa00a436b8105200101f6265808f006e01f436b8dfd01f237fa03ec0371bd500ae25481c50996143c03e802b01521b5c10a810585b60414a364215a006318462f94a50267203c05740a9806e4c8203ec4cb015200a436b8c1b183a3bd416d807c820b47644078336815300dc36b8dae806f04140548093095206e40d6800f099200da082c105258202a2082c6d7020a132426580a9012612a46ab92a9001d041625483fd020a1b5c01b92311d21041610a86d70152142c21f905b2d2a563482140fb8b92152492b40a9820a02a414280fa815303ec08284c921a212a405480fb09821324049800f020a43dc0998f3b22c205c4a628be90e4a1424321812d1d7e3e5c65f8cc1017e0e3c23a90ce826703ec08284cb1b1d041604984a901f61324007810526320f8426484c3098202a409990131e4207e416c834d212e022c09082e12b8504ce26184cb015212a46a48d0d174e0d3416c877905c20fd2082c10501f6130c0b14105820a024c25480fb0992003c09984cb01521b5c504812d1d21041602980fb012612a4264800f0266143c08286d70a124a9c0db903d0ef245341648171298a13045f4853721ee18cc7b685830b5a2364468885d2216441c89292df05d20ec416382492a324002099c3cd01f71b3c01b80930952003c0cf863501f600dc04984a90266003a10ac6cf012612a40078037033e4582099d231074103ee04984a901f600dc0cf86350d9e1b5c0999059006e084c047900107a21b4ca8a905f25e2416a101c3c3040504ce01b819f0dae04cca6285f71ab20b240548d09006e143c10a8529116e22d488588a3221e4fec2e6842904e60bbc78f8869207a23c43bc819711ba1aea10ac6090bfa417c9788d5a8267125401b819f015204cc78f903d0ef208541a6819708ed085678484ab2d2a5472099c08f006e02a477a8ffb1a8a4d8cb239383200a13e427e866e81230e4ca8a40378d9e024401b850b012612a495a800e81231b5c7b6809104260fca048c0370a1612a40e281b9256600dc25481c522c604cc01b84a9038a1b5c048829d244a3a42048c0370952071436b850b06ae0e4436b903d02fa04cc01b84a9038a4aa41ed850b02ca3a3473b804d017e024428784832a3a0e6c44b8529220e228c1ca93ce826712a40e2813301e21b5c25481c5072204cc1f8821d006e143c10a905a843b02fc1c7817d04390fc601b84a9038a04cc1c886d7017e4aa4078903d2c9205f41c78d5a826700dc25481c50dae142c09983578da6417c0efc06706ad04ce1c88133005602fc25481c50dae00dc287903d042a05f41c7904703be4012099c0370952071495486d702650e4601b84a9038a06e428592b3020908560dc850b28d214841c8845923bd04762b1836a80ff00bc543403780fe4c6401b841a80ff024c25480fb006e01fc08e821507c306dc31a4215a02a0b840548f2320d60d3416c8a3320661ba208ec07f042a00de01b931902390b2e6a98cf2806f024c25480fb023a01fc05480371daa0b847ab82cb1a423c9c1fb8f748597354c72b82e1186230d410986cf072618d4b499515036e4a0c1a88f82806f047403f83e100d20cec1659013006e0b8402984ac87c30b2c0bf80bf0b06120c25483f10cca13940a58a6507c218e46a443f1859605fc05f858309060fc41f0c04d00560f82256c4830b060b2c05f817f072d0fde16c8779069a0fd651992e114890fc6165817f017e160c1889627090635245e18d75006e4ddc67a805307c30b841cbc2f70ff50b2e0548f20823b1b3c08e428d8c1607120f1c037032e0b2c1a68a9905960d34997411d820a01fc04984a9001e1b5c08e8f6d03c614241f08e9083c7078c10ec0f12079078eb2e817f0b060fd482f821d20b504767b3811d1d1a1494ad7830b208e02e4a8a81d12cea22da08ed65d023a411a096c05523f601142848c9509be19145f4925b0106156c155813723c61bcc18141298e4e129a091c3f72a29041636b80a91e1d01fe04984a901f601fc0828c3f1ebe310436b951d0d9e3dbc7d093771cbe5a542008f9e820b01fc1cb80a9020a04b436783112c4e12a41f88069051a04a4369812282533a0c63893768247013428780390d9e02fc048821309061904a8e88971142226c88388a3101622e49ea85fb0b66528ca948071067a1fdc090812902461ccc138824d0ca623d447b88e91102) (ReplayFast.packedGroup 6 0xb6c1348023054a00cca21880f116e53fc260880d2216443c174850f031e014c9d881db03a24ecc10f803328862034451850f0c161b4c1608d271b2236542c98112858300cca21881322760aa408281f905be0f14a978f9c820b063c3bc85af020a23ea152c03305b6087c188962700a6143c04b8d8f101a330488588a3221e4fec2e986d305d20744867839121a509a6011826905b612a40e28311050e00cc04b880d2216443c17488132276014c369820d1b2a490c6c883210bfa15f469382a7091909a616d84a9038a008c18882691b1e0a1e26583ea84d3008c106c4df07e104be115812128c9038eaee817a8117031c07180230056031c16d909300a600cc28784a9012e35bc406880f2216228c45b910f27f60ba40e8808b038a4ecca7f85d3124242542c9850f0da64264089c5210f420e04361408b99460aa41889627070e426430491d9098212bc95c808b2242004c143910881c7008c18884cb07ed031e01580230622038cb138113018e04bc2549641038a013426580330a1e0b6c9bc91d905121b4c2fe965326ee5094665412f8622589c26580330a1e0b6c10691d90ca23304369830126ee434c36187a11445031e75f84cb0066143c16d820d23b2194431780c682270c44b138113025e53e401984a928da20345e89377038a063c36984791b2a1fbc6c8412fa9f2363a089cebf006612a4a36880d19f6137c1f881c5031e1b4c23c8ec50fde3b02071c02b0046038c84996410675038e25481c5079a3a92015c4a9005607140718113212e00cc16d8097101a442c2e9964921a9044e07184a9005607140118113140e01a4a178424822712a40e2850f1d5653e405b803305b6476430786050726428a071c2db0056008c01984a9038a025c406910b2c52038c089821f0ba64fec0e8812f1b22222c1f9412fa21e0ba428382a90082137c8d984a11a221524963812f0a421e9c363412f8ba600cc9d982031f31047626f91b30082141c2508549258e190c32282a90c2a1df43cf95cb0be611bc23091c128c9044e28380330952071404b880d1146441cb14850f023a04bc08984cb18e6528c8ec86510ac6183c6f88ec106d63b12089ccfb02263642097c4a90066025c4069107101e22dc08e85072a02130426591ef19f6344c29293ed0916349a08ec50729f2010493984df236630542508e490c8a190c3698549251a3b14963812f0efa1e743b58ec127da0f0c72e40e38066025c406910b0da6426407185d327f642540e8888a81c700cc28780970da6426440688a301c60cec84a84cb023a528a071c097101e22dca8084cb067502a628791d9012e20344518b0f22164fec2eb848921a900ae01580230152038c16d802304d2013418883eb26f20a2476196532be909a616d80330a1e025c8ec880d2216228c13493fb161e175c15284891b350a96019850f23b2025c406910b27f6228c58785d70b9a19440e8910f05d217ec188962709121b0c66486d321c24bf4974931284d3141c13483d31a0109a6a7c8ec281c700cc01b82db28da2034412910b1146428c0718eab054a4b0cb298d7500920b02071c50f23b24fec2448b0f0bae427a054c02b00461304265909705b647bc28383112c4e00cc04b880d1022442c4168a0727f607446628d931e7e010425092e70a6e117ca0e90d5273a3e6c0d19537047a41ec09080e2805702a401183db05b6008c18880330a1e025c8ec826907d6203488588a327f62c3c2eb802a81c70d340c980e287ef0b6c1f543f5a21645d21f5c05300660234241809719264de440682930516442c451833d221e4fec2e6842902121cc495742698046014c019808d0622120c04b8815101a217488588a3067a443c9fd85cd161e0ba4214873104e604341c3930908ce5224177886911e2214c46e86530696093413443db85b6130426583db0066025c406910b221e4fec17483eb07e20fce3698d9487e30c44b1382a90082344425743eb83a200cc04b880d220e47bc28383112c4e11cc30d8387204e344c4458d912712349c2c681a3254a55fc2e48015019e1d8c98643db899657eca36880d2216443c17483870da64262054c0230622589c10a80a8879b0c44b138ca326ed085618083cb26ed02a60548023042a3a94026821300660234188850f0906304416d946d0da608348ec9379102a20344088ec50bf60a2444488a3101211cca51806f0ac6042c1b58ec10ba2019c5fa885522d207e43568e49069a064c1f483eb083a193a10accfb0622589c154833b0082137c88f8d110d4902a626580230622589c25480a929f22f449bb40a989820c44b138cfb123e305402084ae80471b5c10a86d72002008c2618918804702a436b80232086400463e905d18fe0f6c1f883cd1aad0fc616d8525041a1944ad543dba0b20f6c9c88d5687b7143c265803305b6476410686d30bfa194482f934d20b50f3602084df0799008e36b80231d21007e00f90d487a3565c1e6c5070a4a1284251854f0c8620d21d0c0371b490e4eac8909e85830a249bc4163803a0b9c1604023a9a6008c1c980a902c6137c28380410942152464a927307421b5c21f905a87431b5c63e8c7f20023c3c963946d05b64e744068f6d2216080a1c9c0a90dae008c800803328da0b6c6ab880d22164fec0e888a30a1e12a426588c9294647640e285630bae)) (q (ReplayFast.packedGroup 6 0x3b9c7ef4475829e46f4735445d88ba3aa47e881d31f0511760a78e6903aa395a1fec3fd2c1e3f8a22cc6070bfe3f72227c60f290e180c7f6444d8ac63212076c0ed0c0a507a1e7ca5314b60f3c53e4037806e150221bc7f10fea1e8c9304037806e36ec0cb8e34884b0fec83a441d94de2b2456683cf1595106e39d95648827110421e86c687f7104c1fd84cf1abd104e1fd8d68880338ec6ce88ad21450ff67a5841287f7134426a906c87ef18ec19d43f590963df21f9ce45109639621f8c18b06750e5605b95b71ad509661ca825887df06440cb8d0487d747e42fe8a2287cf182cacf43db83b6063413943d3a89a4be21aac51306a90f362f684be87430614491439b809605b21cac1e10bfa50e212cc4d1090200b4025808f0bfa5454a1c88b711720e6c0f281e71132202465284991ed214e4149828b04b21fe21afd13509aa0d7a1c9c0311df50e467138f93176643221c5d0bd1d722ecc7c64387a91641721c0c5110c0a54042ef84c10ac649ea1b5c0652239054e0a9800728650d9e00393b0866b00ec19a4355a88650ac40684c12a090cd6267954306690d1ea6a94f321110d06267905c86774bbc46b83fa865714f45334327a2fa3cc218fcfa5063e060483e431f9f4a248c8704313aa2a425214cc34d03260a62187d5bd055e0dbc2b942ffaa663e1a160c2ff0f461184b4341b585fe117c19940fd82724b6c2a881b5108e10dc07e42a5869a29a40b5832b10210a763ac8ce885370c2c45891f5250648d214cca9901c90a1e42f88da82274fec0a7800f02263f7a139c6071ea1042e28b8053021509c601980311df909a61a3834106ee0da4b0e421f8d7e1a8a0a7c1db029d085e65c961083db04f464983f51019078e064819d271505ee0fd890282b7113c3068226825742f41908f8c823b0e2c11e411380a6003c9da90351f21042e0e983ee820f42f49da936d1fb64c3c7c641058c1a3f6a06bc0c9004d035603a885903c5031e0638d8b018e35541488d4a818f0a6482b82951ffd02be0179405093102460cd880f116e204c89d82dd0c1650c42608104811741240ae8e9680fb1dcc1f34071833240f2037d4570d8d00de8d481952bc500ae2c195a8801f1b3c007807c804749ac961830f061a14940f6801d0c91003e01b802b1bd600ac01b821700461fbc01b802b0952003c109806f01160244716808f005a0134265850f09065a5424c80c72216228c19e80af221e4fec63993d503ce079439882731172202403888dd05260d9a063c4cb005a5a5424c8ca50e26023c0268483100a22d4a95807127aa54541498259089a004408380d50a5a150a048c08b005600dc0638e2d00de12a4015800f0426132c01b8bf317ee024471540c7818e00dc0158e2c818f022c03784a90056003c011804d09960c44b1380370a1e38345fc86d31c6211cc30d82d1018a37249b681e10b0a206c40e883f10fe31cca51813105ee019c0ad86510ac61b0c3ce87010a9214d2062c61b0a0e068c2c6945b0b9215243be81310e0102be88588a3072a4fea045c023095200ac007808b0622589c01b8bf926ed022e01583a080df00ac01b806f1bd501f601b802b1c5d01be037802b00fa00ac01194f9098644dc01b8da52d2a1004716406f805600dc0378e2f1c1a137c66f406f805600dc7178023095200ac00780371c1a0fc466f402b8056130c0f980228057022c057942f2c82008c10f8029009a132c01590130622143c063880d1022031445188090b9e31cca51806f2412042c09582710536154c43040c780d2484c96e819b059205d40638e83201a37bc7af40c78a0e031c0238551063e21d47ae40c79c7e3b3cb018ef6818b132c40788b72a0240aa057c023005640b40459013015e084c0628327014e014c6a6902911e6164c0638eff01ae066c93f900a81af31bc02996290a1e203488588a3221e4fec36982e903a20e4481740c7831e31bc02996290a1e00c48f686d32762203481781d12216228c88782e907210316193902b015e174c40d880f205214143579350815f58a428784a9064e014c0578c6f1a9a49cc77f8031030e4ec40e8811d0b3902be815832700a649b452384c123de3bfa054c3552561022e015808b0152008c188962709520714816850f01ae031c26580c5015e40a481592f5294a3d748b38efe815f00a4029808d0906203440788a3067a31cc39880ae81af008c188962709520714816850f018e132c0628c6b205231b4a8a831315a10316265902d00460c446358c6d015e2b4440792dd059231bc16e80c505ee54bcafc817b1dfd031e1068d4c8153008c188962709520714015902d1d0231bc9bb408ba02600ae16d802b0116425c05480c701ae00cc04b880f116e143ca1894eb0a1e00cc04b880f116e50c4260860b101a442c9fd85d3102644ec011810502265a14a97907881af00ac04590d0818f00cc05480230622031cb208a08818f025c40788b7101a228c28784931d8e132c63991d92a02194430790db06021b0c3d090de81530b6c25481c500460c4401980c7050e43440548d930982035c86a81138066025c406910b221e0ba4369924321b1035e6628053011a0c847cd80d7053a3cfa063c097101e22dc40888090622143c8688ec31412132c026806f23b2545409085fb0c12435486c847328b9022e01580c70116) (q (ReplayFast.packedGroup 6 0x2cc75c90c1042e14943ce84510d821a1c3f540b5894e2fa434b8a2e80ef050c7ed84ff225e27ca012ce21004a03ec03b8895257a20348858083a4160ba49bf8eb880ef001c6c240478c3606ec23587870482091c3fa83af028d0096012800701f601dc6c28083214a388402680470a0a023401492bd102a2034408885d220e202481090bb051e542413281210d5600141338349001a43ec7c6812b03064f3c41c8eb880ef4304012800701f6361405a8e21257a2044416880d220e205442e80290a0e141481080771e620a3c26080d9093e14dc14c81df20e9036665a8cb90a0e190c322928d020214b205ac50521764294710804d011a4af440688112a1220248108f31051e09943558195051e4af4409913b102a217400280db0d5a541a02ac5ad050e0012012c0fb000e3f6c28280250c02166430f8a3d05ce015409880b5008e03340d3927f077a09a427e90392a7a0f4a066c20908ea286a05ac14300b227ca012c007004a42ec041d1ef098201de8108e211b0a4dbc85240258a0a001c0a190bb1fb63cc402c89eb05ce01dc01286b313ee17043c389e7030e38a2012c0251fb501de282800702863f6c798805913d60b9c03b89f113ea1acc4fb840b081e27b406e8b0c80ef3f6c31980259e62408471080251b0901668978d8480ab01548fa88b10616549a02ac05502c647d202ad1f50616245400e805d24ba55e41634025824e0b32003d48b09be00945f4853721ee03ec00391612c6e53149548171036e1324203812d20ea11fc94b90bb0ef216b44688eb92042248c5278eda800f137c0128be90a6e43dc31980fb00aa01640038eb901663f6a02bd65720e9001e02b8fdb03b6496483a80771e3e001c02993dd1f0d016602c927301b1016601280551d720364852802509be2fa429b90f70c66010404180fa80af39ac73f8e4700ae236446888d510ba441c41693ed05f60162059c1db2cae496483a405589be1424020805526d2554c0594083a67241d47ed8053276a408479880831035021616482d3121e41d2041c07510b20bea03bd3e902e2064407b85f680b341d478f8e5a80af39ac22d8e46804b522c012402783260a92012ce2100b2015c012813901f64e4405a80850082137c01385072366128432186450a924a343808137027e10843a38077123a442203bc7a907822d4c3c0922a80b3015c9c88085004a04dc09c82711876203488380b500ed009602b9391010a137c02c84df01f6015c9c88085016a009425880272722020c098819d240a4e04a2640278a0a4e4405a8027010a09c48528c3b101a204c89d91072216023406c8eb91e62039ca84819504060a14356930a816b0f2c6348c0f19560ba45ba4085981a319c654910116e9009602b939109be009402cd273236609c43228c3b101a441c29640258a0a015c013939100820164042928b010607bc0124085a72247740f58083a042036475c90a50066014c095405980ae03ec282939104e230ec406910700b201de15582a32516430407391fd0f461d1c0f783bf0885016614493910082441c04680d9214a0164355950880b34084073910304920062012c2ab23ba078c012833e80af03ec02c84df00ee3444020805724e646cc3218645171e114c1b483a7075e20d410f847680af03ec02c84df00ee34440208083010a2e3c024805714a202d4633803302d902d67dc80b48107137c02c80fb00ee0154041852501ea344406689130606497436284132301033626f8055010603d468880b584e205141b683a70c3e03ec8608fdb01b210dc53b857d031e0f5a041c11121f101de03b82ab0512141402084df010649cc8d9827123d618cc61d83770706203405a910b08a6092488190191f5e174c73f408380ee045430f91f504a6020c1c182b2810714141be82ab05460a2402084df0942129427c8633068646bc1c2852b021d0166282804109be03ec0668083011257bc024805900ae0aac1e8850724e646cc25082710c8619142a48c3b101a442c5288c0b0dde0f8c3808c57276a303a1f1d625181a044c65443d189be010404180570aee022402c933d06fa0aac02084df0942129427c84fd0c8619141a18535235e1bbc10b40cd8a0a010426f80f507a203341bec5370a1d033626f804100aa021c06684a485670df439b820f056505b66068c53197614640b6402789be0f8c013452da18232e406280e6804f010439d811529f615dc43c84a506de0dec02b863328ca009c144852b8492440c810450fa1763f6c7108a770afa151a282c2cf05aa37a227fc4991fb513c636790d489cb0b54148946689c721e4add435389b2196428e9667148504b6b1b812c81f7416c36b90bc80cf06e430d840d0a0e04c41a9806701f64b2a266c0e5106216b2265c51d00ce10821edc3db031a465a264d5570b0a3e3a25dc4d123b512be2688cde84f309e490944ad910644f419b44ab805200d46b64477944e286423b407d85a601f2085c179021503e62c880f88443134411041f7ab2e07da082c609020912662e78a76804723f4011447989a212ea1bac37508f1125601c8aaa883f1ccc29d4317862e107a244c5890bd111e61bf859e88ef0c645244231a14e08c4842444f95c219e45574347868e113a22cc1c51fad01c66fb807120990d1e1a394f32101113e70e81f321110ff61fe844f08b2) (ReplayFast.packedGroup 6 0x43c88c84c123cd03a60ae84810a0a03a41048475142a0b9c3c38a210d5a03d408b8bb32796012c66e41179b8e09e469240f59a7609e46ec40e98a0a057407481db01ea481c09681171f5104b610786df2ce2051207ad07505ce112451b883d142903a62828d3b1bb200bc0878097101a442c07a408581f6001c02a812b020e03a4042850b007a0574827809f08ea04b4a458146825b052caef812c828f3f6c7c6933920ea05dc49188972042429401d864127fa4fec1c78537103602fc79881bf27a5051621e8476827f0ae423b40e982ba03a409f850502ba06bc83a82e71fb6076c2248a15146e208c51440e982ba03a409fce2107163f6a074c1472916051c282815d028a190407485370b1a058c0b6813f032b304c7d4413f85ce04fc41e8a3f0d2e28920b6d20705ce27f450a8ecd03b637620b1d16527d6486410741478a0a052caef8147147e282c36882e71fc2389caa881871e6d051e36883911fc105167d78de915524062074c64127fa03a444b8dd9091e385209fd07505ce27f451c8ecd2bfa375a096c1ad041211d450e412ba182057475c8055025604b42858d850996525ca05412d81f60154096812b000e388428c861b05aa00d404b880d101e442c6c28a9d26fe0ba409f92bb03463e3209fd20b01e504b60958007018d04ae860812b291601549548e2102ba3ae401a92a90a0a025c408889b025a14141738035012e205442e9021214a190403582e906324bda096c72b0a6e4ff4810412b8256015400384a90c364aa403482130b3214140a595df0da2389c3fe80e90a6e1cac1738b5509ae184a095c055255253cc710950f217d04560c583f68197133c86840af8a3a567202ac6d700a9020e918829b23ea004c7fc4055800e423485d8107019602bc07d8083000e057406385190afa120408a802f009601546288c551f5e043c167864122320a3c28e86592416130436082e9175e1e5489285631036208440e881f10b22264436880911be099c977832304ca179412581e50445015628c808f0afa544c02a81db103641d443d82e31e3e08243578a14821f3ebc8958458818f031c158814b021d04566a58d3b059e01540ed907505c63c7c1048a14822352cc46b9362815f02bc083c15d1d7102be0658083015e041c83a8111036e0b8c78f90212c5a03ec6c28641223232e47c684c10cb214740f0922723ce01948d78f3100264a04089410781f6020c06580af022240842be87790c82041c6c28cb9196a3cc490586590a3a010c0d88309060a4a0408984c12231044e25b8df309c50446810949722323612057c0c72bbe1b446c5804b05ae02ba065c00701964232083c1970655032e06580ffa9160092065d0bb214a03ec0ae80830196187c27f8eb90a2a15f4240808f01fe41d41718f1f041211d40898b1310361abc43d40ff80aa3f6a065c0fb02ba020c00380cb1d72430401e8ff920ea4084083864101fd041e01e8cb9196a40841f684c1226e225c1d094631f1a13e49c140ff88c60c243d184770d860d0c52e831b1495032e27094f30296021eaef8a6481071b5c71090bb010e020c07d80cb214a0b540ae8eb900a64e347ed40cb810e03ec2be82d51482204c89d808309020574046880d102e03fc08884ef1022226c065811505aa29040ae880d0afa442c01a8eb900d6014c9fd82e903a2041c0399075034204aa083c2d514822034885815d1d724fec0e8806b05d2014c45185d7096619443628501020e3cc208ad0191d5a3ca49fe92c505fd032e71090bb010e03ec041815d0902023416a8a41101a205c06580ff8afa542493488b281971aaca4b87fc810f001c84640838dae020ca458e2101f6001c04181152bbe05742828a410ffa203426080870da2431475e8fe10a3a5412043d0bb2bbe141407485370ffa130402d812d007e04e4043806524f60abc1b7839f01fe032c2b9412d8a0a577c1934115a91603da088c195243a14f43584083800e03ec088908d02ba020a088c0c70562052c07b810fabbe28c207bc6d12121020e71084ab1876203488580831b0903d628c820681d7141c48b92ce81cf00a41cd40078dae001a068c6e501a1037600790ac81b740b47a2834d20fd036679590ad1f121ed483840d5852218e4b3440b5801e385a03bc00f1e5501d630d81bb08d6019c3959399048d001e003802480e70664039405789b6016c0208f7f09f212e4900887904c201d429780571d0d01d6876830e80e73a2c15340678c361e1c92040578dd659aa02ac1db24b1009636890be800f0094003804d89b20d4c5f44007804a001c07d80571b0a01348608cb9196a019a026d0212c6e42ec852857d009a0a3c16780450a123cc407890750ef203540cb834d100e59cc26090f717d218cc29b805480af009400380fb2042015c2068d85008a01cc96d8551037e190c15a80eb218232e4946959b26f61df410b4073805a0a3c206804502863f6c8978075098201cc403885900ee129c29b912f1e62112c7c681ad267241d41b080b383122ed203bc2cf0cca18cc34486930d2e099c0028a891516092c12687ff211d01d67ed804521ee2fa43198537225e0a3c8528f31009a0994403807510b20bec99c907480af40847ed8d85217613fc147861f00ee02d42a6855501661304852804d2ce6201c9148cb100ad02ce28490f70c86))))) (q (q (q (ReplayFast.packedGroup 6 0x160c0bc833b25de489c10c91708233577c0a58a1c821f1de432093fd01ee227c279923281ff1ebc00340f7a9624ff207ac42f0866552a078c00f1c3103b6018802681cb003c84240e18ef2577c5af40d180b60daa04cc00f2035009604c86d30049033636790888133414436a8024811348ac03ec3b100f9013629b804c80c7160c05f934b25be16b407080e508ae0e344428837291d0096031812d0049020e0c18f0500060d9a031c6d7004b41448608063000e020c01280f10a1258dc30c92a9007a137c64a8be90e4a034423f855b22d61bfc1f6837b06f2118c119408380c600f47fc800700c64aa485d80cd0c3200f4041955b00b6146c20d92f10112137448583ed22de1e94231868f0fe50226273809920ea03dc79880390ef23e342c18759017e16b426088d5299620b49914083819a0264954855901da423430c808309ce41d4044876d01ea3e1c794858324aa0caa07ac619010600f49c98f3101ea1d649b18e5b112e2274451913b161e511c2d640f5898232e465a83ed0612490a044d0751e62022455e823525d5022683a80890eb23e32044d0750982022481090330ef20d345b940ed89c203dca798a608107067c9c1859303e2020c90b40cd8c3200f48ad813922ce06c412e807109f213f49078247047e4e1c23881f5070a4c74958928b04ee09ec27084bf0bda23049ca947d0fd61b9c8a440999e6214f48464063a0a2388403190c0810704648fb40638106001c07f87a10c324e4c031846b25d61e1c8538ebb0a2e04cc406946d2045018e9c9907505aa4bc48528f8d1d7206040314083800e03fc04c8083214902669c98eb881070b5497887a10c32145c03181830266086c7ad40638f42186428b80990266203202bc517026501363198026808f30ac04c4007808e018c003810f03c6041a023c04700c6013400380fb01063a4482880451f7e076c02b93f122a608240a1814713d1020e0038e91009a187c07d8007008e018c0418fbf01da076c8b0914d1436082441194e50abe55ec0af903d149a0d741e74083809a011c00380fb18f631dc7de90531d1e180402890750c3e3c7c0664063800e018c82140679e3e40f2031c0fb000e01348288fbf00c6020c0ae8e9103b6031ca1c8d5680a3146430081db0afa32c40c888d111b6442c43e800b10a24ed402780b10bc21aa41138051291a10ac223404d800e011c0338083009a3bb4828406781f6001c82f804700ce414404180f520b2142c26540f5a086355c268802f04ea5512041c10720a1019e07d8007008e414401e8ff9020e4aa482c903d01064aa4288857d0bfa1de477684dd00ce01c4047855916b626fc5c984f709ea1aac5c84083a9160d048214071836204e436d40678276020c7464047800e37ec02380fb021e01c40038141020e019c7df81e301ea355c77692d91d22012c5238f0e81eb144436780f520b2039c74840f59ab233c46ae818f09b214742268a4280cf018c28880f5028a05b445b8163101e0574033416d8a22355c594904282c722dc45a880f221647b4a368d450186544c72995511c8105167dd8d3309a22ca425d88b70d6a0a0207ac06301ea06540b68e931ab241140ed943881eb14447dd8fc11a6600d40b14067a8da3fea031c6051f7d011e0038dfb028a050403880072c4e417c0e1804702ba410c28381de808f019c395871b0f0e11ac30d87f1082e06ec07a8075008e0904a9b93d70e92152c9af80631bc645ea0e1c1450282043c07d8007038607540f1c8951dd907566ab8eed1d22012c8008623101a442cb3e8102838705b482c419582ba410a0b6d0430bfa144401a8d5702c7134425d86b52a8905160878007020d050608780070259015e083948b00ad031e367838680e3001c82f80fb00e2031c8288141028a410c6fd8a2d020e3bb496c82e7028627ac0a3cfbf1aae049c7874145828a03ac0834145801e4104367948b2091050606390512086041c28384ca82571ce425e4107801e412a063cdfb02564142038c00701f605740389051001e031c6e88da11bee18140ed943919ae1b3c08340c78d9e41745168a41101e22dc06381411cca33c42689500828328b4520880d22163efca898d56818f003cae6407180e2001c82f80fb018e043a09fc03902fa02fc547926511d5031e6fd851102ba120481e8a2d14822034096813f0346031c6788e5329061aacaae40c7818e3db209fca2d1482203c01a861b02ba355c74884d1257504b6367800f2b9d043e003905080e3001c07d8071021d04ae81e9059145a045e2be85fd00e5043e07d800720a237ec81e8a2d1482204c407913b116e043ca8a9058821f13442938d590afa0a9a038c07120a1041ea458e0080e31b3c1c3800f207a01c46fb904d006a11f207ac1bb0c361e1c235824304821fc4220821081d335e464e40078dae001a02ac195240d001e00380552119031e5ea880d1d4502b667681d519d5027e0a780ac810b3e245ea907080ab1b5c083812b02ba021402a80fb013e3f8c6c695131036203c41f92bd1c52454c79c93ed021e3e5204fc12b010a015400380fb02ba031c074850b22a6043c1048475013e454c0e190750892285c0a0805913d1027e69d8f4f1dd202fc07a867d002605c404f410f8a164fc40d68015014650fc3c98823025a0dfc15681c3107a04fa07acd3b1f5e) (ReplayFast.packedGroup 6 0x1160229043008a0124083821901190126022804920b1011603b80451add01de022820303de01160248085019e011403b80e50a164acc21f81ad037207140078f1d07ea421a03bc15d01c901160a08077028e458c0e2800f008a354c17093112c920fcc7594077828203748b181c5008a0ea4007814301b206b40948077024e406c0599070828f003c6a98eb0828314240a380dc819f01240429319019e574c28e850b05c20bdc99d80f32d264e940a0415d8a16051e0df92b282530d842a7812881b301dc00781c91f11030e02195b8810b030c007908311fa0212061c08502c20124b13802301b2051c061821d01b9030e0e2800f215e030c7c4414783b2037206cc0852c4e01240b08023028e0364283821b112a1b3c7f48f9b018643520a3c1d901b3225410f4085810a003c84180852ba604ca067d5d30d9e426a042c161001e01240ae8085038a0374757800f019e4b740cd91ed02ea0362067c00f0a262034885951325ae1b4c85781d1111642ca042c04902c2057404280c5801e1b3c8584085809205840ae800f1d5e01240b0815d01ba589c0fa800f195e144c2839213101a442cb1992d705d2074404284c12c9242bc54e8f890b1a068c0b48015019e051c25140858a26484c406910b25ae07440078caf0052476436985fb216611cc44582d1041e42bc06281bb01090576b13815d2c4e06540e0821f2c4e0654367804b042213048f78fe91e7e291c0c390d5268e0744369888b21b1084681682db180e3fa20e0d627032a087c10c86cf2c4e06548169627001e0704a36880d22160b6cb1381950a3a144c96b81d1044613048f790d51e7e4e747cd858d034640fc95282112bd1088ea36880d102220242839627032a00a47b486d3051214745c68421099612742c68bf5063d087e36790d082c30584706421d8a0e086e2c681008433141c91e421785b60b74804412b8e7604aa107c81110122034885804b108a4eb2024c049041e041a10ac191030a3d3a108c8790ae616540b4420f80920234367905d0cb21b4c9a6905e811b1b4c0034049811a012410142078da60142101c00f1af50126024808d03dd002ea88800a83df589c0ca960a83ab0b7436781171b35070e3678ce483170b7408b416f87de34d40c58d0a815b053c0564147a58e54f41e18a54811b051c47e808c824b1b3c717408d8092023405dd3190169023602481470386071414683012c4e0234369800f215e1fbc859408da88a00a40c78813109e203c45b913b101a21f4369808d001e1494288857d01865584a80827d0a6e13043bb876f0d5a0f2c42a8487090a04940e880bb0036004c02f84a1094a13f436386c50f2a46242ee85630e6623fc0b788c7186e1b8a0b7c16f0ece0872092c57d0a22003c8888225044e07542f08545024a108c2b588be83ab14442fe95348387589c011c2150045051e024814703aa00a4007804b0a26589c36781c3040607bc909880d2216491c1749243215e0c8408b8f892a5e41c20f7c7ef03dd080e00795f083eb003c16d901a838700a40258513032a40b4afa946d05b62034885924705d2490c86a8321022e3e6ca97907a832b070c0ca41ef85ba0b6c804901d2a5e0c847ac41eb8da642e20ead31902c3075400796270d9e07ac3d781611c2d07aeb1381df032a02d20f1c6d31c3d077e3698e3a832b147426c88870329075600793192c4e1b3c7178e170387148426c8a430cb2221c2b7856d0d8246bc3d390eb258e1a7a0a3c0492c4e1b3c0a341c19d863abc60a819589b259bc0e0407385ba01ca0a3c00f0da63b0c0a38eae82db1b3cae98fe882c71fbc86c416197f238bcb378e3082bf1fbc75b415d8da61b3c7618147982a59bc76241459d9204ee3f78eca81e70b84b4992b302c21082024c049001e35ac36795d31ae9002e2be800a809301240799013001e04ec07483e12ba6419c3bc82d905c25a4c31a81b5084e291209dc04901e604ec1f082e126765a4c17b8141a5060c9209dc04901d203ce36780f3038a574c7e940f38092354c0a0800f282e051c0a2845d01e604ec7be4145801e05140ae90871932326c36980511e3e419a0aec04b02ba2ebc2b1957521290576260926d21290516367804b001e422484f957524da158c260814524f5051e00781332ba61fbc369908a828b007499d4141801e3a84ae986cf1d5504ee7a78e572aea2f742b184c109aa2ebc7c240f39fa23aa4a0b8f8281d3067c31a404980923832066c659079a1b0a024cd6f2c4e01248098133001e51b4406880f221622dc84186d31d4a58cc174813b213101260249627019a3f340998301288a204c89d818f0c16003c07480f320cd03a62929445101e22dc409913b031e182c03092231e26196426086c3097e4754a8085ed253a41e2066c00f01d223f49bb80cc809335bc00790830092574caec946d101a442c369952f0d9e3aac8518f850fde2a7484f413b87961964aeb86c909820c4a024d6270092003c09d86d321161fbca97908701863df209dd62700920184ae99445101e22dc367880d10fa1b4c85187ef2a5e427c1c08f84809301247d5946d101e22dc3698fd502761b3c7e9413b8602071432c8f130d921304a8a8fd08093003c07492c311fa50949bb8049201e421c1af908881e74a7407991d482671b3c84b403b80764fda096c0bf0072)) (q (ReplayFast.packedGroup 6 0x16f49218a790c0a585a030c00f01660124011804500c201cc03b8d610d9e574c6b440779aa6003c03b81c51a4633dc6bf81770c0a248c45a9497161501de28e82f705c21044161407380a209bc030c00f0166012401180452c4e018403b80c300e607146918cdb19ee2ecc6bf40c39a6a347c66c8cf3176641e2039c0730d9e574c67240738a3a003c0f980c30982133ca508887101a01cc06c8d2b19d634b41ed95d71a5d03660f984cf0922574c0668bb32c2d01de00780490046011405180490046011406c849103e6133cae995c680e733b47a789231a81018600780b30092008c022962700ee018436781f71b010186248806100e6130478983fa80c30184ae981c32ba6124406194a1101a203c43e88b701be07cc2679617070234b206fc0ad099e4eaa03bc00f00ee028eb038cda80ef124403b958b01bd01ce0f98cd880a3008c6c780a300e602cc0248023008a040c1f38d5301ca05bc0288d0b1ace351c320833a80a30424007805119ee2f145e382071afd01460848cfb2ba61b3c3698d9b17b62f5c02841099a8202b419a8d30820701140118049016601cc0518101001e12443f7878f020604246b08d0b2ba6109408f4109801e1de408495d30da6360a084c4912bbe052c54141038fde1e3c0809489034a1fbc30581910ef2189457a41018d9e02b2072c043019206949f184fd28924fac13f40a38046363c03980b30092008c022823b01461244286843101ca04045d88bad19c6081c6684101801e0754ae9818b1afd039666980ad099e07ca051c4910a1a0592039c0230166012402280e500e6354c248800f0146133c08082312ba63662080c0731aa6028c267800f05c2040c1f3956d05ee5a4c1d89283015a03340808d1f17762edc1038d2a820343a488386c711a214742d587791ac10336afb8d00815b350cae981c48147040c05183e72ada02b43bc85ab227622ec58591d6815b34d468f8ccd0595028e69f8d291b2e028c45a950080e7040c0e58073041227e40568d411a56074c67f407389221434053800f019a130426781010af601cc1188f13092501ce260800f07ce04247898d6100e6336a084c42503aa3392066c1f319c2338c6ef85110199039602480e505c2148420896928207040c6b28d3f02ee34a2081c215083234d2072c0b30092008c02281cb1b7a037c26787ef0f1e283c0e395d304b6445206fc1f301b1030e0c08d268167030c02492b7016503663f786d319cd030e02481f901660124011804501ca03a406c8d971a5216142408d5305c233f40618d15007205f409f80bf1b320e5cae980531af903663bc82e10186037c06c84cf0986042426184cf02063464ae98d0e81b30b8406180df1aa603640918d03022234aa091c7790206048c68b40e5809202cc072819f03e2485c00a931a81cb008c02280490166363c07284c3099e1de417080c301be344c08181099a5a574c69141038a7a0b842c185ad11a2441c96f83b12d25039617080c30da603943ac87ef1a5d03963f78d1a81bf06140cb8d0281b30a7467540cd8a5222dc44c9137147502ce0228023009202cc05584ae816707cc66f40a39b2e248c67e408783e63392024cd570047008c024835680f7010c0d29275013a13f41414049804603fc083851b008a13443d091ff0922052c2758086804701246a98049008a589c03d80230146003c4568e1b231e0882051d627008a012403d80232ba6028caef8220814722b43678e36804723f401181c480f7011403d88ad016501ee0248045115a1b3c03b87ef03bd012603d82e1008a012403d80cd01b2513c05180e50146037c11086411d01037e28584d11d0a037ca5e907881cb39340728e3e81470b840518e6c81b3033403d8049008a040c170944f00961344936802f0212049ca1193e51796201c2fd8899092e14dc3b480d91ec1042602584d124da03647814103809201ec17080a302da0712051c50b0372028a066c07b04de012203dc045115a049402288ad001e01ecae98da280f701144568125008a012c289808f001e22b401784d109020334320913708f201ec44b828b0526442c19e92d70206042421482ef10d2214cae98bf0819b574c6f340498092354c06640e58c82088206ec4eb0ab22e42066c0cd01ca011424880dd027616d401784d12a8a1b3c764413b8da61b3c09d40dd801e00bc26880dd2ba63accaa286411cf90376ae9800f0da6057a066c04501ca012406e80cd001e13440a095d3038a047c06c8efa819b011402481470d9e03348164147801e134407480cd2ba63bec7ac95b70c1210d206ed68101ba0506367902d01b23fa206ed6810096003c26880dd2ba6071406c8129a4da407206ec00f09a20374ae981c5199a03647ac40e58092011475f80cd20510376289802f09a2512c0e8881925ae048440d941504d9036628984d10c8244dc03d88971136442c45c8c02819f5454a188e70819b00bc268913705c21bf2024c045115a0114b138049019a033c47e800f005e134470d918f2a89033e01784d10922008c6ee8e3307aa557a066c12500ee02ce00780858fde078a03bc5250602018406692228093011403b8049010a00bc26886cf1c6e577caa24085801e574c6d18bf117da386c12c8de680ef011403b84910fde1b4c367840080ef003cae98e16809303c436795d31c69) (ReplayFast.packedGroup 6 0x9ac01e804d20aa021c0fc800100aa004c01e90550296577c170809d0142067c27c84fd00e2016c20d8a0d01020d64048861904721e3c1ef80e080e3577c00094f301050156009803d20aa0004038805509c1021e009826b007a415403b804d010e41dc009803d00b6283482a805506b2146c20d80010296577c170809d0142067c27e80810122186411c878f07be2ccc59d83dd16bd024614f851b00b6106c1889627012205ec88440918a36016c20d83112c4e4d9c12285f108be15bc8e7408189fa28341889627010204dc11b8235045a0cb417885f10a66097a02ac51b00b6106c01e83112c4e0152043c077009a032c000814b2bbe020e2708a6480ef09ac02e8013007a0ffc013405d800204ca02ac13903624d9c08e405198ca50c2026c5870a42037c022c013016a522c0924027801e420c000c6d7004e004c00080c6806f3c7c7c44027801e0004a54400b88ce598c0d9813903f602a49b34001800201dc049801316e253e402082df2a5e33e40429693003a0ec4367800b09b6522c93d8257025640b42b192e7006610b404a880d101e21f445b80271cc239cc1c0804c804f004ca458093085a40b40198095101a441c885851d0a26009c3698037197a32147d287ef1f4500de7a78ff712460112013cfa11fde074c0a9400b8d9e000400994f9004e002c00780371d69009e367800119f20954a9780770a26003c00581c5006e40b47c5802705b6074c0414037838a003c67c8251003a0214a9782f705be01dc0098b7109be0aa468883c524062fd49558121088a11941c281351dae021c28f822a804f004c02090b50a0e009c194400ba22e0006367800b00260004a45807729f200dc74f805d03321de4409913b076601363698144806f01dc36780130002522c8168033001614743698037009a3f2c83e835500a1013601b800b00ee1b3c00980012916024c53586d30a26024408b8ff7008b1fbc7f940378002004c28e92010cbe522c99884fd05ee01dc005803709b6016c095927b01262dc402092e7246e4d3c971840708be011405980ac8017000401b8013291653e4367800b1d8d00de28e80130a0e245c210400b80ee144c367800100261474900865f00b6136c93d85632916024c5b882f704ae40b4998946d09fa203443e80371fde1b4c86f87ef00162e3486d879503b6178a01bc4db00b604ac02092e7246e4b8c01b80db080e02cc0e68a008017004ca4582570fde0faa000c00f000201dc00994f90d9e002c74c8e7d1d6a0664549820d10260714146913b253a0242005c6cf00ee003c10b80010126004c026907300aa08344068813038a1b4c89d818f20fa002c028c7ef20f1013603b85130026024408b81c5041a42dc3f781ea804f003c00984df2161000603b800f002653e402086cf00023a647588eb51cfa141c26f927300663254250804d1c89000636780bb038a003c8568077001e085c17b801316e20104283964901461b4c1e58001098246cc8f784a10c66021c29b854f0a92025c409884f018a0aa409892c7251a0144a44901f004e3cba028c2f707961df43ce876b0d860f0c9768ed300a21fb2062c08720e640b40138f2c8003144c00791d9000200cc09440bb802608340624077817601dcaed8b71032a003c00982a905be0bdc1e281e2817701dcaed81248153006c054408585be0ee4b494077817601dc0098b7129f24c640928195038a03c4066800f17da2fc46d18207010a386a066c00f1c0902ee0098b7101764b8c10684db00b604ac9a7806522120104506813710521474900865f266213f40598077008a117c37d9237249e49ec71580ad83f21de405640b3a59a0efcaf340ad839a19cc299841d15be2b341d582bb07b22b0a022d16d0f1e1fbc0224077802603ac2838013001e01da051c605215d021e019839280ef4fcc70b405d9d3e598481640559c0a51b48044051888a1184237812e808b016c26d932a8027004c36b8044809319649a6800680271b5c00940238cb214745d78df30ae5004e02e8023009201440098055098a003c066405580a2012402e954100ed004e028804900ba55040118013014e01740288087001e028c0568d7f0166336c5d980551a4503360f9954119b502b6011800f0146012402e94970b0e14840f980df19b5028eae98048810f19940598049004602b202ec0231b1e1b5c02e82d700920174ae9949680bb1b5c028804900ba004c011952f020253fc66688b72772347202ec6d70165004e01180d90092014405195410206008c02480510166028c009800f00ba133c066405d8206008c02480510166028c0098cfd010e033c45b889901c9004e1728525258649ac009805d013a06ac17e820a8207028c29083890046012402880a3001e0b94b1380b30922040c67b8d7d115e0f24146921b1a460e546874103809223f40118cfa81cb44dc67740a3801e008c0248077014502be00d887924f602bc27540df8a161082011c6d700450366188846881873c4c16b40b3804602cc10140878a26021a059c05100920f8403b40878a2233fa03bc04900460114ae98bcf0d9e021a039d3430c9101860d692c080a30144039850b009201840d692b280e7003c0248023008a028c0308051016601240118045047614742c682f72ba6108408081c30922052c0c681f3099e577c3698a0b1b3a))) (q (q (ReplayFast.packedGroup 6 0x2aa40358047028e222409282e903a2163444581152456039403e8152807b024c07f81190202163408a815302be022201cc00f006a002405180ab0a2e014c0138a4723da061c9d98125102a20349d881471112442c0e8910f11160ba407282bf0142054c16d846c806f014c28b910b11464fec88781d105d20a82007c00f003e00f40848025001200e401b809701e2190404e853d25de054c44b889d220e20bc89d8f1f1e9e018cada4037812202a40588641013a020401b40918122054c026809d01410246029851700720b8c78f80912c36051a048c0530a2e036405f817303a650cc9a0881b049220fc18382c4807b007c01e810f04de001a01ec01f0a16075c01e843f000e024201ec50b087e006601280ff08f6029400c8025014e059c1048a168033054c0c4803d014e06b42c6931102c24b4c5658019069a302c04c81db153504560d783bb14a9003e08a801f021202840268641001d0456b10801e8013027c091948b022a577c0a580930142032c08482db22fa01340048025008a009c2dd84e5030e28fc505880d06b60b9c0d7814680130b6c8be804d03e602ac260802723da203488580090d9a0392004c7ef024a061c9ce93b5028e00240b5910303f20a240d7844e822b027c08a81228233059c0a74115a916052c0508109003e577c0b18025022a09bc2ac800114d9045601380cb0142049408c804d14ee15f408a4119804e04940ed80a72a76082408c4163ac420134007d2ef013a225c44e81f9220e20bc89d800f05f2009c0b18146833b541498f40078daa001a0cdc55900022e7a097c7730ef204ba0cbc20d0049064637595ea82b306840a940558c3a04e40ce93150622589c9668054806300c405f8159266a1fda0c5d661227a0a9a0c0c0ff087503d602180c901ea069494a417da2d60fe20adc17924f221340ad417b8412187c55141718b0e1854202416f8a1610c418e41578a12522c7bf414391a20b84b49910702ad033e15e862480b3050c02c89f080cf019c067416783a6527200bc2df0776069c81882c5002e0b7c064927f1d120ef40d383bb0b2a0bcc0b394f5058a0e0c855416d86e2206ca19406382fe018a0b4c34503ed05961b6837482c714f424a414f829e04a20b0c50b06c21c8c39495888003000453140598002016203cc00100f1057e0008ecc82bb00048974153800241d20a3c0011f1905160008dd882830004714413f80023cda09dc001197104de0009052826b0004711413380024312097c001218d04b60008e2482570004865412980023f7a092c0012179048e000908c8243000479a411f80023cca08ec0011b69046e0008f38822f0004774410f80023c32084c0011e61041e0008fbc820700047c9410180023f8a078c0011fb9039600090c081c3000465940df800232da06dc0011db103660008f8e81ab00047c340cf80023daa066c00120ad032e00090be818f000486440c580023f8205dc001219902d600090a88167000479440b180024062056c0011c2902a600090a68147000485240a18002408204fc0011b0902660009024812f00047d7408d80023bf2045c0011bd101c60008df880bb0004713404f80023ae2026c001217501160009050804f00047ed401f80023882009c1db0969003e01e90548003004c013948b0002003c0099631003e3aba013c027008a000432380132c62007c7614027809a004ca4580270002004cb18801f281d01360228001002658c400f8a9103e63a42013c0450002007c0f9891900e1000636b8001003e004c04594f92085007e36b80270026007c02686cf2916011481683411231007e0098027008a0134a4581f30d9e02ac816946d101a21f47f486d302c61304009805b0a26007c86a81db0a3a49ec5398b8c809b004c013948b00b9009e007904b011a01343328045004e07cc05581c501320b6ca368641102a2034409885d2216213c19c8513009e003c00980692bfe028c6568bb303b64e347c480b1001254bc881823b062e55da046c0270da601140f987ef23e50136022800f012600043678346808b0134022808c8117000475240718002004c24d96311ced01467a7817d017e248c47588571086546440f8009013d011602280510de2004a02ac2f725f90146026805d024a02343678055002658c4000814b2bbe13c40288071012e0284045921b00f63a7c10481db1439022e00980a11c9e022c78d40a19f96486c7784097812e1814050857d07e102860098069092641fc045c1db0115025e0098fef1f9639cc2fe836305f23d3a038c001029601c202ac4f10d9e004c01e9055255200040a595df012e41fc2be85fd00aa046c78d405580aa0cea04bc0130236025a04ec2d90a7a065c0874097a05a0b64aef801325520b84000855916ba2d22045ca1d05f20822043c85901a9020e170953080ab05c4a8d4051ac42004a01bc03720e1013636b8055009a041ca458012809b0154041804d00a21b5c1a040518026009400080870d9e40b436b8fbf0116144c0284091804a3efa043c6cf0811020e02a86cf00020dca02ac01304d61bc402a40818a7a04b203bc2d905c228fa02ac001029601dcaef801304d600f4188804d00aa087c0388081013a100c3678083037a08ea041c01320f63cfc17c853d025a3e6a040c2e503f101c6aef82e10746576202ac0770026) (ReplayFast.packedGroup 6 0x5a000c0090cb2009404f851d0002459c092827926fe07441748061067d004e0078035001200040138013008a30ec406910b0036032c32b950f013e130401f80d080370024a458659013e544c00bc01b0249004e0078027001200040f980130196296431b805b014251b416d880d0046051c0ba835b002d008e05082db007e18dca9780d702a609240c680178d0a440a009d5d30011003e009800f06220024000801f004a010c0d8809f0cae032c32c8017028e006c0048659004a027c0258253027614740008125015e4db440d881d1132202492684c100ca444c089806306124a0200bc31122ce001a009c00f0012000400f8013013e012c32b802f0046032a009c0092916004636880ca801f002400f8045001e027cae980cb00fe0282007c0090002522c06586372436054c050814b00ed002600080d30246037c07080a30a2e0024109800f003e02ac02280250b760b54a4b81ed013d003e00480a302460004b408045004a00e404f40098246028c00080270022002400f80352766051c00780450b762034218910b152a1432007c0270246007c01a93b3028e014c28b82b70002029c0d481d12762005c31840098022173c01380a300a6145c091848101c200040048045001e051c81a81d31036207444c887f0026013408593c502da056c3ae80c10d4e039405093fd083e4b949a64013837e142c0b88012801f009c0228001014e0694064816f009a3c7c9c0815301ea05f4224877914bd002600880a3004e0004137804d001e051c004810a801f010c09181dd034a0324a25809f03a2003a008c0270146014c09181250022007c9c682db014100460518053024600040178011008900be013812503b6029c9da881b107e216444c802f009a29dc92c8153037a3c7c0bd8179028d00be0138043024a029c0df944f063a0b240a3933902a602840bb864100764f42008c125004e00040539153243601ec02681f900f2051c0a18cb0801f012c2638aa527f500261d882e12d2500060918109002200040078009019600bc05584d312364eac0718a2c805f012c32b84d326e601f2008c001001201a400f80cb14b2195c89f8637008a22844059423004e4adc03340018012000400780110156011403580a30047196400dc6d5269a0392009c6d501c900460048001005e012c034802702ba4dccae491ed2be62044404806d2ba6011414780a08003004400780090026007c0228023014609bc02680010036130488c80a0803719648f3801b269a03943b883a5028e160c0bf80f70141008e01c8044802701a400f802704de00042ac80588023004400785210012004cae980a28027145c2639363112e228c1ce83b680230134007826f003d003e0078009005e012c01180130242047c28c801101ce0c84087811701b630ec16a881304f2052407f913b03a20ba408d833702b1004e011800f002602ac07d949f0099008e0118121001e047c08e803d000e043a01ec009007a045c07480db03c20bdc17086350106023416181b5036e109c239822f0c822404b3286f5163900f62be85190c02544c0ed881b103e48a441f88df196217840a98f1f01b649e41a790e8804704940118311000d008e009800f001201a40118051007a18dc26980678002052c06e405180e204dc06684d302220144033403d8a32120402e81330afa03a408180bf02fe07849ae884102a9008eb138013001e00240268045004600f402881468047013409d80690982131caf980232bae064430e965101ca1dc40cd405183c255aa01ec03d01d204d2009c125001e0024009831101fe039402880268027020426084c70116004c5d7804d076a009a040c08102320222045c0690982134c26280c5026614740ce4089805e140c1b280f0802711640548127002502060178503020e03c401ec1110919003e00781088023584c055938d022d003e004800f002200f4044812480d700bc61d881110122034451910b05aa012c047851700d64feca5d82ed05d604340404089805e30ec4088809101a442c16a804b00d2023c28c910504f24dfc0e881e703ca0bac04080a3015e4a940a34081805e120419e88a305aa131c9b8813d271e40ec1029599052e093a01ec009001e004418880ff007a1b54095403d805e004461d880d2216205444482d50622012c523827926fe0ba401e407d818a5a340834011802202ac02240118096009c5238124801f002400781090072007c092850b005e1204025808f014614742458147017e2a741cc86811036054c1d880110492073a031c2c700c306043654051824e076ca8993bb045100e689580a0801f00e4004800f023a02cc090810f00a2206ca89807c80a3226489f95d3027d003e01c8009008a003c09680b5256e04a402884d32ba6031a007c063256e146401780610a06003a030c06109a6142c03480b7018a1474a89881b107e4fb4079810280c30184ae9845901aa02fc0b9867c80c702b4ae9805d00fe022a01cc00900720474090810f00c601f695b811680c7076ca088641011900e6004801f008a131c01c8051256e04a2028d423100e226489b80988073131c28b802f0a064adc007c50b05ee4e94959809702a606b432082d900a1002604f81230212003c0048001238a0282004c00f006a024c0048039004a011405180270b760b549d98187102a)) (q (ReplayFast.packedGroup 5 0x84c2e782db0066023c1e38cf905be119caee8249065e051c14485830062098ca49806c801b065c005c6cd0195001e00280a1000651b4406910b000e0114004c6d500360042003c0a10006009ca36880d00020014b24804d031e0b6c3f780e5020a00243b8814711f610c431c80170195001600180a105b600cc07080df0002049428c8007013e012c3118149102a2034408881305d22174444910b101220b489d93b5153a53f4013814703a207940f381a102a6002c026857d095a06643bc80e50b5a0014065800d01fd001631c829504ce0014036824b06964614613400d862204940018007013e0284311880d221653f428c82db02920ba402593b5004e2a740a381d10342054c000881510ba2224408882d03ca002c026857d0316175c0f388a304a6023c33281950146542425986a709f5002e01382db01c2037c28381a9254a55fc0848015017a0ec40c9834d265e0f941f48773228d001e092800301420b6c0198253027600040208007004e00940cb82f7019618e4006804d001615f440a885d001e054c256818b01ca17ec97e82c105120a7c8e782672212092422a9312801f0bdc67c82df08ce0924a8f832c801b02840008125000e009c0cb80cb0c72009417b800305b6094c09d8507001a054c07e8109273a05ac0768147049214dc24581a3058e516c58b8a750786186c950400d808233e400782df010a119c03a81bb0042094412a80e508761d2c88487b1047a12243c040078142000c000946d03b6203488593fb0146147407584db2a0a0132001c001000e592429080030142007c04f804d005a142421c84310842051c2bd858f001a011418a81530ef200440c28253027604c427692c70212129c05f834d0a6e1332006c0230001001e00f800d000e0112006d3190001000e09d8001003200bc18896490a42094c050801f004a01342848157004e10c421080a3028e03e428b805328664f14065881b001a000c0434019800200bc18880a70142007c0128125059e055c013851903b6028c9fd881b103e48a446f8019009a187c53b8cb10afa03bc2f081530ac61e5478f82e304122c4200cc311004a009c000804126721b44065927300320422017c04500474c6400f401b8a4203943d080e5009201bc051400b814200cc026813b25f6598404d810902a6060c09c800b028e015491c401789fa1484885825300020654051910f019e00da009c08f0906011c02b9283058e09245df87f7069205441f4400f85be5a4a004c583031e18343b8933f187223440019107206d0006091800f006a002400980ab004a011404f82d51876195c40680cb221619640008147153a) (q (ReplayFast.packedGroup 4 0x4600080030022003c3104011800654bc0a9812f2c3d002e0b480008007000400a800b003a0044a7c809f024a007c013804d093215f401480030919005600083112c4e002c18083cb0a4a005c00e80110c3e53e496188fd24d60c34a2a8333003207fc00a82e521d652141d684e90f3a1fd494b92450196198c20a400b8002008409194f90016004c00f4021843a000200ec3310001006e00094f9013e0c4403e81448033000402f8e62802f00041b7837b03fa27ea00ac001252227ea009cd5300010046000800f8402148c981400d91620002005c1f30982030ca4b40098a4a0bd40b288fd224605a405c801d00e5001e3d080fe800b031c10081028003000402740038332168a000c003014200cc0028001008a30ec406910b0011000600287ef01ca002c00180a100020014b2480070fde0394006809f0c46204c89d880d1146442c40a8889009601343b882f70a420b6c01982530276023c8a081950ca2196c05183510906145c9fd910f0f5612cc214800f02a6066400881470b0600c401585ad021217ec29b9281002500462b1810d0426173c0a69167297207a408485fb10925334abe400f800a14848a086510002000cb2480070fde0394006809f00960284311880d1146094c0ca80a30a2e12cc24188111012205442e804d05ee) (ReplayFast.packedGroup 2 0xc36a80e5001a00040034003808a0006000800900260014005805d00061b340a040058002003c009952f02a6002c001814d29f2027c014801d0246006c0c680951026213c008968d0002074405d827300090046000800b001e048ca7c8301244602dc0f9400f80020cc4000821d00220004001800f07f9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32359 : (runProg 6 (evenMask 217) (s32359,get4 s32359 0) p32359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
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
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h38 h44 h54 h56 h72 h82 h85 h104 h108 h118 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u55 := (R u119 Z2806 119)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s32359 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3339,(R (R (R Z7505 u44 44) u82 82) u108 108),(R u1 Z3 1)⟩,⟨Z765,(R (R Z4755 u8 8) u72 72),Z765,Z765⟩,⟨Z1539,(R Z6113 u82 82),Z1539,Z1539⟩,⟨Z2439,Z6978,Z2439,Z2439⟩⟩,⟨⟨(R Z188 u72 72),Z3579,(R Z7733 u104 104),(R Z188 u72 72)⟩,⟨(R u91 Z979 91),(R (R Z4891 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6472,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u56 Z2664 56),(R (R (R Z7088 u44 44) u82 82) u108 108),(R u56 Z2664 56),(R u56 Z2664 56)⟩⟩,⟨⟨Z510,Z3835,Z510,Z510⟩,⟨(R u119 Z1184 119),Z5184,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u101 Z1895 101),Z6744,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2945 121),(R Z7209 u82 82),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z679,Z4308,Z679,Z679⟩,⟨(R u91 Z1391 91),Z5677,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2284 37),Z6852,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3194,(R (R Z7355 u44 44) u108 108),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3388,(R (R (R (R Z7539 u44 44) u82 82) u104 104) u108 108),(R u65 Z31 65)⟩,⟨Z793,(R (R Z4782 u8 8) u72 72),Z793,Z793⟩,⟨(R u27 Z1559 27),Z6196,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2485 u104 104),(R (R (R Z7009 u44 44) u104 104) u108 108),(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3641,Z7762,(R (R Z296 u69 69) u72 72)⟩,⟨Z1022,Z5065,Z1022,Z1022⟩,⟨Z1760,(R (R Z6542 u44 44) u108 108),Z1760,Z1760⟩,⟨Z2697,Z7128,Z2697,Z2697⟩⟩,⟨⟨Z565,Z3880,Z565,Z565⟩,⟨(R u56 Z1219 56),Z5354,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u119 (R u101 Z1998 101) 119),Z6769,(R u119 (R u101 Z1998 101) 119),(R u119 (R u101 Z1998 101) 119)⟩,⟨(R u121 Z2978 121),(R (R Z7250 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z700,Z4472,Z700,Z700⟩,⟨(R u91 Z1423 91),Z5805,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2342,Z6889,Z2342,Z2342⟩,⟨(R u119 Z3245 119),Z7384,(R u119 Z3245 119),(R u119 Z3245 119)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3445,Z7643,(R u65 Z65 65)⟩,⟨Z826,(R (R Z4808 u8 8) u72 72),Z826,Z826⟩,⟨(R u91 Z1598 91),Z6272,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u54 Z2560 54),Z7041,(R u54 Z2560 54),(R u54 Z2560 54)⟩⟩,⟨⟨(R u1 Z417 1),Z3708,(R (R (R Z7802 u44 44) u104 104) u108 108),(R u1 Z417 1)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5099,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨Z1818,(R (R Z6632 u44 44) u108 108),Z1818,Z1818⟩,⟨(R (R u119 (R Z2853 u117 117) 119) u120 120),(R (R Z7153 u44 44) u108 108),(R (R u119 (R Z2853 u117 117) 119) u120 120),(R (R u119 (R Z2853 u117 117) 119) u120 120)⟩⟩,⟨⟨Z612,(R (R Z4024 u8 8) u72 72),Z612,Z612⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5463,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2139 u44 44),Z6788,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z3074,(R (R Z7277 u44 44) u108 108),Z3074,Z3074⟩⟩,⟨⟨Z716,Z4584,Z716,Z716⟩,⟨(R u85 Z1488 85),Z5990,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2374,Z6920,Z2374,Z2374⟩,⟨(R u56 Z3273 56),Z7428,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3508,Z7673,(R u65 Z127 65)⟩,⟨Z901,(R (R Z4859 u8 8) u72 72),Z901,Z901⟩,⟨Z1641,(R Z6355 u82 82),Z1641,Z1641⟩,⟨(R u119 Z2639 119),Z7064,(R u119 Z2639 119),(R u119 Z2639 119)⟩⟩,⟨⟨Z481,Z3756,Z7845,Z481⟩,⟨(R u85 Z1124 85),Z5151,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6725,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u57 Z2926 57),(R Z7188 u82 82),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z654,Z4156,Z654,Z654⟩,⟨(R Z1358 u82 82),Z5500,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R Z2169 u108 108),Z6830,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 Z3137 121),(R Z7315 u82 82),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z739,Z4724,Z739,Z739⟩,⟨Z1516,Z6040,Z1516,Z1516⟩,⟨Z2406,Z6942,Z2406,Z2406⟩,⟨Z3300,(R Z7464 u104 104),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3353,(R Z7513 u82 82),(R u1 Z10 1)⟩,⟨Z772,(R (R Z4761 u8 8) u72 72),Z772,Z772⟩,⟨Z1543,Z6122,Z1543,Z1543⟩,⟨Z2449,Z6986,Z2449,Z2449⟩⟩,⟨⟨(R Z192 u72 72),Z3603,Z7737,(R Z192 u72 72)⟩,⟨Z989,Z4947,Z989,Z989⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6505 u44 44) u108 108),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2676,(R Z7094 u82 82),Z2676,Z2676⟩⟩,⟨⟨(R u27 Z518 27),Z3860,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5199,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u101 Z1938 101),Z6752,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2949 57),Z7228,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z683,Z4348,Z683,Z683⟩,⟨(R u27 Z1395 27),Z5705,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2307 101),(R Z6858 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3203,(R (R Z7363 u44 44) u108 108),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3412,(R (R (R Z7546 u44 44) u82 82) u108 108),(R u1 Z36 1)⟩,⟨(R Z802 u8 8),(R (R Z4787 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1570 27),Z6212,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2499 57),(R Z7015 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨Z317,Z3651,(R Z7771 u104 104),Z317⟩,⟨Z1034,Z5071,Z1034,Z1034⟩,⟨Z1765,(R Z6570 u104 104),Z1765,Z1765⟩,⟨(R u54 (R u37 Z2708 37) 54),Z7132,(R u54 (R u37 Z2708 37) 54),(R u54 (R u37 Z2708 37) 54)⟩⟩,⟨⟨Z579,(R (R Z3976 u8 8) u72 72),Z579,Z579⟩,⟨Z1232,Z5379,Z1232,Z1232⟩,⟨(R (R Z2033 u8 8) u38 38),Z6773,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2982 121),(R Z7257 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z704,Z4508,Z704,Z704⟩,⟨(R u91 Z1427 91),Z5854,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2351 u38 38),Z6897,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u119 Z3252 119),(R Z7400 u82 82),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨Z88,Z3463,Z7648,Z88⟩,⟨Z830,(R (R Z4815 u8 8) u72 72),Z830,Z830⟩,⟨Z1620,Z6307,Z1620,Z1620⟩,⟨(R (R Z2590 u82 82) u118 118),(R (R Z7046 u44 44) u108 108),(R (R Z2590 u82 82) u118 118),(R (R Z2590 u82 82) u118 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3719,(R Z7808 u104 104),(R u65 Z437 65)⟩,⟨Z1095,Z5115,Z1095,Z1095⟩,⟨Z1824,Z6676,Z1824,Z1824⟩,⟨(R (R u119 Z2857 119) u120 120),Z7163,(R (R u119 Z2857 119) u120 120),(R (R u119 Z2857 119) u120 120)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4044 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1307,Z5475,Z1307,Z1307⟩,⟨Z2148,(R Z6796 u82 82),Z2148,Z2148⟩,⟨Z3096,Z7296,Z3096,Z3096⟩⟩,⟨⟨Z720,Z4616,Z720,Z720⟩,⟨Z1501,Z5996,Z1501,Z1501⟩,⟨Z2379,(R (R Z6925 u44 44) u108 108),Z2379,Z2379⟩,⟨Z3277,Z7438,Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z141,Z3539,(R (R Z7690 u44 44) u108 108),Z141⟩,⟨Z908,(R (R Z4866 u8 8) u72 72),Z908,Z908⟩,⟨Z1647,(R (R Z6372 u82 82) u104 104),Z1647,Z1647⟩,⟨Z2649,Z7072,Z2649,Z2649⟩⟩,⟨⟨Z488,Z3762,Z488,Z488⟩,⟨Z1148,Z5162,Z1148,Z1148⟩,⟨(R (R Z1869 u104 104) u108 108),Z6731,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u121 Z2932 121),(R Z7194 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4180,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1378 91),Z5530,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2193 u44 44),Z6835,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z3150 121),Z7334,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z747,(R (R Z4734 u8 8) u72 72),Z747,Z747⟩,⟨Z1525,Z6062,Z1525,Z1525⟩,⟨Z2415,(R (R Z6951 u82 82) u104 104),Z2415,Z2415⟩,⟨Z3309,(R (R Z7470 u44 44) u108 108),Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3375,(R (R Z7523 u82 82) u104 104),(R u1 Z18 1)⟩,⟨Z776,(R (R Z4767 u8 8) u72 72),Z776,Z776⟩,⟨Z1547,(R (R Z6141 u44 44) u108 108),Z1547,Z1547⟩,⟨(R Z2458 u44 44),Z6997,(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3616,(R Z7744 u104 104),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1002,Z4963,Z1002,Z1002⟩,⟨Z1712,Z6510,Z1712,Z1712⟩,⟨Z2683,(R (R Z7111 u44 44) u108 108),Z2683,Z2683⟩⟩,⟨⟨(R u91 Z544 91),Z3864,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1201,Z5214,Z1201,Z1201⟩,⟨(R u37 Z1960 37),(R Z6756 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2953 57),Z7233,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z687,Z4416,Z687,Z687⟩,⟨(R u27 Z1399 27),Z5755,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2316 101),(R (R Z6864 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3209 u118 118),(R Z7372 u104 104),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3420,(R Z7556 u82 82),(R u1 Z40 1)⟩,⟨Z809,(R (R Z4793 u8 8) u72 72),Z809,Z809⟩,⟨(R u91 Z1584 91),Z6253,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2537 u117 117),(R (R Z7021 u44 44) u108 108),(R Z2537 u117 117),(R Z2537 u117 117)⟩⟩,⟨⟨(R Z324 u8 8),Z3666,(R (R Z7778 u44 44) u108 108),(R Z324 u8 8)⟩,⟨(R Z1038 u82 82),Z5082,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1788,Z6582,Z1788,Z1788⟩,⟨(R u54 Z2758 54),Z7139,(R u54 Z2758 54),(R u54 Z2758 54)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z3992 u8 8) u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5417,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u121 Z2096 121),(R Z6779 u82 82),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z708,Z4524,Z708,Z708⟩,⟨Z1447,Z5955,Z1447,Z1447⟩,⟨Z2361,Z6906,Z2361,Z2361⟩,⟨Z3265,(R (R (R Z7404 u44 44) u82 82) u108 108),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3475,(R (R (R Z7660 u44 44) u104 104) u108 108),(R u1 Z100 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z4840 u8 8) u72 72),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1628,(R Z6317 u104 104),Z1628,Z1628⟩,⟨Z2594,(R Z7054 u82 82),Z2594,Z2594⟩⟩,⟨⟨Z455,Z3742,(R (R Z7819 u44 44) u108 108),Z455⟩,⟨Z1109,Z5129,Z1109,Z1109⟩,⟨Z1831,Z6713,Z1831,Z1831⟩,⟨(R u56 (R u54 Z2872 54) 56),Z7176,(R u56 (R u54 Z2872 54) 56),(R u56 (R u54 Z2872 54) 56)⟩⟩,⟨⟨Z630,Z4080,Z630,Z630⟩,⟨Z1330,Z5481,Z1330,Z1330⟩,⟨Z2161,Z6819,Z2161,Z2161⟩,⟨(R Z3102 u108 108),Z7301,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z724,Z4668,Z724,Z724⟩,⟨Z1506,(R (R Z6004 u44 44) u108 108),Z1506,Z1506⟩,⟨Z2383,Z6934,Z2383,Z2383⟩,⟨(R u56 Z3281 56),Z7448,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3564,(R (R Z7698 u44 44) u108 108),(R Z164 u8 8)⟩,⟨(R u27 Z945 27),(R (R Z4874 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1651,(R Z6380 u82 82),Z1651,Z1651⟩,⟨(R u56 Z2654 56),Z7077,(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨Z499,Z3787,Z499,Z499⟩,⟨(R u85 Z1175 85),Z5172,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1881 37),Z6736,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2936 121),Z7198,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z671,Z4204,Z671,Z671⟩,⟨(R u91 Z1382 91),Z5611,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2217 u108 108),Z6842,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u54 Z3172 54),Z7338,(R u54 Z3172 54),(R u54 Z3172 54)⟩⟩,⟨⟨Z754,(R (R Z4742 u8 8) u72 72),Z754,Z754⟩,⟨Z1529,Z6067,Z1529,Z1529⟩,⟨Z2430,(R Z6955 u82 82),Z2430,Z2430⟩,⟨(R Z3314 u120 120),Z7478,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,(R (R Z7531 u82 82) u104 104),(R u65 Z23 65)⟩,⟨Z784,(R (R Z4776 u8 8) u72 72),Z784,Z784⟩,⟨Z1552,Z6172,Z1552,Z1552⟩,⟨Z2471,Z7003,Z2471,Z2471⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3633,(R (R Z7753 u44 44) u108 108),(R (R Z271 u8 8) u38 38)⟩,⟨Z1008,Z5061,Z1008,Z1008⟩,⟨(R Z1735 u38 38),Z6533,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2693,Z7119,Z2693,Z2693⟩⟩,⟨⟨(R u91 Z554 91),Z3874,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u56 Z1208 56),Z5221,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u37 Z1973 37),Z6760,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2974 121),Z7242,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z691,Z4448,Z691,Z691⟩,⟨(R u27 Z1403 27),Z5780,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2329,Z6870,Z2329,Z2329⟩,⟨Z3234,(R (R Z7378 u44 44) u108 108),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3437,Z7633,(R u1 Z44 1)⟩,⟨Z819,(R (R Z4803 u8 8) u72 72),Z819,Z819⟩,⟨(R u91 Z1591 91),Z6258,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u54 Z2554 54),Z7030,(R u54 Z2554 54),(R u54 Z2554 54)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3691,Z7793,(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 Z1070 85),Z5090,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1813,(R (R (R Z6604 u44 44) u104 104) u108 108),Z1813,Z1813⟩,⟨(R u54 Z2771 54),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨Z602,(R (R Z4008 u8 8) u72 72),Z602,Z602⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5452,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2122,Z6784,Z2122,Z2122⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7271 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z712,Z4544,Z712,Z712⟩,⟨(R u85 Z1475 85),Z5966,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2368,Z6911,Z2368,Z2368⟩,⟨(R u56 Z3269 56),(R Z7410 u82 82),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3489,(R (R Z7667 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z887,(R (R Z4847 u8 8) u72 72),Z887,Z887⟩,⟨Z1634,(R (R Z6324 u44 44) u108 108),Z1634,Z1634⟩,⟨(R u119 Z2626 119),Z7059,(R u119 Z2626 119),(R u119 Z2626 119)⟩⟩,⟨⟨Z472,Z3747,(R (R Z7829 u44 44) u108 108),Z472⟩,⟨(R u54 Z1113 54),Z5135,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1847,Z6720,Z1847,Z1847⟩,⟨(R u57 Z2915 57),(R Z7180 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z643,Z4116,Z643,Z643⟩,⟨(R Z1354 u82 82),Z5493,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R Z2165 u108 108),Z6823,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u57 Z3112 57),(R Z7311 u82 82),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z732,Z4688,Z732,Z732⟩,⟨Z1511,Z6014,Z1511,Z1511⟩,⟨Z2392,(R Z6938 u104 104),Z2392,Z2392⟩,⟨Z3291,(R (R Z7454 u44 44) u108 108),Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z176,Z3572,(R (R Z7713 u44 44) u108 108),Z176⟩,⟨(R u91 Z970 91),(R (R Z4883 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1655,(R Z6462 u104 104),Z1655,Z1655⟩,⟨(R u56 Z2659 56),(R Z7084 u82 82),(R u56 Z2659 56),(R u56 Z2659 56)⟩⟩,⟨⟨Z506,Z3811,Z506,Z506⟩,⟨Z1180,Z5178,Z1180,Z1180⟩,⟨(R u101 Z1889 101),(R Z6740 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2941 121),(R Z7205 u82 82),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z675,Z4272,Z675,Z675⟩,⟨(R u91 Z1387 91),Z5670,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2222,(R Z6848 u104 104),Z2222,Z2222⟩,⟨(R u54 Z3178 54),Z7347,(R u54 Z3178 54),(R u54 Z3178 54)⟩⟩,⟨⟨Z759,(R (R Z4751 u8 8) u72 72),Z759,Z759⟩,⟨Z1535,(R (R Z6076 u44 44) u108 108),Z1535,Z1535⟩,⟨Z2434,(R Z6974 u104 104),Z2434,Z2434⟩,⟨Z3319,(R Z7501 u82 82),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3341,(R Z7506 u82 82),(R u1 Z5 1)⟩,⟨Z768,(R (R Z4756 u8 8) u72 72),Z768,Z768⟩,⟨Z1540,(R Z6114 u82 82),Z1540,Z1540⟩,⟨Z2443,Z6982,Z2443,Z2443⟩⟩,⟨⟨(R Z189 u72 72),Z3589,(R (R Z7734 u44 44) u108 108),(R Z189 u72 72)⟩,⟨(R u91 Z980 91),(R (R Z4892 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6473,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u56 Z2665 56),(R Z7089 u82 82),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨Z511,Z3854,Z511,Z511⟩,⟨(R u85 Z1186 85),Z5190,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1898 101),Z6748,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2946,(R Z7210 u82 82),Z2946,Z2946⟩⟩,⟨⟨Z680,Z4320,Z680,Z680⟩,⟨(R u91 Z1392 91),Z5678,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2285 37),Z6855,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3196,Z7357,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3390,(R (R Z7540 u82 82) u104 104),(R u65 Z32 65)⟩,⟨Z796,(R (R Z4783 u8 8) u72 72),Z796,Z796⟩,⟨(R u27 Z1560 27),Z6198,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7010 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3642,Z7765,(R (R Z297 u69 69) u72 72)⟩,⟨Z1025,Z5066,Z1025,Z1025⟩,⟨Z1761,(R (R Z6544 u44 44) u108 108),Z1761,Z1761⟩,⟨(R Z2698 u120 120),(R Z7129 u104 104),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z567,Z3881,Z567,Z567⟩,⟨(R Z1222 u8 8),Z5361,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1999 101),Z6770,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2979 121),Z7251,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z701,Z4480,Z701,Z701⟩,⟨(R u91 Z1424 91),Z5816,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2345,Z6892,Z2345,Z2345⟩,⟨(R u119 Z3246 119),Z7388,(R u119 Z3246 119),(R u119 Z3246 119)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3446,(R (R Z7645 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R Z827 u72 72),(R (R Z4810 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1603,Z6276,Z1603,Z1603⟩,⟨Z2570,Z7043,Z2570,Z2570⟩⟩,⟨⟨(R u1 Z424 1),Z3715,(R Z7803 u104 104),(R u1 Z424 1)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5100,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨Z1819,(R (R Z6636 u44 44) u108 108),Z1819,Z1819⟩,⟨(R (R u119 (R Z2854 u117 117) 119) u120 120),(R (R Z7154 u44 44) u108 108),(R (R u119 (R Z2854 u117 117) 119) u120 120),(R (R u119 (R Z2854 u117 117) 119) u120 120)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4028 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5467,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2140 u44 44),Z6789,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R Z3075 u44 44),Z7278,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z717,Z4592,Z717,Z717⟩,⟨(R u85 Z1493 85),Z5992,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2376,Z6921,Z2376,Z2376⟩,⟨Z3274,Z7429,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3512,Z7674,(R u65 Z129 65)⟩,⟨Z904,(R (R Z4861 u8 8) u72 72),Z904,Z904⟩,⟨Z1642,(R Z6362 u82 82),Z1642,Z1642⟩,⟨Z2644,(R Z7068 u82 82),Z2644,Z2644⟩⟩,⟨⟨Z482,Z3757,Z482,Z482⟩,⟨(R u85 Z1129 85),Z5152,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6726,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u57 Z2929 57),Z7191,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z656,Z4160,Z656,Z656⟩,⟨(R u27 Z1363 27),Z5506,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2170,(R (R Z6832 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u121 Z3138 121),(R Z7316 u82 82),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z740,Z4728,Z740,Z740⟩,⟨Z1518,Z6044,Z1518,Z1518⟩,⟨Z2407,(R Z6948 u82 82),Z2407,Z2407⟩,⟨Z3302,(R Z7467 u104 104),Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3359,(R (R (R Z7515 u44 44) u82 82) u108 108),(R u1 Z11 1)⟩,⟨Z773,(R (R Z4762 u8 8) u72 72),Z773,Z773⟩,⟨Z1544,Z6126,Z1544,Z1544⟩,⟨Z2450,Z6988,Z2450,Z2450⟩⟩,⟨⟨(R Z193 u72 72),Z3613,Z7740,(R Z193 u72 72)⟩,⟨Z992,Z4949,Z992,Z992⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6506 u44 44) u108 108),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2677,Z7107,Z2677,Z2677⟩⟩,⟨⟨(R u27 Z522 27),Z3861,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5202,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u101 Z1940 101),Z6753,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2950 57),Z7229,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z684,Z4360,Z684,Z684⟩,⟨(R u27 Z1396 27),Z5707,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2310 101),(R Z6859 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3205 u118 118),Z7366,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3413,(R (R (R Z7547 u44 44) u82 82) u108 108),(R u1 Z37 1)⟩,⟨(R Z803 u8 8),(R (R Z4788 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1571 27),Z6246,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2516 121),(R (R Z7016 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z321 u8 8),Z3654,(R Z7772 u104 104),(R Z321 u8 8)⟩,⟨Z1035,Z5072,Z1035,Z1035⟩,⟨Z1773,(R Z6572 u104 104),Z1773,Z1773⟩,⟨(R u56 (R u54 Z2754 54) 56),Z7133,(R u56 (R u54 Z2754 54) 56),(R u56 (R u54 Z2754 54) 56)⟩⟩,⟨⟨Z582,(R (R Z3980 u8 8) u72 72),Z582,Z582⟩,⟨Z1238,Z5403,Z1238,Z1238⟩,⟨(R u57 Z2067 57),Z6774,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2998,(R (R Z7258 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨Z705,Z4512,Z705,Z705⟩,⟨(R u91 Z1428 91),Z5868,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2353 u38 38),Z6901,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u119 Z3257 119),(R Z7401 u82 82),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3469,(R (R Z7653 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R u1 Z833 1),(R (R Z4820 u8 8) u72 72),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1621,Z6308,Z1621,Z1621⟩,⟨(R Z2591 u82 82),Z7047,(R Z2591 u82 82),(R Z2591 u82 82)⟩⟩,⟨⟨(R u65 Z441 65),Z3721,(R Z7811 u104 104),(R u65 Z441 65)⟩,⟨Z1106,Z5116,Z1106,Z1106⟩,⟨Z1825,Z6688,Z1825,Z1825⟩,⟨(R u119 (R Z2858 u117 117) 119),Z7169,(R u119 (R Z2858 u117 117) 119),(R u119 (R Z2858 u117 117) 119)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4048 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1318,Z5478,Z1318,Z1318⟩,⟨Z2150,(R (R Z6798 u82 82) u104 104),Z2150,Z2150⟩,⟨(R Z3099 u108 108),Z7298,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z721,Z4644,Z721,Z721⟩,⟨Z1502,(R Z5998 u104 104),Z1502,Z1502⟩,⟨Z2380,Z6926,Z2380,Z2380⟩,⟨(R u56 Z3278 56),Z7440,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨Z161,Z3543,Z7691,Z161⟩,⟨Z909,(R (R Z4869 u8 8) u72 72),Z909,Z909⟩,⟨Z1648,(R (R (R Z6373 u44 44) u82 82) u108 108),Z1648,Z1648⟩,⟨Z2651,(R Z7074 u104 104),Z2651,Z2651⟩⟩,⟨⟨Z489,Z3763,Z489,Z489⟩,⟨Z1154,Z5163,Z1154,Z1154⟩,⟨(R (R Z1870 u104 104) u108 108),Z6732,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u121 Z2933 121),(R (R Z7195 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4184,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1379 91),Z5545,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2194 u44 44),Z6839,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R Z3155 u117 117),(R Z7335 u104 104),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z751,(R (R Z4736 u8 8) u72 72),Z751,Z751⟩,⟨Z1526,Z6064,Z1526,Z1526⟩,⟨Z2418,(R (R (R Z6952 u44 44) u82 82) u108 108),Z2418,Z2418⟩,⟨(R Z3311 u120 120),(R (R Z7473 u44 44) u108 108),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3376,(R (R (R Z7524 u44 44) u82 82) u108 108),(R u65 Z19 65)⟩,⟨Z777,(R (R Z4768 u8 8) u72 72),Z777,Z777⟩,⟨Z1549,(R (R Z6142 u44 44) u108 108),Z1549,Z1549⟩,⟨(R Z2461 u44 44),Z7000,(R Z2461 u44 44),(R Z2461 u44 44)⟩⟩,⟨⟨Z247,Z3619,(R (R Z7748 u44 44) u108 108),Z247⟩,⟨Z1003,Z4964,Z1003,Z1003⟩,⟨Z1726,Z6512,Z1726,Z1726⟩,⟨Z2687,Z7112,Z2687,Z2687⟩⟩,⟨⟨(R u91 Z546 91),Z3866,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1202,Z5215,Z1202,Z1202⟩,⟨(R u37 Z1962 37),(R (R Z6757 u44 44) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2954 57),Z7234,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z688,Z4428,Z688,Z688⟩,⟨(R u27 Z1400 27),Z5759,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2317 101),(R (R Z6865 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3210 u118 118),(R Z7373 u104 104),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3432,(R Z7557 u82 82),(R u1 Z41 1)⟩,⟨Z813,(R (R Z4800 u8 8) u72 72),Z813,Z813⟩,⟨(R u91 Z1585 91),Z6254,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2541,Z7022,Z2541,Z2541⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3670,(R (R Z7781 u44 44) u108 108),(R (R Z347 u69 69) u72 72)⟩,⟨(R Z1039 u82 82),Z5083,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1791,(R (R (R Z6601 u44 44) u104 104) u108 108),Z1791,Z1791⟩,⟨(R u56 (R u54 Z2764 54) 56),Z7140,(R u56 (R u54 Z2764 54) 56),(R u56 (R u54 Z2764 54) 56)⟩⟩,⟨⟨Z592,(R (R Z3996 u8 8) u72 72),Z592,Z592⟩,⟨(R (R Z1251 u72 72) u120 120),Z5437,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u121 Z2106 121),Z6781,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7266 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z709,Z4528,Z709,Z709⟩,⟨(R Z1469 u21 21),Z5958,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2362,Z6907,Z2362,Z2362⟩,⟨(R u56 Z3266 56),(R Z7405 u82 82),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3479,(R Z7661 u104 104),(R u1 Z101 1)⟩,⟨(R u65 Z872 65),(R (R Z4842 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1630,(R Z6318 u104 104),Z1630,Z1630⟩,⟨(R Z2616 u55 55),Z7056,(R Z2616 u55 55),(R Z2616 u55 55)⟩⟩,⟨⟨Z459,Z3743,(R (R Z7822 u44 44) u108 108),Z459⟩,⟨(R u54 Z1110 54),Z5130,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨Z1834,Z6716,Z1834,Z1834⟩,⟨(R u56 (R u54 Z2873 54) 56),Z7177,(R u56 (R u54 Z2873 54) 56),(R u56 (R u54 Z2873 54) 56)⟩⟩,⟨⟨Z639,Z4088,Z639,Z639⟩,⟨Z1331,Z5487,Z1331,Z1331⟩,⟨Z2162,Z6820,Z2162,Z2162⟩,⟨(R Z3103 u108 108),Z7303,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z726,Z4672,Z726,Z726⟩,⟨Z1507,Z6008,Z1507,Z1507⟩,⟨Z2386,Z6935,Z2386,Z2386⟩,⟨(R u56 Z3282 56),Z7449,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3568,Z7701,(R Z166 u8 8)⟩,⟨(R u27 Z954 27),(R (R Z4875 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1652,Z6454,Z1652,Z1652⟩,⟨Z2655,Z7078,Z2655,Z2655⟩⟩,⟨⟨Z500,Z3789,Z500,Z500⟩,⟨(R u85 Z1176 85),Z5175,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1885 37),Z6737,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2937 121),Z7201,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z672,Z4220,Z672,Z672⟩,⟨(R u91 Z1383 91),Z5623,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2219 u108 108),Z6843,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u54 Z3173 54),Z7339,(R u54 Z3173 54),(R u54 Z3173 54)⟩⟩,⟨⟨Z755,(R (R Z4744 u8 8) u72 72),Z755,Z755⟩,⟨Z1530,(R (R Z6073 u44 44) u108 108),Z1530,Z1530⟩,⟨Z2431,Z6971,Z2431,Z2431⟩,⟨(R Z3315 u120 120),Z7479,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3384,(R (R (R Z7532 u44 44) u82 82) u108 108),(R u65 Z25 65)⟩,⟨Z787,(R (R Z4777 u8 8) u72 72),Z787,Z787⟩,⟨Z1553,Z6185,Z1553,Z1553⟩,⟨Z2477,Z7004,Z2477,Z2477⟩⟩,⟨⟨(R Z272 u38 38),Z3635,Z7755,(R Z272 u38 38)⟩,⟨Z1011,Z5062,Z1011,Z1011⟩,⟨(R Z1737 u38 38),Z6535,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2694 u120 120),(R (R Z7121 u44 44) u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u91 Z555 91),Z3875,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u56 Z1210 56),Z5282,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 Z1995 101),Z6763,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2975 121),Z7244,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z694,Z4460,Z694,Z694⟩,⟨(R u27 Z1404 27),Z5788,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2330,Z6874,Z2330,Z2330⟩,⟨(R Z3236 u55 55),(R (R Z7379 u44 44) u108 108),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3439,Z7634,(R u1 Z45 1)⟩,⟨Z822,(R (R Z4804 u8 8) u72 72),Z822,Z822⟩,⟨(R u91 Z1592 91),(R Z6262 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2557,Z7033,Z2557,Z2557⟩⟩,⟨⟨(R Z352 u69 69),Z3692,(R (R (R Z7797 u44 44) u104 104) u108 108),(R Z352 u69 69)⟩,⟨(R u85 Z1073 85),Z5093,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1814,(R Z6606 u104 104),Z1814,Z1814⟩,⟨(R u54 (R Z2778 u38 38) 54),(R Z7146 u104 104),(R u54 (R Z2778 u38 38) 54),(R u54 (R Z2778 u38 38) 54)⟩⟩,⟨⟨Z603,(R (R Z4012 u8 8) u72 72),Z603,Z603⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5458,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2134,(R Z6785 u104 104),Z2134,Z2134⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7272 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z713,Z4548,Z713,Z713⟩,⟨(R u85 Z1481 85),Z5967,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2369,Z6913,Z2369,Z2369⟩,⟨Z3270,Z7424,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3491,(R (R Z7668 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z894,(R (R Z4852 u8 8) u72 72),Z894,Z894⟩,⟨Z1635,Z6328,Z1635,Z1635⟩,⟨(R u119 Z2627 119),(R Z7060 u104 104),(R u119 Z2627 119),(R u119 Z2627 119)⟩⟩,⟨⟨Z475,Z3749,Z7833,Z475⟩,⟨(R u54 Z1114 54),Z5136,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1848,Z6722,Z1848,Z1848⟩,⟨(R u57 Z2917 57),(R (R Z7181 u44 44) u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z644,Z4124,Z644,Z644⟩,⟨(R Z1355 u82 82),Z5494,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R Z2166 u108 108),Z6824,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z3118 57),(R (R Z7312 u82 82) u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z733,Z4692,Z733,Z733⟩,⟨Z1512,Z6015,Z1512,Z1512⟩,⟨Z2401,(R (R Z6939 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3293,(R (R (R Z7461 u44 44) u104 104) u108 108),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z181,Z3574,(R (R Z7714 u44 44) u108 108),Z181⟩,⟨(R u91 Z971 91),(R (R Z4884 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1656,(R Z6463 u104 104),Z1656,Z1656⟩,⟨(R u56 Z2660 56),(R Z7085 u82 82),(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨Z507,Z3816,Z507,Z507⟩,⟨(R u119 Z1181 119),Z5180,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u101 Z1890 101),(R (R Z6741 u44 44) u108 108),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2942 121),(R Z7206 u82 82),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z676,Z4288,Z676,Z676⟩,⟨(R u91 Z1388 91),Z5672,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2276,(R (R Z6849 u44 44) u108 108),Z2276,Z2276⟩,⟨Z3181,Z7349,Z3181,Z3181⟩⟩,⟨⟨Z760,(R (R Z4752 u8 8) u72 72),Z760,Z760⟩,⟨Z1536,Z6080,Z1536,Z1536⟩,⟨Z2435,(R (R Z6975 u44 44) u108 108),Z2435,Z2435⟩,⟨Z3321,(R Z7502 u82 82),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3351,(R Z7507 u82 82),(R u1 Z6 1)⟩,⟨Z770,(R (R Z4758 u8 8) u72 72),Z770,Z770⟩,⟨Z1541,(R Z6115 u82 82),Z1541,Z1541⟩,⟨Z2444,Z6983,Z2444,Z2444⟩⟩,⟨⟨(R Z190 u72 72),Z3593,Z7735,(R Z190 u72 72)⟩,⟨(R u91 Z982 91),Z4908,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6474,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u56 Z2666 56),(R Z7090 u82 82),(R u56 Z2666 56),(R u56 Z2666 56)⟩⟩,⟨⟨Z512,Z3858,Z512,Z512⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5191,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),Z6749,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,⟨(R u57 Z2947 57),(R Z7211 u82 82),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z681,Z4324,Z681,Z681⟩,⟨(R u91 Z1393 91),Z5685,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2291 37),(R (R (R Z6856 u44 44) u104 104) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3197,Z7358,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3401,(R (R Z7541 u82 82) u104 104),(R u65 Z33 65)⟩,⟨(R Z799 u8 8),(R (R Z4784 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1565 27),(R Z6202 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7011 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨(R Z298 u69 69),Z3644,(R (R (R Z7769 u44 44) u104 104) u108 108),(R Z298 u69 69)⟩,⟨Z1032,Z5067,Z1032,Z1032⟩,⟨Z1762,Z6554,Z1762,Z1762⟩,⟨(R Z2699 u120 120),(R (R Z7130 u44 44) u108 108),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z570,Z3883,Z570,Z570⟩,⟨Z1228,Z5376,Z1228,Z1228⟩,⟨(R u119 (R u101 Z2000 101) 119),(R Z6771 u104 104),(R u119 (R u101 Z2000 101) 119),(R u119 (R u101 Z2000 101) 119)⟩,⟨(R u121 Z2980 121),Z7252,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z702,Z4488,Z702,Z702⟩,⟨(R u91 Z1425 91),Z5837,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2348,(R (R Z6894 u44 44) u108 108),Z2348,Z2348⟩,⟨Z3247,Z7394,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3449,Z7646,(R u65 Z68 65)⟩,⟨(R Z828 u72 72),(R (R Z4811 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1606,Z6280,Z1606,Z1606⟩,⟨Z2581,Z7044,Z2581,Z2581⟩⟩,⟨⟨Z429,Z3716,(R Z7804 u104 104),Z429⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5101,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨Z1821,(R (R Z6640 u44 44) u108 108),Z1821,Z1821⟩,⟨(R (R u119 (R Z2855 u117 117) 119) u120 120),(R (R Z7157 u44 44) u108 108),(R (R u119 (R Z2855 u117 117) 119) u120 120),(R (R u119 (R Z2855 u117 117) 119) u120 120)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4032 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5470,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2141 u44 44),(R Z6794 u82 82),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R Z3076 u44 44),Z7279,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z718,Z4596,Z718,Z718⟩,⟨Z1496,Z5993,Z1496,Z1496⟩,⟨Z2377,Z6922,Z2377,Z2377⟩,⟨(R u56 Z3275 56),Z7434,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3514,Z7678,(R u65 Z130 65)⟩,⟨Z905,(R (R Z4862 u8 8) u72 72),Z905,Z905⟩,⟨Z1643,(R Z6366 u82 82),Z1643,Z1643⟩,⟨Z2647,Z7070,Z2647,Z2647⟩⟩,⟨⟨Z484,Z3758,Z484,Z484⟩,⟨Z1135,Z5154,Z1135,Z1135⟩,⟨(R Z1867 u104 104),Z6727,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u121 Z2930 121),Z7192,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z660,Z4164,Z660,Z660⟩,⟨(R u27 Z1371 27),Z5507,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2181,Z6833,Z2181,Z2181⟩,⟨(R u121 Z3143 121),(R Z7319 u82 82),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z742,Z4732,Z742,Z742⟩,⟨Z1521,(R Z6048 u82 82),Z1521,Z1521⟩,⟨Z2408,(R Z6949 u82 82),Z2408,Z2408⟩,⟨Z3303,(R (R Z7468 u44 44) u108 108),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3372,(R Z7516 u82 82),(R u1 Z15 1)⟩,⟨Z774,(R (R Z4765 u8 8) u72 72),Z774,Z774⟩,⟨Z1545,(R Z6138 u104 104),Z1545,Z1545⟩,⟨Z2451,(R (R Z6994 u44 44) u108 108),Z2451,Z2451⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3614,(R (R (R Z7741 u44 44) u104 104) u108 108),(R u37 (R u1 Z201 1) 37)⟩,⟨Z995,Z4953,Z995,Z995⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6507 u44 44) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2681,Z7108,Z2681,Z2681⟩⟩,⟨⟨(R u27 Z531 27),Z3862,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u119 Z1193 119),Z5209,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R Z1957 u104 104) u118 118),Z6754,(R (R Z1957 u104 104) u118 118),(R (R Z1957 u104 104) u118 118)⟩,⟨(R u57 Z2951 57),(R Z7230 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z685,Z4364,Z685,Z685⟩,⟨(R u27 Z1397 27),Z5711,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2311 101),(R Z6862 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3206 u118 118),(R (R (R Z7370 u44 44) u104 104) u108 108),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3415,(R (R (R Z7548 u44 44) u82 82) u108 108),(R u1 Z38 1)⟩,⟨Z804,(R (R Z4789 u8 8) u72 72),Z804,Z804⟩,⟨(R u27 Z1572 27),Z6250,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2523 121),(R (R Z7017 u44 44) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z322 u8 8),Z3661,(R (R Z7776 u44 44) u108 108),(R Z322 u8 8)⟩,⟨(R Z1036 u82 82),Z5073,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1786,(R (R Z6575 u44 44) u108 108),Z1786,Z1786⟩,⟨(R u56 (R u54 Z2755 54) 56),(R Z7137 u104 104),(R u56 (R u54 Z2755 54) 56),(R u56 (R u54 Z2755 54) 56)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z3984 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1248 u72 72),Z5405,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u57 Z2074 57),Z6775,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7261,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z706,Z4516,Z706,Z706⟩,⟨(R u91 Z1429 91),Z5953,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2354 u38 38),Z6902,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3260,(R Z7402 u82 82),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3470,Z7654,(R u1 Z92 1)⟩,⟨(R u1 Z840 1),(R (R Z4831 u8 8) u72 72),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1622,Z6309,Z1622,Z1622⟩,⟨(R (R Z2592 u82 82) u118 118),Z7048,(R (R Z2592 u82 82) u118 118),(R (R Z2592 u82 82) u118 118)⟩⟩,⟨⟨(R u65 Z443 65),Z3722,(R Z7814 u104 104),(R u65 Z443 65)⟩,⟨Z1107,Z5125,Z1107,Z1107⟩,⟨Z1828,Z6698,Z1828,Z1828⟩,⟨(R u56 (R u54 Z2870 54) 56),Z7173,(R u56 (R u54 Z2870 54) 56),(R u56 (R u54 Z2870 54) 56)⟩⟩,⟨⟨Z618,Z4052,Z618,Z618⟩,⟨Z1324,Z5479,Z1324,Z1324⟩,⟨Z2152,(R (R (R Z6799 u44 44) u82 82) u108 108),Z2152,Z2152⟩,⟨Z3100,(R Z7299 u104 104),Z3100,Z3100⟩⟩,⟨⟨Z722,Z4652,Z722,Z722⟩,⟨Z1503,(R Z6000 u104 104),Z1503,Z1503⟩,⟨Z2381,Z6928,Z2381,Z2381⟩,⟨(R u56 Z3279 56),(R (R Z7446 u44 44) u108 108),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3550,Z7693,(R Z162 u8 8)⟩,⟨Z936,(R (R Z4870 u8 8) u72 72),Z936,Z936⟩,⟨Z1649,(R (R (R Z6375 u44 44) u82 82) u108 108),Z1649,Z1649⟩,⟨(R u56 Z2652 56),(R (R Z7075 u44 44) u108 108),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨Z497,Z3784,Z497,Z497⟩,⟨Z1156,Z5165,Z1156,Z1156⟩,⟨(R u37 Z1879 37),Z6733,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2934 121),Z7196,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4195,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1380 91),Z5592,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2207,(R Z6840 u104 104),Z2207,Z2207⟩,⟨Z3158,(R (R Z7336 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z752,(R (R Z4738 u8 8) u72 72),Z752,Z752⟩,⟨Z1527,Z6065,Z1527,Z1527⟩,⟨Z2427,(R Z6953 u82 82),Z2427,Z2427⟩,⟨(R Z3312 u120 120),Z7474,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,(R Z7525 u82 82),(R u65 Z21 65)⟩,⟨Z778,(R (R Z4769 u8 8) u72 72),Z778,Z778⟩,⟨Z1550,(R (R Z6144 u44 44) u108 108),Z1550,Z1550⟩,⟨Z2464,(R Z7001 u104 104),Z2464,Z2464⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3620,(R (R Z7749 u44 44) u108 108),(R (R Z269 u8 8) u38 38)⟩,⟨Z1005,Z5015,Z1005,Z1005⟩,⟨(R Z1733 u38 38),Z6514,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2688,Z7113,Z2688,Z2688⟩⟩,⟨⟨(R u91 Z548 91),Z3868,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u56 Z1205 56),Z5217,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u37 Z1969 37),Z6758,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2955 57),Z7238,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z689,Z4436,Z689,Z689⟩,⟨(R u27 Z1401 27),Z5774,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2320 101),(R (R Z6868 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3211,(R Z7376 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3433,(R Z7560 u82 82),(R u1 Z42 1)⟩,⟨Z815,(R (R Z4801 u8 8) u72 72),Z815,Z815⟩,⟨(R u91 Z1586 91),Z6255,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u54 Z2547 54),Z7023,(R u54 Z2547 54),(R u54 Z2547 54)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3689,Z7783,(R (R Z348 u69 69) u72 72)⟩,⟨(R Z1041 u82 82),Z5085,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1799,(R (R (R Z6602 u44 44) u104 104) u108 108),Z1799,Z1799⟩,⟨(R u56 (R u54 Z2766 54) 56),Z7141,(R u56 (R u54 Z2766 54) 56),(R u56 (R u54 Z2766 54) 56)⟩⟩,⟨⟨Z593,(R (R Z4000 u8 8) u72 72),Z593,Z593⟩,⟨(R (R Z1252 u72 72) u120 120),Z5440,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2112,Z6782,Z2112,Z2112⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7267 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z710,Z4532,Z710,Z710⟩,⟨Z1470,Z5962,Z1470,Z1470⟩,⟨Z2365,(R Z6909 u104 104),Z2365,Z2365⟩,⟨Z3267,(R Z7406 u82 82),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3483,(R Z7662 u104 104),(R u65 Z115 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z4843 u8 8) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1631,(R Z6319 u104 104),Z1631,Z1631⟩,⟨(R u119 Z2621 119),Z7057,(R u119 Z2621 119),(R u119 Z2621 119)⟩⟩,⟨⟨Z463,Z3745,(R (R Z7823 u44 44) u108 108),Z463⟩,⟨(R u54 Z1111 54),Z5131,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z1837,(R Z6717 u82 82),Z1837,Z1837⟩,⟨(R u56 (R u54 Z2874 54) 56),Z7178,(R u56 (R u54 Z2874 54) 56),(R u56 (R u54 Z2874 54) 56)⟩⟩,⟨⟨Z640,Z4096,Z640,Z640⟩,⟨Z1345,Z5488,Z1345,Z1345⟩,⟨Z2163,(R Z6821 u104 104),Z2163,Z2163⟩,⟨Z3105,(R Z7308 u82 82),Z3105,Z3105⟩⟩,⟨⟨Z728,Z4676,Z728,Z728⟩,⟨Z1509,Z6010,Z1509,Z1509⟩,⟨Z2388,Z6936,Z2388,Z2388⟩,⟨Z3283,Z7452,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3569,(R (R (R Z7705 u44 44) u104 104) u108 108),(R Z167 u8 8)⟩,⟨(R u91 Z964 91),(R (R Z4876 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1653,Z6456,Z1653,Z1653⟩,⟨Z2656,Z7081,Z2656,Z2656⟩⟩,⟨⟨Z501,Z3791,Z501,Z501⟩,⟨(R u85 Z1177 85),Z5176,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1886 37),Z6738,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R u121 Z2939 121),(R Z7203 u82 82),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z673,Z4228,Z673,Z673⟩,⟨(R u91 Z1384 91),Z5641,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2220 u108 108),Z6844,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3174,Z7343,Z3174,Z3174⟩⟩,⟨⟨Z757,(R (R Z4745 u8 8) u72 72),Z757,Z757⟩,⟨Z1532,(R (R Z6074 u44 44) u108 108),Z1532,Z1532⟩,⟨Z2432,Z6972,Z2432,Z2432⟩,⟨(R Z3316 u120 120),Z7482,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3385,(R Z7534 u82 82),(R u65 Z26 65)⟩,⟨Z789,(R (R Z4778 u8 8) u72 72),Z789,Z789⟩,⟨(R u27 Z1554 27),Z6187,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7005,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3637,Z7758,(R (R Z294 u69 69) u72 72)⟩,⟨Z1014,Z5063,Z1014,Z1014⟩,⟨Z1758,Z6536,Z1758,Z1758⟩,⟨(R Z2695 u120 120),Z7122,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u91 Z557 91),Z3876,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u56 Z1214 56),Z5301,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u119 (R u101 Z1996 101) 119),(R Z6765 u82 82),(R u119 (R u101 Z1996 101) 119),(R u119 (R u101 Z1996 101) 119)⟩,⟨(R u121 Z2976 121),Z7248,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z698,Z4464,Z698,Z698⟩,⟨(R u91 Z1421 91),Z5796,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2339,Z6880,Z2339,Z2339⟩,⟨(R u119 Z3239 119),(R (R Z7382 u44 44) u108 108),(R u119 Z3239 119),(R u119 Z3239 119)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3441,(R (R Z7636 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R Z824 u72 72),(R (R Z4806 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1596 91),(R (R Z6268 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u54 Z2558 54),Z7037,(R u54 Z2558 54),(R u54 Z2558 54)⟩⟩,⟨⟨Z406,Z3696,(R (R (R Z7798 u44 44) u104 104) u108 108),Z406⟩,⟨(R u85 Z1079 85),Z5095,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1815,(R Z6610 u104 104),Z1815,Z1815⟩,⟨(R u119 Z2850 119),(R Z7148 u104 104),(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨Z605,(R (R Z4016 u8 8) u72 72),Z605,Z605⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5461,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2135,(R (R Z6786 u44 44) u108 108),Z2135,Z2135⟩,⟨Z3052,(R (R Z7273 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z714,Z4552,Z714,Z714⟩,⟨Z1483,Z5982,Z1483,Z1483⟩,⟨Z2370,Z6917,Z2370,Z2370⟩,⟨Z3271,(R Z7426 u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3495,(R (R Z7669 u44 44) u108 108),(R u65 Z125 65)⟩,⟨Z896,(R (R Z4853 u8 8) u72 72),Z896,Z896⟩,⟨Z1636,Z6332,Z1636,Z1636⟩,⟨Z2630,(R (R Z7061 u44 44) u108 108),Z2630,Z2630⟩⟩,⟨⟨Z478,Z3750,Z7836,Z478⟩,⟨(R u54 Z1115 54),Z5137,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨Z1854,(R Z6723 u104 104),Z1854,Z1854⟩,⟨(R u57 Z2923 57),Z7182,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z645,Z4132,Z645,Z645⟩,⟨Z1356,Z5496,Z1356,Z1356⟩,⟨(R Z2167 u108 108),Z6825,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u57 Z3123 57),(R (R (R Z7313 u44 44) u82 82) u108 108),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z737,Z4700,Z737,Z737⟩,⟨Z1513,Z6030,Z1513,Z1513⟩,⟨Z2403,Z6940,Z2403,Z2403⟩,⟨Z3294,(R Z7462 u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z182,Z3575,(R (R Z7717 u44 44) u108 108),Z182⟩,⟨(R u91 Z973 91),(R (R Z4887 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1657,(R (R Z6466 u44 44) u108 108),Z1657,Z1657⟩,⟨Z2661,(R Z7086 u82 82),Z2661,Z2661⟩⟩,⟨⟨Z508,Z3823,Z508,Z508⟩,⟨Z1182,Z5181,Z1182,Z1182⟩,⟨(R u101 Z1891 101),Z6742,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2943 121),(R (R Z7207 u82 82) u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z677,Z4292,Z677,Z677⟩,⟨(R u91 Z1389 91),Z5674,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2278 37),Z6850,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3187,Z7353,Z3187,Z3187⟩⟩,⟨⟨Z761,(R (R Z4753 u8 8) u72 72),Z761,Z761⟩,⟨Z1537,Z6082,Z1537,Z1537⟩,⟨Z2437,Z6976,Z2437,Z2437⟩,⟨Z3322,(R Z7503 u82 82),Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3352,(R Z7512 u82 82),(R u1 Z9 1)⟩,⟨Z771,(R (R Z4759 u8 8) u72 72),Z771,Z771⟩,⟨Z1542,(R Z6116 u82 82),Z1542,Z1542⟩,⟨Z2445,(R (R Z6985 u44 44) u108 108),Z2445,Z2445⟩⟩,⟨⟨Z191,Z3596,Z7736,Z191⟩,⟨Z985,Z4922,Z985,Z985⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6494,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2675,(R Z7091 u82 82),Z2675,Z2675⟩⟩,⟨⟨(R u27 Z515 27),Z3859,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u85 Z1188 85),Z5192,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1936 101),(R Z6750 u82 82),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2948 57),(R Z7214 u82 82),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z682,Z4328,Z682,Z682⟩,⟨Z1394,Z5700,Z1394,Z1394⟩,⟨(R u101 Z2304 101),(R Z6857 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3200,(R Z7362 u104 104),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3403,(R (R Z7542 u82 82) u104 104),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z801 u8 8),(R (R Z4785 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1566 27),(R (R Z6208 u44 44) u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2490 57),(R Z7012 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z300,Z3645,(R Z7770 u104 104),Z300⟩,⟨Z1033,Z5070,Z1033,Z1033⟩,⟨Z1763,Z6556,Z1763,Z1763⟩,⟨(R u54 (R u37 Z2706 37) 54),Z7131,(R u54 (R u37 Z2706 37) 54),(R u54 (R u37 Z2706 37) 54)⟩⟩,⟨⟨Z576,Z3886,Z576,Z576⟩,⟨Z1229,Z5377,Z1229,Z1229⟩,⟨(R u56 Z2028 56),(R (R Z6772 u44 44) u108 108),(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u121 Z2981 121),Z7253,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z703,Z4504,Z703,Z703⟩,⟨(R u91 Z1426 91),Z5841,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2350 u38 38),Z6896,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u119 Z3251 119),(R Z7399 u82 82),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3456,Z7647,(R u65 Z70 65)⟩,⟨(R Z829 u72 72),(R (R Z4812 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1618,Z6305,Z1618,Z1618⟩,⟨(R (R Z2589 u82 82) u118 118),(R Z7045 u104 104),(R (R Z2589 u82 82) u118 118),(R (R Z2589 u82 82) u118 118)⟩⟩,⟨⟨(R u65 Z434 65),Z3718,(R Z7807 u104 104),(R u65 Z434 65)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5109,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨Z1822,Z6656,Z1822,Z1822⟩,⟨(R (R u119 (R Z2856 u117 117) 119) u120 120),Z7159,(R (R u119 (R Z2856 u117 117) 119) u120 120),(R (R u119 (R Z2856 u117 117) 119) u120 120)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4040 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5474,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2143 u44 44),(R Z6795 u82 82),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z3089,(R Z7293 u82 82),Z3089,Z3089⟩⟩,⟨⟨Z719,Z4612,Z719,Z719⟩,⟨Z1500,Z5995,Z1500,Z1500⟩,⟨Z2378,(R Z6924 u104 104),Z2378,Z2378⟩,⟨Z3276,(R (R Z7437 u44 44) u108 108),Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z139,Z3536,Z7688,Z139⟩,⟨Z906,(R (R Z4863 u8 8) u72 72),Z906,Z906⟩,⟨Z1646,(R (R Z6370 u82 82) u104 104),Z1646,Z1646⟩,⟨(R u56 Z2648 56),Z7071,(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨Z485,Z3760,Z485,Z485⟩,⟨(R (R Z1147 u82 82) u118 118),Z5159,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R Z1868 u108 108),Z6730,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u121 Z2931 121),Z7193,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4168,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1377 27),Z5508,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2188,Z6834,Z2188,Z2188⟩,⟨(R u121 Z3144 121),Z7333,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z744,(R (R Z4733 u8 8) u72 72),Z744,Z744⟩,⟨Z1524,Z6060,Z1524,Z1524⟩,⟨Z2414,(R Z6950 u82 82),Z2414,Z2414⟩,⟨Z3306,(R (R Z7469 u44 44) u108 108),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3373,(R Z7522 u82 82),(R u1 Z16 1)⟩,⟨Z775,(R (R Z4766 u8 8) u72 72),Z775,Z775⟩,⟨Z1546,(R Z6140 u104 104),Z1546,Z1546⟩,⟨Z2455,Z6995,Z2455,Z2455⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3615,(R Z7743 u104 104),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1001,Z4954,Z1001,Z1001⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6508 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2682,(R Z7110 u104 104),Z2682,Z2682⟩⟩,⟨⟨(R u91 Z541 91),Z3863,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u119 Z1194 119),Z5213,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u37 Z1959 37),Z6755,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2952 57),(R (R Z7231 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z686,Z4412,Z686,Z686⟩,⟨(R u27 Z1398 27),Z5741,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2313 101),(R (R Z6863 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3208 u118 118),(R Z7371 u104 104),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,(R (R (R Z7551 u44 44) u82 82) u108 108),(R u1 Z39 1)⟩,⟨Z806,(R (R Z4792 u8 8) u72 72),Z806,Z806⟩,⟨(R u91 Z1580 91),Z6252,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2529 121),(R (R Z7018 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z323 u8 8),Z3663,(R (R Z7777 u44 44) u108 108),(R Z323 u8 8)⟩,⟨(R Z1037 u82 82),Z5078,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1787,(R (R Z6576 u44 44) u108 108),Z1787,Z1787⟩,⟨(R u56 (R u54 Z2757 54) 56),(R (R Z7138 u44 44) u108 108),(R u56 (R u54 Z2757 54) 56),(R u56 (R u54 Z2757 54) 56)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z3988 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1249 u120 120),Z5409,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u121 Z2093 121),Z6778,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7264,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z707,Z4520,Z707,Z707⟩,⟨(R u91 Z1430 91),Z5954,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2355 u38 38),Z6905,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3264,(R (R Z7403 u82 82) u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3472,Z7656,(R u1 Z99 1)⟩,⟨(R Z852 u21 21),(R (R Z4836 u8 8) u72 72),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1626,Z6311,Z1626,Z1626⟩,⟨(R (R Z2593 u82 82) u118 118),Z7049,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨(R u65 Z450 65),Z3724,(R (R Z7818 u44 44) u108 108),(R u65 Z450 65)⟩,⟨(R u54 Z1108 54),Z5127,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1830,Z6700,Z1830,Z1830⟩,⟨(R u56 (R u54 Z2871 54) 56),(R Z7174 u82 82),(R u56 (R u54 Z2871 54) 56),(R u56 (R u54 Z2871 54) 56)⟩⟩,⟨⟨Z621,Z4072,Z621,Z621⟩,⟨Z1329,Z5480,Z1329,Z1329⟩,⟨Z2160,(R Z6801 u82 82),Z2160,Z2160⟩,⟨(R Z3101 u108 108),(R (R Z7300 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z723,Z4664,Z723,Z723⟩,⟨Z1504,(R (R Z6002 u44 44) u108 108),Z1504,Z1504⟩,⟨Z2382,(R Z6932 u82 82),Z2382,Z2382⟩,⟨Z3280,Z7447,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3563,Z7696,(R Z163 u8 8)⟩,⟨(R u27 Z941 27),(R (R Z4871 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1650,(R (R (R Z6376 u44 44) u82 82) u108 108),Z1650,Z1650⟩,⟨(R u56 Z2653 56),Z7076,(R u56 Z2653 56),(R u56 Z2653 56)⟩⟩,⟨⟨Z498,Z3786,Z498,Z498⟩,⟨(R (R Z1170 u21 21) u55 55),Z5171,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u37 Z1880 37),(R Z6734 u82 82),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2935 121),Z7197,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4196,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1381 91),Z5602,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2214,(R (R Z6841 u44 44) u108 108),Z2214,Z2214⟩,⟨(R u54 Z3166 54),Z7337,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z753,(R (R Z4741 u8 8) u72 72),Z753,Z753⟩,⟨Z1528,Z6066,Z1528,Z1528⟩,⟨Z2429,(R Z6954 u82 82),Z2429,Z2429⟩,⟨Z3313,Z7475,Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3380,(R Z7526 u82 82),(R u65 Z22 65)⟩,⟨Z781,(R (R Z4773 u8 8) u72 72),Z781,Z781⟩,⟨Z1551,Z6170,Z1551,Z1551⟩,⟨Z2465,(R (R Z7002 u44 44) u108 108),Z2465,Z2465⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3632,(R (R Z7750 u44 44) u108 108),(R (R Z270 u8 8) u38 38)⟩,⟨Z1006,Z5059,Z1006,Z1006⟩,⟨(R Z1734 u38 38),Z6520,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2689,Z7114,Z2689,Z2689⟩⟩,⟨⟨(R u91 Z550 91),Z3873,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1206,Z5219,Z1206,Z1206⟩,⟨(R u37 Z1971 37),Z6759,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2973 121),(R (R Z7241 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z690,Z4444,Z690,Z690⟩,⟨(R u27 Z1402 27),Z5776,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2322 101),Z6869,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3233 u55 55),(R (R Z7377 u44 44) u108 108),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3434,(R Z7563 u82 82),(R u1 Z43 1)⟩,⟨Z816,(R (R Z4802 u8 8) u72 72),Z816,Z816⟩,⟨(R u91 Z1590 91),Z6257,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u54 Z2553 54),Z7027,(R u54 Z2553 54),(R u54 Z2553 54)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3690,Z7787,(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 Z1069 85),Z5086,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1812,(R (R (R Z6603 u44 44) u104 104) u108 108),Z1812,Z1812⟩,⟨(R u56 (R u54 Z2768 54) 56),Z7144,(R u56 (R u54 Z2768 54) 56),(R u56 (R u54 Z2768 54) 56)⟩⟩,⟨⟨Z596,(R (R Z4004 u8 8) u72 72),Z596,Z596⟩,⟨(R (R Z1253 u72 72) u120 120),Z5445,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2117,Z6783,Z2117,Z2117⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7268 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z711,Z4536,Z711,Z711⟩,⟨(R Z1473 u21 21),Z5965,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2367,(R (R Z6910 u44 44) u108 108),Z2367,Z2367⟩,⟨Z3268,(R Z7407 u82 82),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3488,(R Z7663 u104 104),(R u65 Z116 65)⟩,⟨Z884,(R (R Z4846 u8 8) u72 72),Z884,Z884⟩,⟨Z1632,(R Z6320 u104 104),Z1632,Z1632⟩,⟨Z2624,Z7058,Z2624,Z2624⟩⟩,⟨⟨Z471,Z3746,(R (R Z7826 u44 44) u108 108),Z471⟩,⟨Z1112,Z5132,Z1112,Z1112⟩,⟨(R Z1843 u44 44),Z6719,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u56 (R u54 Z2875 54) 56),Z7179,(R u56 (R u54 Z2875 54) 56),(R u56 (R u54 Z2875 54) 56)⟩⟩,⟨⟨Z642,Z4112,Z642,Z642⟩,⟨Z1352,Z5492,Z1352,Z1352⟩,⟨(R Z2164 u108 108),(R (R Z6822 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z3106 57),(R Z7310 u82 82),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z729,Z4684,Z729,Z729⟩,⟨Z1510,Z6013,Z1510,Z1510⟩,⟨Z2389,Z6937,Z2389,Z2389⟩,⟨(R u56 Z3284 56),(R Z7453 u104 104),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨Z175,Z3570,(R (R Z7712 u44 44) u108 108),Z175⟩,⟨(R u91 Z967 91),(R (R Z4882 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1654,(R Z6461 u104 104),Z1654,Z1654⟩,⟨(R u56 Z2658 56),(R Z7083 u82 82),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨Z505,Z3792,Z505,Z505⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5177,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6739,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2940 121),(R Z7204 u82 82),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z674,Z4244,Z674,Z674⟩,⟨(R u91 Z1385 91),Z5663,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2221 u108 108),Z6847,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u54 Z3175 54),(R (R Z7346 u44 44) u108 108),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z758,(R (R Z4749 u8 8) u72 72),Z758,Z758⟩,⟨Z1533,(R (R Z6075 u44 44) u108 108),Z1533,Z1533⟩,⟨Z2433,Z6973,Z2433,Z2433⟩,⟨Z3317,Z7485,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3386,(R Z7538 u82 82),(R u65 Z27 65)⟩,⟨Z790,(R (R Z4781 u8 8) u72 72),Z790,Z790⟩,⟨(R u27 Z1558 27),Z6194,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7008,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3639,Z7759,(R (R Z295 u69 69) u72 72)⟩,⟨Z1021,Z5064,Z1021,Z1021⟩,⟨Z1759,(R Z6538 u104 104),Z1759,Z1759⟩,⟨(R Z2696 u120 120),Z7124,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z560,Z3879,Z560,Z560⟩,⟨(R u56 Z1216 56),Z5318,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u101 Z1997 101),Z6768,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2977 121),(R Z7249 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z699,Z4468,Z699,Z699⟩,⟨(R u91 Z1422 91),Z5800,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2341,(R Z6887 u82 82),Z2341,Z2341⟩,⟨Z3240,Z7383,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3443,Z7639,(R u65 Z63 65)⟩,⟨(R Z825 u72 72),(R (R Z4807 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1597 91),Z6270,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u54 Z2559 54),(R Z7039 u82 82),(R u54 Z2559 54),(R u54 Z2559 54)⟩⟩,⟨⟨(R u1 Z411 1),Z3707,(R (R (R Z7799 u44 44) u104 104) u108 108),(R u1 Z411 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5096,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1817,(R (R Z6630 u44 44) u108 108),Z1817,Z1817⟩,⟨(R u119 Z2851 119),(R (R Z7152 u44 44) u108 108),(R u119 Z2851 119),(R u119 Z2851 119)⟩⟩,⟨⟨Z608,(R (R Z4020 u8 8) u72 72),Z608,Z608⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5462,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2138 u44 44),Z6787,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R Z3073 u44 44),(R (R Z7274 u44 44) u108 108),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z715,Z4555,Z715,Z715⟩,⟨(R u85 Z1487 85),Z5986,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2371,(R Z6918 u82 82),Z2371,Z2371⟩,⟨(R u56 Z3272 56),(R (R Z7427 u44 44) u108 108),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,(R (R Z7672 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z898,(R (R Z4857 u8 8) u72 72),Z898,Z898⟩,⟨Z1640,(R Z6353 u82 82),Z1640,Z1640⟩,⟨(R u119 Z2632 119),Z7062,(R u119 Z2632 119),(R u119 Z2632 119)⟩⟩,⟨⟨Z480,Z3754,Z7839,Z480⟩,⟨(R u85 Z1123 85),Z5146,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1860,(R (R Z6724 u44 44) u108 108),Z1860,Z1860⟩,⟨(R u57 Z2924 57),Z7184,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z647,Z4140,Z647,Z647⟩,⟨(R Z1357 u82 82),Z5497,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2168,Z6829,Z2168,Z2168⟩,⟨(R u121 Z3132 121),(R Z7314 u82 82),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z738,Z4704,Z738,Z738⟩,⟨Z1515,Z6038,Z1515,Z1515⟩,⟨Z2404,Z6941,Z2404,Z2404⟩,⟨Z3297,(R Z7463 u104 104),Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z187,Z3577,Z7719,Z187⟩,⟨(R u91 Z977 91),(R (R Z4888 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1658,(R (R Z6468 u44 44) u108 108),Z1658,Z1658⟩,⟨Z2662,(R (R Z7087 u82 82) u104 104),Z2662,Z2662⟩⟩,⟨⟨Z509,Z3830,Z509,Z509⟩,⟨(R u119 Z1183 119),Z5182,(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R u101 Z1894 101),Z6743,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2944 121),(R (R (R Z7208 u44 44) u82 82) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z678,Z4304,Z678,Z678⟩,⟨(R u91 Z1390 91),Z5675,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2281 37),Z6851,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3188,(R Z7354 u104 104),Z3188,Z3188⟩⟩,⟨⟨Z764,(R (R Z4754 u8 8) u72 72),Z764,Z764⟩,⟨Z1538,Z6088,Z1538,Z1538⟩,⟨Z2438,Z6977,Z2438,Z2438⟩,⟨Z3337,(R (R Z7504 u82 82) u104 104),Z3337,Z3337⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32359 ok32359)
