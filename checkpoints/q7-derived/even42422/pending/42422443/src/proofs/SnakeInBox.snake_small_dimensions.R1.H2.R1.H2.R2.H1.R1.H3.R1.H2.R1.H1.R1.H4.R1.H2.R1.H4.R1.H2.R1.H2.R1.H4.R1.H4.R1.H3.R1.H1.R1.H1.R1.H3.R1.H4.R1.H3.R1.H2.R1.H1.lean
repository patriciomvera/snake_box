import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s34698 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926620958785) (lf 57349) (lf 57349)) (node (lf 10625756950164884652056) (lf 1135043455203901560) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12685107355) (lf 9150620990736868098106) (lf 12685107355) (lf 12685107355)) (node (lf 123710025212065) (lf 13288718350) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 9961593105863866925062) (lf 3293473) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11745435815) (lf 9297969744653746339864) (lf 11745435815) (lf 11745435815)) (node (lf 12819325103) (lf 999877188910473230) (lf 12819325103) (lf 12819325103)) (node (lf 13429734148749317144620) (lf 8707863083279293595668) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5838725143) (lf 3457383) (lf 5838725143) (lf 5838725143)) (node (lf 8707709976289488437388) (lf 9297996768450533867548) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131956429430928) (lf 13960265907) (lf 131956429430928) (lf 131956429430928)) (node (lf 1007715) (lf 13288865824) (lf 1007715) (lf 1007715))) (node (node (lf 85837127663781805736280084) (lf 837755302262030364) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 417827) (lf 9298167911833444024360) (lf 417827) (lf 417827)) (node (lf 14698569883) (lf 96766418878476) (lf 14698569883) (lf 14698569883)) (node (lf 70926889492573) (lf 13289095228) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 89070240841860) (lf 141303956250849) (lf 89070240841860) (lf 89070240841860)) (node (lf 123705863938201) (lf 9150287705672744402968) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723570860061) (lf 9150593984532266614870) (lf 68723570860061) (lf 68723570860061)) (node (lf 6778806307) (lf 6936669407425293664276) (lf 6778806307) (lf 6778806307))) (node (node (lf 114910844559503) (lf 3309873) (lf 114910844559503) (lf 114910844559503)) (node (lf 96768366002340) (lf 8855401009271242670104) (lf 96768366002340) (lf 96768366002340)) (node (lf 96718788228421268019740704) (lf 999897533499818004) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1135037413930598572) (lf 936845489851465754) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 2214797333) (lf 3391859) (lf 2214797333) (lf 2214797333)) (node (lf 131403519221903) (lf 9298275991627431346204) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916693) (lf 129756332187756) (lf 14295916693) (lf 14295916693)) (node (lf 9224480056518695862450) (lf 891809494248849444) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121508719763613) (lf 963857191340261406) (lf 121508719763613) (lf 121508719763613)) (node (lf 134702859460773) (lf 7084387488397454164012) (lf 134702859460773) (lf 134702859460773)) (node (lf 121510733455517) (lf 1062963870664851468) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224719037) (lf 999920076843630684) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 188423) (lf 3260681) (lf 188423) (lf 188423)) (node (lf 15235063971) (lf 6420223625954293252120) (lf 15235063971) (lf 15235063971)) (node (lf 139101174472891) (lf 806222408020246540) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443547813) (lf 8781370836397368541204) (lf 16443547813) (lf 16443547813))) (node (node (lf 5570256915) (lf 3522875) (lf 5570256915) (lf 5570256915)) (node (lf 128655344124066) (lf 9372080980121890029592) (lf 128655344124066) (lf 128655344124066)) (node (lf 9445602264933327044768) (lf 135802974896160) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 132507192058031) (lf 1062963871604375578) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 85232590957988797898440714) (lf 3539327) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35737416605737) (lf 8486511167091189219358) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510272597) (lf 6493920523659648335884) (lf 6510272597) (lf 6510272597)) (node (lf 16443547829) (lf 1062963872275464228) (lf 16443547829) (lf 16443547829))) (node (node (lf 52229017165839) (lf 1134999474738790440) (lf 52229017165839) (lf 52229017165839)) (node (lf 1564839) (lf 8264979110216524578862) (lf 1564839) (lf 1564839)) (node (lf 105785658228184424664186958) (lf 5682263785514463297550) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 115457138711704186634747966) (lf 1071978771064406110) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 221195) (lf 3277077) (lf 221195) (lf 221195)) (node (lf 99517413531813) (lf 8264916047727113371672) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808194401632412) (lf 1112510063635562508) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16040960235) (lf 990900779605524500) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980840616371454885892) (lf 3244381) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12684992677) (lf 9150341751067296202780) (lf 12684992677) (lf 12684992677)) (node (lf 745551) (lf 990882084149420068) (lf 745551) (lf 745551)) (node (lf 1657395039200723052) (lf 6936714450018637217824) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 15944730714125) (lf 783709907710230552) (lf 15944730714125) (lf 15944730714125)) (node (lf 97318390276241) (lf 8855247895680004816936) (lf 97318390276241) (lf 97318390276241)) (node (lf 991329) (lf 84671790792716) (lf 991329) (lf 991329)) (node (lf 140754200477880) (lf 13288996912) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 105014032031887) (lf 1135009370343440442) (lf 105014032031887) (lf 105014032031887)) (node (lf 8120639513) (lf 8486367063997741006900) (lf 8120639513) (lf 8120639513)) (node (lf 1144037465621479582) (lf 6936696425724523053070) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70927023841377) (lf 140752387571806) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 286727) (lf 141304359002361) (lf 286727) (lf 286727)) (node (lf 88521357631641) (lf 6198808653873847435288) (lf 88521357631641) (lf 88521357631641)) (node (lf 16845856923) (lf 9298167925027583557696) (lf 16845856923) (lf 16845856923)) (node (lf 141302345474257) (lf 1062963870799069198) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 96216999387271) (lf 3195173) (lf 96216999387271) (lf 96216999387271)) (node (lf 15503515811) (lf 8412553050711841521688) (lf 15503515811) (lf 15503515811)) (node (lf 17114325167) (lf 12013649934) (lf 17114325167) (lf 17114325167)) (node (lf 132507057873125) (lf 130851816718356) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 14429659287) (lf 3195245) (lf 14429659287) (lf 14429659287)) (node (lf 34637904994319) (lf 9298122869240100470812) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698586323) (lf 1622135) (lf 14698586323) (lf 14698586323)) (node (lf 2007267) (lf 13959954464) (lf 2007267) (lf 2007267))) (node (node (lf 121506840682651) (lf 1008892088102420508) (lf 121506840682651) (lf 121506840682651)) (node (lf 1466531) (lf 9150666016837537234984) (lf 1466531) (lf 1466531)) (node (lf 68725987057749) (lf 8117414146134136815628) (lf 68725987057749) (lf 68725987057749)) (node (lf 68726792364093) (lf 8707854098070271393852) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 303109) (lf 9482770506747171700960) (lf 303109) (lf 303109)) (node (lf 123705863905425) (lf 6346391613663047041048) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738221912093) (lf 9150666047623862812768) (lf 35738221912093) (lf 35738221912093)) (node (lf 15772475619) (lf 8191048004439824875540) (lf 15772475619) (lf 15772475619))) (node (node (lf 114910844690577) (lf 3424565) (lf 114910844690577) (lf 114910844690577)) (node (lf 11745468579) (lf 8855446045267516456984) (lf 11745468579) (lf 11745468579)) (node (lf 106115557171361) (lf 1153019920830693396) (lf 106115557171361) (lf 106115557171361)) (node (lf 69826572574823) (lf 8117414153830718210074) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 88520954929301) (lf 3424633) (lf 88520954929301) (lf 88520954929301)) (node (lf 16040583343) (lf 9150341752166807830558) (lf 16040583343) (lf 16040583343)) (node (lf 16443416725) (lf 16577691740) (lf 16443416725) (lf 16443416725)) (node (lf 8389566549) (lf 8707655926492527198244) (lf 8389566549) (lf 8389566549))) (node (node (lf 121508719730829) (lf 1134993977180651550) (lf 121508719730829) (lf 121508719730829)) (node (lf 9002857885867424759956) (lf 9298023798844391161900) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139103322218653) (lf 120955675049996) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664527069) (lf 1062971571138560094) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 10134610055) (lf 3260685) (lf 10134610055) (lf 10134610055)) (node (lf 29139809902627) (lf 7822176175558769311768) (lf 29139809902627) (lf 29139809902627)) (node (lf 139100906021037) (lf 806232303625043980) (lf 139100906021037) (lf 139100906021037)) (node (lf 1612353544697692198) (lf 8781388850795878055956) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (node (lf 59926672416805) (lf 7084261378811794538524) (lf 59926672416805) (lf 59926672416805)) (node (lf 15369674885) (lf 135803645984800) (lf 15369674885) (lf 15369674885)) (node (lf 140203773485231) (lf 120956614574106) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 102815008776339) (lf 92368640958504) (lf 102815008776339) (lf 102815008776339)) (node (lf 11215908654132681343016) (lf 9150620975343705309214) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 794711) (lf 8117234002149041668108) (lf 794711) (lf 794711)) (node (lf 974951) (lf 120957285662756) (lf 974951) (lf 974951))) (node (node (lf 86441664369572614550798358) (lf 864785696119324716) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2023591) (lf 8265105211006091182126) (lf 2023591) (lf 2023591)) (node (lf 123710025195735) (lf 936830095883141134) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304358887647) (lf 17181573248) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1206988891270258698) (lf 3195163) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 125905692565637) (lf 6862972505321892069400) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362592287) (lf 666610818162524174) (lf 4362592287) (lf 4362592287)) (node (lf 16040943843) (lf 1153030366191157268) (lf 16040943843) (lf 16040943843))) (node (node (lf 117110136316053) (lf 3162463) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906349229) (lf 6862963500321660567580) (lf 15906349229) (lf 15906349229)) (node (lf 876635) (lf 11006828580) (lf 876635) (lf 876635)) (node (lf 141303419363537) (lf 90170691190816) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 51129237069837) (lf 954846693550620696) (lf 51129237069837) (lf 51129237069837)) (node (lf 106114751733905) (lf 9150422822457658785832) (lf 106114751733905) (lf 106114751733905)) (node (lf 1794139) (lf 891800696545083404) (lf 1794139) (lf 1794139)) (node (lf 8255266875) (lf 13960085552) (lf 8255266875) (lf 8255266875))) (node (node (lf 122608365592719) (lf 1135012668878323776) (lf 122608365592719) (lf 122608365592719)) (node (lf 16711622837) (lf 9298167918430513791028) (lf 16711622837) (lf 16711622837)) (node (lf 6510338141) (lf 6493992582353198022670) (lf 6510338141) (lf 6510338141)) (node (lf 70927023808577) (lf 9445804952201567518828) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 548883) (lf 141304358969537) (lf 548883) (lf 548883)) (node (lf 88521357598865) (lf 6862891440528599253016) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738222026797) (lf 9298239982621621616704) (lf 35738222026797) (lf 35738222026797)) (node (lf 1153045214564942032) (lf 120955809267726) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 95667176464518) (lf 3457321) (lf 95667176464518) (lf 95667176464518)) (node (lf 1384489) (lf 8265006119719660945432) (lf 1384489) (lf 1384489)) (node (lf 35738222010401) (lf 1112519959374577678) (lf 35738222010401) (lf 35738222010401)) (node (lf 139104127639725) (lf 9445804903823055896596) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14429708439) (lf 3342701) (lf 14429708439) (lf 14429708439)) (node (lf 11142328850567662002214) (lf 9298167905236374257692) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14698569875) (lf 135805659562094) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 120957017227296) (lf 2023635) (lf 2023635))) (node (node (lf 103914386186381) (lf 1134992877669023772) (lf 103914386186381) (lf 103914386186381)) (node (lf 33538661720085) (lf 9372062974519473537064) (lf 33538661720085) (lf 33538661720085)) (node (lf 12839366271999406669852) (lf 990900779068653580) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224768237) (lf 130854501072956) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 10000375941) (lf 9482770504547611443392) (lf 10000375941) (lf 10000375941)) (node (lf 8265006124671624773784) (lf 7822131139562495524888) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 68723570810925) (lf 9372063005305799114848) (lf 68723570810925) (lf 68723570810925)) (node (lf 59930162520101) (lf 6051252713483388846100) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 7674638256168252850316) (lf 3408183) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 15772115117) (lf 8486529178191163850776) (lf 15772115117) (lf 15772115117)) (node (lf 141300197728417) (lf 114361223036954) (lf 141300197728417) (lf 141300197728417)) (node (lf 110621361578709332567834702) (lf 999907979262935066) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 828750302635278484) (lf 3375485) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8781505959783715618958) (lf 8264952079822667284510) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609976631447) (lf 16577822828) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980582645) (lf 8707709969688055742500) (lf 16980582645) (lf 16980582645))) (node (node (lf 8117414157133615939724) (lf 837761899331797032) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515699) (lf 8855446056262632734764) (lf 1515699) (lf 1515699)) (node (lf 1135030266232520860) (lf 122055186694156) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872513900345131228) (lf 17181491328) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13356032135) (lf 3211535) (lf 13356032135) (lf 13356032135)) (node (lf 55528894341157) (lf 8855193843688383250456) (lf 55528894341157) (lf 55528894341157)) (node (lf 139101174472877) (lf 1112492471449255948) (lf 139101174472877) (lf 139101174472877)) (node (lf 1108012517094375590) (lf 8191147083631627206676) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1220629) (lf 3547567) (lf 1220629) (lf 1220629)) (node (lf 33538124849165) (lf 9297870667660967264284) (lf 33538124849165) (lf 33538124849165)) (node (lf 15302557828) (lf 12013797408) (lf 15302557828) (lf 15302557828)) (node (lf 1144046262788374702) (lf 122056126218266) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 981886983952629915) (lf 1008889885857701912) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 97318524526737) (lf 8855211866882985787432) (lf 97318524526737) (lf 97318524526737)) (node (lf 712729) (lf 9445399575458545303564) (lf 712729) (lf 712729)) (node (lf 2023655) (lf 8707863092075386617892) (lf 2023655) (lf 2023655))) (node (node (lf 88521357615247) (lf 1116987275252531244) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362543157) (lf 8486529190285791756334) (lf 4362543157) (lf 4362543157)) (node (lf 123710025162911) (lf 8781316789903305113614) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445881521099734106334) (lf 122060555403356) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 95118293049477) (lf 3490077) (lf 95118293049477) (lf 95118293049477)) (node (lf 8412526037914533249156) (lf 9371729699350954491928) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341883) (lf 738668407637180430) (lf 8523341883) (lf 8523341883)) (node (lf 2056427) (lf 1062963871201722388) (lf 2056427) (lf 2056427))) (node (node (lf 7822122132367603810436) (lf 3342687) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 130304007577765) (lf 7084360458003596869660) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 135803646115888) (lf 7449862223) (lf 7449862223)) (node (lf 141303419347121) (lf 96767761055776) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 51129505521685) (lf 1116976280136253464) (lf 51129505521685) (lf 51129505521685)) (node (lf 7084346957107568115856) (lf 9298023796645367906344) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6376087579) (lf 936838891842076684) (lf 6376087579) (lf 6376087579)) (node (lf 16980598971) (lf 120958090969136) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191210140627843104910) (lf 1144031962760986710) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12416524441) (lf 9372026952319524274228) (lf 12416524441) (lf 12416524441)) (node (lf 6510338081) (lf 8191093037137563779086) (lf 6510338081) (lf 6510338081)) (lf 70926889590897)))) (node (node (node (node (lf 1335429) (lf 141304224751809) (lf 1335429) (lf 1335429)) (node (lf 123705863954577) (lf 8264843990133075312664) (lf 123705863954577) (lf 123705863954577)) (node (lf 33539064504349) (lf 9372081002112122585152) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214430625952) (lf 130851414065166) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 97316511015053) (lf 3178801) (lf 97316511015053) (lf 97316511015053)) (node (lf 10920724719606218145828) (lf 8265096191712208519192) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 35737953509409) (lf 846775146168942612) (lf 35737953509409) (lf 35737953509409)) (node (lf 139104127590573) (lf 8117288053041151606810) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1677910037) (lf 3309935) (lf 1677910037) (lf 1677910037)) (node (lf 11879702671) (lf 9298194926834138529820) (lf 11879702671) (lf 11879702671)) (node (lf 51132995624981) (lf 1703987) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056371) (lf 129753110380576) (lf 2056371) (lf 2056371))) (node (node (lf 103914654638229) (lf 810734804009386014) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916265447589) (lf 8264952087519248678956) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709890978005) (lf 1153030365654286348) (lf 123709890978005) (lf 123709890978005)) (node (lf 139105067180221) (lf 1704134) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (node (lf 1335331) (lf 8855148807692109463576) (lf 1335331) (lf 1335331)) (node (lf 95509714816837451367415836) (lf 9298276037806919712880) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15369789605) (lf 8117288049742616723476) (lf 15369789605) (lf 15369789605))) (node (node (lf 1543675923) (lf 3522871) (lf 1543675923) (lf 1543675923)) (node (lf 102266259734690) (lf 9298239960631389061144) (lf 102266259734690) (lf 102266259734690)) (node (lf 7121298999747529801888) (lf 16577151002) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 132507192090855) (lf 1153030366593810458) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1269787) (lf 3359103) (lf 1269787) (lf 1269787)) (node (lf 62125695688749) (lf 8412553054010376405022) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108007568553951382) (lf 6493893502061884063756) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549861) (lf 1062958374717325348) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022454287) (lf 1008898685172187176) (lf 18144022454287) (lf 18144022454287)) (node (lf 2023609) (lf 9150611975841031946284) (lf 2023609) (lf 2023609)) (node (lf 69825498701911) (lf 140746884644876) (lf 69825498701911) (lf 69825498701911)) (node (lf 9335178535360133824700) (lf 1071977671552778332) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 335897) (lf 3326223) (lf 335897) (lf 335897)) (node (lf 88255274414894044026257412) (lf 6641602569237720039448) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139100905906333) (lf 114361222922252) (lf 139100905906333) (lf 139100905906333)) (node (lf 7449976939) (lf 103364025614356) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801187861) (lf 3342667) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686309) (lf 7084306414808068325404) (lf 11879686309) (lf 11879686309)) (node (lf 14362927238) (lf 846775147242684452) (lf 14362927238) (lf 14362927238)) (node (lf 70926084202605) (lf 130852219371546) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 18143888236565) (lf 702645114417414168) (lf 18143888236565) (lf 18143888236565)) (node (lf 106114751783057) (lf 6641611585233067819048) (lf 106114751783057) (lf 106114751783057)) (node (lf 6510256153) (lf 891797398010150924) (lf 6510256153) (lf 6510256153)) (node (lf 140754200477940) (lf 140748495257636) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 105014166282383) (lf 837768496401563700) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362543145) (lf 8264979113515059462196) (lf 4362543145) (lf 4362543145)) (node (lf 140202699612319) (lf 8191048001141289992206) (lf 140202699612319) (lf 140202699612319)) (node (lf 9408965512754617893054) (lf 140752253354076) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 94568470126724) (lf 3178785) (lf 94568470126724) (lf 94568470126724)) (node (lf 3154452519) (lf 8264952076524132401176) (lf 3154452519) (lf 3154452519)) (node (lf 12953575611) (lf 846754803257671694) (lf 12953575611) (lf 12953575611)) (node (lf 68727060930661) (lf 8707854076080038838292) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7822230220957885309060) (lf 3539301) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103915460010125) (lf 8855247889082935050268) (lf 103915460010125) (lf 103915460010125)) (node (lf 16107962577) (lf 1112510066856788028) (lf 16107962577) (lf 16107962577)) (node (lf 1085498367919390896) (lf 8781496943784004911136) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 33537050976269) (lf 756690508969213980) (lf 33537050976269) (lf 33537050976269)) (node (lf 8855301943827497287824) (lf 8855401018067335692328) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14832853147) (lf 891809492638236684) (lf 14832853147) (lf 14832853147)) (node (lf 16846250171) (lf 8781650074967428808752) (lf 16846250171) (lf 16846250171))) (node (node (lf 18144022470681) (lf 1144037460319125600) (lf 18144022470681) (lf 18144022470681)) (node (lf 11585104751533025091634) (lf 8486511182484352008250) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 70925010313249) (lf 8707655914397899292686) (lf 70925010313249) (lf 70925010313249)) (lf 70926889525313))))) (node (node (node (node (node (lf 155653) (lf 70926084087873) (lf 155653) (lf 155653)) (node (lf 10625756967207516225564) (lf 1144050654458658936) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 16845873339) (lf 8486466149786613104704) (lf 16845873339) (lf 16845873339)) (node (lf 141302345490641) (lf 1062958373240930318) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9961593105864873598986) (lf 3326241) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11342766215) (lf 7084387477402337886232) (lf 11342766215) (lf 11342766215)) (node (lf 12819325087) (lf 999897533097164814) (lf 12819325087) (lf 12819325087)) (node (lf 13429788193594314407980) (lf 8781650059574266019860) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10268893331) (lf 3539303) (lf 10268893331) (lf 10268893331)) (node (lf 1433647) (lf 8265006121918684200988) (lf 1433647) (lf 1433647)) (node (lf 5704933395) (lf 16577593542) (lf 5704933395) (lf 5704933395)) (node (lf 111830139851395718072385586) (lf 1071965573703647264) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88521223397525) (lf 864776900026302492) (lf 88521223397525) (lf 88521223397525)) (node (lf 417811) (lf 9371954888128416448552) (lf 417811) (lf 417811)) (node (lf 16846119067) (lf 8707655913298387664908) (lf 16846119067) (lf 16846119067)) (node (lf 70926889492541) (lf 1071965575582695484) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1089541) (lf 141303956250817) (lf 1089541) (lf 1089541)) (node (lf 106113677893777) (lf 9297861658262689251352) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738221977645) (lf 9150621006130030886998) (lf 35738221977645) (lf 35738221977645)) (node (lf 15504023779) (lf 891797398547021844) (lf 15504023779) (lf 15504023779))) (node (node (lf 97317584773261) (lf 3326257) (lf 97317584773261) (lf 97317584773261)) (node (lf 101166412513444) (lf 9150548914451132366872) (lf 101166412513444) (lf 101166412513444)) (node (lf 106115691421857) (lf 12013699092) (lf 106115691421857) (lf 106115691421857)) (node (lf 1135039063399366828) (lf 8191147086930162090010) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 2214797333) (lf 3539315) (lf 2214797333) (lf 2214797333)) (node (lf 11745419407) (lf 9372062967922403770396) (lf 11745419407) (lf 11745419407)) (node (lf 16443482325) (lf 130855843815534) (lf 16443482325) (lf 16443482325)) (node (lf 2007157) (lf 936845490522554404) (lf 2007157) (lf 2007157))) (node (node (lf 103914386137229) (lf 1008893187614048286) (lf 103914386137229) (lf 103914386137229)) (node (lf 134702859460757) (lf 9297996777246626889772) (lf 134702859460757) (lf 134702859460757)) (node (lf 139103053766813) (lf 1071971069919608844) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653533) (lf 14765572188) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 319495) (lf 3178765) (lf 319495) (lf 319495)) (node (lf 1368227) (lf 6641584554839210524696) (lf 1368227) (lf 1368227)) (node (lf 103916399665325) (lf 806225706555179020) (lf 103916399665325) (lf 103916399665325)) (node (lf 1099008066820260004) (lf 6493992585651732906004) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10134659219) (lf 3277117) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 6198817663272125448220) (lf 1417261) (lf 1417261)) (node (lf 9445602263833815416992) (lf 114359947124768) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 140203907735727) (lf 1071971070859132954) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 102815008792731) (lf 3277185) (lf 102815008792731) (lf 102815008792731)) (node (lf 62125695672361) (lf 9298167906335885885470) (lf 62125695672361) (lf 62125695672361)) (node (lf 712789) (lf 6936642381429482881036) (lf 712789) (lf 712789)) (node (lf 16443416757) (lf 1071971071530221604) (lf 16443416757) (lf 16443416757))) (node (node (lf 52231030448159) (lf 1144006673993547816) (lf 52231030448159) (lf 52231030448159)) (node (lf 1564823) (lf 9150422825756193669166) (lf 1564823) (lf 1564823)) (node (lf 105784551419033653416149022) (lf 5903624714399380570126) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 115457138711704186634616894) (lf 1153043564357222494) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1155085) (lf 3293461) (lf 1155085) (lf 1155085)) (node (lf 125906229469349) (lf 8855211858086892765208) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298023808193998979228) (lf 999897532962947084) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15906726115) (lf 999907978860281876) (lf 15906726115) (lf 15906726115))) (node (node (lf 83418980840616371656237060) (lf 3277149) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11611185293) (lf 9297915703657241051164) (lf 11611185293) (lf 11611185293)) (node (lf 876623) (lf 990882085961695268) (lf 876623) (lf 876623)) (node (lf 141303419363565) (lf 936838893184253984) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 33537051025429) (lf 810731505474502680) (lf 33537051025429) (lf 33537051025429)) (node (lf 106114751766673) (lf 9150395800859894513704) (lf 106114751766673) (lf 106114751766673)) (node (lf 794649) (lf 8781343810401557757964) (lf 794649) (lf 794649)) (node (lf 8523849851) (lf 1071965574777389104) (lf 8523849851) (lf 8523849851))) (node (node (lf 122606218076303) (lf 1008911879311720512) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953526453) (lf 8855301945472603127860) (lf 12953526453) (lf 12953526453)) (node (lf 1144037465621446814) (lf 891800696679301134) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70927023841345) (lf 8781713150650979549278) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 548871) (lf 141304359002353) (lf 548871) (lf 548871)) (node (lf 88521357631633) (lf 6346382606463792283672) (lf 88521357631633) (lf 88521357631633)) (node (lf 9224227824150620029082) (lf 9371954901322555981888) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890896033) (lf 1071971070053826574) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 96217938927759) (lf 3227941) (lf 96217938927759) (lf 96217938927759)) (node (lf 11745419399) (lf 8486340027006813945880) (lf 11745419399) (lf 11745419399)) (node (lf 17114325151) (lf 9530433550) (lf 17114325151) (lf 17114325151)) (node (lf 139104396091627) (lf 140747421515796) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10671546515) (lf 3244397) (lf 10671546515) (lf 10671546515)) (node (lf 61027123601455) (lf 8486511165991677591580) (lf 61027123601455) (lf 61027123601455)) (node (lf 14295916691) (lf 2023622) (lf 14295916691) (lf 14295916691)) (node (lf 2007251) (lf 1062963872007028768) (lf 2007251) (lf 2007251))) (node (node (lf 86322065875085) (lf 1026906486611935260) (lf 86322065875085) (lf 86322065875085)) (node (lf 1466515) (lf 9298239969427482083368) (lf 1466515) (lf 1466515)) (node (lf 53332555767837) (lf 103363488743436) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419804) (lf 8781641074365243818044) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1409392645) (lf 9482770506747171700928) (lf 1409392645) (lf 1409392645)) (node (lf 123708011454617) (lf 6641539518842936737816) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723839311917) (lf 9298240000213807661152) (lf 68723839311917) (lf 68723839311917)) (node (lf 15504007331) (lf 84672327663636) (lf 15504007331) (lf 15504007331))) (node (node (lf 792721505079378060) (lf 3473717) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12550791341) (lf 9150593950447406153752) (lf 12550791341) (lf 12550791341)) (node (lf 141300197728441) (lf 806232304564568090) (lf 141300197728441) (lf 141300197728441)) (node (lf 62129856897071) (lf 103364428267546) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 101715631349909) (lf 3449251) (lf 101715631349909) (lf 101715631349909)) (node (lf 16040452239) (lf 8264925058224903012382) (lf 16040452239) (lf 16040452239)) (node (lf 1098999269653364884) (lf 14899634270) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389566517) (lf 8781442902787499622436) (lf 8389566517) (lf 8389566517))) (node (node (lf 6936696433977169445004) (lf 1144001176435408926) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9002839869819446395028) (lf 8265096202707324796972) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103053717661) (lf 8707854071681992327180) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104664527037) (lf 1071978770393317470) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11208351879) (lf 3293453) (lf 11208351879) (lf 11208351879)) (node (lf 29140078370853) (lf 7895963151853741735960) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100906021021) (lf 1112477078286237708) (lf 139100906021021) (lf 139100906021021)) (node (lf 131407143526599) (lf 891809493175107604) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161207443) (lf 3375425) (lf 14161207443) (lf 14161207443)) (node (lf 33538393350157) (lf 8264852999531353325596) (lf 33538393350157) (lf 33538393350157)) (node (lf 1867988) (lf 990890335050367008) (lf 1867988) (lf 1867988)) (node (lf 140203773452463) (lf 8707854079378573721626) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 120409073901723) (lf 94567664214060) (lf 120409073901723) (lf 120409073901723)) (node (lf 11216124826914795126824) (lf 9298194927933650157598) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8120967255) (lf 81373255860236) (lf 8120967255) (lf 8120967255)) (node (lf 974935) (lf 8707854084876131860516) (lf 974935) (lf 974935))) (node (node (lf 86441664369572614550765582) (lf 963864887921655852) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2023575) (lf 9150548926545760272430) (lf 2023575) (lf 2023575)) (node (lf 140202833862875) (lf 8117234003248553295886) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304358887615) (lf 1071986467645800556) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 9887652997285959254020) (lf 3244315) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 6641602578041397330052) (lf 8264925054926368129048) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523358271) (lf 693632411363393550) (lf 8523358271) (lf 8523358271)) (node (lf 16846282987) (lf 990906277163663380) (lf 16846282987) (lf 16846282987))) (node (node (lf 117110136348821) (lf 3211615) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906218125) (lf 7084324429206577840156) (lf 15906218125) (lf 15906218125)) (node (lf 12175328519692063621130) (lf 16577232932) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 141303419363505) (lf 8707601881097975398432) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 51131384569883) (lf 963853892805378072) (lf 51131384569883) (lf 51131384569883)) (node (lf 132504104607913) (lf 8265006128515753967656) (lf 132504104607913) (lf 132504104607913)) (node (lf 6376104027) (lf 936836692818788364) (lf 6376104027) (lf 6376104027)) (node (lf 17114833147) (lf 1062963873080770608) (lf 17114833147) (lf 17114833147))) (node (node (lf 7010483411371519295630) (lf 1144019868133081152) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953526441) (lf 9150620987438333214772) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329693) (lf 6936714440123032567822) (lf 70925010329693) (lf 70925010329693)) (lf 70927023743073)))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358904033) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677910169) (lf 7084252369413516525592) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738222026781) (lf 9372026958916594040896) (lf 35738222026781) (lf 35738222026781)) (node (lf 1013431976714698912) (lf 122055320911886) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 95668115996815) (lf 3359023) (lf 95668115996815) (lf 95668115996815)) (node (lf 3288670247) (lf 8855301930079440338968) (lf 3288670247) (lf 3288670247)) (node (lf 35738221944865) (lf 1153019920428040206) (lf 35738221944865) (lf 35738221944865)) (node (lf 139104396091621) (lf 6051252716781923729434) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14429642887) (lf 3162479) (lf 14429642887) (lf 14429642887)) (node (lf 11142328850567594819598) (lf 9371954881531346681884) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 981902380739747986) (lf 140754065866880) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2023603) (lf 8707854082677108604960) (lf 2023603) (lf 2023603))) (node (node (lf 121506572230797) (lf 1144000076923781148) (lf 121506572230797) (lf 121506572230797)) (node (lf 93091568025198314593337380) (lf 9372080988917983051816) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12839492374438441861148) (lf 999907978323410956) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224768221) (lf 140750105870396) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 11074117765) (lf 9482761497348356702400) (lf 11074117765) (lf 11074117765)) (node (lf 8265006124671624773776) (lf 8264852997332330070040) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723570810909) (lf 9372081019704308629600) (lf 68723570810909) (lf 68723570810909)) (node (lf 1603345245797105700) (lf 6493974571253223391252) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 936845490254913678) (lf 3424567) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12550791331) (lf 9150620972045170425880) (lf 12550791331) (lf 12550791331)) (node (lf 141300197695665) (lf 1112510064575086618) (lf 141300197695665) (lf 141300197695665)) (node (lf 110621361578709332567834670) (lf 13288816666) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 101165338640532) (lf 3391869) (lf 101165338640532) (lf 101165338640532)) (node (lf 1450033) (lf 8412526032412612132894) (lf 1450033) (lf 1450033)) (node (lf 118211661586583) (lf 15973376110) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114405) (lf 8781496945983028166692) (lf 16712114405) (lf 16712114405))) (node (node (lf 8117414155484147122316) (lf 864783497096069160) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564857) (lf 9150593961442522431532) (lf 1564857) (lf 1564857)) (node (lf 1135028616763703452) (lf 8781650055176219508748) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445872513900345131196) (lf 999920077514719324) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 891803995751956615) (lf 3244303) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 88253503491431971867082756) (lf 9150341748868272947224) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139101174472861) (lf 108863664783372) (lf 139101174472861) (lf 139101174472861)) (node (lf 1108016365720617126) (lf 96766955749396) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 46732801122323) (lf 3162443) (lf 46732801122323) (lf 46732801122323)) (node (lf 59927477723173) (lf 6346436651858344083484) (lf 59927477723173) (lf 59927477723173)) (node (lf 15302557828) (lf 10738393120) (lf 15302557828) (lf 15302557828)) (node (lf 1144046262788341934) (lf 8707863086577828479002) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 981886983818403986) (lf 774704902311346204) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 132503030849709) (lf 9150359772062875484200) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120885273) (lf 5903651734897633214476) (lf 8120885273) (lf 8120885273)) (node (lf 2023639) (lf 8781650068370359042084) (lf 2023639) (lf 2023639))) (node (node (lf 105014166282395) (lf 1135001673762045996) (lf 105014166282395) (lf 105014166282395)) (node (lf 3825639465) (lf 9150620984139798331438) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862815) (lf 6051225688587089690638) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881521099734106302) (lf 8781650099156684619868) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 85771571798148) (lf 3359007) (lf 85771571798148) (lf 85771571798148)) (node (lf 8412526040113556504708) (lf 6862999526919656341528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 806234502782550030) (lf 4228243487) (lf 4228243487)) (node (lf 1941613) (lf 1071971070456479764) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957885309074) (lf 3514795) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103915728511117) (lf 7896017197248293535772) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989263) (lf 12013928496) (lf 6375989263) (lf 6375989263)) (node (lf 132507057660081) (lf 8117414157129253093408) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 33537319477261) (lf 1134990678645768216) (lf 33537319477261) (lf 33537319477261)) (node (lf 8855301943827497320616) (lf 8265096200508301541416) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14967087323) (lf 90169349013516) (lf 14967087323) (lf 14967087323)) (node (lf 17114816747) (lf 8707854091473201627184) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140627843072142) (lf 1080987065535823968) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16711622825) (lf 8265006138411358617658) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329633) (lf 90169483231246) (lf 70925010329633) (lf 70925010329633)) (lf 70926889590881)))) (node (node (node (node (lf 1204359) (lf 141304224686305) (lf 1204359) (lf 1204359)) (node (lf 123708011454623) (lf 8412417942723020161048) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570860085) (lf 8265105231896812109908) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859683) (lf 140747018862606) (lf 1859683) (lf 1859683))) (node (node (lf 114908697059469) (lf 3211569) (lf 114908697059469) (lf 114908697059469)) (node (lf 97318121824421) (lf 9150539907251877609496) (lf 97318121824421) (lf 97318121824421)) (node (lf 70922862469153) (lf 135802974797844) (lf 70922862469153) (lf 70922862469153)) (node (lf 1135039063399416036) (lf 87971265249306) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1677910037) (lf 3375473) (lf 1677910037) (lf 1677910037)) (node (lf 16040468655) (lf 9371981903129110954012) (lf 16040468655) (lf 16040468655)) (node (lf 6241820693) (lf 1704115) (lf 6241820693) (lf 6241820693)) (node (lf 1859795) (lf 130852622024736) (lf 1859795) (lf 1859795))) (node (node (lf 121506840682645) (lf 837756401773658142) (lf 121506840682645) (lf 121506840682645)) (node (lf 103916265447573) (lf 9150395803058917769260) (lf 103916265447573) (lf 103916265447573)) (node (lf 139103322218715) (lf 990906276626792460) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067049149) (lf 129756332343404) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1351813) (lf 3178761) (lf 1351813) (lf 1351813)) (node (lf 10699552943005363372067) (lf 9150296712871999160344) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 95509714830349899516968988) (lf 9372063014101892137072) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16443613413) (lf 8191075026037589147668) (lf 16443613413) (lf 16443613413))) (node (node (lf 1812111379) (lf 3359035) (lf 1812111379) (lf 1812111379)) (node (lf 128654538801314) (lf 9372026936926361485336) (lf 128654538801314) (lf 128654538801314)) (node (lf 9445602264933595545776) (lf 806234503990509600) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140203907735787) (lf 990906277566316570) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 32437673631771) (lf 3383707) (lf 32437673631771) (lf 32437673631771)) (node (lf 35737416622121) (lf 9150422816960100646942) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108003719927611542) (lf 78074720927756) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549845) (lf 990906278237405220) (lf 16980549845) (lf 16980549845))) (node (node (lf 52229017165851) (lf 1026913083681701928) (lf 52229017165851) (lf 52229017165851)) (node (lf 1564851) (lf 9371972904725949218860) (lf 1564851) (lf 1564851)) (node (lf 53332690001951) (lf 8781713105571002810380) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445872510601273245884) (lf 1153042464845594716) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1188972293469028356) (lf 3178773) (lf 1188972293469028356) (lf 1188972293469028356)) (node (lf 88255274414894044227608580) (lf 6862963498122637312024) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7084401006900703232156) (lf 114358605504524) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7315742819) (lf 8707709960891962720276) (lf 7315742819) (lf 7315742819))) (node (node (lf 83417800140907063963435012) (lf 3342675) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685025453) (lf 8264898035527627112476) (lf 12685025453) (lf 12685025453)) (node (lf 15436669062) (lf 114360215560228) (lf 15436669062) (lf 15436669062)) (node (lf 62129856946225) (lf 140747824168986) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 18143888236557) (lf 711652313672171544) (lf 18143888236557) (lf 18143888236557)) (node (lf 132504104607919) (lf 8264925063722461151272) (lf 132504104607919) (lf 132504104607919)) (node (lf 991317) (lf 936833394283855884) (lf 991317) (lf 991317)) (node (lf 1153058410315284664) (lf 103365904662576) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606352326799) (lf 864790094165835828) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362543129) (lf 9150422829054728552500) (lf 4362543129) (lf 4362543129)) (node (lf 140202699579551) (lf 84671925010446) (lf 140202699579551) (lf 140202699579551)) (node (lf 2105473) (lf 8781713149551467921500) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1171471) (lf 3211553) (lf 1171471) (lf 1171471)) (node (lf 6912548903) (lf 8412526029114077249560) (lf 6912548903) (lf 6912548903)) (node (lf 12953575599) (lf 108863664799758) (lf 12953575599) (lf 12953575599)) (node (lf 68727060930605) (lf 8781641052375011262484) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1237015) (lf 3359079) (lf 1237015) (lf 1237015)) (node (lf 130304812884133) (lf 9150395794262824747036) (lf 130304812884133) (lf 130304812884133)) (node (lf 15034097808) (lf 12617932860) (lf 15034097808) (lf 15034097808)) (node (lf 9445818464107209818288) (lf 114362498154528) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 51129237020685) (lf 774704907478728732) (lf 51129237020685) (lf 51129237020685)) (node (lf 8855301943827363070096) (lf 8486511172588747358248) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14967070931) (lf 936845488911941644) (lf 14967070931) (lf 14967070931)) (node (lf 16846119099) (lf 129754184122416) (lf 16846119099) (lf 16846119099))) (node (node (lf 53330676293661) (lf 1135032460087623780) (lf 53330676293661) (lf 53330676293661)) (node (lf 94905178124558541550665754) (lf 9150593969139103825978) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8657838113) (lf 891816089842319374) (lf 8657838113) (lf 8657838113)) (lf 70926889394241))))) (node (node (node (node (node (lf 286725) (lf 116061638510497148659695680) (lf 286725) (lf 286725)) (node (lf 10625756967207516225560) (lf 1144052853481914492) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 138001394393243) (lf 8855446067257749012544) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025113761) (lf 990906276761010190) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 81605370723245044522893318) (lf 3391779) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 15503532199) (lf 7896044216647034552344) (lf 15503532199) (lf 15503532199)) (node (lf 17114325179) (lf 999877190588547086) (lf 17114325179) (lf 17114325179)) (node (lf 13429788191944845590572) (lf 9445732846229017837588) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10671562903) (lf 3359083) (lf 10671562903) (lf 10671562903)) (node (lf 26941189316623) (lf 8855301932278463594524) (lf 26941189316623) (lf 26941189316623)) (node (lf 102157552558725185994768402) (lf 1622067) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023669) (lf 990906277968969760) (lf 2023669) (lf 2023669))) (node (node (lf 88521223397517) (lf 954848892573876252) (lf 88521223397517) (lf 88521223397517)) (node (lf 1482931) (lf 9298185926231953539112) (lf 1482931) (lf 1482931)) (node (lf 9224371956933029675162) (lf 9445525676248111906828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889361469) (lf 13960183868) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 106501) (lf 141303956119745) (lf 106501) (lf 106501)) (node (lf 123705863938193) (lf 9371648634557661675544) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738221977629) (lf 9150666042126304673878) (lf 35738221977629) (lf 35738221977629)) (node (lf 15772459235) (lf 936833394820726804) (lf 15772459235) (lf 15772459235))) (node (node (lf 114909770817677) (lf 3375413) (lf 114909770817677) (lf 114909770817677)) (node (lf 101166882300070) (lf 8412724187497681911832) (lf 101166882300070) (lf 101166882300070)) (node (lf 141300197744817) (lf 16577101844) (lf 141300197744817) (lf 141300197744817)) (node (lf 1957999) (lf 96767358402586) (lf 1957999) (lf 1957999))) (node (node (lf 204821) (lf 3252619) (lf 204821) (lf 204821)) (node (lf 16040452263) (lf 9372080982320913285148) (lf 16040452263) (lf 16040452263)) (node (lf 14832803989) (lf 135805659644014) (lf 14832803989) (lf 14832803989)) (node (lf 8389599349) (lf 8117360116132747804708) (lf 8389599349) (lf 8389599349))) (node (node (lf 121506572181645) (lf 1080950781652107294) (lf 121506572181645) (lf 121506572181645)) (node (lf 6936804533563976614036) (lf 8265006130714777223212) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 139103322218709) (lf 1153035863212425228) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224653501) (lf 1071977670881689692) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1543626759) (lf 3195149) (lf 1543626759) (lf 1543626759)) (node (lf 1859747) (lf 6862945483724127797272) (lf 1859747) (lf 1859747)) (node (lf 139100906021045) (lf 806229005090111500) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892455) (lf 936838892378947604) (lf 1892455) (lf 1892455))) (node (node (lf 10403094675) (lf 3309885) (lf 10403094675) (lf 10403094675)) (node (lf 33538393350181) (lf 6641539521041959993372) (lf 33538393350181) (lf 33538393350181)) (node (lf 680003) (lf 114361223086112) (lf 680003) (lf 680003)) (node (lf 140203773485287) (lf 1153035864151949338) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 120407194837147) (lf 3342721) (lf 120407194837147) (lf 120407194837147)) (node (lf 62126769446957) (lf 9371954882630858309662) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120885333) (lf 891794099475218444) (lf 8120885333) (lf 8120885333)) (node (lf 991351) (lf 1153035864823037988) (lf 991351) (lf 991351))) (node (node (lf 17044242358287) (lf 810742500590780460) (lf 17044242358287) (lf 17044242358287)) (node (lf 2023615) (lf 8265006131814288850990) (lf 2023615) (lf 2023615)) (node (lf 105785658228184424664186910) (lf 6051198666989325418510) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 141304358985967) (lf 15839395948) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1206980094170578948) (lf 3326229) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 125905424130181) (lf 9150359763266782461976) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362592315) (lf 12013633548) (lf 4362592315) (lf 4362592315)) (node (lf 16846266603) (lf 13288767508) (lf 16846266603) (lf 16846266603))) (node (node (lf 99516339658901) (lf 3293533) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218149) (lf 9371702679952213475356) (lf 15906218149) (lf 15906218149)) (node (lf 647179) (lf 11006271524) (lf 647179) (lf 647179)) (node (lf 132507192107217) (lf 8117306070738196004896) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 51129237069845) (lf 837753103238774808) (lf 51129237069845) (lf 51129237069845)) (node (lf 132504104607917) (lf 8264979106917989695528) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120967193) (lf 9445426597056309575692) (lf 8120967193) (lf 8120967193)) (node (lf 8389615675) (lf 990906279042711600) (lf 8389615675) (lf 8389615675))) (node (node (lf 122608365592731) (lf 1080969473349779520) (lf 122608365592731) (lf 122608365592731)) (node (lf 12416622761) (lf 9298023803242437673012) (lf 12416622761) (lf 12416622761)) (node (lf 1144036915530088606) (lf 936836692953006094) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70927023808625) (lf 130857722298476) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 155659) (lf 141304359002337) (lf 155659) (lf 155659)) (node (lf 106113677910173) (lf 6420169582758764707864) (lf 106113677910173) (lf 106113677910173)) (node (lf 1548349) (lf 8855464081656258527296) (lf 1548349) (lf 1548349)) (node (lf 141302345474209) (lf 1153035863346642958) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 96217938911367) (lf 3309861) (lf 96217938911367) (lf 96217938911367)) (node (lf 15503581351) (lf 9150422813661565763608) (lf 15503581351) (lf 15503581351)) (node (lf 1581121) (lf 16577052686) (lf 1581121) (lf 1581121)) (node (lf 139104127639781) (lf 8781713109969049321492) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14429642899) (lf 3260781) (lf 14429642899) (lf 14429642899)) (node (lf 61026184060943) (lf 8855446047466539712540) (lf 61026184060943) (lf 61026184060943)) (node (lf 14698602707) (lf 129755661099116) (lf 14698602707) (lf 14698602707)) (node (lf 2007219) (lf 1071971071261786144) (lf 2007219) (lf 2007219))) (node (node (lf 103914386186389) (lf 1080949682140479516) (lf 103914386186389) (lf 103914386186389)) (node (lf 1482805) (lf 9372026945722454507560) (lf 1482805) (lf 1482805)) (node (lf 68725987057693) (lf 8781496932788888633356) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419772) (lf 122058407919676) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2483134469) (lf 9482770506747171569856) (lf 2483134469) (lf 2483134469)) (node (lf 123708011454609) (lf 6862900447727854010392) (lf 123708011454609) (lf 123708011454609)) (node (lf 68723839311901) (lf 9372026976508780085344) (lf 68723839311901) (lf 68723839311901)) (node (lf 1053968771944571042) (lf 8707556838504631844884) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 936836693155233932) (lf 3506485) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 15772016813) (lf 9298167903037351002136) (lf 15772016813) (lf 15772016813)) (node (lf 106115557105825) (lf 806234503587856410) (lf 106115557105825) (lf 106115557105825)) (node (lf 69826572574767) (lf 8781496940485470027802) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 828750302635278484) (lf 3187075) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 131403384938639) (lf 9150368773764572102686) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 16577708126) (lf 1761367) (lf 1761367)) (node (lf 7852564565) (lf 8117414159328276348964) (lf 7852564565) (lf 7852564565))) (node (node (lf 8117288054694580748428) (lf 774711504548495400) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9002857884217955877012) (lf 9150539918246993887276) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1135030266232520916) (lf 8781641047976964751372) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139104664395965) (lf 15839314028) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13355835527) (lf 3326221) (lf 13355835527) (lf 13355835527)) (node (lf 55528357437477) (lf 8264898033328603856920) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557138605) (lf 806234502648332300) (lf 106115557138605) (lf 106115557138605)) (node (lf 131407143297191) (lf 936845489448812564) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161240211) (lf 3408193) (lf 14161240211) (lf 14161240211)) (node (lf 59927477755949) (lf 8412426952121298173980) (lf 59927477755949) (lf 59927477755949)) (node (lf 1736836) (lf 1112510064977739808) (lf 1736836) (lf 1736836)) (node (lf 1144046262788374758) (lf 8781641055673546145818) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 837756402579759250) (lf 138548129792067) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11216124835161333678124) (lf 9298275992726942973982) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6510272537) (lf 8707529812508821061644) (lf 6510272537) (lf 6510272537)) (node (lf 2040055) (lf 8781641061171104284708) (lf 2040055) (lf 2040055))) (node (node (lf 86441664369572064459407374) (lf 1008900884195442732) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9076653869361316282518) (lf 8486511175887282241582) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025195679) (lf 8191020979543525720078) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304358756543) (lf 1153051260938616940) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 95117487743109) (lf 3277083) (lf 95117487743109) (lf 95117487743109)) (node (lf 8412526040113757855906) (lf 9150368770466037219352) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228341807) (lf 806232303759261710) (lf 4228341807) (lf 4228341807)) (node (lf 1958123) (lf 999913476418420756) (lf 1958123) (lf 1958123))) (node (node (lf 117110136283269) (lf 3277151) (lf 117110136283269) (lf 117110136283269)) (node (lf 103915728511141) (lf 7084333436405832597532) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925339) (lf 1062947929356861476) (lf 1925339) (lf 1925339)) (node (lf 132507191877809) (lf 9445471644047699640352) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 18143888187405) (lf 1008889889079164952) (lf 18143888187405) (lf 18143888187405)) (node (lf 132503030800529) (lf 8855301938875533361192) (lf 132503030800529) (lf 132503030800529)) (node (lf 6241869907) (lf 8117288045344570212364) (lf 6241869907) (lf 6241869907)) (node (lf 16980599019) (lf 1071971072335527984) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191075032088930599054) (lf 1135023663994601556) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953526425) (lf 9150666023434607001652) (lf 12953526425) (lf 12953526425)) (node (lf 53332690051105) (lf 891802895702589454) (lf 53332690051105) (lf 53332690051105)) (lf 70927023743041)))) (node (node (node (node (lf 1106053) (lf 141304358904001) (lf 1106053) (lf 1106053)) (node (lf 123705863954585) (lf 7822122132363240767512) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723839311931) (lf 9298276011418640646208) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564941984) (lf 8781650056275731136526) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 95668115988614) (lf 3440943) (lf 95668115988614) (lf 95668115988614)) (node (lf 3288670245) (lf 9298023787849274884120) (lf 3288670245) (lf 3288670245)) (node (lf 70922862567473) (lf 792714901700608020) (lf 70922862567473) (lf 70922862567473)) (node (lf 132507057823917) (lf 6936696432321592819738) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7895918115861830975622) (lf 3260783) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879702695) (lf 8486529180390187106332) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 120960239165532) (lf 1744981) (lf 1744981)) (node (lf 2056419) (lf 8781641058972081029152) (lf 2056419) (lf 2056419))) (node (node (lf 121508719730843) (lf 774706006990356510) (lf 121508719730843) (lf 121508719730843)) (node (lf 93091568025198314593337364) (lf 6862999537914772619308) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12839492372788973043740) (lf 13288701964) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224768189) (lf 120960239321180) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1155205) (lf 3162371) (lf 1155205) (lf 1155205)) (node (lf 8265006124671624741008) (lf 8412426949922274918424) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 95507501207548606221221916) (lf 9150621013826612281444) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15906676963) (lf 6936696429023057936404) (lf 15906676963) (lf 15906676963))) (node (node (lf 936845490254913676) (lf 3473719) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 15772115119) (lf 9298194924635115274264) (lf 15772115119) (lf 15772115119)) (node (lf 141300197695649) (lf 1112511164086730778) (lf 141300197695649) (lf 141300197695649)) (node (lf 110620845065368920025317422) (lf 1062958374046236698) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 101165808427158) (lf 3416479) (lf 101165808427158) (lf 101165808427158)) (node (lf 26941189365801) (lf 9150395795362336374814) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976533143) (lf 17181335680) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114389) (lf 114362498187300) (lf 16712114389) (lf 16712114389))) (node (node (lf 8117414157133615890572) (lf 954855489643642920) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1515687) (lf 9298167914032467279916) (lf 1515687) (lf 1515687)) (node (lf 1135030266232471708) (lf 129751768203276) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9445872513900345000124) (lf 14765654108) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2751668231) (lf 3260687) (lf 2751668231) (lf 2751668231)) (node (lf 88255274414894044227608610) (lf 9297915701458217795608) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 103915996946589) (lf 135802974732300) (lf 103915996946589) (lf 103915996946589)) (node (lf 9076870067985174806694) (lf 8781442893991406600212) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 29139004497941) (lf 3195211) (lf 29139004497941) (lf 29139004497941)) (node (lf 59926403915789) (lf 6420223628153316507676) (lf 59926403915789) (lf 59926403915789)) (node (lf 127008023044231) (lf 16577200160) (lf 127008023044231) (lf 127008023044231)) (node (lf 1144045712696983726) (lf 8781650062872800903194) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 981886983952621714) (lf 1144000075715338268) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 97318524493969) (lf 9297933724652820332584) (lf 97318524493969) (lf 97318524493969)) (node (lf 794709) (lf 6493947545257412608012) (lf 794709) (lf 794709)) (node (lf 13872528070710259515448) (lf 129753378816036) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 122606352326811) (lf 1144008873016803372) (lf 122606352326811) (lf 122606352326811)) (node (lf 3825639449) (lf 9298194936729743179822) (lf 3825639449) (lf 3825639449)) (node (lf 140202699612375) (lf 6493947546356924235790) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881521099733975230) (lf 129757136912476) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 94567664820356) (lf 3440927) (lf 94567664820356) (lf 94567664820356)) (node (lf 8412526040113757855876) (lf 7084360455804573614104) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8523341871) (lf 738668412200583182) (lf 8523341871) (lf 8523341871)) (node (lf 68727060930667) (lf 8191345242015231868948) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7822230218758660702340) (lf 3375461) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 130304812916909) (lf 8264952078723155656732) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449731087) (lf 16577331248) (lf 7449731087) (lf 7449731087)) (node (lf 141303419117745) (lf 103364830920736) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 51129505521677) (lf 1143997877900525592) (lf 51129505521677) (lf 51129505521677)) (node (lf 8855234388183685070992) (lf 8855392010868080934952) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14832853203) (lf 8707601870102859120652) (lf 14832853203) (lf 14832853203)) (node (lf 17114816731) (lf 8781641067768174051376) (lf 17114816731) (lf 17114816731))) (node (node (lf 8191210140077751713934) (lf 1117015862554853472) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16711622809) (lf 9298023806540972556346) (lf 16711622809) (lf 16711622809)) (node (lf 8657838173) (lf 936845489046159374) (lf 8657838173) (lf 8657838173)) (lf 70926889590849)))) (node (node (node (node (lf 1335431) (lf 141304224686273) (lf 1335431) (lf 1335431)) (node (lf 88521223381137) (lf 8486204919017992585240) (lf 88521223381137) (lf 88521223381137)) (node (lf 33539064438813) (lf 9150548947436481200212) (lf 33539064438813) (lf 33539064438813)) (node (lf 6913040483) (lf 5903651739295679725588) (lf 6913040483) (lf 6913040483))) (node (node (lf 97317584773263) (lf 3244337) (lf 97317584773263) (lf 97317584773263)) (node (lf 101716705222821) (lf 8265105198911463276568) (lf 101716705222821) (lf 101716705222821)) (node (lf 96718788228421268288241712) (lf 114361222987796) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1080994218402152620) (lf 936838892781600794) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 2214797335) (lf 3482023) (lf 2214797335) (lf 2214797335)) (node (lf 97318524477583) (lf 9150666010240467468316) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832804051) (lf 1704055) (lf 14832804051) (lf 14832804051)) (node (lf 1859763) (lf 140748226822176) (lf 1859763) (lf 1859763))) (node (node (lf 103914654638221) (lf 864777999537930270) (lf 103914654638221) (lf 103914654638221)) (node (lf 101716973625493) (lf 9297969755648862617644) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709890977949) (lf 999913475881549836) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224719085) (lf 130855843971182) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1105927) (lf 3211529) (lf 1105927) (lf 1105927)) (node (lf 11208532131) (lf 9297870665461944008728) (lf 11208532131) (lf 11208532131)) (node (lf 106115557187757) (lf 9372081028500401651824) (lf 106115557187757) (lf 106115557187757)) (node (lf 134706081079461) (lf 87970862596116) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 5570207763) (lf 3391803) (lf 5570207763) (lf 5570207763)) (node (lf 128655344124076) (lf 9298275989428408090648) (lf 128655344124076) (lf 128655344124076)) (node (lf 9445602264933595545760) (lf 1112479278651703328) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132507192090799) (lf 999913476821073946) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 85232590831888008332066826) (lf 3408255) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 62125695688745) (lf 8265006123018195828766) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553853078) (lf 5682263784414951669772) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549813) (lf 999913477492162596) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022421519) (lf 1080956279210246184) (lf 18144022421519) (lf 18144022421519)) (node (lf 1466535) (lf 8264952088618760306734) (lf 1466535) (lf 1466535)) (node (lf 69825498701855) (lf 9445795892225754628108) (lf 69825498701855) (lf 69825498701855)) (node (lf 2089087) (lf 14899871838) (lf 2089087) (lf 2089087)))) (node (node (node (lf 106507) (lf 3195157) (lf 106507) (lf 106507)) (node (lf 125905424130211) (lf 7084324427007554584600) (lf 125905424130211) (lf 125905424130211)) (node (lf 9298023808194401697964) (lf 135803645820940) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8255283307) (lf 8781496937186935144468) (lf 8255283307) (lf 8255283307))) (node (node (lf 83418980732527781374738436) (lf 3178845) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686285) (lf 8412471988117571960860) (lf 11879686285) (lf 11879686285)) (node (lf 126458200121478) (lf 114361223118884) (lf 126458200121478) (lf 126458200121478)) (node (lf 70926084202545) (lf 8781713113267584204826) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 33537319477275) (lf 756688309945958424) (lf 33537319477275) (lf 33537319477275)) (node (lf 132503030849681) (lf 9150368779262130241576) (lf 132503030849681) (lf 132503030849681)) (node (lf 696345) (lf 8117261023746805940236) (lf 696345) (lf 696345)) (node (lf 1153058410315284664) (lf 8707709976285125509168) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122608365609119) (lf 1135006071808557108) (lf 122608365609119) (lf 122608365609119)) (node (lf 8120705081) (lf 9297996781644673400884) (lf 8120705081) (lf 8120705081)) (node (lf 1144037465621479638) (lf 6051252710184853962766) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 70927023841401) (lf 129757271130206) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 9961448981879698046982) (lf 3244321) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 6912598055) (lf 8486313005409049673752) (lf 6912598055) (lf 6912598055)) (node (lf 12953575583) (lf 135802974748686) (lf 12953575583) (lf 12953575583)) (node (lf 68726792429613) (lf 9445723839029763080212) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 2080579607) (lf 3408231) (lf 2080579607) (lf 2080579607)) (node (lf 130303739076749) (lf 9297969746852769595420) (lf 130303739076749) (lf 130303739076749)) (node (lf 16107839632) (lf 16577429564) (lf 16107839632) (lf 16107839632)) (node (lf 1153054011731607728) (lf 990900780410830880) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 51131384569877) (lf 783712106733486108) (lf 51131384569877) (lf 51131384569877)) (node (lf 434227) (lf 8855446054063609479208) (lf 434227) (lf 434227)) (node (lf 16846151899) (lf 8117360102938608271372) (lf 16846151899) (lf 16846151899)) (node (lf 2072701) (lf 130853695766576) (lf 2072701) (lf 2072701))) (node (node (lf 53330676293657) (lf 1135039057157390448) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819341499) (lf 9298167921729048674362) (lf 12819341499) (lf 12819341499)) (node (lf 123710025212113) (lf 103363622961166) (lf 123710025212113) (lf 123710025212113)) (lf 70926621089889))))) (node (node (node (node (node (lf 155655) (lf 116061638510497148122693696) (lf 155655) (lf 155655)) (node (lf 10625756967207516209176) (lf 5829873772398985314328) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819325083) (lf 9150593972437638709312) (lf 12819325083) (lf 12819325083)) (node (lf 141302345490593) (lf 13959806990) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 87420906365063) (lf 3522851) (lf 87420906365063) (lf 87420906365063)) (node (lf 11745419427) (lf 8264979098121896673304) (lf 11745419427) (lf 11745419427)) (node (lf 12819226783) (lf 1112511163281424398) (lf 12819226783) (lf 12819226783)) (node (lf 13429788193594314358828) (lf 129752305074196) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10268893319) (lf 3178861) (lf 10268893319) (lf 10268893319)) (node (lf 61026184060967) (lf 9298023790048298139676) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430150867) (lf 1622195) (lf 14430150867) (lf 14430150867)) (node (lf 2056437) (lf 999913477223727136) (lf 2056437) (lf 2056437))) (node (node (lf 103914654638235) (lf 963856091828633628) (lf 103914654638235) (lf 103914654638235)) (node (lf 1532083) (lf 9150620980841263448104) (lf 1532083) (lf 1532083)) (node (lf 1810525) (lf 891816089708101644) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 120958896275516) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 172037) (lf 141303419248833) (lf 172037) (lf 172037)) (node (lf 106113677861009) (lf 6198817661073102192664) (lf 106113677861009) (lf 106113677861009)) (node (lf 68723839311925) (lf 9150621011627589025888) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369789603) (lf 8117261028144852451348) (lf 15369789603) (lf 15369789603))) (node (node (lf 114910844559501) (lf 3391797) (lf 114910844559501) (lf 114910844559501)) (node (lf 101166882300068) (lf 8486511163792654336024) (lf 101166882300068) (lf 101166882300068)) (node (lf 141300197744801) (lf 1112519959777230868) (lf 141300197744801) (lf 141300197744801)) (node (lf 62129856929839) (lf 8781442897289941483546) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 270361) (lf 3408249) (lf 270361) (lf 270361)) (node (lf 12819226767) (lf 8264898036627138740254) (lf 12819226767) (lf 12819226767)) (node (lf 134705007206549) (lf 14765416540) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131061) (lf 96768029491236) (lf 8121131061) (lf 8121131061))) (node (node (lf 121508719730837) (lf 1116979578671136798) (lf 121508719730837) (lf 121508719730837)) (node (lf 9002857885867424759972) (lf 8855301941074556616748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709890928797) (lf 8191345237617185357836) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224522429) (lf 14899789918) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 2617368583) (lf 3244301) (lf 2617368583) (lf 2617368583)) (node (lf 1351717) (lf 7084306412609045069848) (lf 1351717) (lf 1351717)) (node (lf 103916399599773) (lf 1112473779751305228) (lf 103916399599773) (lf 103916399599773)) (node (lf 13208400242012121219110) (lf 90169885884436) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 14161191059) (lf 3326269) (lf 14161191059) (lf 14161191059)) (node (lf 26941055082509) (lf 6862900449926877265948) (lf 26941055082509) (lf 26941055082509)) (node (lf 811075) (lf 114359947681824) (lf 811075) (lf 811075)) (node (lf 131407411994799) (lf 8191345245313766752282) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 120409073885339) (lf 85771571191836) (lf 120409073885339) (lf 120409073885339)) (node (lf 62126769446953) (lf 9150611968144450551838) (lf 62126769446953) (lf 62126769446953)) (node (lf 5839167513) (lf 936830095748923404) (lf 5839167513) (lf 5839167513)) (node (lf 1040503) (lf 8191345250811324891172) (lf 1040503) (lf 1040503))) (node (node (lf 52228882915343) (lf 837764098355052588) (lf 52228882915343) (lf 52228882915343)) (node (lf 1368215) (lf 9150449847353957941294) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424664121374) (lf 891794099609436174) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358985951) (lf 15973613678) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1206988890263601156) (lf 3162395) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 125906229502117) (lf 9297933715856727310360) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 16577036300) (lf 4362592303) (lf 4362592303)) (node (lf 1941739) (lf 1071965572898340884) (lf 1941739) (lf 1941739))) (node (node (lf 117108525703317) (lf 3342685) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992653) (lf 6641602571436743295004) (lf 12684992653) (lf 12684992653)) (node (lf 876611) (lf 12013830180) (lf 876611) (lf 876611)) (node (lf 132507192107185) (lf 8191093047033168429088) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 33537051025421) (lf 864774701003046936) (lf 33537051025421) (lf 33537051025421)) (node (lf 132503030833297) (lf 8855274917277769089064) (lf 132503030833297) (lf 132503030833297)) (node (lf 991257) (lf 6936696424625011425292) (lf 991257) (lf 991257)) (node (lf 8523833403) (lf 999913478297468976) (lf 8523833403) (lf 8523833403))) (node (node (lf 122606218043535) (lf 1116998270368809024) (lf 122606218043535) (lf 122606218043535)) (node (lf 12416622745) (lf 8855392017465150701620) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 87970459942926) (lf 1843297) (lf 1843297)) (node (lf 70927023808609) (lf 140753327095916) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 286739) (lf 141304359002305) (lf 286739) (lf 286739)) (node (lf 123705863954589) (lf 6641530511643681980440) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738222026805) (lf 9150666030031676768320) (lf 35738222026805) (lf 35738222026805)) (node (lf 141302345375905) (lf 8191345238716696985614) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 86871083442310) (lf 3375401) (lf 86871083442310) (lf 86871083442310)) (node (lf 15503515783) (lf 9297996766251510611992) (lf 15503515783) (lf 15503515783)) (node (lf 35738356162593) (lf 1071955127135223822) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307900350637) (lf 9445795896623801139220) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10671546503) (lf 3309933) (lf 10671546503) (lf 10671546503)) (node (lf 61026049777679) (lf 9150593952646429409308) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 135805525344364) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 1153035864554602528) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230805) (lf 1116978479159509020) (lf 121506572230805) (lf 121506572230805)) (node (lf 33538930286613) (lf 9298275998224501112872) (lf 33538930286613) (lf 33538930286613)) (node (lf 12839492374438441861204) (lf 114362497990668) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672658288700) (lf 129754989428796) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2483200005) (lf 9482770506746634698944) (lf 2483200005) (lf 2483200005)) (node (lf 8264866511433774596240) (lf 7084261376612771282968) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 33538661785629) (lf 9298276029010826690656) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876069) (lf 8781343814799604269076) (lf 1876069) (lf 1876069))) (node (node (lf 936845489248256140) (lf 3359031) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12550774947) (lf 9371954879332323426328) (lf 12550774947) (lf 12550774947)) (node (lf 141300197728433) (lf 846761400327438362) (lf 141300197728433) (lf 141300197728433)) (node (lf 69826438291503) (lf 114362498105370) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 87971199107220) (lf 3219847) (lf 87971199107220) (lf 87971199107220)) (node (lf 131404458745999) (lf 6862999530218191224862) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609976631495) (lf 15839158380) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852564533) (lf 103365099356196) (lf 7852564533) (lf 7852564533))) (node (node (lf 8117414157133615939732) (lf 783718703803252776) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 93696104730989123072213014) (lf 8412724198492798189612) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1008927827197329564) (lf 9445723834631716569100) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139104127525053) (lf 15973531758) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13355901063) (lf 3162383) (lf 13355901063) (lf 13355901063)) (node (lf 55528894308389) (lf 8486258962213521129496) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557073053) (lf 846775145632071692) (lf 106115557073053) (lf 106115557073053)) (node (lf 1108016365720846502) (lf 8117360107336654782484) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7748434236364146507923) (lf 3440961) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 59926672416781) (lf 9150296715071022415900) (lf 59926672416781) (lf 59926672416781)) (node (lf 1867908) (lf 10737836064) (lf 1867908) (lf 1867908)) (node (lf 1080995317913796782) (lf 9445723842328297963546) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 981871590655615122) (lf 1008889885857349643) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11216124835161333661736) (lf 8264916056523206393896) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 991319) (lf 8781316788803793485836) (lf 991319) (lf 991319)) (node (lf 2089207) (lf 122056797306916) (lf 2089207) (lf 2089207))) (node (node (lf 88521357615255) (lf 1080958478233501740) (lf 88521357615255) (lf 88521357615255)) (node (lf 1515577) (lf 9150593962542034059310) (lf 1515577) (lf 1515577)) (node (lf 140202833862871) (lf 81373390077966) (lf 140202833862871) (lf 140202833862871)) (node (lf 140204578824415) (lf 1153052360450244718) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 95118293082253) (lf 3326235) (lf 95118293082253) (lf 95118293082253)) (node (lf 8412490009117514285188) (lf 9297942723055982067736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228341791) (lf 720654013691068430) (lf 4228341791) (lf 4228341791)) (node (lf 1925347) (lf 13959856148) (lf 1925347) (lf 1925347))) (node (node (lf 6641530511650192507012) (lf 3318163) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 97318390243469) (lf 6862999529118679597084) (lf 97318390243469) (lf 97318390243469)) (node (lf 1917146) (lf 1153019921904435236) (lf 1917146) (lf 1917146)) (node (lf 141303419347153) (lf 936845490254118944) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 33537319477269) (lf 1080947483117223960) (lf 33537319477269) (lf 33537319477269)) (node (lf 132504104607889) (lf 9150449844055423057960) (lf 132504104607889) (lf 132504104607889)) (node (lf 6241869851) (lf 87970325725196) (lf 6241869851) (lf 6241869851)) (node (lf 16980599003) (lf 8191345257408394657840) (lf 16980599003) (lf 16980599003))) (node (node (lf 8191210140627843104918) (lf 1008923973939626070) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16711688377) (lf 9298239976024551850036) (lf 16711688377) (lf 16711688377)) (node (lf 8657838175) (lf 936838891976294414) (lf 8657838175) (lf 8657838175)) (lf 70927023611969)))) (node (node (node (node (lf 1204357) (lf 141304358772929) (lf 1204357) (lf 1204357)) (node (lf 106113677910161) (lf 7895909108658213191704) (lf 106113677910161) (lf 106113677910161)) (node (lf 33539064504365) (lf 9372062987713613070400) (lf 33539064504365) (lf 33539064504365)) (node (lf 9445746397716005126304) (lf 129751902421006) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 88520417992845) (lf 3522863) (lf 88520417992845) (lf 88520417992845)) (node (lf 3825606697) (lf 7896161310237346398232) (lf 3825606697) (lf 3825606697)) (node (lf 70922862567457) (lf 792714906264010772) (lf 70922862567457) (lf 70922862567457)) (node (lf 139104396091565) (lf 936836693758312474) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1253401) (lf 3285391) (lf 1253401) (lf 1253401)) (node (lf 12819243183) (lf 9150620974244193681436) (lf 12819243183) (lf 12819243183)) (node (lf 6241820755) (lf 135804451684444) (lf 6241820755) (lf 6241820755)) (node (lf 2056403) (lf 122056528871456) (lf 2056403) (lf 2056403))) (node (node (lf 88521223348365) (lf 783713206245113886) (lf 88521223348365) (lf 88521223348365)) (node (lf 93091568007182266614972436) (lf 7084360466799689891884) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12839492374438441811996) (lf 1071965572361469964) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067180253) (lf 122059750948958) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 11074183301) (lf 3227907) (lf 11074183301) (lf 11074183301)) (node (lf 8265006124671490523280) (lf 8486213926217247342616) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 95509714830349899919622172) (lf 9298276032309361573990) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 130307497681061) (lf 936836693355659284) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1204243) (lf 3506487) (lf 1204243) (lf 1204243)) (node (lf 15772115107) (lf 9150666008041444212760) (lf 15772115107) (lf 15772115107)) (node (lf 141300197630113) (lf 12013748250) (lf 141300197630113) (lf 141300197630113)) (node (lf 110621361578709332567638062) (lf 1071965573300994074) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 101165808427156) (lf 3441021) (lf 101165808427156) (lf 101165808427156)) (node (lf 35737416622125) (lf 9297969747952281223198) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568553951430) (lf 1112519965682810988) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114357) (lf 13288898596) (lf 16712114357) (lf 16712114357))) (node (node (lf 1302559) (lf 963862688898400296) (lf 1302559) (lf 1302559)) (node (lf 1515671) (lf 9371954890327439704108) (lf 1515671) (lf 1515671)) (node (lf 1826911) (lf 130851279847436) (lf 1826911) (lf 1826911)) (node (lf 9445872513899808129212) (lf 1062970472298020956) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 335879) (lf 3293455) (lf 335879) (lf 335879)) (node (lf 88255274378863047984037892) (lf 9371702677753190219800) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100905971885) (lf 114358604947468) (lf 139100905971885) (lf 139100905971885)) (node (lf 1925227) (lf 8117414150532183326740) (lf 1925227) (lf 1925227))) (node (node (lf 46732801155093) (lf 3260747) (lf 46732801155093) (lf 46732801155093)) (node (lf 59927477723149) (lf 6641584557038233780252) (lf 59927477723149) (lf 59927477723149)) (node (lf 15436792007) (lf 1071955128343183392) (lf 15436792007) (lf 15436792007)) (node (lf 1974385) (lf 129752707727386) (lf 1974385) (lf 1974385))) (node (node (lf 1286173) (lf 1144040757645852739) (lf 1286173) (lf 1286173)) (node (lf 132503030849705) (lf 9371720700947792756776) (lf 132503030849705) (lf 132503030849705)) (node (lf 8120967253) (lf 6936669403027247153164) (lf 8120967253) (lf 8120967253)) (node (lf 141303956283577) (lf 130852890460196) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 88521357582479) (lf 1135002773273673774) (lf 88521357582479) (lf 88521357582479)) (node (lf 8120639541) (lf 7084387492795500675124) (lf 8120639541) (lf 8120639541)) (node (lf 122610245099679) (lf 936833394418073614) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445881518900173848766) (lf 130856648556636) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 94568470151309) (lf 3490079) (lf 94568470151309) (lf 94568470151309)) (node (lf 1368103) (lf 7896017195049270280216) (lf 1368103) (lf 1368103)) (node (lf 8523341855) (lf 846754799298174990) (lf 8523341855) (lf 8523341855)) (node (lf 68726792478821) (lf 120956211920916) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 7822230220957683957892) (lf 3391845) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 130304007577741) (lf 8486313007608072929308) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353681) (lf 990895284127760444) (lf 132506252353681) (lf 132506252353681)) (node (lf 1153054011731837104) (lf 8707709967489032486944) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 51131384602653) (lf 711654512695427100) (lf 51131384602653) (lf 51131384602653)) (node (lf 8855301943827497320592) (lf 8486466136592473571368) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16846135515) (lf 6936768482219049484300) (lf 16846135515) (lf 16846135515)) (node (lf 17114816699) (lf 122057602613296) (lf 17114816699) (lf 17114816699))) (node (node (lf 1318945) (lf 1135030261064368224) (lf 1318945) (lf 1318945)) (node (lf 1531963) (lf 8412724206189379584058) (lf 1531963) (lf 1531963)) (node (lf 6510321697) (lf 96766553096206) (lf 6510321697) (lf 6510321697)) (lf 70926889525345)))) (node (node (node (node (lf 1335443) (lf 141304224555201) (lf 1335443) (lf 1335443)) (node (lf 106113677893785) (lf 8855139800492854706200) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570860077) (lf 9150593983432754987092) (lf 68723570860077) (lf 68723570860077)) (node (lf 7181475939) (lf 6493947549655459119124) (lf 7181475939) (lf 7181475939))) (node (node (lf 114909770817679) (lf 3260721) (lf 114909770817679) (lf 114909770817679)) (node (lf 828759099802173604) (lf 8412679151501408124952) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 96718788228421268288241696) (lf 135803645886484) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1135039063399415980) (lf 90170288537626) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 204823) (lf 3359091) (lf 204823) (lf 204823)) (node (lf 105015240155279) (lf 9298239962830412316700) (lf 105015240155279) (lf 105015240155279)) (node (lf 121510330785941) (lf 2023632) (lf 121510330785941) (lf 121510330785941)) (node (lf 1728691) (lf 6936768495413189017636) (lf 1728691) (lf 1728691))) (node (node (lf 121506840682637) (lf 954849992085504030) (lf 121506840682637) (lf 121506840682637)) (node (lf 103915996881045) (lf 9371756731943835041836) (lf 103915996881045) (lf 103915996881045)) (node (lf 139103053766869) (lf 13959790604) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719069) (lf 140751448621184) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 122887) (lf 3227913) (lf 122887) (lf 122887)) (node (lf 1351843) (lf 6346436649659320827928) (lf 1351843) (lf 1351843)) (node (lf 106115557187741) (lf 9372081032898448162936) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906676901) (lf 8707583860102396117012) (lf 15906676901) (lf 15906676901))) (node (node (lf 5570224147) (lf 3440955) (lf 5570224147) (lf 5570224147)) (node (lf 128655344107682) (lf 9372062965723380514840) (lf 128655344107682) (lf 128655344107682)) (node (lf 9445602264933595480224) (lf 1112492472791433248) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 140203907735783) (lf 13959905306) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 85232590957989897477251082) (lf 3441023) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 62126769446959) (lf 8412724190796216795166) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798001593970114710) (lf 5903624713299868942348) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547861) (lf 13959987236) (lf 16443547861) (lf 16443547861))) (node (node (lf 34636831121423) (lf 1116985076229275688) (lf 34636831121423) (lf 34636831121423)) (node (lf 1466519) (lf 8486313017503677579310) (lf 1466519) (lf 1466519)) (node (lf 69825364418591) (lf 9445804899425009385484) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023726687) (lf 1062971571809648734) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 122891) (lf 3227925) (lf 122891) (lf 122891)) (node (lf 125905692565667) (lf 7822194189957278826520) (lf 125905692565667) (lf 125905692565667)) (node (lf 9298023808194401697948) (lf 990890333708189708) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13355992209000642732130) (lf 114362498056212) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 83418980840616371656237074) (lf 3195229) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 15906250925) (lf 8855193845887406506012) (lf 15906250925) (lf 15906250925)) (node (lf 126458200121478) (lf 114360216117284) (lf 126458200121478) (lf 126458200121478)) (node (lf 70926084186161) (lf 9445804907121590779930) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 51129505521691) (lf 774702708455473176) (lf 51129505521691) (lf 51129505521691)) (node (lf 106114751766697) (lf 8486313014205142695976) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120868889) (lf 8191048000041778364428) (lf 8120868889) (lf 8120868889)) (node (lf 136905708437688) (lf 114362498285616) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 87421577519247) (lf 864793392700719162) (lf 87421577519247) (lf 87421577519247)) (node (lf 8120639529) (lf 8265006135112823734324) (lf 8120639529) (lf 8120639529)) (node (lf 1008928926708973726) (lf 6493974567954688507918) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70927023841393) (lf 130856782774366) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 9961593097067773902854) (lf 3277089) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11342766243) (lf 9150395792063801491480) (lf 11342766243) (lf 11342766243)) (node (lf 17114341567) (lf 114361222938638) (lf 17114341567) (lf 17114341567)) (node (lf 13429788193594314408036) (lf 122055723565076) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2080563219) (lf 3424615) (lf 2080563219) (lf 2080563219)) (node (lf 130304812884109) (lf 7084387479601361141788) (lf 130304812884109) (lf 130304812884109)) (node (lf 131956429430928) (lf 1071960077420576828) (lf 131956429430928) (lf 131956429430928)) (node (lf 1153054011597390000) (lf 999907979665588256) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 51131384569869) (lf 810733704497758236) (lf 51131384569869) (lf 51131384569869)) (node (lf 483379) (lf 9150593959243499175976) (lf 483379) (lf 483379)) (node (lf 14967070875) (lf 8191147079233580695564) (lf 14967070875) (lf 14967070875)) (node (lf 68727732019293) (lf 140749300564016) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10625612834976808796184) (lf 1144046256412147824) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 105016045559963) (lf 9150611983537613340730) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345490653) (lf 999907978457628686) (lf 141302345490653) (lf 141302345490653)) (lf 70926621089857))))))
set_option maxRecDepth 524288 in
private def p34698 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x462e37491898f921b428c3c7310f7146162bc84eea2ab00cc8aa51838cda40528c0c23f057145fe0938206a2fb08fc135517b8dd245e630184f8a2ef0614039517587da12e28b9c5eb0b2542c630790be89cb139427090b0a2e3183c27f516f8a3616528b6c09f22d7181427d5169802a43728b3c01702a544ae167912aa2cb179c27d505385c6414a8b1c5150b2945860199141847e45028afc57f02a9457630184fea2a72114497887b22a5230e48b88c2909b2324426515b8c0215cc83351598ae613ba8abc15700e545561718078a2a7049c0ff5151922e21fa881c66d0582440c15e514f925e237a8a6c66d0da1452e2b99142a293012429d51478656024a8a2c097223e005404751438cda13ba8a0c2e304d544fe2b985e0a27b02d404951398ae61f2489c513b8ae644e62ff85e0a26f0cac89ac66d20f544ce300819f0ae617842d785b10f9e44c639d87b2a25f1474266512d818a1eea895c025223144a61fb91278cda0b02892c0c5224715fc0a75121975201bc4f4511f812e44760cf8072a2370094033511989c643da88bc7530e9e179288ac7530e9e1772889c1e909120252888c23f0041443e1de871d0c9d443604e910b86420242884c1db21c1441e2008150a20b056c86880bb215d21b648b886ca20708fc18051018dd61b42825c13f028203fc82581caa1ff08fc16047a18f9217823cac7950f421c8287ec03b21f70b8487cc23f04dd43de8738066a1eb1654879c62f0a2a1342878c78905ae05fc3418ff500d143be34190ed921e2392875c4a7096a0f32874c38b07120082873cff50d05439614a8252a1c7433c04a50e18656025286fc8330d8620b286ec32b0121228647788a0a1b707440a750d983b6177a86bc4e10b21435686a8fbb0bd23f0a86ac5ef0bea3eca869c0390a4a1332868c05d005605b403250cf83ae07641e64fed84f63fb2866c02b00d63fd4340490f91de243a865c03b09a143261f88134a18f13b42ef50c58d7613ba861c10d0a7142263a7848521111f563a787d4a1831d8c3a387df0d5a1f0285fc6e909fd213e427892d107542f61db83b303e942ee30085b091b3236427550b988fe12ea41fc925107d1d863a68760921324bc48443fb86fe0fea845c3b7076607aa49cc93b12711276845849c8eb71d341f9875aa16f15c40e3813ca16b0f0c26050b3844612fa858c0bb027942be09e90ad9ff2210a855c1112153141c29d50a7878e07aa454c92b115122ee49d88ba850b0a1432850a59a9e056c71750a38e9a1d6a84dc6df0dba3f2a3aec74d0eb90f861bf846f02761d141f080fd2135428639c86930f61427e23e84c0a00b122436749278e72249a1b5c3eb08fe0dac25d488f85320ebc802888ea13b1cf41d5509b8392412e1d7904b10e924760bf8e58872b0df41ca48918e9e1dac3e8458b923a224206cc0d90b1604ec7134929925624a284ccf271e5e0b2c6b950978e721ed21d6c385075938860ad8e20924f1a4c3d941f1914e249a0f6c1ed078607c284ac1651aa5424e1009091908a423e497887a923f3b246d4815b1e21240648e8900907320e448f8702a11b188c328508b919a229e49a88a6a1131ddc3ea48af907222bc1d748fb927623ea70ec1751c39421e3a083aaa10b05a40ad8e38a1070e1c3a787770e410e9e1c283a687570e141d550818eca0fe61bf83f8a0ff1dac3e9507d8cce41ee11f82ba94bf29942ab8a5e90c3245c43047bb8af2053a1d2c38507491ede3dd87070f6d41e63a981090a0e14e283bc74d0e662a6a83ac7390f7241ce38a8642a0df1d3483750718e761ee2250c46709420ebc80288caa07b1d3481e44c38ea20a24315864e826f1c1c38b852a825f04dc1db812e897f130c1d984bea0df0fcc39a875ea0db302c61687ff186141ae1d983c1054541a66078c390fc630ea833c19b0a4a16ba832c1d520c703140a75061833e417e01a8072a0bb0fc4152505b832e415a82cc0e720af00c403944b3826a07741e6421387da084c09a44a5896612941e6505585fa414e0198074a0a300c40d28072a09f0fbc3b0504d806a133a825c92b1165411e3a69046a09300d403a504787e61d82153c2a707861f5a822c3eb07e208d2821c7530d7613bc28685d50eea14e41e187d4a0830bbc03a503f821204d2153c74f0a721c5c3e842a185420ed41534a9b87e61d7a54cca9915362a8c2a08aaaa07b0fd43af4a99a0762a742a28a98a077152c2ab8a96a0730a34311864ea06f1ccc3ac5035805a0b1c0339033869640c6422892f113540be18d86cea05b164c815c84911c7245c47150298e721c82813c66709dd409633084eea0470914390502185d61a7280fc6f309fd2236477888ca03b15ec39041d387fe074c0a6501b8dca198434e5019861a020280bc6430dca193a80ac57f09dd3fce0168ff300cf01740335013814e403a3aec7310eb9404617580748103017c040500f85ba01d2806c3190121402e1f684c0a0131b6c3405007875e2294802c93b115d400e0908200a00300642674fff8dca13f27fec8431ff724b44274ff9925a219a7fbc869125e21427fac90f11de212a7f9c257108e222e492888a84cb12143bb840a84bb097413280209fe30fb411381349fdf0a14327436186c201bc1804c23821214e23a5c7490e96308a7f6c61d0c8d3fae1e883db14fd) (ReplayFast.packedGroup 6 0x1c823d0c57f0f4149ce29480f0a4e31ccc3118642a4df1f2441751a99ff215bc8d4813ca4db221c49f526b8072133a934c5150b21480e7fc856f028246a600888b2a21f15bc882c0bb028143360128064a187013487050b78ae20f82857c03f00fd4216167911a825704a409583cca097027481dc3210125405e01f80809fdb013486e4943809a025249dc0c501e124d62ba85770c721c82499c1c711de24be003807e8d6f196418686b6925b0134047492b8632024a492c03f10863fec0404923809a0c6404a492180c2412a259c105096519ae387866a922f0184882491382b246a2482c05d219923de311901687c300ac85741f983f20f82479c177240523be03090b691a31d247f648c982c24212153c74f054d1d562b2903a8c931d2432446478e92191a3a2c7450ea91f0e3a387c28f831d1c3e0414180c2050209fc061027d04f6030813c8107017c041439386fa0e4a1cbc37d072d01f602f807c810b017c042407f80be01fa032c05d00c901a602e806880d70174035423b91a208ea460c8d11181225e4688896910f24ac44348c79192231a437c8c910dd2196464886490b3232442c48b5925e22d2444c92f111121c6479887091d324d44904837926a20da46dc9351265235e49a88f6917b24d445e465f9276197a449c93b112521ce49d8872918b23bc46248d5922e250a009c925002522ce49688b2906b24b441a48d3925a244a45bc92d11d11c0e49187028cbf241432f450591b61412275c8d709d522d646a84ea9167234c27543af916e0eba458c8b5075d221e45983ae910b22c41d7423b910e08ea41bc8850475004e41b8012906b20d400950c188ea4302142c7510509423628790c2a0ff1d3c83f504f8ea242321b5c81506d540de3a69036a0731d348274a9b8e9a2a6a7f5c75120711f463a787d087bb0f747f547d98e9e1f623e9c74f0fa51d7e3a6875e8eb31d343ac47d78e9e1f5a067c38b019d0ea61c283a88ca31d4432846558ea219527f7c7511fdd193e3a8864e8ca71d443294c238ea6308a29bc7530a6d14fe3a9853e8a731d4c29c453d8ea614f2389c713221d41f6172907c8e971d143a55267813a0c640e88092a4cb0274931c04d2019245635b85c7122a23b648b88eca15f01740b080bb215e01aa930c01f055e054a92fc2d920f5497616c826ea4b700ec291864109a548f62bb923ca4b314542665257863a0f3248cc8ef1231495616c8319047e0ae483d86710816024a86cc5730c024362124c24901b5494e3b882bea23b028c88e52518cb21ada927c0a320c10c461d788b312562254188524d83121eea925c7390f654926336831b0575491e30484fea48b1e242c94275824e17dc103426d84ea0064136432d80960cb4048524389720f8c1f680eea48314242c2523f83be0f3291ec5750e41099613291aca4771edc4f45239a1da1a1246fc8df125e48de43d820291730ebc46888b8a30f20bc8c3883090ff1f248d64869925e21a2420c84110fd48d617191369d2f48d40b581771d2d48d6782815d1d7548ce1f584b8a32319bc8c85231879a012c1918094a45f164c916c207211f423c46f50f5a1ea1a12915c87b040d48862bf81e32441355e74a8d671aae057c6c44e959d2a056c0ba8ea89d2b3bcc0b48e94a45320f4422c92f1089489e2fe84faa44b0e1c13252238ae616ba910c14f1d8f006c0474da79d8e369c0b58d5e9d8f059c0bf8ec6a43f1dd43ea5147841e451a90ec7890d05486e04f9170a4332e3c5c087e71725485e15684eea42b40c41a65213864e0f32908c6050a01483e1f691d9026948363a980490a7947e623e91f903e5482e1f691d90259482625f898288170e1c241840aa40f15e48a15205856a13ba6a9cd5302e605740bb8d5c9aa748140bf816b1aa548166b681671d3142fe30190be8cd71c5433586510da9278e4f589e30fce279a901c4e10f0a48062fc8592a3ff15f427751fd870e102a8fdc32b0cda0aea8fcc3b7097114ee3a9853a90cf219c06e892d10b547de249834ca3eb19c439051f3892a10da89cc23f057d44ce89c913291ff24ac47f51f18cda0af2451c8c9114547be2838720a1ff0c04195866d21fd24864908702a243448458351ed8062062c06280f6a3d7025400d8154a3d30fdc8cfc32b0cda467a43bc8f310ed479e0978a12a3cb05740b78e249083245c42051e3825e259a8f0c1bb23bf17c48eec1270401476e091802701b944960f1912490bb24bc42e4ff19fe20fb48ecc3c3097147268e485aca3af148c28e91a6a3ab14948e551d38076133a8e8c84922a2081a8e7c09f2319473637484f8a39700e426951c98a46471e28e91aaa15744e43e485dd0ea642aa8e2c12301b9470e2ee8753022214ea8e0c56303fd217e492885ea37f026c27d5149a22e177c0478507229146f611f8270a37719bc27751b98ce246ca8dbc245004146d627791b38cde1c82109ca1f04262c128d8c1ff235f219c4968878a35b0cac8a650bb8ae642ea441c8c91105149e293851f2357469c27751a989ca219c4968879024207fa854c7532151469e33586690e4146960ed87a0a347124c10151a1802a133a8cfc2c1003a02528cec3f70581466e05d80daa33319ac2775197814a45aa8cac0a52319464e2bf8150a323091416047a18c0e1e828c7c7090e2a1ee28c6c60b09f5)) (q (ReplayFast.packedGroup 6 0x52c16054458f7e171aa21c1a905e601da873d0e700d54ace2b792b2a8830baca1fc667057d50f628d9298a877231c473543983a2023aa1bc39b01dd50d60a99433803e0afaa18c02b02f601929c3c12102b202ec06e885b1ff63fe49c3542f818a50b620081528edf1b04146864e850f0084874828707991db63b6876f09dd50ae23a87c0a853005400e8272a84f0cbca12c1d90125508e0cf85ae905f20c4417873115355086336925e901b1dac40687b08cab182c27f45338e360f1c299865487f71d9c1fd541f88f247f2a0ec04d0121506e3b187c0a8333c6478e87811e21505e40584890d8641faa0ac73d0ee247f41d9848120fa0e9aa09c46b093d5046383870b0b9e14e41e187d4a81f11a424f540da18a1f4aa05c14308155026330869ea80f1dac3ea5405814e01daa01c01509b545ce2b59172a80300b416a8066a7ff0c64336910d209613bc00e81d127fb4ac48935255a4ce495283dc2d9047e13b42bc857720f60afc18b91fca7f70bbc03c53f989161f62820c03320814fde86385dd09161f4a455c6610d35162e2c588aaa7274e4c83153f58ae6177a9f9c4ed0d394fc60c485790b5d4fbe27685aea56b17fc95a53ed8062069403c53eb8a5249fa9f4c57f27cf062c83153e5804a4f8e0ba8064a647067c99153e182d215bc2c853df91c6163a832c18320c94c46351869d0eda4c429eec1db011d4f6e3d1860d0b6213b434d53d98cca198c9ebc5230a3a1c829eac12501b90dee25b837aa7a7028c82d53d18f92178a9e7c7a30b594f3601286811fea019a9e5c1db20954f260158066a78f49cc39053c59ff622629e1c62309b54f06450834ea77f17fc2d853bd8afe07ca9ddc6610da14ee628e8538a60719b498153b781860f329dac03126554ece3b891fca763079c04753af803a0aea9d6c00700b54eae3118720a67315f499c53a98afa15ec9c553a791760fe29c1c12727054e962e1852d09b14e8e1868082a03313d480c53a1832601ca9cfc7810bf2165a9cec3d70e894e6e3df8a24a73316c42d7873b0eda1c829cbc0bb26b912163bb84850fa54e562468378a727120c0a953918a0e14aa9c7c1c10bda4d1a9c6c5830b024e2a807c035201d4e2e31a863b0e4140ee04c903a89d7238c2755389a5824cdc42c88e6a67748f499d5387807e13929c2c1b9215d403e04c900ea70700fc9a45381832600d49bfc2dd00f14df6088853ca0131964804537b8e72190a9bcc573204d4dde27888b2a4af023c92b8090a6eb0f9c1d4537390ca239a9b8c01f016e09c41c680daa4270c8c909536f8a8e08029b6c1e703d20f3292bc48724ad4dae287853aa58317b49605369800e03729b3c18f26cb03140a95111809a44429b1c5730b5914c62988512a6c3031c9afc52f0a2523063b687b28e072304381535d837615c409e4249849220d29adc4c309bd4d66024804b07994d5e01d85830b0249d4269523f83c248fa9aad31309dd4d4e2b781b9027a46bc1005259a4b216429a8c61913ed4aae2b781b9255604f29a7d1a720294d363e48618a38b146c8e2534b8aaa15741005349838217c49a3d337268b08049a1d15110a94d0602883cca66f13cc99b533f825e2562272c1b909ca01fa99ec0bb01b94cee39093398ce213ba99bc1c100fd4cd603f8ffd00c94cce32c86ab0d01497611f925ca663198480a532f8bd6163a996c03526570bac03c53298576006403c532785fa00cc03c532585d601da991c0a305ee01da990c06510c32184424486b90be21aa98fc2c700cd4c76122862ca6370c5415d531989e6071c04153178ee2102a98ac24300414c4e33293118cc61c82987c0ef01e21d0c1d3530d8e820eb2985c0bb02c223ba984c84d11b14c1e91e87210cca13ba982c3c320fd4c0e19582c0a6031a7435087a30df94bfe2c1840902a54bf616f869ca5f74a2c427c84f00b503e6063851281e703e400b80f2a5f3199c16f82baa5ef074404a52f58b021c82979c69b25e31ea4977d23d09dd4bb60e89288a5d714242be872081d70b9407552e9908a01aa973c09725cb0bac82452e387ca0ea2970c4d307ca1d0c1d452df81464b7617b9048a5b71df434d52d9807618fc26952d79ffa01aa96ac83310624b4e3b587d8a5a302441058094a59f12143bb87d8a58f1b5c96349018c46193a458c90111614b36047804907994b2e2838538a5931984373869ca51713d494552c78c5e1a72962c0b7028103ae01d863f09a6199c11f92bb04e609bc1f280eaa58715bc0a052c18ad6164294cc56b25314afe4268064a57b12048fe5023828e16042c19023057d4aee31d86a10e76134a075c0eb07514ae639d87b4a56f00ec31f84cea56b1f242ee52b38176059409e52b18ef6102a957c10b021e0082956cffb00fd4aae436885500fd4aa605d813ca54f1df434252a585220d2a951c7810dbe1a1a950c62f20994a7e31784ce8233046402d529d8c96133c266929b8e7e190a94cc5e90b214a5e017825b21e6038294ac7810dbe1a0a8cec23923394a4e11a811701b94a4604b9060a51f028c946c2dd20914a2e01f9018a513060c83152878606405a942c49f117a2332941c04d0606025211ec23d00414a062b7813ea4ff1484390527d8c72133a4a0c8c1128149ee0bd802b00d549e6325862ca4ef13a42c9493b830624ea93ac6390c82) (ReplayFast.packedGroup 6 0x129e253903d00d9129e39a87330995099615f831b060101b68e684ed0af215dc03681a10336067c1328f1f11de0ccc411806d034215e42bb832923fa306c4778c1d059e0ccc78f84a7033e168c2d084ed24b60c0415f801909a61d0439990df0446271c4e989c508363e1260ecf1f09da15e42bb806d0342066c0cf82651a720c0c60e4d3991de0ccc78f84ed0af215dc03681a10336067c1328823a20602bc4114c1b91de0ccc78f84a709da15e42bb806d0342066c0cf82650b4616842b9925b0602306c88182bb1e62006439984d298370c0c60d48ef80da168447784ca92673fe47fd84f3126523be78f84a709da15e42bb806d0342066c0cf82650b46055c2b987331e523cc488183031a723e146fa8f671d423dac16b88ee9e634894a0f882c9e5312dc37588329e3f129c38687050aee01b42d18575271651d260fc6e32811208ea05941f0469129e27685790aee01b40d0819b033e099425388230342066c8e685791d7e0c0c60f48efa63223bc428800325d135d6086802093a30e24122923c90471f2c54c44a78af215dc03681a10b4648948fe941f105a0ecc3af426586564b449ff8015003a013402582bb224e0e1c91291fd04ca1b541d986e3209e0c0432882a504e21c241d4406d8aee15e4036832b0f96129c88f945f0f4651d495888231531129e03684a7096208dc118809f036e0b9c16188298af215a48698828939721b4424806a9053367c75f83e11cdd1f2e27685538ea21d3c36a44a7865615d42bc84ed05760af400e8389048a024404a821725621e9c23185b50e8648f4841874d10590eae3a183aa864b0b5c16a8f1e84d309a47ae82d11e5109a616582c71e61043e1628d7481db27344e5854b13a101b619285790ae601b4076810f09060abc95781f4821f03b40368325021e1e7c13485b4821f15e42b9947903ea0f2c087810b15320aa40104269864a01b4076859f04d215e42b98735105a1f2c0fa8111154509a62bc8573042e12c425384b700e607d41e5810f0216008411f82a906022a64411947481db01b419285790ae613b407692b1057e0af41c48245065207d41e58111276d03b62bc857309621e9c23184610b6a0e143a1848303ea0f2c087810b236e48f2036c5730af20c9485e84ed003201b492482bf256212c43d38463046e16d407687430aa64e72036c019064a15e403682db06364ff2036c06d05d20b84414406d84d201b419285730af20064a3d81f502220f2c1df84ed2562449c365931d276f48f43cf85b50e6a2a8a134c573064a15e400c947b03ea0f2c1df8823247a188c2ba857709da4edc367831b271609a4414d1cd10514ede13493b680db15cc1928579003251ec0fa83cb077e13b40368269104648f431186cd276f1b8c37486eb105320a401a80ae905308dc25884b720c20c02411c79f0e7e16d2036c3250ae615e400c947b03ea04441e583c7217a06dc2b484ed10461b449ed8303063620a42cf87a70586008ca3e806d06024edc60d806710863feca3f8ddb07c2373aa3fc03f00f9306e6b08c1b0176352aa3ec2371032151a414c5730af242f42da8c21105151ee2438483224d308639a875e91b71d8ca0d878f11b624f2411c6eb0dd251ec11b8823154751f46108a9d0ac22a8a610c5670ac63082a3ec5490a9e1544555547b80da02baa3cc3c5090e2a62250c33b04f212822a9c4ed22aa01b41d582bf08c64ac2192c5530b6a148c1925477959e2b2c2b28a06a8eb13b4371869a864b154c11884b7045e0c94371940905d64e768e680ae9aef1c9c9ce4d5595b615945044a4f8aca293a69ccd551a72350405d8d769837352c6b08d8b1a76306c6d8546b89da51963a8874f0d990c962a985b5046212c42769465064a1ba440a86d50606149460f946aa8df13b403c8019057d307e2b98c1ea8d715e475f5469809e136aa33c89b108a4f22a31c643099d0c96118946528ce154c2bc85770962507c25384b5045e13b441486cf0e9e0c0c192946928c60afca35946f23a551ce01b80eea8df08c4a3384ed0d9e0c0c414874f28d615dc2ba946f24e951c606180ee9aef35fc6a08c1b1aed51be8e68d1aa8d720a43a78231096212dc25384b5045e0c04052806d09ae51aca36c3bf00a643a2a35c3cd28da4c3ca35546d818651ae2b98c1f0af23acaa34d46710521d3c2bc85770962507c25b85750ae613b4a35853f077e044c086923d048a0afc316802104d251a2a35c5750ae614e408984daa8d301b4180546789da204441186cca8cb08c425a85530af215dc258941f0ea22a643af8754983b15e42b98c1d1dad51865688ac508362b1a60ece871fba3e3c60e8e16983f3e147038e6f1f7a307605d8c1b82c623be98c8ff711dd2a668939191071248f23aac6cb0d8220a22a9c23109da167c3cf8819101e207436694610a8f2a642a987550a9a151c60f4755983a156461045538abe1d542a98c1aa8c7007c00e8019022a0a1a9dbc03701e603c41c293b6a8c31d442ba85730a720efc91e864b0a6d447e2bb857906564ffca2f92b12206449c00c911ea8bf08c4a0f919ea8bb146ca2846758cea22ca956c03f255a210aa2dc7c9220151663ed8618a8af0b3c36d8682a8ab24bc09e545382d215bc09e545182f650c4a27d02b0b2151361958f56a897026c039544982b60b3c034544789da))) (q (q (ReplayFast.packedGroup 6 0x29c96e550f8ad61652a86c66705754afe27992bea563052c958540585ba5012a49c1c109e617b42b59492aa17055c9c7550989e601faa83c03100f154160b69382aa0717f427c55018c1613e2a7fc5070a6d4dde2b59376a9f31bb427e5347858e01aa6bbc1c1268d2506238876707f21f064a087c083e353e40f88d76a9fb03140a6423d80a208f2a10c60f014a13fa9bac31b28411e3e3b2878e9aaf1cbc1ca47459aa6355a074c74301d24dd21efc3df0e8922ee45d9080853309e414c54fb8e560e52a7cc727072553de39e83a6903320641f7875ca9eb04140f554f38e621d62956c7e30ec61f0a866d2ad219953c60078140a9df180411854ed8f4e16c2a74c73729d153ae1f483a8a9d30fa43af54e787d21cdc1d354e588ae16caa71c8c3109153863768654a9bf1bc43d2869ea9bb20fc02d50b98f5e1a7a408c3ef102242e2a6dc34d206201aa0eec7cd03ba1782a49d4930b85216642c88f0a9b3113c25f53c581064f141a654d782ea01a2a6ac34b07b20d32a69c2e70f9553460d494a4a99f064c03c531f805a4c7aa66c2c3226d50b62bc942ca9971eb439054bf8ae652fa883c579032a441aa64c3cd24260ff415c54c7852a0b1c1a754c588020532a17c18d285d010e0208042a987010402d54c1809a0082a5fc5fd0bc152f604f84faa977062c82b54b9824e016aa5bd28b061a52d2489c1630372124c090891291df13cc47754b5a78a0d2aa59c2e700ed529601994a49227244c0ff9343215d52c60d4803105ce01e2a57c0a500e552b6052905a80fb016c19d807ca957026c82954a980660be403a52c587ee4b12a53c49304e9529617c8078a94705c480154a187e20a7aa4fc04d02221362a4ec66d0da9526e20382b8a9330c8404c941ca6a31e149a85497864250720dec045037a01faa4ac01d0986136aa49c8f110b201faa48c2b9003e054aa47c39113b952360aa801f0571522e8198068a91306e4101887b10f221a47fd808300fa1384003813ca90f03240e7814ea90b0f941d2548382ee468aa40c39f04d551fe0c69124a8fb40ac034463d85f6199c8db46378c7a18dc3904915811e02440db8303122951ee04a821901210e5e1eb8396a8f31e2432c90e6a8d70dfc23788b8a8bf0f9c0748132a89f09ec324c61d0c91503e22887b6a81b100415e53ff85ca44e29fec099063201d400a8090a7b709bc136824107421c829dbc2ff00ed4e960539040a73b15bc0af813ca68305dc2f6856b24894c660b9806aa57f15ac45b8ffb0bda4cdc0e0803d274946de11f8401057d447e4968091022214e438d876ea2330b3c033510189362e52871c6350c7648f42d650df859e446285ec773281908d604782350092012c87550838a0e3cc608885389e5302948294d838b2634e695f88e6983b03342894c038c061bbc27c4be1a89e01aa5e7c73b0a552f2e0ed892c979342b40324bc782ea2f16a278068977b013c9a04bab83c605525d4c17902da3bda5d1c03509a5010e02188ae97432ecc2af8baa973b08fc1394b97a37a0c025cac5fb040d2dde0908aeb8722283a574c04d09b12b9e1e183b302692a66126824f0875261e4c789850a8a261a4e8c363097d272e20889da91df071c85748978e761ce4265489585a201aa449c54f13dd21ce2d288298e761ec23e5c1a900f110be26d853a885349d4865441d885210bc20e8bd68c37186c3aa8ae7081e2baa3aac61b082610645cb474b817600ac4e581408c372ba45ca84251741167e1348d82894f068423043ab87562ea45ce840f17450eae1d58ba108362e5a1d5c415084e2e52189d2250da107d608281f484cb03a41d541cb9c02071c759406d983a129c03684ed04ca167c29181cb09920c4c1dc83ed247a20cc41686bf26390c4e13281cb239a132400a8d39094e167c79485250a46168460e806d0aee15e42768133078e0f2c082923d263a1d5454c90e31e6202bc25882328397099429285230b3e129c03681cb21be12d409983cb13a2040a0e5cd39183a099429184a70b3e3ca4292857300da41e42ba85770af213b43ed86a50f962a644e8923d1e62040c15d861b081a12c41748133019e0b0c17088ef088620cc41683b5079e0fc401086bf09ae014c03d874b03ee20a40e5847310e604042a4889304fa191c18988971205224e449827916f5224e2398313112a224c44388cb06fa503c5f0487388e621cc1898895112623fc4658647281e300a439c27904fa2dda0e5c1cb179215845e541cb83962f1c2b08bc483970404a078469119e232c4948873039616ec5de8d77179d34e613285230b3e1684253806d0aee15e401a905f00f2089c173882d21be3cc43a78a9884cb09942da819f1a7109961328f5d806a133278fd2250da9040e08381030041099660e879f0b461e8c41185750aee15e42b984ed04ca134c78f907b24ea0f2c1e2946b0f961ba440e832b015e07d411942658f3e1e8c2bb857909da006401d82650ea23d7454c82bb244a44041804f5d86360ca418091fd057d3c7e32182450c46099678f86cd0d9e48941324f1f8dd6202c18086d5057e0ca48fe4d399046129c03685770af216d47948f31043e20cc86f86e3220530761c58385183a0ec41df813300d930760cd8525007203da60dc6c109b523be37490b1044e029441987a70601208e0d087a70b69) (ReplayFast.packedGroup 6 0x48063c09200ac2f1d1c3a486b0ac2b15e40ca85b0ab3f0e7cacf51f5858246448fa53638bfa4d8aaf6d5ed0a714dbe912919ea36f513c8db86b28a8315049b7561382b60802a94c5ed2a5156760c4959cac23066c2da560f82f61e04873560d9cde3ef485b8ebeac17213488c56018db63f1a0a4c14900412f260ad8bc92c01582624d8206ac0f090401056058be6126c10256038af20552b00c15b26b940ce8199118abff06842da4f39858e3ce2afece8702c23b5aafdc671057557e60e895f2a75f0b0c86e832b0cda4ebaaf3c3870712449a8bbd5e722ed57de092816501b957d60ed8094abe7208c200818709da0542af8c1d121c157be8768686abdb141c07855eb836e24b2af4c52d036e553aaf3c015012e50e2af2c7530e9e178aaf1c2cd0f121a1aaf0c097065654ea78fc32b047e3c7c89b50c383b6430aaefc78902d6164a894c23f225157760c394c4abb7203c83f55d983a249328cdc15d02420e448cd40c381860082aebc7892b7948b62f6934102ee48b28d8c1bb23624e5aadcc16f01b956be0d1839f2b5e007ca3951e9836e47a22e2d5b90b8956a609195a8abab454444f55d388fe1f5a78fc2e11e3e449a81fd08d01ee03c41f3903e8c5b090431653bf8ae64efa09fc1b7027d574632c8682a54b0c0c9529480a1f300cc17190f8a6cb062c9b255cf847e0b841cc8272a93b1d3c3a8832b293957361c2838904e10e96001939c84c309841f284550749572e0c68152ab9304141e651f7859a47daa40c23f290105260858148a9030b84a4055c78376468aae2c2e1226d4a0e0db9282ab87007c1354b9d85c22e728d1c15d23454876166921c9d8f078c7638154ab83423401055bfa5620b02954c159255156de2b795b6ab7b081c8478596ab77243c95155b98f7a46b2994c1a905ce4ca2a92c88d2a2f20fca8b54e5a3da062c2bc93ed29ca5492adbc15f0b2156d606483ccab67041406487baab63126c2f98202ab4f08fcad355af85f25202ad6c0c902a956ae0c985790b6556a60b78206ab4f100417082b8ab4b04849cb81590176219a2e1c1bb0ae2170aad1d5a3069d43be9a0878921dd51be173916788020644a37916700f1568e484889aab4303140c580f0ab3f03140c69472ab3b15e40a852cd8afe4b32acdd39909dd56660ca8150ab2f11f425c4149890605240f7559589360d3aac9c1770bda4d0484791a2ab2305cc10153678af24d9a74cc4970405389e0b981791c6d387618f809308fa0dda464c8c91c3a05b40bd8e989c3b232470e8e269d2b0134496941d09de3fac2eb84de9c4305cc0b68e209aa7018c6a98e94ab1f05cc0bf8f04ab1b06d496681b0a76301249d8558b8ade05a42c95589873e0664ac3c4ad08c5495e276869e9e2b012c92b4ef38ea21d4c02684de9c7307440a84e359c7205fc0bd8e349c733bcc0bc8e389df33be40bf8f14ab0b0bd43d786a2a5fb199c97e55839e2205ec71e55818ea2137aabfc2f521714b060ba92c0aafb1a6c27685ac84db09b4a14836d06ae0242abdc571037604faabcc66706320af2abbc66706325032abac38b070e054a749cee502d23a4aab9c6670d35538e2bc942e886b01aca718434aae306240e88ec70f7555be062818d006e0e7c07b556d8b064bd295ec2bf257a0aea222c273088a1a82a19c667286555ae00f814caad306640e894c4aacf13b43504b9d806e0e7c5ce553b83b6024a966c0c502a90e9e3a083a6a19f433c96654798ea604441e6546d8f4a501aa0ac7af26a7068485d52ab85ae51e2250c3d9094113960ac84e4a407057c955502389da408a8d4c15f26a545260309202a1e301848d44755925a452220ec41d0ea91d2e0b0874a8d6f1b6c35b50e580ba43c247bc75111ed0f5e01490e483e30f5c0f841dd8c0e077298cc02526314e1e0139386864b0b3c1925255877a51b2036c60d00d90e0604e925484770e0411d4837870220da282c4c50a094ab6174953aa2ef025c8bb51b788d64ab21cbc727072d208e17091b688e318344114445888a50521fdc47107f51e860ea87a0a21f059488753ff8cce4ffa98ec66f263909961f38264aacb0424854508d8ea64232399c7330eb5280e39083a104e527ae50189eb0fea2812ab1c579204d558608281f2aabf02a480f555d8c0a407aaadc7a30b6155662bc81890b61555e23d8330aaab1b6c35a55538cce1a7aaa8d4950041553e2b585c2aa9b06dc0aa5433880250cc0a641cf818a074c2568183285e100416d84ed29fa0afc22d82bd039e007400c839b050d0e0e0b48382aa970c6ca06438387060dfc9615005a00a1b327f7c6231fdd50de0959436a98b0314a6255498ae618042d75481806e5202aa3c03500f144b60c7912caa8b182427c50e587020df487255438aee4e2aaa0c579032a16ca0e9c18703a554f60ea953caa7f0b6c1fe8317057154f62bf8187029d54ee33383fd057954e617f8074aa6f4ea48135535800e21ec42e80dcaa6717f427f55318de613f2a97c4f3250d54b62cd84eeaa5700fc99b55298ad6164aa93c0a124c554969f681a5006203142bc91ed01e216cc39e83e705c60e9a9cbc159272d548e17e86a0aa430264885551f82424cf60ac933caa3b1cd43ac551ba29e24242c8951989d21a02a8bc05b0012095aa8ac51d0b3246aaa89c62f099541962bf9064aa23)) (q (ReplayFast.packedGroup 6 0xae2b91c7b108b95c8602684daae3f21a409e571d812e416ab8dc19d276d5c661c4838b29815bae0c496eaae2f19848ac5715870e0e1417984ad08b501560048054abcf0c0caf3571387120e1c9815575988206e4aba5711915224fab87c2c3287d5c36174943f87120e1ca1f570b85c65c1ab84c19127795c1e1de83bb07120e1c15c82bf0cda0cc24edc9db13be106c4f4544187120e1ca2056f98166414a17ec03505fa5be2b82c4e90b295c0e01a90e8ae030c0c15c5603870e0e2cb0156a1805e5a82b7fc2f3035d5bf6b679386adf70ec41df8385071600c40d296eeacb30e241c39658aaeb06dc1c3838b188231140e081550afe318a9dec3bb077e0e1c1c5814d277a55d2b7cc389070a18fc139548f8f12523ab7bc389070e0b7ca1f4ccb8606449a655c15702f6058466596eb19555bd60c996ea9d8f15fc76356f3960e106c57f56f1832a5baa3c7c72b0f1d5bbe09a80eeaddb0bfc03c56eb8af255d2b74c06f14b15b9e07883e701ed5b769588942ab83013457494952b81219e4338f98a54f18bc95385ac90cf219c6cf56b18a4a47540d3857326c213bc2d986250f355a5e43c8200ab97031420295caaaa305dcb584bc9a0f22ba2433c86717925b6c86980252d2e019442491512dce5b72984c3511285223e2fd888e9793219c01280390cb22f2402686a5018a55425e4c05d1d7e3ef40ad8571179213c4032801126115b6e0f18922929f253c49656b785ae593a4a7c35d1285219e7378f99004e0484b6d96e91b3605c44a7851b124606dc0f18d5b0176219c959494f9b3605c432c8d9d0bda04bc309943d12a2253cb5b56e9adb604840b690d11092454449181b704025b9e2fb8fb4adc717c42fb8fb2adb7367c090816d21a221248a896e32db55b96314864eadc7179c4918ae92dc614bc2b9812102da4344423885f009a3bcc01381e309de1a9426d87130c524e640d5879b0b5a145406e80bb1d7d5b8e3528673009a2ba4a4a908d004200ecb7185390222248ab71c70b0e36141cb70c64309955b7e42491512db55b7609396db9f860802358c6b111a623727e1c1b71245223e2fb8fba88d33eec2f68fc287b3081c10083d908d2223ab6cc31929230b6ca4856d7825e282ab6ad02b0b2d5b4e18c9654ada3031c07b539585224e52b67c5151eb95b360f18094ad9715fc0f185deaa8715d4aa156c986320b6c20082b891d706ec9cb857111d55b1e42293e4ad8b14542655683ad0616d2b61c1bb216d5b062bf81e3029d5afe0f192ccaaef0bd4abb56bd818a572ab5dc56f02be4802a4dc783293558f63c0963cad730b6ca0656b7a6ee2372b5ac40103695ace0be96b18f12165ab57c0a109f552462bc819529215ab6050900c86e30b641b84491892249b2b55c7a72a8121be4379396ad5305ec93d96a7a05650f2abcc2df2af12256016889491e31bc497e486f8b8621bc47856a58e2e1eca5d7c02f02de5a925cccb99169e093c5d756a58722036ab51c4ad2c615a861c88258988f311c62283ccad3f0c6497c48eb90d223ac2e3569d82b63b32b4dc105261d1a4634884eeac630c64b184e2d82b605b4716569982da05d40b98e56ad2f056c0ba8ebaad2b06b44bd5693a10e1172b48c11109bd5a3e3d79614a9971e9cb0a479b8f36532aad9c1952b655a362fc8fb2ad1705b4b44c1751cd55a1e16d82baad0b1a342d656838af206aab40c3ed026159fe0cc839f08b554f64c689830fda264aa4dc497086d3e269de81529cb702dca9e4ba9975238fc0b98e5a85370a7414d83cc9e270c5ca4d492f837224bc9ce4ef79dee05cc0bf8f129def3bdc0ba8f88acfb10fc0aa567b878e0ed40985679819a054a143c28705160f3202ac253000e015406d5491880252428d9c40102a9129e2bc81a10802129c0a9879b0f5a007c06691b3057d494e92992bcacef0b7c34f531185ea1a8c3d59310aceb1bcc97e56738f0a45cab38c1bb1bad59be27685b2a44717f4911555d815255729e3c245020a4f1ab36c1b927394ab618b92acacd715fca1756698f5e1a82b33c30305220dcaa22c4f50ae2071ca22566596fa2e0c3f68b6a9c4f389c7c25063831a418ab31c385071209aab30c1e3011d40be336902ea85b0654a1652478dea491ab2ac2db2ca9030e11f953f29020a6c11f803729020a741e68bbd0185597e2528378acbb179c280565b8bce13e2b2cc31b224d595e3e4914d86364532b2ad42f09da503296ad09100c9278e3de89e30fd21fbc4fa4a9b82fe059c75d482fa5aa20bc54d87070fb1594e25b86f506ed59463ed96471f8d593e3c195d086eb0c641ba509d813a0c64a9d4371813a0e04256831906e11186230909d08b5593627988b2ac971e04ae856498c964c72924c2db2491591e36c8fc8ac8b238c2ca56438606569ab20cb050fea2c72b1fc29b062a0dc2a70c0a929c158f632c86d90cfd58ee30585b0ac7305e47c3491d923a39da369c74f0da558de3c089fcac6b0e141c3845a9cfb05e40bf8e7cac6713a42c7563185b60dc2b17c6d90cb258b63c1817921cd574636c95d0ac5705e4035474d8e9a1d3c418562983aa061c2009192ac4f05a475f51718dea45c2ac4c2ed2b1158968c88720a2e302a48b85623aada0552b10c5830e414aae0bf92aaac3f0b641b9561d8c124732b0dc175240158660ad81bb2b61) (q (ReplayFast.packedGroup 6 0x4a4a84ccf551eb21e044a5c5f5213119d6ad88f5502ae452c7a480691086018c8a1857f1d3e01842b4912b1dd20ccc2e296192c3619d4227894b1eb21b7cb1b494b8c0e49ba33ac94b139e19d44e9561b9eaa3cbc180878913a558663be90990bce13fc79f55b1a2963d248a1857f1d3e13b49d594890d361df484c85e7274e3cfaa44cceb19ce4ea29d5c6e51e7d307e2bd857d09da1f243718c1f0d3a1b343ce93aaa8eb460c74f544da3ae45629a9d0d31c8d44ae8958f3ea64b0bfc92cc7a5183d44ae0fb8333217e3ffc27d8f591eaa17f424d8f490f0218a46b988df0f6e12fc4f448df85ce4122314c2cf29ae212c424890f11c64a54274961a8b8b138c2e28df309e613d479f8f4f1eae45ec7ac86291ae6237c774912b1ffe53e427d8f551e4e17f41678f49252a3fd4a6b512b91be3ba43148d730b8a37cc27a8f5709e63d3c79f84e122563c9c37684f90bce17f47a493e502ea51744248e47246f00e44719258a257237c31485c5066602aa46fc6291ae617146f98f3f09e63d3c27a8f5722f63d64302916b09f202a436b86e51e4e3d54895877d0f021e0c7a493531e5d18a62e28df309e63d3c79f8629232e3ba2314c5c51be63cfc27a8f570caa3c9c2798f4f22f63d6424d86291e9217e48c1866d1d3e06e40af88df29123d5418186e521bf13e4b9886d091bf13842fc849b11be480232ac0a729f118a62e28df309ea3d5c279914b1e9d17163148f4f1e7e3cdc02693250122028479392371ae619547aa80252232210c45b8943036e13c47ab84e115d214b486f85e709ee171286fc6291e9e3cfc79b804d264a02440508f27246e35cc32a8f55004a446442491511096243c167809f1dd213c47ab84e309f2473436b8f5921be1e0c94a96190efa3cbc7a496151d3d4e4686980391e92133428a92c0a64b18a47a784f1289948de3148f4f09e23d5c79f8f37009a026c86e46299e7e3cdc3148ee911e7027c5e546298c5213f44798f490c5219547aa84e3013602846b98f2727ca0b3c42584f9121e180c94a8f5891e7540c314cf370c521dbe49684fb0ba22ba2314c6d70caa3d5427184e1013e026c0508ee91ae63c9c167911b1096243c340862f0c523d242fb945d24d6391a314c6d70caa3d540508f27013635cc895877d1e6e013426d809f1dd213842b9936309de18a43b789430a4a06dc0f18e47122e3a7a32acf3711e63d3c2788f3f1eae3ffc4798f4f1e7e13c47ab86e5204a198432a8ee919d6339c04d80a11ae63c9c3948e9f0af216042c18f4902ea4f9442488e32a521df474ad38b0d3523ce4798e1da6f23d22479c8f3264a35cc32a8ee902ea3cfc0508f2727ca049c42491512c12300c7ac48f39e7e195477493251ae60134b308e9f09c224b40db89171c8e056c27e93911c3a1bbc3798e951eb23c9c24d88f31e9217f42b987af034e16c2479c6551dd217e447992369d2b1a2474a5391a04a1b942e684fea64b013432a8ee9264a3cfa32acf3f013e3cdc0268bcb125a5ccc7a784f11eae409437290b1243e13fc7ac820f043654f432a93911e914e9e37284fea7234e446b981691d3e07444968f36a72345dcb8d8e9f02d63cba479d14f108a23cc9f28d7291e73cdc02688f31eae13c479f8f4f264b407c04d96611d3d23ce47986610efa4c947a790151d3e4d7680f8f3ea64b54a479f815702e2026c82b8e4691e7198481286a128ea0bfc7ac88f31e5d48269d484eea133562c473884d004a5caa3c6c0a12a611ca670e840d203e35cc9c88673037615c484c93972af64d747238003241221248a888e32b623d649928f490bda16442c982030eca1ca4247878d274e24c2992c6ef2a894826b9590ada1a63d2284cd3911ff221e48f04e1da03e35cc7978e1d1e9e482484c9319215a4c92904c0a124c63cda70ed2091e5e407c6b9939102724de47a48e1d1e4e426424993191092571e8a882749c3b02843798e1d267247f4abc52099e5e407c6b982c32632210c4248ff922a24c947a7920901423c9c24993b7a7224de413a8f48a64b4e4480f8d732af64d741fb80032af201ac793884922a217c4ae3520985863cbc80f8d73272204e40fb93252e7e3d24a6b884922a20b7c7938493276e4822b9fc5fd0ae65cf634885b0a64b489c0d8501f81364c94b9e901f10f621a4808813903ee00c40d78e47272e4de47a7573d85fe412280fc09b27223cbc1758075002a00c40478e47036e048410081ff0bce124c80f8f26a76f1bbc27f85e70c06571c7a7532581364c929c8c15702ba056c7978d7301364eda93bcae300de2702328c19129490a26144862b0ca12bfe034884b1092243c47188ada4ee1a12438c735272106061ca818110e222b21cbc0d5072d1d863ac87610e120ed4327461b94322a1c20c8a78883b186c20e8aff15de10445784aff8846105c57f4107820e5cf460387ed18615cf63f58803182d041e3ff87fd0fca302a082c105020e023ab9dc7dd13d15ce64f189f8ae6f0f1c1da8132ae6b1e0487b50ab8ae642aab99c091090e023aac1d7332b0635bab99d7331b5205b473b573382e205d46a557318b9613bab97c63f007609bab96c7a3183d5cae0b48064ae53059c165806aac1317e4b0457278a1e043406753fb80664feaa84c03f2a1126ce39a90a2935f26f44d9833f135d5c961c4838705b2) (ReplayFast.packedGroup 6 0x480c2b78011240222d47ac86590c0647347ab518b90a221ec8c5503da4de3cbc2bf865b1ae601c479f809b1be640f494591431ead40f60bb8493207949be32d946f1ae5462e32d8d7300e2171404d8df3270a42bc945803f1d3e06dc7ab80810afe4f9c1818e470cda04840b8918b2c123d62895c65b1ae601c404d8f3ea133188c36a465b9e6e0ccc03880631e7e196c05582af1eaa0b3c88d8847004a3ba4424915110be212c48c890f0b8a2ba4b90852f0c8a049c84c8f570cb2402431784cb099e00e472386db0d6a0c0c4a1851503c64cf474f5099855e3d546758ce70c9645ec7ac8629093617ec7a482070ae617f48ac81572731196e1578f55059e446c42488e310863fec425890f00e2171404f8df32516405c7ab83032286460c33685690ae63a7c8c58f491eb205a495187810b121652157c071055e210c7fd8f3f0cb63ba404f86052aba37cc793928b1eae24be37284f88cb7196c74f93791e923cfc157884922a2210c7fc8ffb00e217144978df301423c9c6018f5909364eda70ed58d2325196e3339014855f0abc32d80251ae5196e32d82af004601e484c8ee9032e387284cc2af21323d2400180010b8a44ac74f920326ba37ca8b7c1a31e5d44ae15780230cb601e40c58e1c8cb742647a482c30cb645ba84cc2af21320bac895516f85d635ca84cc2af213244ae6b9802b26a542669f68e1d804e391a5e5c2ff2a8d0abe1578f3e940b00c40cb932a8d2315fc0ea8185029e005c99542af80e217141578d73013602940538df31dd23c9c3488f49179600c450282eb213201e2502c177140a0bfc7974bcb8d223d2403880a51dd2391c0b88bca8d23387403880a51dd2026c6f985730bfa44ac72381212dfa3a7cb4781931e5e16c40b786912dad44ae9f681a52e79387670e82c300e2029c79380a51dd2026c6f985c5140a551c5e590998346062c7978e9f09264e1481ed5c710a92f2e038809b1be602947748e47024200fc0538f2719d6339c8268c0327523d6427796090cc221e47ab8ffb203128160ab817100f200c472342af80ca4de47a493e3055d25369ec84ee8cb701a4a6b82ae8a271c84290851280e301c401c8ceb19ce133426785290a42275c79f8f3709f64ce427787210b92188c26b4071929a196c0388f3e93f700540288901099d01c672380711ae63d24a18884922a2211c42f817b005645ac27d8ee9025e179c8e2812312b2517410080b7035a06d422385692a9925364a6865b1e9125364a68ceb19ce1334267873f13ae482439f858713db190c38d852a93af199c4c2c66f0c85253672380711ae650c44218ff91ff6161c2e28017002a00644a68df3007e405c03f8303036e0aec15c84ed07ee443c74f8401029e06d48b58f3e929b01c46b9943110863fe4b30808f1d3e06dc05d945280e3237c03848f9835252ca44cc19d29651cb60d1905680e301c47ab8f2f11f2416c018905703163ba403a8e9f113237cc0dc872c913322640268f36913323e4018807520ae062c74f815720b63ba48288f491e5e01c47ab808f012206dc18182c30b8a403c1758f271eaa124c32c86db21e222641a648f9806a01cc03a8f2f0cb623e46f9894d035e2f2c79b494d83c63b1c155809291f33d240388f5711f2242401a807505ba0bac7938f551297196436d921c91f321442e2901700e23d5c186928d1e4d1cb616185c505ba0bac7938f55061a124c36d93c48e47485c04946778db647da32dd2271e7d0abe1578ee880e301c479394f91e7d0f860f185e0838b005426640d78cc24822038cceb19ce44ac774914b1e92035c6b982af038a460c74f856f00e2198427793a907c201a416186a1183e1df44a58f5887c3198442488e30b2a4eac96d4071a2963d248c18e9f0ade01c48958ee901ae35cc15781c5130a251c02e83330b8a3d54167806912f62f1442188490602179c45988e30b2a1df433b878113163d6439f87c9096208dc182d03d105907168958ee922963d2406b8d73038a0abe0b4817b1d3e419472341c5a8ea14548a58f4901ae35cc0e2884300d25cac16780231eaa134c330948909dd07168a58f490ade01c44a380d71ae601748958ee90b8a33ac6738ff91166195c27781c50c5e4ea47aa82cf00d2212c48792a31eb242c479f41c58a2a0ccc6728ce91316134c8e5872d0c3e00541508e470c664f744bc910f256623d46f98297052611bc0e288ae81af417c038d14309da15f42bf83e11ae644ac774819d1d3e416c7238f2f0af615a40ab914b1e9219d41758f550f1201c406b88dd22dd035e2e28ffb1ff2443c95983f7036e467c89392871be501c60ce8f2f1e920bac7aa878900e2416c723806102ae17146758ce919ce007415782a9048a4f743908df30e4628144a689e113ae0c1406b85150e7e1d0c2ca89fb13ba23741c78ff911664acc32d81c528d6087e47c863281af2e8c4f6874113ba103c06b89e9043e25ca502d07520e2134a33ac07500324af21f0d14309da33ac67383e105860b3c7aa93ab27521a721f0d14b1e92450c2b4815700d2212c424890f11c656c47aa86750dae0f843be85950d0e162631796c487c356c40ab914b1e9201a4423885f10863fe403191430afe3a7c2b4912b1dd20ccc352961b081a0664723802b221e0f8405d81b721321f6c30387c9128227e450285890962))))) (q (q (q (ReplayFast.packedGroup 6 0x15cca11539189e6017c7fd88b300164cda9c4c6031f194d7632c84f12aa9480e0b484f5037243c442193e30002000c90141e583ca101c96651c582e247129a9c19f22a94bfe0639274a5b70bac333807509de006495882bea5271c6c32152878d9a401490f526f802a3cdc266516f8c1e473289cc49b1f25447e32c9456a15b00d480950998e361c24295502d85aa1b6432c9734a03f40dca8e91caa0074374336832b003a13bc04992b1224d3d6611f92529eaf13d49d14f55807213325cac49b024e2e527a7d05f09f6169c7ae46c18d823faa7a4c0a101213cfe31286938d264dea79cc04f0192136408887ba9e6f135ca3492ca9e5f08bc11983ed02653c9e04f95709dd317449654e9f85b6552a723c2cf1e7136f617091389b0b36f46c286db1b7d37ce0bd902d24f535ce0bf8894864b1b0c24487d284d30c941344ceb8e3e14ea673c3f3154521b623090690b8711842e1448190da41a4230848090db1f943f687df1829171624383308b871fe461f44618ffe1fa423044818fca1f7460844618fea30f21ecc7dd0fce3022110c3bf0e3e14e20e9c3b30946120423041bba96a0202039c5f1200501c60e98d731e7e01c47a785c519d6339c1108ee9006a06ec72383d91d3e048479b84cd209a170c6f981c1215e00fc42a915100e6029c79396051eb218ac7a481930af2147430484ef0c4a4e62315c171271d01ce0388f3f03a635cc01a8f370b8637cc01f81bb1c8e0884774812107b23a7c7a793a100e6542c7a445c381361ca21ecc0711e9e06ec72382211dd2074c6b980272d9e56920ddd0ad04423ba40388f4f07b23a7c2e1885511de06ec6f945c384423ba41ec85c31d3d0f660e98d73006a08847748f3f00e23d3c2e2818b2976512c0538df31e4e0704857885522a218ac1ec8f488c571494a7243d980e23d3c0e081d31ae617b4a4183d8837701c47a781bb03a635cc0188f3f0136407c3968f551e5e564c8098f268b87057c0388f4f037617b42b581d31ae600c4436915111c64e74abd820104061644a9480b7022e105428a916f01e1088679b8f3f03a635cca568e47014a01c427d87291be6049482f81d31ae63cfc05280711e9e061410782211d3e071c4ad41d3804a18ac7a485c31be63cfc0388f4f0b8a33ac673926f1c8e00e426684cf0a2a148429491af1dd2074c307911f11ba239c9438ffb109a3d5ca8488ef202e01948d381b71d3e0c0c0ab928929fa160c84490990e41447e79f80711e9e18ac7a485c31be649bc7238039099a14548d78ee903a6183c7ac85e90a42133c2b58ceb19ce4a642c7817f02d21e047978e9f1eaa33a49c541d38c563d240388f4f24de391c01c84cd0bd2170c6f98515235e3ba429084cf004a33ac673911f1eae4a1c94c815702fe05a47978e9f018a074c9498f272516214442291191eaa4bfc9c552939e7e01c40549171095a3d6481b87d72e714a1e0388f4f0c563d242e18df324de391c01c84cd0a2a46bc774802519d623744738ffb109a23bc94580651d3e3c9c0bf81cf1e5d447e0388f4f0c563d242e18df3235e3ba42b58f3f223e13ec27c858f01521b944738f272c163d52937c62b1e9201c47a79201a86205ecb53511f9e7e473427c8f590dca1e047aa462b9e7e18ac30585c31be601c47a785c519d6339c01f911f00fe23bc0db8e9f249a56740c48579002e006c066963b0b5e133c39d87710e424f0c79b511f8b8637cc8698e471e7e18ac30580711e9e33ac673885110d24c2c74f81890af258eca4385af0e76147429c8f3709b246ac26b84ef00a25b92315cee921a6391c0388f4f0b8654146f945c39e7e170c774809f00e21ca479b45c3804a3cfc0388f4f0b8a049c2f88f3715d214b4846862b1eaa1ca40508f272232210c42488b722a2238c2e193911d3e391c0b6928723be081c7a481b709261eec0ca8f2e8e532ba402684db223e13f2315cf3f0c561e34793462b80e23cfc7a78f3715d2423402684db19d6339c3948e9f2402391c01c84cd0042570429485210c56588481252019e7e01c47a787291d3e3cdc57485f1024e07dc068812f240213e49438f490af218248128f5924de3d5a943c56b28b949be3ed87bf0dba0a9c55d52019e7e01c47a786ef0dca3d641538f570f7e25d427b8aae8d8f1b1c14696e4a35f4b040ba938911ce000481ec84d27c533a62c195ca99cb46bc9cb48b583260bdcaa343d9a8de3cba187c62f17450abe175940880e301c41578f27061e37cc0508f3e861f3cfc1878f49055e3c9c03885c519ca33a405480a71dd235cc0ba93e50bee049c01f80251086211c4248ffb107e454480b81bd00b609e41ec465b8c964a6a187c8b51ae601c41578f271e7e02a477481270bfa196c2e28ce519d213e486986ed0dea0db4723812f1eae3d640b690d1061e17ec4218849149a3fec8a881bd07b122d61578f2700e2029c79f465b9e7e0abc79380710b8a02a40538ee91ae6405c428884521a24d4a157c8b51e92196c6b98071207a026c0528df31dd20abc8a58f56855f196c6b982af1eaa4a2c18686db10ae22848fb8f2f231706a4895c2e72a8d40f6895865b1ae60ccc038903d016522d632d8d73116a40f477446d58daa1b3c3e486fea07b01c40528f3e916b196c6b982af1eaa01c42e28f3f013637cc02f803f2316453c81e8e9f02be) (ReplayFast.packedGroup 6 0xec1354b57973209b41618389070e0e145ab845d06b60ae25ccc683274a01c45cc8683014e1bd4379826d05861c643868389070e0e141698cfb0572510c1ad972297331a0c3798d2e8d075bdc13682c307120e1cbaa86831a4209b466e82d518b12d5e5ab82d505ae33625abcc4d05a6313a321c4ad0c851a0e13682c307120e1c5a9426da8c61a0c389972104d91ece38c870d0de61bd43d9426d84da4d5468086f31a19190e38c870d070e0e1422e845b03421ec21a9c60103b644fa136d35504da0b64339826d1a361c3438e864328c64d541a991a11e9109b668d935528c60284824867326aa1c743868389070e09b43218b5380765d5a136c3b10e1a4d5437a90a328c60ef41c2826d05462d4c5ab8d3496a72ee45a9963b17352d5e9aa9463077a0ec41c2826d05460eec38c86830dea1f4c5cc8bbb173e58ec5ab4b99a6aa518c1de83b1070a09b415180a12ea2196436b87bf0fba1f9c1c3838500e2319469580291732439c76386050bfa247aa31d4631a355c061818925924a446aa31d46300764d541c483872e025d5eb31835705715c0616c9354a8c74d5437986f52eae5d4436b8389070e518c01180391a5e32246328ca31a6a196427a803f223658b44218cfb1ff6020416d9700a8c71c3438e9462aeaf4d5416e935507120e1cbaad04906ba0ae2ba8c6831a654d56341871326aa5c84683574b8bda553a9aad35519e55c2e88d8ff520114d5634186d71a66322418684f5251600fc0dd88512912211488d970b18c9357618684f50375235e30e88fd11ae18ca665c5db15451a0e34194412cb21a0c1d883bd054a0e148b0871d0e1a190c82646839a361ba437297130dae35746978c8907120e1c01f8c65210a212c421890f1ff61a0c2718ccb202d1a0e7fc8ffb0d061df469a92950f06349c67d96f1196e23bc69585fd0ae616c40d081a719a213946514d5d8dda33ca4f0c03b2b9927764ee840f13c12c7631d9354961f2c74587974b16192c766ae8b210fee2c726aec7fd2ea1261634489849a7b232469e8d5d1a9205646b656bd8eea407298ac6df1ec94256388852a9a7b34f484a8d3e9a7b05c40af8d3c90c300ac430428ba62a090c14582b8a5eb5af467492f4963758dc260491f923e2c6c6b081751d352c6e58d891e8b7b16f456d4f1587923c52b44d6891c6d2c6e0af81691add21860bd943110c2038a572c22b104e1302355c6ad0d562c6a561c81f097d16f657285bd15852c8e3f987e11645369e00f82c093df3e140be816b1c4916ee210974e8b7327bc2dd89ab0b7226824f8cda71f1916ee2dd85bd13e12c963f38b24aea72c3c58887dd16255d463f98b1eae971fc4ba5574f8fe63e4aba6c16702fe3b224f7c9f913de16fc4d1518185b24602ba5cb210ffa2c427c4cf891dea3aac0af8f869f133e2474d816b1e213e260bb815d1d91333663081ea997f08ac09a4b838fba2e0a630cf89029931461f380e502592bfe16b878915fd312e65f8c4b18c205dc6284cbf997e33e40b98ccc997f05d40bf8cbeae93012c047427f850609faafbc0270a3657dab4bc1b912665a5aba3c5c9204d1b2627685e5218e1b2424486030fa540f681e88e6ae8b180c37b568591ce220c10055358bea1e04ac551998f0245ca147c4d709b2188c14787211202160c8cc5533a7b25a145d1407383824d24a9a8072a92700fca4954179ffa4cda3aac5fd0ae6027c0ed95332a7652fc3aa941726c55d0e0529054ae831d6481b87310d3547469f2817523a15cfe18d91f084ff09fc010573d883203546ab57398ee61f4292fc03b047e497c16c95fb0cde5cce93a84290e421d0c139520d925a4834047425b8cce0af212ac02900b5001612d800504a95c563bd92bcadaf01c4b53c2951ee15a3e018901297272e3c3f28b92a0e714a45d14be98e0e41ca38dcbe9081e302238ac71b0e2a1612456d14f121222b2b29d645121958fe0e081b91da11356846802109aa044c29e563b849e01c2a83c1a32a0d58de1e083b3053d588617593ecac37026c8085355a7524d52b0cc18b22a94fce9d493f2ac17068c895468b8d1613bab02c0ab244d3cde3118f36a873027ca1c530b80724e2c26752bfa57e210c9f24ff7a6163fdc47751b3836e46caae5c2e7035d571e3db89f6ab73070403940dd8176058c06e55b1865e0252a83c2ff2a0d569684491268d971b2c7f552d389124b4aacec46f210156363f68c3297af10c420f8bd6aaf70484adc555d881247d2aaac0ab2a0202ba834c8170fad2f762db90d488231044215842317b91186240906908c2304aaa5c3b5078e04d2a94c635260d542e01a82eb265652d6824819f016552ce28a858ea95f0134a0e95f50169522614a80709caf05d40b68e5689031ef424043d98fd20f623c7c41b0f1d51d616c963ea8af02a4b295453804e5692a19c2e928651ade27a86b6a72f18049cb5393833a5c529b5c0c5272532ae0b68caaa48f028492353618af64d8274fc66d1d3d3ba60888ee8821b04349b5491589e22452124c02f04914f6eae693daa6e3005c9b8539989da4e62a11c57727cf1dcc27753c590a2211498f5135860644d29dbc185295d4eae04d941d2e421b0427e53a3852a009498f8ff3108e0024a6e5369908e20fc42f936900b54e762fb8bc4927715e401c8525225a419c10a893aa72f)) (q (ReplayFast.packedGroup 6 0x30042b28bf88eef1ddc84492250fa615fc862552987c6113425d552381aa1cac2198180aa2b422cacb428d8d9a0a34368550d8c7e1a726a1c17102ee350aa7cc02d05a2019a8dad339236953b62c29142a9d7027c27f4c438502310aa51c2e90d3d523e3b687b0a0cf18bc6624935a3aa419c92d8934a8c715dc3b685b2a767076c11853a3985230ac3fa8c049a6b1834a7649c38f7e270a0e9c66705d242e20b0c15702c205b474d93a327663afc0e98d351d65510e91e85ae9a6b182c03d8063231a474c01d925b0152555431c8d3503d64ed4a02d23d2b354ed63a9875109ad074e9d1815702f205840b68e9b27663afc0688063276a3acc305955f0cce13bc03d918d2aaa24bc0f594951d5615dc2ba87af05d2559ca86938b03a60f2419853dfaa86559a9dac16102da3a6c9d193b31d7e0344afe803f024a00ac9da9119108e20fca44805aa76b46340548ea4a7674e8c9d9816d02c23a6c30594bd1bb54ece0b08ebe9ffb44647fe9018a74705ec0b08ec8a7270b1c9d15355986230cc3fa8c0aa65f1b9ca04462d8c9618b28e3d23d238d4c9e1db83b303e51a3634684eea1f3068ca524d0d85c608fc68690f8a5c715ac3c0932ea46758dc91952d985d6199c195950d057a007404a92b1a562409a139c2eb0cce1a84019932720fa4ffc11f90f9064e112c5dd827303160f9439e83a8a587025cb8d52a9832244c617995469e631db489845d78bae3cc2929c47d03e546a633086e52e81468617b8078a30f064ca02515f814e489a86bc2cf2012241c4888ffb109a406400091189e930b247ad4eed832e4552773c2c9052a32ea772d2530d3d3a4e0c593b48c9b0a0432682a48a171334284850722863fbc26b427f807643ecae790cb0a1609fc1524a03807649d45014dbda7d613326bac8ef038e15c405d971f10a1008e16780231e3134d626685070a12142c26b914309de08f4b724cbd8ce2100c6de402380460b1c31f80708f5315ec27740238586199c35082c3058e0b2c3d48d751dca34d4a1f86670efa1e643d587a51dda008ca86940d1d36435c8af8e30804735d416382c305961ea469a87a51dda1eac3cc877d1dca32f4a1f86671dce38c48a08e9b1d2615bc8af82bf07ee3d242b7800300464b0c7fc84d311ba458a8afccbd00320914390852109a5450620082bf048a4bd2773c7a51dda50fc65e87ab0efa199c199802b02f6435c74d8401057e007c12282432c46121c032884911c645cc77381e30662406c77150d782f600ac820c56f1e9317d46c14d7585860b1c1658d35088b18f42224d35a56e3b823d4c6670d4259a43d48ee10076475411f972f1a1b4b8c13944458cce4ffc11f863f0076111267dc51d2a5133be05584fc8c9b0ecc198405180a2193426d4ced8dca1b42672c2eb2a193366284852a998b15ac95187810bd64f7c4864cbb8db652da65bc4af105532c62d385a10b564722656c6610dce55fa655d0492dfe417a639c5232a29317e266801509b1314e01c84d326c22c72627c7891b053136b0387208edf017cb2647298ede1ca2624c3ef214526ce1f788251365311e3bd8147283d311623f921e9887121cae44c418e56109c1c947378e6e53aa089c1131ae92eee22593b297735ce4448869e97574c9c31f92d927b216aca91430f8a2a0c3a078c0f101ea0e7c0d84b9f8efa360a5cdc0bb2351236632c84f511b10e1e68d838719e5174667291e0870f174405181eb070e0e2c6448d0709fa13e405485e719a22e6c69595031a4e05d49f281271092454410081b70372457c65b4b9b99a24afc69390d3194632ac9c145d183d617425ccc387071615fc5d54b578f92461a5a9c77d22c5278e012972b0f67211c42f8643817657da1aac15b037225da136c0a129f1028e0518c5903d60ef41dd83b1077e174462083552a06434c6318c4304da02a462481f32a5655d4b018851188e21a42b892a88ba3028427e4355814631640f583552aea31241c4c0a909f90d560518c5903d613f40518c5907121334620803f0072310c00a8c5f03d60e1c1c580a91892314c0b8812106aa4e3c43d84f909b2318c43485c90ba24acc0aa8c448713028c62f8c5903d61c3438f851504da02840548c41189255d427c85e70a5600fc62483b1077e0e141c58039026a049c077815704020d6643d8879229e3fec86b807e86ab07acb2d94a284db028c62c81eb09f9028e80780a32e060ef41df8052814700d438c870d07120e1c1c2971901465bdc16e928d2026348415c8c7f198a0d641aa914119ba190c65896fd193a5becb05826c8c87348438c870d070e0e14b7a970904db1ee41368f84814707ac38c870d070a028c96f9393249e190c9e984fd1a421ee468a8c9d1f0a523c66e468386325c92321c0a3208116a6240886d183109b616983aa83d707ac679826d058650fc2d4826d1a5e0b2403845a983d609b416183bd07620a945cd435b814a5c6a0f5c26d0d061bcc5cc81eb18ca0b5469741eb84da0b0c0f5836d173601c20f5c6830de609b41618389070e07ac5a98cec83d71a0c37a86f30e321c345ab87b104da0b0c34186f30dea2d5c3d9864307621c3485183bb0e321bb43e98389077e0e1c1c296f105720d5c1ad83191736116c63981eb19de32ec65685a90372278c4d54b5784da0b0c1c4838716a62d5a5cdc389070a) (q (ReplayFast.packedGroup 6 0x9a4087859e9563109ca7d4a9f876e0f1c15247658a7604442f043f98eca119420a83f88b8b0a042e24a97804e55ea547c4ed27ed297e16b8a5e8b77199c2dd4a8d834234d2545c2f529bd0bf617e8baa95130fb45724a8587da32fa51bc42b17ad21b6246886c8b871fb42e14445805628da17dc2fb088929f601895a094f711fc8344a77887e311a2ebc50d0bad29ce23f95da94d30064808405580020152253d6eb094d297e015962c949f00acb07486d890221b22e1c6d70b8528f62ff90aa90cf07dc4334a3785ae58ba51ac02923350f4e0ac91b083f30f4c0fc4a2d838e3a6a3b5c2e724491cc6398876b0f6128ae27b861894230d9425f48d5891641fa468c091042e025244fc3d1188121de0e09334902b0fac58d48118e860eb2402c00f04a51dde1db90b48e5f356c6a381651b351c9e57d8af90fe22bf2380d6f3081e109c58046c382f2225235dc57920491a562b985230a3a46d2323c70b2d49186e0c381d1286516ee20082e9286916363308cec8b171bbc90d43e1a02a14e21cbc3e1072e05cc0bb816f1a910a36146904f0d99156606b84ce8a9b53a483780f48977369c0a944839eba413428a862f2bde165223dc6db059e3574186800120650ca6194866d05820aec1fe830088e7505c868446dac664a52226c3f118850f8671a83971a7e05f46b643d58ee21ee21e7ca5f0ab215945d643af9a8205c46be4397872e395c6a18d88872f38d46b343958afe0f821b7c47d08f6024a0fcc72b04960e4c2c581f886d701c41788fc486bf3d7484c929a864b0fc4099c10302650a660a18483177509e61f5835f097107c612881f0844f0f8c22684b883f30cd414c41818ae616c2080ca370201035623f88150302035462285d5045a0dbc07e9039154507269ac80948303431423f881527ce1f4a080c3d529f5035606a82e7102a040462290c52ba504061b7847f102a03f426083ef020206042ea84f71545060685e84ee82030dbc40a818101aa02c408086c3227906060e4821708fe0dbc40a84c1076e0354227843d03021f542ec90c483031b0c3ba87cf0301072623f881501b303643e9418183de054c00f912682771dd4277410185d21bea07ec2272015035606a80d98eea4f9a06ac36f08fe2054a94836b2166274411382170eee12ec1e7822d03ee204424687d5064a1f4c2db91930d7e036454582790c5e1a5449390bb01fa07246138beb162e2acc5a48c370b1a0404395813b01aa06020e4c1c903f2108420d8af683f33e4c7c787810fe63aa45a0813b1615072658c8b4b17aa2fe455a41018832106c58c40fd96f62d7c5c385bb08d903661b7847f102a54a41b590b313a2089c10b8777064a1f4c3ea84bb079e08b440880d901fa249c0808a8d0ac62fea080c1010ace29ca080c567150e28442a68a8e81fb1a940e480fd165e2cec59c8ac7145a234412788fd114e0e5a07ec27b0e921a940808bff17b62a345e188d106fa03f40fc410182022f642b28a72820309ec3a486a506fa040407e856517ee2f0446881f988e622c2080c27b0e921a945448a6911a211cc86289030baa22e40808a84839329145b2856516d103661b7847f102a54a41b590b313a2089c10b8777064a1f4c35f86a50faa464c2db84bb079e08b40fb88110e9e1ef40f5848d072a07e41d7869501b2431498e96bc81b31f543bb83250fa61a5c85d81f70d4a0e5435d91930582006434a869704f61a942db801f01de43142ea861b01b207221d7c48d06de1ef440a847f2a5220441b590b313a207dc116822709760f3c19287d30faa16dc10b877723261a941ca83af03f115363f984331f2507260e48a7a875f09ec35d86a5232616dc23f881509760f3c0fb88112a521d3c0f582c12322440c8a1801f003244cc2ea96bd01de503c30d80d9039229dc53c854b14fd0726237837f0e9203f41d78877039204ec579854d15e90366237837f0e92036407e88b9075e221c4818877117e191c0e4870102760fe420d8b111642152c58440d988de0dfc3a480d9020222e41d78887120621dc45f864703921c0409d83f90836288a06cca9d153e285c39f80d9152d186e13d874911a2240ca3580fd020229dc46888fd114e093c39783930832186c2b08a2083f311bc1bf874903f21c9c4028ae116ba294c13e80fd200e5cf2402cbcd1aa907e656b8a4316c607e45ac472785861b5c2dd8f931eb60d3c44f872711aa2b845bf8a53100a04ec2c695228e4f11b456d8a4d16b607e613e81f88b77106420d8ae3124e2b72236c2c30dae3e4c7ad87f3069e226c48486871f1e1a5c34a8b84872b0e545948b270aca289a1caca2b0b760e5451d8b2d168e2b3c06a846d124e10645a68a3729f50e563938a3515962cfc5198b2b0832249c06a846d16860e5451bc8bb114928d651a8acd124e2b44a30974e946b10647c987f30aca28d44938a3c8b772cd45988b33158a249c2dd8b369457234447e88a7146e28ac59a8565166128de397824f07261064a3b42798fa61afc3ea91930b6e0c945458279169228dc2b28b4084f309e45bd8a4f170d09e653e8279186a2ac45e88bf9162909e6237837f177e2f4c58b8ab304f2106409d973d01fa32bc8034bbf977e28745e6c41902763aaa5dfcbbf0aca2c2a5dfc1f904f215945e64a7d977e2fac57b8a7d17f309e40fc4a8b9516) (ReplayFast.packedGroup 6 0x1a6c3d2946d17ba1844b328fc8a8ab02d4784892d02ea05144bc510da6623ef47b48af51f0a33b4af88f08983b4b44a3d8ada923b4b4410b8adf15aa0cfc56c45db9b3e0ccc1c386e70cc2176c16182d125923e1431a863b1516307499445db9f6a00b433086e728ca0ccc1c38067108e212442f915111c6176c703803f123a3afc5978fbd0c864084737491d9f6a1984373946506660e1c90f933125921a6c26584cf1f7a0bd43be851500722474a8745db809a0c8488685db12863c247de81b702ea477a370c6730d4a1b82676c5ed19d950ee91e9026a86b0ba44d652f39de61984b2492f2a8671b9c35d804d0642176c88689432776122ca4f81eea8534fac9b0540f916e503aa0bc84922a24772a07c52d0b81176e33086e70642250c36885db15d14ffe33086e728ca453416f973f25fa487c91253f782d624ca9cec03f10ed4dfe1c8851b024621822a0c84911c6454442188b702ea0704279854125814dbe43d887910d23feca2a51c78a46471a9acc5f702462e6a2a0c5412e954d360369026a6531b9c16f973f21124532402c39102f2201298ec2d1058e3d6a094c037073e06640949470a5ff05fc44a902b2531100e174840297c315bc0b48be0900b20140704d8985d636240c28076a5d705f424a878522e650ec5e64e998be63a6296bc02d005639125e9c16b1ab50e2e05a866121ba0ba45e9438587160e141df83b12ddd4ad6330832b26524b6285cc2ff217122ee175932b003222ea516c1c114594ace015962aa55f044c29e529d833a3e1294bc01926554a1624d85f9040549fe015816d25ae4cda93bd72b27c63a6a6dec0391b791b867e486e10dc626f2930c49b0bf230125a9cb530d3549260ba939c88770e3421d47cf8f9e1f1430a524590ba222471c45bba71a16ea90fd38d09dd487636b93c0a437026c31b486b90d64aca8ffc5f7024e2a42288c0210a22033a8f9c01b029947be1d883bd054a598a8f6c3c1209e40128f4d4630851433e0628333070e00ec176839f2336581c31c942886e312b411f953f06e251d414e90ce889b08cc11b844d06ed47660b681731cb146f63c191f2a32705cc8c951b182ea05b473d519b99d24facab7491d923a05ecb1c519382da39728c4c17502e63e2a676c1f72906124c0db8ced06914506086854696f700ec5bd5139847e32f45ce92ff00413c7e3368f1ea26715bcaef4405830e10140a8512ba44a179287dc66523fd42f633390bc97a700745e950bd85d2503285ac48b2b6142ce05d816301c142ae0db90f0a14f0b7c997507f986a06d2839d2af03e541a61c88179000540e69b791ac88cb105423250338f125c1487250218072156280ec5710e9647a485b50119d4a3fdc729500bad6a0552803c17f2ce53d2633691889dcb15cc88a944c9177199c85c87508f1f1e3c45d89309d971a843d286fc96af4ce45ab4e97a28619b45b14e57833a529271cc02f02fa0b141c88805058a0e4494b4e29833a44aa6f5c7411745369e04b90529b130bac3338a691dc935b61798d678346551a6aac2e3047e2d8c2774d4985920b147c74bc380624cac0cb8bc29a871e24b19921c9a83582c7ad4d358f123e4a676c303227932fe1879550995f100476340e9a1f603a48de4c4782ee529a622c579032a16ea621d4d31f19149e2b9911522b2069429393ee9883124cad44c3797aa3dfc24b8f5a986b0b6c200948c984f51bc6f54c1d8cda2f4699c8bd098034bac8a14bff801e5a825fdc789006a3d7426785150c5e48e4aa84191a5520644059905e97f3460c7654bf7974641cc93f4beb888e0dca5edc39100052f5e333902097ab124c89c4bd386560aea5e8d465203a13ba5e6c2c507221e1421d4bc38166404253eca7d23da0f9ca7b4bc1a57645025dfd34d0bc9100e20182be9777100c15e4bad82d23a6a5d5c57f2cfa448a5c3c6eb2cad2e1624390a706612d8eb8a82be8c6f2d8c8244273806641f49ff823f04e6022481380210ef6144431b4b7ba4b6133c2668639238d2da6885801d2492400a5b2c8e110be000a5b1c2e720051d463338ee48da71d443694b5f85e61f2a5aec15726fd2d6e0928e3c96b300c45a6c1a526fd2d2e0b18d74969311fc4079406968f4db40e44b438aea147460e4b418ae64ad259fd27716a92cee91a96f895a32b447704b3982fe491259bc1b703c64acc74d4b35830e100471c4b33818a00e40104b31830653f222bc45729ed2cbe0e384f302d24cd2596c58323552cae39f91ee963706949f6857916352ca604b8898964f184c4f94b1b818a00c40a7936b03e649849574a019f2a17a47cb40e38fc61fa450040df8b4e1694231400381c6000c06f4b19a64e5a6c0f943e5890a460c844426387ca098c1d34b178a3a16ba58ac80920fd2c461e080510fb10da61b492329617487c9f387d4961300ac0b0806a960315fc8da4afb8bfa13bc8dd911527312bde20081872ad60b02579c2e105b652247b082e105d22bcc16d82e129123d844fdc4d913f6135a57ad4891ed12bce26c84d7002a4a72572c69524452b86a448f7695630f445584add85a63d22568d46f1d3521de0ba8876959f3f547b886db1fad2b361db91d8959705bc0ae8e28958f3a5c7c24ac583225bb255ac2cd1e31284640e8a1095673da4b008fc48b3f08ac805446588ca4a141fc410f9f1e)))) (q (q (ReplayFast.packedGroup 6 0x547434f85ef13b2574c4fb4bc3a1c655f2178c32f1b463ee45e1856b2aa60bd41788f851e86302e0168ada8eb31f6c3ac475d8fb62bb460387bd0cea0fbc605875c985b1f7c3f28c2e985318ec34d43a78c7e0e9a60ed51d206e132a60dd6e509bd2bb63ed8c2d2ba622445764c078fb6301a605c7db13e60d8c603c7e315db2bb44ec49f78e020d8c4fc87df13ed1c06380958d18111d76624875d0c761a8a5fed3b51a212ece5fe8bb31a9d2ff60b08dad02ca358a5fac4f527092d16984892c945b28b40f68b4497cb0704a9593431d3104eeb9c813b0fa12f7e25f8c3718092b6e3c28ada916753e4815900690b323bc42c94448d4f01747fd88b30d4e405a5eec0af13cf0a8457a89bc89032f747b443cf879e279a083c10709022f7c40087ef18752f7e240810718261f9c6074bdd8dba3f1a5ecc1611cdd2f4e0c3967897873ee42f58fc0976739ec0b48e2e95db1f5c3e883b30e0e428a29fc53f15da05847304bb1859a46f25d2d1831d2d2bee2b98afa84e751041394b3783b62cda590c71716412e868c48ef88a1f005c28747eb8fee1faa380c7f90e012d8eb8d8d8896571d4c595443189da2d8a0fcc43103f12e0e8d4832e95df0ef45774b67ad3238d25b0c57b26bd100e33884029423114450840eb85f603aa065c57b01952d4e01d973281e300dc0784b25883e2502591c4ed2a652c86387955c8dab0cbc36a4afd865e4c02080c41b02012bc60198d0c91b3017c46c4aef878e3c52298d72524bd032e065853095db14fc0b481611c452b6e0bf8d8295ab0ee41e482a4865f4adc197453f9b2235140b28d588a1f143c089853e9537088c11685b093cf2e84530446988d2279cb468f06945b28b4b388de48ceb30a433a8c2a946f30145d8834116f9200e3fb880293d748643f087f3172111a62348f0e93cf17cc2f58f048fc730b461587e31809107620e8f8493bf005cae146758fba30b220bc6751f0910462088f92881f105c20749ddae4e0082401c7fd100630524edc9db067e0cf456c49db95aa0d1c57649d9a746276461787ff181127663fc87f70fe2301a3f5c8030fd63062380c7df0fee302a20ac70115de2bf420a8af092f30cec4bc40e393d6038cb9d89e68857107c2158bf293972ed45d987f5174926c690c8b8316fd122e2458b0a93175d4c5918b2516410f669aa83d9185e1f8c603491d8ea656023f4c0c52ada054a20bc7e9082e272a3f4c9d90846277a38dc6e70e362ff2373c6e7084e106c5f946e797b210545ef46e193b6277420a842713b1170e2e18f8488c31b842308dae8dc305fc0b38ece8ceb19d46cd817d1a8d19d60bf81791cd5170e54d8bd31b3516a6ab6814e8903041c8368c290fd23012230c16b1ac9104673e8d5102fa36ba1d5c411075628dc5f2841717e9115e24085a908c2170c3f88c168823123420883aa865f3e6419784570cc22d4c19784570dc219848c290250cea0cbc95a84568dc30ccc1c38ada88af0cbc4c5832f006a4094330845705d64aec48e4457865e1b841978333070e0bdc964932f0e721b9c812866116c2115c4d88bd096c30ccc1c393fe96a70bfc3e590b9002a006460d8ce48ceb15dc1758b630cea0064059819f26552b6e81297170cc21b9c17b932f28ca5cb4978864b250d271605989bb8c2626e24d8c64b0d9a175426b498b806a0bfc33092bb204a541c48eccd91eb9115e9929328882726f45a88b6700de2b7c20c841308422d845b68b8b07c6115a370c6e11785093e4bf898b049e25e248dd0492a8e0614059476fa43e41323b4d4891de11b8e018818b00f11b8696c832e8d77122ca03432f80e20cbc7cc45db8fb61842207c9c5138e103c4e4432f9b3e0cbc2ed8cad0f5e2bd415086bb015e4094a1a82c719e21b8235dc32f0bb61ebc77990250d761b86161970f27bd1aee0168067065e1aec2ed8cad15ea3afcb8b8661109622843d78f691f7a528c86986d71cde0d2c94190b68cbf48a4035461f95c61fec56d45db805a0cbc7c282d10bb65c5c30f816700d6210c70389331f79187e35d8ebe8bb73e14168802d065e50cc57a900328663e1405a934d286640942ba85771de61aec68d8f691d7e3f249c59729092a4bcc90e884a865f367c2ed82a115ea0cbc30f80af0cbd187e30f85db05422bd419780af005a3e1468d8d1f1f6a381cba68ebf007e25e459781b320423ef230fc5db05422bd419780af0c3e197e7b482c72869187e7da85db065e0a840578af5263a3e14016806710862124471866109de05fc4bc814713624cc42b489490ce61a9468d8d1f1c0e3ef490f876f200e26ec30f87690cbe246c370432f8bb60a8457a86e3065d1e960cc94368dc7013433082c3058e4c7492c8f651efe4374195940d21c202d4a578ea10432082c7b381690bd62b6a1c5c30328f50d26026941d25ee02d2197d0250ad23bcc2ed8af50cc2346c7da8f692236212c42388491142217c8a888e3065e3afc0b483491f7a52bc06b83030c8640d473786d716a6472a1a4cebf02d23da402682a115ea19841a4838b0f4a528c36b86e3206a3f2418185eb18391e963be87a522e63f221a4cebf02d23da41508af51f0a33b48038f091f921b8c801832b123a4382197c5db1ed23ed468d90251de601341508af50cc24cc490f8fbd221a515497b8303065e40d41a486d7091a) (ReplayFast.packedGroup 6 0x86c9cc48e7963e089461544a98af614ea251c4a909460f32441c4d9292a277232ed2a709a5171e34a84cc8923061c11943138cda0c4c88144758ade15ac75841bd805a4d1a041d46f1eb5011e27985ed0ad64d0402388dd0cb24e42023c1c10ad64d040bb88dd11ce3fec45b939111064cdc0de80830b8e19741018047285611d42484af981f23da2022c8a112323fec0224adf859e4f22549ca932259298e2f88a62952715e401b818f26d641ca531c4f30ae205749b791a293cf1edc4fe47c589ae51a435b46cf89e61512365c1251c7d1516012939c8a231c1484a442d885a109c57c44b9809a00d404b91772e3a4124a0e892d055a075c154851109dd0c3eaf1830f1a850f5657495e912850e2e9be920c85e31b2c4154241988200ac974887a81f33f147de80f907160904b008fc905e2395c91a82e3047e450c48d843085e33e64b00806d2c02367c8428847107e210c7fd80251a3e346c01d8fb50a8a19b41788e0709e600fc80b8b2f2a120c0c19e8ebf036e1b3c02d8183018a192c08b92730b510bc602687c484830e2c07c824126a60e2c07c82411f7a3bb472b8f85175e3ed4737856b0f1205f424142419f32367c07c84b9210a210c7fd82411f9201b4703928b1f8d0906842884710be212c45080f9071612e41208f85059a3f2401d9719009a3bcc0128f850c1a24d41ea8e6f060604940bc834b052208fc0368021211a4dc47f584de84830bc462c8da518ba0902178c2cf05e23bcc4f344b99f7a03e425c838a90d721ac32149db807644e24e7c23f2bf2277225ccd9f1f6a0b3c842856b1096212445088e31f3212e42f48b391f0a06644ed92a5139d276e6cf82cf05e1273e6cf804d069251ec75f816916190f566cf8943069206dcb06438b81f23ef41c58fc907aa3e648268f5d135f3cdc94d43d5ac0201b46cf90851092238c4218ffb00e20b2457a82a11f6a15ac7cc84b90bd22ce47c284b103320f54b00832b1b3e0d24b1389da87ab02bc703952f135d0e2e07c8af507160f549488baf1f92381c65d806d1f8d0f561508af501f20e2c5d78fb51c523e143c48b8b20ea2e8c39d83d487173e6457a82a101f23ef44e78b5106020e2c0d08adf1f92367c54684710af214945ec438b95ea01c46cf8fb517ba17a4026903507162c9a209cf3b072239aa1eac3d5082527460bf89d093cf3f2468d824093a351f459c49c58e164a4a2a2cd9f1f6a39bc16796a889733ed4b548e6e81f33ef44f38f9901f2580468d8d1f1e123d7428a84b90a3a148c29291ab1cde15e4a298ebe89733c242f88b3b0c263c2409382a115ea27145e48a4c81f33c244f384b90a8a03e4292812f024e2744a688f85059a0b8c53149d185422bd46124545a0a204bc093896e81f3279c5d184b91f3200d40598ef32e32151492d94d10c723e1491e82cd092603e4097812714c62a4c03789d10b66207c2d740f9a4b62e8c31c923d006a069481f80f923d1151602682a115ea2dd461281a5207e137c5bc92710a8a2e22612c12f146f049c52844b99f7a279c7cc86130be212e451b4b2785422bd45be44b9806a413425c8f5c946f02cc59344b98e7e013457497212786423483c85070a72135494d825d0a560edc1e1825f2b5e12e451b4c078a9e2ada5f2c1c12b252c9e3098be513e5279e7de8f991b3e02d460389e7164e1494097896f1817049c0928e36980f5804784908510863feca958fed1c0d279e05a8bc313cd2c9e5938be58be217a47824bc38076133220ec45b08392ee62b585e90f12163a5dbc64326e650f23f4c4090fd12bae0b78aea975f0b0c166929d2a8d2c9e05a8b26964715ac9244aed8be2049c4b64aa1a1a63e52516c121272527e629584cc93ef2a842b38c248a1f007c28749cf85920b3c6b847c5a26e57148d6832b21c243fc3e292f7081518b68d3862c916306e48d1485985620aacb6e84ee8f5f0b347c646b7a11a57b235ac137165511ee5ff8bae88ef14748dc427ba37213ba022c2cf0db6196418684f521ae11ec80c86b71eae535435a827b289e011423b88b08ebb03849b9859484e33af4b7e8e6c84831e9c92d803b09622a34238860d0aee15d491e883324ea0904a74906f04e101b6036914285e302bc17846a38056547a2ddd5e321e640ca1b5c5550b290bc617089ce81d70cbc075848106d61efc4fb40eb8fb60cbc178889101d60bdc96f803523424ff40ab85bb0b563d722ddc7db08d216ec3df8a2d03223e147848be51c0d16ee1978fb91e1a382c5f2803f1f0a4e3ca8381211ce503ae17880eb06d61efc2f7832f0fb622446cf87af1f0a4adc03882d105be2eda075c36b0f7e0cbc3ed82f111221df419983871f6a367c68f856b0bd627e40758f09013a381c42c80251d7e360c56d92fd02ae16ec7c240eb8ad605d46c18b13005a03ac038436b865e3f1a178c333070e1f6c19782f105ee4b7c34f836b0be611a46648b2286d71a8c31d87db17720dac6038c490ce90dae351863b0fb62ee43ae8701189230b2178c32f05e21efc1b589f78bde2bb21b5c36b06660e1c3ed832f1a3e27da1b5c2f10f7e1f6c197836b21aa2bb21b5c2f10f7e0cbc3398fb51b3e15ac2f5875d05ea0dac6058f848ebb1f6c5dc86a30e0230cc31d87f1189230c2178c2f10bde0cbc3ae42f1865e349419983870fb60bc44fbcbc327b2)) (q (ReplayFast.packedGroup 6 0x13d4352886fa1a627ec296908d03ee36c46a585f1270621bc0ab816f0af23ce43dd81531b160ffc0f94aa58dea55121b6c24d03ee434c0518d93270631546a2912b02b235648839491285a4c9c18b83152b6909362fe857321a613e4913836d0dea0d9c0fb812f00e2049c6dc85fb149a2984126824b09de2a9453c8741130946a627e84fb0c121bda8d0c5fd030121be6a58db110de35828cac6f303a5213e01f928b024e00a414a884e9e6317f49118f310301235614a8ee284cf23542ef40dd81ba3c4406e82670d4a36a405294ad22e63e8a546c0a52519037613380dd1ade1a947808a8d1e9f413401a89fb099a1cfc3a994950a3a044c29c85fd22b2540c34489850c4a07ac37b94d124ea4e643e38793032652fc84595150ebe20b2546c0a71e9d0376133919521a6099c8d08d3b0c161a946328d811a96319c01f8125004e4a2c42888531b2a217441f89fb00b613e4a4492b724b600ec8e986f7099a18e428a8b2b247a1e4c54695591b1603746b051a383d6182c405820b15c9202e0f5913f0d2a202c9b151a184ce10b6054918c84cf3ed478490d30d4a367c0cf924f1ed239bc7038d1f061a4a2c0928027007e214442b88531212228441f805b2912551c17e94a5209a0b0c37c8fc515663e143178267069a10b43435189a446147c57d517389fa07ac835d04d13f600d426686b5a1321ad2345c5790d16556246ac8d50bb920be835882e8e9b0afc9628020889b12dc1bd874d08992ebe7ad8baf1efd44362bc910ca273146cb595135872215bc3aec0bb0eb9366624d8d98a257361c0b78d44956b2ad41648ee0a21b064c2d84bbf83c62efcb654ba5847e0b8c5d24e358372584a1fec2db07fa5cfa441c8832b812406261931b12010c9e0f483271285178e01c80e7099917862f085e30af638d287fce2921fd38d62be8e348c9b193457c49cf8076276c4e74b178a72175c58b51039cae02cca5450ff8166237a879c035009a4134441d72111063facb6650bb9dea43e471e506f80660b8c11f906ea16f44d40404d5d852a3572837d06f00410c3e8a78909061d235e16183412a8e055c13a464991ae1922855c03d04a901160229084a12b1b1c2774d518cce40546a85081a6724c2a468d47b11a2041a83ecd3d035a2562720c127024a3902839c303295d41be9f694cf2e4d41b61999489054226f282ac495298d0fa61f483cc961b12545865021812e4082774cee915d140fe29790c68ea34be41ae8750a067066cb0893ef1eb12d563c18b54a0434b6c4964e9982de3a625a0c31f284928f60cf90bb272e18042b991151e622d0451e5019a4b619b411f91430aee15d491e927524f12d068ac8669033e4e5c30090bb27323cc42978b4084e709cc82a4f15a94a3d6a789c0b3025e25924eed15505c652d248ec1a12a91137e93284df26f23c521b8c09d06e20e0211ed015006a4ce4337823f123a2d4c11e852f2dca135a1e4c2d725650e6611f82d91e2606244ee84ad2b4e10041e48398912f148c44b85b29ee74ce469a862c9bd70eb42918dea9eaf5bf47664f3783724d149c24e498052009c7244f33860606dc29891810a5e44aa796c39114b1247600d801f019a24745a94f15809a248cb4f9577255a130cb4881ee9df31e8c3788c0688b712b422d4ecfae423fac26541498076013418c892324ca08fc0a491809d9714742984e97a22a1a5273ed37b0995129e16a82d71e65042e883942d062e042a22dc2db094d0e661cc845a9c7f0b5416b8f2c8217042c0f9469d8cce0b7c34e4e35a15210a2711d27527b518b621492750a5218b49f546b78e72472a0ebc04d283a250c96881d704221ada70ec127024a38ca6c4c66705d2409c9f993a91d951ade01c86b69aeb423429c8581029d0ace1598b329aa30bac6a8464d8bb627ca137c03b20fa18fc172823f0c9a09ba1d2c84510d20e949f144df9aea248a1ccc401030e208caf9839909da1b1ca3c81530036137a0e7d3b5039d301e3339676874f4ed467640f78072472cb7383a701ed1de63bc8c069b0742ac49146cb824e1b2a676c63b19d935d695895788297052c81344b3aa9612ca6b2c5210a711a76350869d0de24ae26a8c0350cce4aec27793390af610c400e8245123a1c826a1c245057534d629093609a2355b4944435785be199c01d863f20fa54341ab925c9a1b1e0469a435f86be4132676d313243d32b628a8f5497930b5c5e44c49802e133a620c2d713a130eeadb9373267930ce31c942924e930c699c8b2a96cb05c45b29550985f1484294934e8e0742043c3877f0e0530b60b28d74985713b457b425b85be096a612c82309da50ba603c77b09dd2446b8682e90cce42f420082bf003e090c12283312aae0f141d984872c461eacb4986a091471b6c4a5830d1222228c8fb4bdd85960b346d0447988f211f49664bd98afe38722ddc17f059601a44258849121e238c2dd4bc9a1ca13a44e845bb82fe16ea5d7c7830f0a3dca5bcc2cb059e3e3a5bac5070b592ce61c8817901b51bfe167804500cd1bf637f832f0df90116425804510852c9e165921500d12c36165802b02f2536a34fc7990d3d1c2665e87090e0a1ec2384c23f05c25c1c65e87b10e161c2450149f793ee15446034a4f82f61e0493d8a4f109213a4b2249dd85c206842bc95f308022f4c41184a70cde) (q (ReplayFast.packedGroup 6 0xc34163924c808b5b5c3528acf008a3dc416394b6808b3d2c7928ce319c20112125c24b010a017c1d18593015254c41bd45c18c7614a48e5437b887200e41bd843500e23ec47d686d9005a17021bdc0a909ea1a9430784b70dea0dec417837905865c02322c83125a620ca2e0cfb10b823eb22c9c0a9087254c42c9437b8152183c25b882f06f5164e01c8fa3086b10d42664439815245aa1d1c3a3015254c4054917122d601c401684fd0dae10e42c98e870b83196416a97348b27146c9008fdd05aa293a21ccfe124023a2a1d1c0a92a6202a43528fa309fa27ec37a916b054e01c473b8fd11fb23f5422287bf05aa3e1c16d89d48497021412583a30871150e2b58907121a22dc47185c10a864b8a21cc0a900723654266916b086b26bc267424b810a092c1d1c6f30711092e042824d015213d46da8d4b0cb2146c6ca84fd0dae1bd48b590771b7236c432287bf0d624b8a042c0851e11073ea00884911c6211c41f884b118a243c16a802d02fe1e243818685272a2a62042c0711b3e021442d8f68810b367c1d18333070e01c4016808500be13d47cc81cf1a3e00fc3338439086a2a2c2b78169165e5cac7e48fbd109217d469a88e30b261df4125443980720b7c33392bb007e347c0168f8501c205fc6b98fbd266a210c45993f7036e3f2475f8d110c6a23c20e7c439039e3f1416d819905aa500442686a10d3a2362350d62712a51a762b78ebe88733e140bf84f5007e00b499a81b71ae6210c7fd9017109a1a9421c8183018a41940a794fd0ad24b3c7e2817f25562364356895488733f140bf8d731092238c1b58ebe886b0bd401c86671a3e2f0475f43a380be3ed2125c2f50332561c1d19313163a1a8208dc5210999038669a933927161a74629408580be13d43528cd31dc6331c6618e371e0a35ac016817b010a038477780b1058e1bfc78582e912225a52070c4f500be334c77180851ad63c1471b851b005a0b6c056812f007e0494a18886112be211c12594dc810b38dc782851b1ad605ec0168cc3198e3e1444a81b505a20e444258843108e5aa444688c51ff6217c783880517b642cc070811b1d3602dc003857f02a6448c1fb81b7087210d404287850941216e9e2928a8e0700fc02d855d0ac6165a1b5c789226615bc1b5446f8cb2146c27a86430ade216c42f886511b2452487888e1098e131423787030b29334e02f8cd31b3d49e628d8895108e217c0928bda912b105c44a8f8499a701c47da8e6f0a360494a18920110c2211c7de839110be3e1432196291d7d2f6e20b8bdb1f09333e6698ccf1e321bfc778405fa1a6017a926d24d037549be09286c385a21b0c425884717ff223442f8bff0b1241a25ffcbff1671202e3be95d080bf161c06e805f00e2202c7298e3d1cde0b1c14a94b70c16493636b84f8901704949258ef11016199c9bc8f771fee4614752480b824a492c7b4860b19ea00b427a86a51ef6500432c82d510863fec85781b709f21b5c37b90f710161df47bb95591fee3a9202fc05f249a38f49378e6ea49b017c0388333070e161c06e924d24de335433396750c6a18ec977524d89ea3c24092924d1f0a50546228fbd1fee3afa926c6c31086211c7fd885f215e2ce40db924c88b71efc4ba405f80be38f42168e6e80bf01c419983870b0e037427a86a500be10b466a8f192802196416a884b1086243c7fd90171e020c0ca4a8aa51e3a1b64b5b93cd1dea18bc16d9687099657ec33793d680bf161c06e8f0909ea017c7e28d1f007e0494a0082d51086211c7fd883f10be01fc12a81b7249a2ce47c281a108b60b6c0b0895304912ce60168b38a49b02dc05d924d1d7d49be305955e95d70b5c035473d83263e1439e8aeaa4bf0374427824ca4bb044c29c525983ee06e40ac8a07170a2832925c029007e0a5497d521d824e48749c3473d875a1cf43a195aaa43b155479b4f2d80de3cb290ac127140d483675096fd1c9947a60918aeaa257405479e49bd83823af2427c84f0cef1a9433b81f705fa26f44ee467785fa4e9470342fd83ee1a9489593a51e9e47a4186928b10ae2284a688d0b1f020bf433b8faca3d34e947b0512b83ee44ac82f93fb016544ae0c981a52281213e895884f03ee1a9470389bd9e9e3802427d12b03ee1a944de950b1e9e01c44278f60937b07dc35289bd1e9e01c47b08ee71f5926f615081f70d4a2bd437c80b3156626f2895d12b116a544470348b585ee4fb4a8888b5228144ae89580352026381a8dec41b29e144ae856912aa28339bcb7e8ebea25700d45af8f8503ee0b749f694cf025e37ac895914105a639bc796c1231e59450673896fd1d8144ae72296fd1d390a6e4fd84cd0536474a126c24d1b5141de93784da849b03746cf824d1e73365418a81f70156489c79c4315862a365479cc6a518a3474c01d89fb099a18e428385390f9b0f1c3279468862b365419986a523a600ec4fd84cd070e0a6e31c8c30853353a483b917c819717f42b991150076496c16c823f236a1a5457280cb21964d8c14c8317062a0a6c029917d004253a4628914085334ce42fe8573222a460414c844b227e492c3e68a730dea0a6cb0f4c558c12532a437c1c118a909366cf80dd1a7609340fb80ab09ea1a946ca922710dd357e05586a5235131560dc8d5e849b093469d436d82762aea126c36d049a) (ReplayFast.packedGroup 6 0x44c3f4d1b907c11d460af8f3684a301ec126805f024e00fc6cf80711b6a352c28d82510c5636e41258db08cff4e247c94405880a3142128c1710cb21b643c0939f11ca2384487885f2c9619fc1288002833b34e494c40c383ee01ec3f488f10ea207dc03d819d2e86030a478c19d0ea207dc03d805f10cb029497241d59cda190c75e419d91e2367c3a88a050ea20bac432819d00f6246c0ea48f183ee01ec48888f1274a030a478c75111e224463a892df1b3d23c637980a903ee01ec5b1805e90cb07dc03d80dd0fd3018c061475190ca01ec0fb875100c603743f494ad014a161c35291731f592256a44924500e121963f48751014a4124161807b03ee018c06e8587295a1a948b988651ec232ec829948890cb1fa454687508fd301ec0fb875100c603743f488651cae22547c248658d4a0674348807b03ee1d4403180dd11b24a2c4288909007e252c7a082c51ab91a4636b909b01f107567de8e6f185a3afa0cec75110ca067405281d521f65c6c33382eb14d24af20cec8650ea206744328751140a23c4432807b03ee1d4403180dd12221a4475f4911a516214442e8643193a35447cc419d833a2f2a478c75110ca4b7c7b448ed82fa1ac2432c751232e2192460c94b0f12594a432c8650ea2230446cce291f0923063a8807b03ee018c06e8895a5162144484889392963f12432c751232e1fa20ead4ad0c0a02940ea857f030a521c79748338a360e8a3f4cf69251e1d423b8ce450c863a723a8c1f700f6030a384c2fb0e111c6616f87508c7b18f448846ff83ee2f7a372c70f0fd11ac601393d48d0700b481644df8a86137a0e3c495038d040e38b810286e31a0c1b840f9866603e2075c5b701d51a7627692868c8b1c6459041338e1a04ca2d9c58117a516361da8aee8a8f163419745438f1a0cba292d01b065d11be497832e889b4e9c19743999ffe0cba147c6e5065d09be9da828e838f05f45e641038e1e2cb2061c05f0d4a071c061810308de0e64352826f0c0a00ec352844d00764ce492a8f6123a61334317863921ae34c49f543998d4a0e64237c26f08531a946288f610d4a31448e9862f21ae3eb21ccc6a50732161c202826f004a34146848f610dfe3eb21ccc605073207ac27c4399a672181401d86a523a6133431c8b2b053a27ec7d1429d8ae63a5a081c0c300be0ccc1c3810283eb224c4fa41338e0a1c2c38385290851040e081803b0d4a0b648e984390532314423781f50bce18bc1ab84f51f623e9c7d687bf0a8658f2081c10300761a9416c823f23a6190414c843918a24abc0998fa283eb02a427d413386ae02a43058525033624ec49a83990a8e0f1425681f4820708fc16c803b0d4a474c14c843918a24abc26685b3020604cca2f829d22f916ce551860b1f4511be30784b70dea1914a2b41f583ea08ca061c1c700be030c352826f05373da49458851108a42147e240c380be0d5c1998387038e017c14d8fc506660e1c23785b30d3a030c7c2469d9f7a15ac2f48c408b6739bc9008fbc88df0ccc1c3846f20ca16cc061cd1f01863e622d9c025007e08fc16c858709ea3e142e1843105ae4cd44928d1f1e663e62237c5b3081a58a4737817b1a3234742378ebe8b67009401f823f05b2161c27a8f85082e0b5c9559335124a347c7cc9647036e0c0c30382bb207e14c214dcfc51f6a434c14d439983360b6483d90330b6618344608f5885373e6473782d9007600ac14d8f85073232f40b0803f024a0194423883f00b60a442668d1f0a3a388a14dc03b09ea0b5c4928303099a347c76541c780be1a940e3803b0d4a319414d8d94889b27ec26691d309f218e40f58c30880b00ec4fd84cd23a614bc320852a85db0bb425681992b1259fc20287710f621c14385873b08511016054860f0dea11321bdcd4b1b72358428d85f50f020e8a0e3cc511b2902162c1840480bf02140e3805f06f61a74038802d1e2233546688f170ad617a401f945d165e38f43588e9a90632ccc74d482f8cce59d416f89008d3b01c40168f11199e00b427a8f171e3215ac2f482d5007e5aa449289d1165e38f41818ef52caa3a6a2c9c02d1dce1a72042c37b010a071c02f86a500e23c442c980ab105e3c044fd974709f520be352870389fa5d1427d45938d4a164c379870313f65d1c27c470386660e1c66095372ce9164e0168f19205a092c78e437b838e35ba125c6f522f1071e125837b038e1c0c2c9480582263592381c30d09ea01c416389248b27017c125837b038e0e1c7b88f61276a3ddc038802d0b2600fc59792011d4a394c358c667243e49aa2c9c6a5292a27ec038802d0bd215ac84684f51ef600fc16a8c4124022cbc4928f5b1ca63a941818199285e1004a23814c838f01c412684f50b263604945924b10aa15442b181251b2a23b49da8db118ca352caa78039038e133c33386a1a43e358234ed02d1efd0e8e2b7864326e6163a1bdc0850c0a092c1d1869d0d4201c41bd838719ea199c81393390f5215a4601930b1efe394c2fa945c8d43181403886a106f752241bd46a180e218147bd865905aa5004425884709f2243c42f86d70d0243943178f5b099e58a401c8ea50c86394a34ec2a10c0a1a740388d812912492c2b385630aba2dfc5b98c032a391a7603885939b023b9c6da43a3810a017c12696d700e23dc41bdc03f09ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18ec9838a07037232d2417c24b01c20ccc1c380c300f615e435687e9832a50b40858719819a2bea356c0c3039e038412590d306660e1c11e8081204e1ab2372cfa723b24e0a356c2f50d5317f488a869526c646ec73e435da7063a0490e8ed28217042ca4842f597523e3c9c18e8124de3d42125c0e1039e08f4093808100c6030c352835d025e1ab437288c9035a092c7d686670de620bc9568a8b05ea287c50e87d30d522892125c333070e08f409384f50d4a27ec261801509b620bc12546e58d5a0b6c0e78333070e08f404084f50d4a10043508fad217a0c0c80b88512d8e3e8a350d4950ec21a84a0146ad81860d7409780e1039e08f4093808100c613d435281b516ce256437294950d5a1c64125cfd504963b5a372c081047a3e8c7328f8126fe01c2356c333070e1d8400a84db00e220bc7ea8f8f26fe3a1a1aec07b01860ccc1c380390d5a0c5c16d81cf01c208f404086a5099a133c39f852113ae24041ae8fad0de60bd43f4938b02b605d4659435d93f6525427794692d0e14e42e484fb06ba13e2356c6a501c200e40e786ad0dca02040618d53047a1334267873f13ae1fa47c78be92536189c95e82c32632210c7fd8bf51d691b96199838713f613349da9495099e044c283873f237214e427785c9086213ec1b384f88d5b1a9419983870072073c3b0808100c6030c26684cf0e7e14844eb86ad0c6a1fa40ab8c4b0dca4c2a3f4c039099e0ccc1c3823d27063e9c68592088d5b020411e80c31dee4e0c356476193f613349da9495099e044c283873f0fd11ab67d48d0f16011a7e9da956d04f503860e7823d0102030c07090d30d5a1d8434f8ebf1fee39ba3b0cc451f891ab671393830d3f3f149bc8fbc81c3030c03d808100c602b40e7823d024e13d412d80e1025e254c4ac81b50d3e199c5458619111e25b234fc9551e81038627a823d04b60ccc1c380c300f600e4070831785b60314a17965519d2063420084ed0b020c5c63094fd057e0f2c9e3425b824e24bc7da424b8bee1d42070c1cf010208f47c2817327060ccc1c38f991a3e3f140708fbc839f092c12d90d309ea020411e869f0606030c03d8063015a196435696551f0a3ed403885f7135e073a356c6591d7e480c7da469f924a0b54038425b818601ec0408063049602b411e8127025e01c416a8e6f12be49bc34f424b84b6092a353c2db1775092e040823d09ea01c4a0082d51096210c492890f1ff60c0c5fa952b215e3acc7d381b70afe30d47c0964f04963ec2341c6150fb6049c71f8b6722364e0c42588471e8e39d45ff867e84b7020432c8673047a049c012803f018613d4352807113f65254a0082d51096210c4238925121e3fec41f830317ea54ac857805b036e0a4412d8039099a133c089929b0a4218bc31191bb0a724f3499985690baa1ab44ab86a684b71a9416a825b13f60ccc1c3812700c604bc2619583002e1d842fb91d10d0612344ea82db036a286447891230c063b6a4eaca6112be13dc1b947619d923f44891857f20fd096ea4a89fb06660e1c869825b025e005426d87611da2441c4784761954a4ed419983870bfa489ca81869506ce1d841e749d1a1a63e8a4d7c6d7179125560168fb727c621248a8884710be17dc0ba80631ce2048c28d91c528ba08045ed80b70ad246ca4a9c16d2d1124ee42388490ad2246e42f915111c617dc0919139238a08047c280b7236523c673f8f8d02461b0a34fc2db1f090bd617a869e916b4ed426593d90de3166427746b592e22aac27b8ab68d430afc36382b88987133435a84ce85ef5474265425ba76a13340898695277108f612d808100c601ec02f8333070e030c3528cd5047a3c0212dc08100c601ec02f80c30d4a096c16ec4051e01096e040806300f6017c199838701861a9478082518076314426693b50d2908f662893391866474a040c23d06ae094416e823d05ee544409384f5116a3ed42fb875101021b8c75f408189ea094411e82dd2a220bdcaa381572706199c45a8fb5024e17dc3a892dd018604bc350825b180e1df40408e6e84b71a94378835d0c32096c6728a6b090a130c55786af154d1a868958e9c85bb08f46cf84f500f6093412881270bee1d4405186672cea319c35040818bee049c01f851b02e256f42cb848d11ba23847fd883f0102599c12a4251847a094406195111e11094611e807b06ae017a11ec251006a404c7e2825109ea196448d8127047a35b47c282dd0bee05dc3a888f1270606dc49a893b27f6062c75f493b9d3a4fa479e49358bee0b4c5fd42dd80f6497c7da423d9236196412880a3018601ec35282dd12760bbc9fd8157270624d40c88f851f32108c64f823d1cd9108e3c485f7024e146c5b295bd08462fea49dc5f70b0e030c09781270cb201ec49a81911f0a05dc3c48f5d209a2fec28a8137261a56f48388423150124d627a8127125f17dc3a88ebe85bb028c06186a505ba0bbc9fd8157270624bc0c98d171f6608f47ca492f925e534473596fd1d7524be9fd807b109e06ba16ec0c3025e049c03d925f1e7639acb7e8ebb05ba51bc7c2841305a629641d6d30d075a1d0c5d1491b81863c22488d27523a50c56867959f07960ee409a4251862a0942478d345215d094627a807b049a017c09385f70ea209443528d9518ca319c6b08039099a27eca4a85210a52) (ReplayFast.packedGroup 6 0x3f7a02fc0451f5500de01b84f500be33cc0818f6080bf13d401b807b19e602b402f8f71015a00e431e810b1eaa10d42678529130a405227ac045006e13d47b140378a624dd401b431582ea133427c8515235e4e7caa8867e820704cc7aa8103276a1484316410b82ea17dc9f293831092238c26684f90a2a55442c84037870e0c5401b810b0ec22742085c1750bee0114267810b1f2114c6298865b070e18ac4e8405f8072017a32dc53100720e1c315863d82ea4e0c7d384cd099e4054334929a8c5700e47aa93b5099e14a4290934f0cb641da2c8c1750bee049c9f2884922a2238c1008591273e06dc2b490630cfd14c6056804500f613d401c83870a62017c7d24531807213342678515253646bc31290151f4d13d60228d3300721d8224ed40127ca3d320dfc1750bee048c868851b10c221248a888e3040e080489c939f0b2e0f4444f81bf0939053e0a7815517562faa1d2c1b9074a21ec71a40ad8a6202b2272c03b23a6133468f8639238d02b627a8fc525ae049c097807b00c602b401f807128020b5442188471092257c7fd8ff910be4544a958e6f1f7a05b427289591d7e15fc2c98fb5032a49bc7c24593a38a02dc2c385f7036a0804223954c8a633da402293751f8d13d67b4847309ea434c7da44f5863619b4093803f0bee05d412593e51aee21247de915128b638d47e48ebf092e5ae47c24473808a3f1a214c15b02da387a1d7c58702ea0eba203d175044e03ba1e5c603097d0d76b35861280e73ddcadc8e528003146c0b881230c560004039430d806a413483584cd0c761c7c29542fd8e3a4a6a16ecf4f20d50b66a378ea080e7048c039429bacf60cc41e183b30261096e01c8c2505c252045ce8cbd23de2a7c56a863924ea43249f580c701e10936062818d08024ef497a83cb078a3182065c6a51565030e0af81751ab502060dc89bc80bf538c8969367018a063c20391891631011603d804500be03742c380c30d4a032c0408f0119a241aa040c0cb0102017c06186a51e0233546688112810301ec022805f01ba161c06186a5049a0b7412680812516214448480cb00f6011402f80dd0186034485d894b1e310936040928b10a2217448480cb00f6011402f80dd0186093412d8eeb1c62252c3218ad084b7492c77386ca849b020494588511212032c01a807b008a017c06e80c3099e18bc1268eeb1296402477082c31acd0936040805f01863b9c78c4113806a413426689fb292a14840898b1d0a71020602f808101863bc2065c05f008a030c6b7405f824e0204352805f256e032c01a8f5d209a01c431a924b19e63d844fd94951656141c08990fb0a71032e093804501020b646c0405f80be011403d825b019619dc79c40cb84b60a6c945885522a2214c41f88510076133428a91d30c5e049c01f86a5049a032c2028e651f463eb401381710bee1b6c02d88d72a35032e945885711420c3404086a521f20bf40658acf23ee3e1a17ed0f9251621548a8812709ea17dc62387512c323aaa126c25b0536474c31c8127008a13d4352807b049a31946ca8db518ce17dc45184050ea2362c8cd8d608537049c022808109ea1a9403d8d811ec20bf42028f712c3217dc3a88ea484b7049c022829b05b2096a1abc01509850a6e03d823c84b702040228d811eba413439f89ed01023dc40388f7b0cb224d46a0405f81863c24093807b008a0a6c02f823d8b0e497a02fc127010201ec06180b3008a13d435286f91566367c12d896f297604ba022c06300f6011402f80810186009495b8cce808b011411e808100f6030c03180ab244e049c8698357256e01c49258f772a0a394a1abc081018601ec0318d5e847b0094031803f0102030c03d823d00be3bbc7fe92b71e1508f6093823d05374adc14d82d9a49601c214dc0811ed108f6040829a808b018c03d804500be08f495b8356808b049c11e808100f6030c03180ab0d4a0b6409780452b0625640d6863d03690116061812f024e020403d8063015613d41ab804500e217dc2a2924b12da3dec7bb86030b250b66093808109ea00e426684cf0a4214a416c92b70c6a01c49258cf31ee233d47b093130bee15143a8869f24123b4216cc03905b20d5e040807b0186018c05586a50e06020421442d9810201ec061806301561a94381808100e210d442d8f60847b020406184f5047a3bbc1868023124908f67da808127ca210c7fd928b1ed1042e3178afe81c30d9c13540cba56e3f52040c6a500f6030c16c835d01c20ccc1c3835704a2032c040810b1f4e434c7598ff71cc9042e3528333070e03841ae82d904a208fc03d80c306ae032c11e80811526042c37242d986ba0384199838705b208f4040803f1a3e00ec11f90d323a6133473786390a3a11cc5a993391f790d761ae80c30102018c48f84f5047a009401f80e10d4a019499a8843037258fc7fd8cb9202e0c0c75985311a6a10121aec0e106ae00ec1998387047a020427a86a50ec23eb47d191d302ea17dc9f2862f10862bfc7fd8f812c86405a18bc6c31f19092e09385f723a1073e16d8401285e063427693bd057e006418b40e1847a020419984f5070e073c070824b21a620bc35691951c5a0d742b986a88d5b20bc06181cf01c2092c869812f06660e1c11e81270102018c03d81ab1c421ab49c185750ae60bd40f696750c6a)) (q (ReplayFast.packedGroup 6 0x64c9fd82ef8e7a3d0a138c0030146011c03d82712d1e029c097918703da011482f81572706068c0dc8ed484e301147e0803516ba4e0a001c0a300060e92051c04701462d6417a80a3070e011c01a8b5f1f0a108c17791e5270609c2177c035299e4e84177835106ce1b4c8c28669238e2e8c9bd95aa8847452c02342f5a15a028a0d1c12712b5028e02390d30006367c0018127025e011c03d86ed2c3a13e4a81808303da21bc0d193b5014631cc26581cf946240dc2ad8a3a8347049c01f8d93269235640ac8d448107481c023407f863619b4b438289205d011e023807f1ee1011e03f8003008e35ec04181919ece01ec05982f48107000c6bd8f6b0bee01ec059905f024e055c04181a303163e140e78ea0810701ec059905f02ae48347268191202a3e1432b8422808f1a0c03f8f7b008a020c0238f79292614b44fd8f62808f020c02386ad21f23d6c0bb93831eed1ab66798f6101fb00d482693b5099a271439f929b23561c54311818b04de308c3e24083808a3df40238083217e1cb461b84bf175e48ea041c047010643e45d24083824e011c2fb808315ce3d8499c803519e641349da84cd1a6a1cfc8bd951d253646ac3d88f7f01fa192c26b85d50b920f62041c0470bee33cc01a933919ea3d8482684cd1a6a1cfc8bd929b23563dfc3d8864b0f022ab42e484d6808f020c1af86ad0fb61b3c7288c97192a4e0c02381571e291b3e0008f76810701143678e552dfa05c475390150cae108c04146cf86be45ec356cf7f0f0217dc72981272dfa05c428d95bd1d4a194461b468380fe19de0018d808b5b14ac284914286c72ed41b18c0880ff01fc7e290ad00fe000c6da407f80fe42b40018da9000616b432a80030b5a1a0c33b917b23060dea341c677000636c4ac193828cef000c2d69375062a36522d6d0ad074b01146db42f5806a455c9c140ad808a36cca49852d13f6365a03fc473015a000c03f8fb485e75bf48c18eba80ff367c01a82f302ae01fa179c2f323064502179c5f7024e35b47c291831d7e073e0dc9685226502b60018fbd1f6a4e0c0ab807b000205dc7c2913102ee3e146a381cf018501fe03c817705e63e12001c0031ef60bd4056807f0006056c86986cb0b5a1bb4a8184f90bce5a5c7ee42f580063eb403f80ad00060e1c86993b50b5a1bb4a8184f920ee192c33b8c73099a00ec1d282f48cef38b49c18ed2874b15e40ca8c73112e5b8203fc07f00063eb405680030b5a1bb427c85e7074a164e9ba8314874b1b2c1d28fd480e701140398fda80ff000c2d68ed726ea000c7d680030b5a02b418a85ad0dda13e42f3807e829f217c8a8859280ff3f54365803f004a4f9495f8e8700e2210c4238fdd24de51747fd883f10be15fc7c784e1202e01fc02d814f23890c567aa80390a420c5426745ad808a3f920a7c1b7060602dc148814e81e316648a14003815a03c4001806300f616b434186770d5302ac350d1650c7919de056800301e216b433b86839d4a1a0c350816d1c551a8637693832a063b42341c0631a7a00949c180651092238c7158ec91da2146c8bd939f1db516b686980f10d0616b234fc4fb0dd21852341c0ad0cee01cc7b846778dda196e27c85e70c7b056c093802525aa38d22d6c0f1000602b475293751d921bb401c84cf099a13e428a8521235e0c54758929b0cd25cc414643158e7e1bb427c8387276a4a6c8d386230d9a41dc2e784d681e3000c0788314893b06e4085c10b24390c5602281bf02b606e4866810b89c2245c74440f1815a434c031804501e204bc72091b1035a042c7668e7b037248742708916821701148d885f7062a0e9450c849d0d9e38bc42480e10a36238c301810a81e301142d68fd727ca17dc031884310923fe447181bf074a59b4adb8117016e145407845ad808a127442488e30c5a17dc0df84a7995a56da0dfc0451db1042e9cf8ede81c301147e98ed500e7049c01bc5f70749000e01b80ad0216000c056803b048e018c03d80e1037e05b4868884922a24dd40558f71244e01ca0dfc247007603849ba92071c9d0386093803f02ea06fc9f2938f109239fc47184cd22f614549cf8e8a8007011472083150076011401f8025062e05b48689505108e20fc42f84cd1fbe3f5c7d7805b0a2a540c91394950522000c1c680e11ef90c5612380450b0e06fc2028e66821700dc056810b062a16b4a8284a71ca516b618a80ad025e018c03d84a701560a84093895d2dae2b842fe90bf12da17ec7bf44a78dda13e474f9143230615e43414315825e018c03d86cf062a02ac70e82a112ba460c57043158d9e3a7c2fb9143230615a46208f8c82170e1c01b812f015a018c022807b1c82042c72a80ab1e5600ac0b690d127060b544ac884710923de44af885f22a215fc8d485931ee9042e0228e4100f6042c18a87e90c590c5e0228e88862b01148c984a7062a17c40e08590862b18b42bc8045062a0c5c37a85fd26720a742d68927099518b60228fd68b23424c0344531808a46c49c14315808a464c253806910863fec18a95032a560c5e74183171ea50c5673d8f4d0d863e2a085c0451c8204bc2c385f702ea1274424854122a2238c10081b7021613d418a90150afe100499c8c3502aa043436444f5808a3f7a18ac40105b61a82085c1750b0e018c0da8959143213dc18a80172246) (q (ReplayFast.packedGroup 6 0x1edc01885b709ee3d7428a85290a42407c36285e7024e19fc7c48fe701063f62370c7b717aa049c82b896713d2039457391fd0dc23e3c7c987811f0d149e001827500f60ccc0c881e50aa214045ea80ab0cda460c8ac85908a031ba4301852701561402362c4570e9e5cc43629255234d1b16b9885cf0d8a135a367c1a51e61149e01886e90c062d5c0d283850a4d1ae635c84ee8ca345ec25f459183621d144c145518aa216447d34551832209d42a8842f05f916b60ae8ac91fe2281a2c8c1910aa200c40938275000617c40e0952b270621540ab9151070a081424990d31f0203f40818f888aa307940c88003066601ec2a0c0ab0a21068e199899d241e068a17ecf55209a0bf407e4511a1a61a7a217c2e3047e45548a1818b08610bce0dc8a6284eb0644b05827481fb434c07e427583ca0644001833300f60bcc2fb80ab04ea10bc85f8511230618f476b45118c5259ac3508eda885f10bc0f242759b6a000c199807b015607941798511217e460c6dc849b0a8209d443d914f2d7635822a0c587123d14460f28003066601ec055842f8b0e1a7a1aec15f2d76423c94242f385e60d740f28003066601ec0558da90d423b221aec2f303ca000c199807b015606440c693bd13a23d549da8c2f0d3d07960c88003066601ec17980b306ba3e140f294bb20922b1c1618fb50bee311c43d8fc5073b453c3c48cbf11590796001835d1f0a124c1798fb503ca092c6d041e586ba3e1400182f31f6a05dc2fb8493066601ec059878903ca06c44c489831322207c30c41e586ba000c199807b01663e142498bdd05e63ed42fb878906ce2f940c881e50496363a0f2c333060208fc5998f85092600e4125804f018a0ccc1808f850f1205dc2fb8bdd18ba31646ce8127188e0794041887b177a1454456839d0c5e03d48648b9686bb000c199807b01660644396800305e63ed41ae842f018617dc75f81b90c7a35c401f8127052a08044208254885f000c0c882f30666096a1aec191184a000c0c882f31f6a17dc199807b06ba05d46b8803f024e0a5412a883b1ff654ac33690151b390d760c680b306ba26221b3c9c9139a2b0c4e94357a266423c45842f3a1a60642040c7db00f602040f689a31042206c4138813134e26a44ce89ab0e4a124c24788da83230d5c0c8914b00f600d439e9255209a3d7439f8511213230020c8c1910b5a0d5a0c8c2f306ae0644097807b240e07b401a807b06ce49547ae81271936398c63982f486cf00d49da84cd2c3a0d9c2fd8127194658fc6398a3286cf3a1465485f1038231cc0938a3286b30a5412a435785e60644001833300f60d641ab8d4d06ce39e405590bf0496126c747435785e60d640c88003066601ec1b380ab217e0d5c2178d9486af0ccc03d80ab06ae13ec80a8d3d035a38ac0dc84ef0b9a25da217ce610c5239a21b3d14b06b30bcc001833300f60d64055869e86bf00fc6a28e6302ea049c9a4435985e60644001833300f604bc05583592286481c2ba81ed1c5614dc0dc89a10aa2256a1acc33300f602ac09793b509fa0d9c27d81eb230a07b471581b912b631cc2ae899e85e7064473742718a82535a0c8c00300f6048c0c886cf05e610bc13885f702e2146c01a8f5d0a2242648bd835924aa413439f8c0086b3413439f852b0a12141c3d484d709b20d7c362803d0bca06dc1ac86e484e310bc13886cf03225bf45fc442f84e21b3c0c8812300060ccc03d859102e210ba2c8c33300f636ac0b6842f825e02ac2c842f384e21b3c0c881231f6e17dc5cd91831d8109c636781910246000c179842f0ea217dc0b8851b1736020c8bd8f5d008e42641388f930ca23b6a3a8cfa30e7b00d482693b5099a1cfc84c852b0e3e3002372c201040a055ca528bd4885f0bcc36781910246000c199807b025e02ac217817112b206b42bf901506ae36540a7c02b15be0b3c4238849029e257a1abc4fd03d61ae426b835709b510be199807b0156048c217459192b2460c0d6442f825e13f427d85e71b5205b4167859112b2257c0db81ad036a111c2bf90152b5a055486286b90036033421785e485e71b3c0c8812300060ccc03d80b30dca417c0ab82f30bee146c041871da1fe3e12372c003024604bc199807b01661b3c0c88fb50bee25b430c87c912ea1f6c28d817112b206b40418f85008a25042008f12884705c4015842315bd1b3e0c88003025e1b3c2d6c035209a16b426646cf82460ccc03d80ab0d5a1a7e34f84fc8d5b184cb71896c8b5b1cfc2d64423908e246c4244191825e064435684232296481cb7e8ed300f607b401a812300060ccc36746ad832204bc211914b0006481c03d81ed006a048c19986e50d5a58fc34146e580f607b4091816f18861b3ea6986768d5b58fc503468392b60ccc0d4806f0cee1ebc5144423a296000c199807b015604bc091920703da58fc4ad436789fa1ae483b4191825e452c001833300f602cc091920700f602040f6895a814717f42b991c3297d020e24995d6808f126c3c095bc8007011c00180a3010601147b6807b1e9e3d8a041c423008e434c00180a3008e020c8c5807b03da04bc70e819106ce19de0e082f50c1230dc25f8a2e86cf3a8cb7e8e5085eb17c40e08a3284e34a6c82640a38cee000e02380a3000609c48af8035169a00d45af8045024e04bc73996fd1d86) (ReplayFast.packedGroup 6 0x11e07280451d1202c4023813101ca01147ab93591db104c607280451d1203940228bb3035a062c0014047a8de039418b812f026202c404080e500060ccc022807b0246057409c848d01560604227895f029e17dc28d896d040e180c43d8845286236ec0238dbe829f3f6c1678dac8273011407280b102ba048c09781310afe0204001833300f602ac0c0896709363f5c2fb896d0c0636fc0a78fe8826351bc02280e501620794001833300f604c409181a70272114c21f844f025e02ac4b6897312ca257c30a88170fb62c944ba413980060ccc03d80ab00060394058812f034e04c40918045081a259c24d848f03f604dc09c895b038213d209cc13902864fe44b289750ece1f041fd41fb824601144b4851b1fa614c46d641e58be217dc7e941a7808a03940588003026205740c5c123066601ec0c0c0ab267d05768d881711b5904c60228e7b1d1a353c74182cf04e103362aa8a18816302c4a588081016206a40728003066601ec09885730bfa468491187a704ce141c7a780cc826304c404080b1035204bc02280e51c825344001833300f607b4085895b140e0604517818b102a289c0ae85fb146613dc51c86df067a3a3492c8edc831701143d386090b6a0bd428a8e83270e3b520c0c49b03f628cc304815d9d22056476f4131a8de02c2066c5730bfa099c0519305215102c686980e500060114058848d019a04c40c08e8c82630334058848d010203940018333008a01ec09181311dba0f4cb028fe28263011407280cd024602c4246808100060ccc03d8130819b02c404080e500060ccc62a80cd18aa06542bc96f10bfa40548d09223222a099c3d684410a0e50140a98625189103363bb807b24a6441a058c08101ca000c199804500f60334746812301623b740dc812f0156256c91381ec81633a346dd816d18aa02c424d8fe8819b039402280cd02ba3a24001858701020ccc03d9605008a039408081230006123c24d833300f607b408580ab081a0ccc03d895b12ee0a6c4cb8337132a115422384591332266c3c789a882bb03340728003008a05740c0ce2f1a9e06e40ad915328910576066808101ca000c199804500f6048c098d6050202042c0ff887b10f2211456f8d63126636ca085c1b903823b52080c16d02b2358a066c08101ca000c022807b019a048c080849b18aa36fc0b683330156065419989592b660a6c098897d07e225e2066c1950af25bc403d8ca7220e1004a16801f0192033457d81f3090e464425d91f50f3659bc3a1845e82030204001833300f6048c05581952de201ec4b395b30262441ca168719264d02c60ca83330156260a040c0e500060ccc0228fcb010212340588fb9021617dc7c28be501063f04739818106ae00c406284790316490a058c08101ca000c199804500f604047c284bf0162057401881a527da069c761951505e63f049df880f2275069e2bc80c526d6101a0aec0b1008a03947e5800302023e14166808106662b347399681024605bc4898ec30326282c17182ee816301140728fcb000604047c282cd01021234199807b1b4602c40b9815d034e3b0ca8a81b90345069e2bc818f018a4dac4bd9175044e51cc180415d808a03947e5800302020ccc03d80b101022b3473981232d020ccc37c960112dd04068c58081091a01140728fcb00060ccc03d8da301620b3c0ae8e73034e538c76181b902b651241aa897b10922e1423e822708a210f48a8897d12fe26444c081ff061204020aec04501ca02042468003024643440b6884922a244040ff8fcf037207947614081808a03947e5800301023e1424982cd02ba3ee42fb817717ca1e247e082752242020c739842106af0d5c76144218afe062c9b29155081241c453e408382ee17dc091851b010509d60408f85008a03940ae8fb90006124c0c0c24b1b45057602280e51f96000c0408f85059a124c199827503021bec7e785fb21361e0c37f89e5174e304403785a5160a05bc0ae8e7329ca3b0a0c0c275000602047c28493008a03946918d25066601ec2108ec3037205741798fc10ae617fc4898e73034a2b240c085af170a1e4c3cf93170a3e5892210c27500060ccc03d842101664142210c27503260114072800301023e142498e73024605bc8f34275808a03947e5800301023e141668493066601ec6d180b102e601a44c1884922a209d40c78ec3037247044584275800602047c28493066601ec058804501ca39cc09191e2810303940018333008a01ec08580810df63f3c24d909b01662792085c04501ca3ee40858ec304ea4d64b058e7284eb011407285f70c7a368a085c04501ca3ee4a37804501ca3f2c0018da3059e09c47e0857f2cd6108c73940818f4e020408581a9277d042e04080e5008a07946918d251b463e74b5880451d86056c0dc810b1ce502060f285870fb601140728003066601ec7e080f90be202cc04041e58f4e06549df94e3008a03947e08e73008a5414a378da281cb000c19981e504ea154432880e483230c041e740e5824e154413a81e50322000c199807b0a022f5429391830d9e4ce43db86c5084217ec6048a9101ca3e3c3c08ea919f233dc0dc8b3d211612ca210cbd5024e3e4c07285f71fb103966048a9115ce47f45f986e70842039458146c5800606440f2827500f60ccc2a885010a4e460c36793390dc2)))) (q (q (ReplayFast.packedGroup 6 0x6b40d5807b03da042c4ad80ab0de655fcac286650cc604e4199838713f62a9459581ce820301146d18e73093a3b0a01bc003265a00c400080450202062c7208131030239ec01b8e2e8303011401880010202000c0c581a303021bcc09881a526b206fa0d2c0450cb63b320d1c0451ce63ee49ac8ec282030404852418b808a00c4720812f000600049bc807b03da042c50341818062011403d8e41030104c60228d631a9e4d646d6403180061984147803109de00d499680d70261057601a866109de0a3c2b98131899a0396284807281af1984277828f0b3a168c226806f281100c6001800100f600c40d68d3d02ba03945c1818b01ae02ac098844c83170a3c33087a900e5035e19983870cc20a3ca3280d70995057603d800103da00c469e81ad025e58fc90a414f882a3e4a098c66109de17244c340e598060cba018c00300f600c405583988063000c01886612a5a11ba018d0a70005000600180311d26000c0188001026202b61868138806300c42bf90270005017e91395030de602aa018c0450002000c09880ad0062039402f84f30a8a3e92072c0391eaa4ed44fd84cf0a4208846764031800204e4000813101ca000c03d89fb04424ed44fd84c3002a136c01884ed0b024e341f084cb078e4264327403193f6130c00a84db211a4ed427786650cc65b941e383b507822c4429c81f30e16141c2d481550ebe132c0da843f08961a244158030815b01140568dac827301147d74131aac6000a072c0451b463f0401f802509e64e0c43b816d1f72434c73940018006198414784ef0b0215e400080351d261334039cbcf185214aa000c0010006198427785810b0615a4998807b00e617dc0bb93830262517407280b106bd039633084ef0af216042c1933101ca02c465083a68263000c998866109de160c2c0857900e600040bb9383051e519403d8c63243e039614786610d36132c0588bce80e7000420680030cc213bc2bc85810b064cc47e8800300f602c403940018006000474980010006198427785810b0601ec05840e19b3235e2058c661065e0a3ca3284fd261602ac023c333070d00060018661051e519499880b1008e00d45628f8d000232643b740b1800619842778579008e00d45628f86808f011c1998003065e0a3c03d8cee808f000c023832f016219547ad40b185fe459a023c0030cc213bc2bc9331008e02c42fb80030cc213bc2c08569051e519499880e1070e487c29293110d360b0c6bf8e510efa37ca070c0030cc213bc2c0828f28ca0e1c90f9311075e4e0a023c0030cc213bc2bc9331008e02c67c68073872e4e0a023c0030cc213bc2bc8581051e51949988387243e149498882c31afa3dbc727803f24fd00c630a84f88007011400180e5008e038401880730c5a3f942fb817701030b34623839d10f501ce0228f90806303840408073016200c40d28385231102c607280451d12000c040804701c201cc07281390162244c0df40b1808a3ab467f96fd1cba06948c440738272038402380e500060ccc022807b03da042c098849300e641440d28127016216b476a40738262000c0728047027201cc022810b00f607b407080810666390409786830cee2b2c503413981020384b7a8579032604e42fe911515c904e60708047010203940018333008a01ec58d8e41025e04c4249813902de02c474141398326284c25f8acd23f218246ba910d1432285c40c854b144104c602280e501c2011c0408003066601ec7a78f8281c3011c04080e500060ccc03d80ab029e04c45bc81390e8a06c40c581a70bee09c4249898901c20f2c2c841398262000c0408047066601ec0558139244e000c249814f066601ec055804701ca01140f6810b0345053e00180e50102011c199807b0156053c0ae81a7092601145bc81b90bee3f5a0dccba100d221248a8917e834f2de40228f8b1f1e09c4314867f09f50576001833300f602ac02380e5008a36ec6d68d8d0bee1e240938c4709260b340bb83672b7a21ec1808515115a18bc865414f80060ccc03d80ab0102489c098800301ca0204023833300f602ac09c817309262de40228069109245440a785f11fbd053e0b99591040e06dc8968e4082733e3c84288431ff654ac9138f8c826303941d240b1824e17c40e0952b26860812039c0451f1e3b741798fe2808f011cb058003066601ec055813901ca02c40988045029e011c0408003031605740d380730ade0b3c6569248834f17dc0228edd0c52049c9c18edf12da180c76a415d8bee01146dd8d630372049c9c1835d02ba25b20c5c0451b5a1a84766415d9b66180c6df413980060ccc03d80ab0271053e0a7815f02ea358a0a7d69d1b5904e609c8131008e02c404080e50006011403d8ae729ea053c2fb8dad1d9a06e41aa855501ce267a0a7c0450bc6053c0dc835512ee057c6d6414f9dba3b346b181750c5226243018ede827304c402380d10162103407280030666011403d81ed021607940558ae72a96268c1988615132e1f6c184814f135625044cd8139132a0cdc19c899d151226920a7c8171026267419f89a482734b3c2218449087a26ac4cc89a9133a2ac4b88941a8263011c0c680c501ca000c199807b026250bc20084ed29fa04e48c882c1049a00649394139890e33341e383308263011cb35807b15ce011c0c695612989) (ReplayFast.packedGroup 6 0x68e75281a71ee101460dc806d000201f430284f903d64ed4028917b0162460c0d48f7f210a211c4248fd91db6217c471816906d6190c7c98e8b00723d5429484cf18023dcc31381a3278506e6036800100fa181427c81eb22f630749da80510162460c0d48d810cda4ce43d48911054252240e081b900723d5429484cf0f6223dc6d484d70f02410c90c41c180da01f48bd8db883730dec6d441b1802e130a0d4c6ed0152484203ec07d1f89068e194801500361e945de410b9cbe278c75740af82f6146cb6a927a80fb01b403d810b015e367c058807d0dfa3da47da8fc90dbe1e044fe906d0e121eda03ec025007e000430387a11ed23ed475f908502d2210c42388491ff620fc42f88e30c860dac7378f850962066411b82331306045c0db807c821702c46cf80250216068c7da8fc91d7e069e0b487812081068e08580b100da00048328fb51f9239bca1887810bea05ec28d96d482172e1c03640b1a29601b60368fdd00da3eb4058803f00da36d4012810b1a5e3f5459792011dae3a1c081862a821700049da860b21a606a47438ff71dad02c67e2806d80da3e9c03681a7000201ec279810b059e3e64842892510860c0c7fd9509036e072c6858d07016219b48a18fa315ee15a42f48c411f01042e03681a31ec102c630580b080db00040d181a700da3ddc1678fbd22de042c842884b10923f8448788e30bea1e0495192950c5e13a4a5984ca82173ddc9da803f004a42144238fd11a5620fc8698e7f024a016c5bd8ae080db00040d384f300da06c42b585e902160b3c9008c41007e00948428925165e212c4218303121e3feca8481b7038206e494a8e591c56195c57b41c19d163e4caee8eda837300e47aa84cf0c5e1454662410b836217a42b5806d276a069c0d183871efe00fc0128b2f15b648047ad8ea51ca633a401c8f550a4214a46de84cf021609ba0d8c1b1276a01b427980010346069c0dc82cf007e42144928843108e0c0c7fd883f11de54240db81c1039e349c764866d228616042c18af712220c043db8f87054252245aa41cfa76a182ca8090d3035207ac7159019024a522412a807083833f649038eda837f13dc5bf41b980024ed47b8860b21a606a480841b183463da40d1806d0dfa2be42f7807b015e13cc0d382cf0dbe1934492906d2bce1392036c00122de13cc00081a3034e01b42b585e918823e147b482cf007e00948428925165e210c1818ffb2a1206dc3368af71d7d01b6000806d1f69069e6d88d95034e17a427985871b3e068c000916f007e36040d886df0f0206e4150948900e20b2433681bb060607040df84f917022d3c3db876d0892428480082c0837f13dc0df41c1886a27044d680190f6e112489341bfa91241b43688b8b045253cc406941113ed06e63c0856b09e617a401d91d3099a18bc28a8cc50b1e0b0c46e8ffb216d06c6000916f1b71069e6d88d9f0346069c6ca41a9add602c20d3cda9276a00fc000860b21a654040f580b11b02352c6b08027024a23bc429883f00b62deca4441a38002062c7de81a3034e15ac2f4803f004a2cbc6208f851d3e3afa0d3c00103163ed40d181a7004a481c0b0806510863ef44998ebe834f434c73741a38002367c0c5c6ed071102c69f891d72309019e579830080631e042fa846c800754d47d84001800202c400180010062019c0c58cd100bd062e033828f006201ec677803100ce1984147946506660e1c8a1831b229a0b7cb3a8c07205e1dd497c93f327162d2400c82890a160dca02fc66109de00d41479465209a133427c8559243e017c072406780ce000478040678062000c0008067209a3d7432a873f2286142478c8ef10a56060417e960b25362ad48bd9183231e3e2425f8ef51e3a506424a912080cf00c4001800100f6068c6b780711e323c44a0082d51092019c47180ab0d3e42fc8c1818b1e39019e19986ed062a13e46b78f112b0638f42f3802500ce146cb5488491e2e238c8bd94190b2d06960f5904d1eba1cfc01a852b0986142435c84d683474ed401d937523a618e426680ab0c821a7c27e81eb1801062ea9a8e9a830343e42174131a6ea2cea001d0d302620004022800319ae3c3403d818105ba3c0a0c0c0010262011478690ad000504c68a590d3000204bc01880031e024ed46688035209a1334b0e90370a3a471c6398aa30217189c92e40d781ae22ea001c003000202c60228f1a8007452c0008003240e3a6c8698f171fee38f201bc03b00e100c60008f08800735bc000c045000600c401b80011f5e2ff46998112800300dc000807b08e60e940df86a9000200dc0018473074a06fc379865a806f000c237803700060cbc14780310bfa180c2e080b12a0e4ce43da82ae8163000c01b803100f640942bd857d0161040614782e9281100de0018031000200dc056c46f00bf198414790d30c2a13bc7aa85210b0a1e441574037800611bc0188003065e01ec2a080310072000c330828f28ca0ccc1c3805f21a6133c26686150c6a4fac3e78791006e4eea02fc00300621444197403786a25022018c0030062017c056800326f200dc02f81a9000200c408080451c8204bc03d81ed0216256c05386771daa3a0c7c689131ef104060228e732dfa3b0a02fc03702ae00c4000800300f606b4080805f000200c401b815702020114720812f0006)) (q (ReplayFast.packedGroup 6 0x35ec4a5890d11c6099c6ad85c30ade44cc2aa88c081ef3e141348fc700c603dc7db8f651e761b6c14a903506063e54a5781d715d103de7b480c582fe0094035884b121e224a002d2b7000a03149738d8e818b40846cf400582ce3cd47ca8f851ae6211c42f8005049a397a002cf851ae62124471817f000a3abc97680c520ca060c2b48a0124d203da002cf5f0ade0a540028d031a023e5c81393a924d5059e03881671f0a09c40318f851ae6211c42f8e6f024a146c5ed4271a4de39aa137c84710be190c7374267809a07441a482b31661059e01c97191de63d5429090812b8100166b9884911c6210c7fc884b111a059c01682d10bd24bfcac58515239618bc00291bd04ad0936092851b20d108a64a587890926089c4868291118610ec8b042278db6252c24995a2840b0e6c22e41fb8cda0c6c37690de82531bb48a6866d0636154cb2c9207025248948c89127238e006426641298dda19b4b0e812883e749d411f82e114062e7484c41ed880216120f2c98d08b227f20e7cf85036a124c4c1920b12b1072e090849b23a107063309465243d06ee0af8e2483732ec41819128820319b4147944105d6519460f810083530b1c7a040f58e8203d20d2c1732935068e0ba8bac832f0b3c16a8f20829f52246c041399f0a2b741668f228253453418d83fd0d4e1f52080c28f0a4a425ca04406d8942016a022c4bf0f6e2c1a01fc4930f1210da001c0b11ed1000602280031f5e0404036803f0072000c00080451eaa27ec5fe84cf0a4218d43e68539029e07ac072c689241100fe09480e5007e04040018045256e3a2409281391efa01c47eb9489286248a412a413980da0004080860b008a000ca80868b256e04a40728025007e04940b08f7d00e25224163865f04a904a603681010de60e2400041178dde183c27c40e5820201b4000886501c9040608b80010202465c03641018006045c09c80350201045e02280031fca000c0228faf00da00040728129022e1814001804513f613e49da852f0dae07ac37b81a30072434c7aa9065099e14a43178f7d1fae3b6416790850b7605a49e6884b1f22138c48781990962433434381b7236a1df40cb41a38002045c30284f9276a45ac012803f000601147be8e89210a0494423883f00b652248d18404832f17541828230822f000c0228faf007e000c0228c511efa01c48429489108e20fc12a8125022e3a22094c06d000202a48b580e500da000c02281291f5e040401c8e88825300040548129000600048c6862c8253000c90084f480a704a4a4089db0506014a08bc0391eaa27eca4a88048203314421a40e580060e92036c0451f8e000e0008003030a000c036800108de0cbc14786610c1e5d02036c00308de04040018001065e183c302860b051e1984277876d073208b4112811701ca0a3c330806c822f0a3c34e866128ca192c08b80e58996133c01c80e4822f18ec34c90972c6a55b49c592410a1a317a080c00308de000c19780010c1e181430585e7051e198434d863528ca13bc2b4806d09fa08b41128219022e3d5428a8101032e2c2c3ba83bb1b79065e14794090586151c22b82ab1f2653f42308fd9178a36e208bc69b0c7e0394266801509b20884286853927160edc3ba877b210e117c08b4185865e0a3c0528b62829f181427c411788ae10440a741018202000a03ec28f0cc21b34802946c80db0a348f68b0a80070004001806d00fa0294a569061022e3eb20b1d51d206e2e8a08bc1a509f901f67e2806d80060004036919700064134001800100da0294830807d006a4edc4e28be929d901f603680031e520002036c003000201b499c8117030a3e1403e918302c6456c0cb8fb50f123afc0b58d1f1a360ccca4482a115c6463c83a8bf682c7000c0368117030a01f47c28035007e19b48ac8fb5291201c47378895024a20f412a407d8006000403e93d31ed101f6001800100da06141c38a3d1f0a045c0b187892306450c4f78569251e3c8c7268ea1005201f20b1d28f1ec9045e001806d02c62e9203ec51b07221d7203dc51b226901b67de8f990352000c03680b1030a3e1401f807d000201ec0d18fb50bd20c3c42888ef107a065caa382c309e62bd40dd95e7060619b401a84ef0aa606e412a81171d7e3d743e285830c964faa0dcc1a300e106a60368f68834700040018eed00f701f40368003006a00fc000807b03463ecc79e8f671cda00a414a812500b620f492288d8834701ec03e806d007e06147c28af51cde009c092805b107a453c7da819f8a362ee20c2c00302c738a400040b18dae1b7c57c407b800601ec0369103000202c40c2866d1aa902c68aa800280fb434c0008003033e01b403d8e2913ba3e141d6920700fa3cf475e8f671cda0a541c88163024a2b5c5079737294101f69038003000238a47c28e6f16963afa036c003251e0002028c7830f123eea001c07d00da000c8c1917b1b6a009476b8fe701623f540b4856f0bea5caca2e8849246e3a1a001c00100da01f48c181a9016201440dc802522f6068c842884911c63e8c0018eb28347068c7bf41b980a236520d3c9b9137e155c2a58565136a26dcab2895c80a302c4000806d00fa460c0d4860522f64ed427c8c1d03d606e401f802500a2069c8428847107e19b499c87a912220a84a44805b0ace158c5bf41a7804a) (q (ReplayFast.packedGroup 6 0x1b60b881ba804300447e29601001a01b40978f09024e00842fb8011025e1be4554861321e63e62010c0b500f632bc010406d801a582c05a800d002201b42fb825b010251fc0c68401285e184ca7e85d713122ba40ba8d8e810302d406180b90102368a05cc0c3016a00442fb80b91b4235c436d812705920a546c7892d283a06dc18182012baa0d2a05cc0c3016a020609385f727ca211c424883f22a208040db892d011e3cd401e835880db3c34785960b0db635ac05a8023210a212c48790090c5e01b45ce8ee280db0a5481a8303283a3bea01fceef1af605d42fb80b5024e4f94424915100d9004678485f700220034093812f0cce0ba401f90270afe15ec03d8035257627e203dc0b520f900fe17d861315ea0a845264021816a1ab200fc4471d8e06b2008c00d1e1217dc7cc970d05f6541c05a8ef315ea0a846c489ba801b02e401f8f6b1f0a3bbc2fb807b1c9a44e4470885f0a36237400f8d7b006a3db432c8789074623b475080b7002200349bb8f6703c615fc0aa84ef056e00840268f9880f7007c01f8d7b01723bbc03d8133006a33c4679823f2c3235548dc80c729823d7a03dcf6d1ed619647c285f702722fea01fc0b9003e3e1401f807b0bee02047c281271f8a124c0bb85f7059a0e7491540819b42368c6a3894b21da44e203dcf0d1e1601ec71b86db120e243428d817d1ff2234c47188c1177244e4270856f1e0e179c74d8b37072a1ef4928830312863bea01fcf85003e02e478485f7007e032c7c281770bee03bc0408fca81df311c43d890912963e6a065cf85003e02e478485f7007e00e40268ef32e32032c11f961905c6008421880c7026609ea065c0b91f0a3c2424986f901de032cb008fca81df0a8457a85f716da2df45668a85146d00fe0bb8da11b462f744a586590db6243487788c311c6367401f913307ee5afc6ad40c58542290a05ccf6901723c247c28177024e031409784930bee3e6417594411f0a3bcc81380ef0afe184c50c8a9114c2408c0a384bf0f3a2a1c20f8aac81df0bac0d792970861031605a81ce81733c2400f8d9f1f0a124c623887b1102222445080c501720b0c16286e30cce355479a40b9824e3e14623887d107e2204450887b1112124c33382eb1d26355479a829504aa002405c40c59f0a3bcc06282c504e601c2062cef30cce09cc1758e93204e10c411c8071017300a414a8257258e0d3a03dcf0d12963c2a00fcf852b1e018c01280b500ca21248a8801f1dde17dc093806d9ebe57ac100401f804a01944249151188e3c22002cfb5000a007c5948d9e80ab066403d401f80aa001400f806d2bf2042c036803b2e323bcc02689cf09b101b60368f231ed6393416a851b02f65aa493d8f67108e217c32186b11cb63a82036c02500da3f2c7a18e73210a0a54092851b02f64da2036c06d03a2031405c830318562cd205cc2cf210a212c4879009108e217c48c88a10cb2009436d90f70f021dfc3c3834d29aa0d2c14982950c92336c66f8e450d664d7428d817b0d6211ac3e180b924d9031673892012c523efa036c10b00c601b47608e9d1c4a1b6c14a9201206a41cc75e406d804a018cb958843108e22dc42f86430ee239c414a86db206a0c0ca57806d03a9007e0cc801f00f70e7c01c8cbd173a520417086410c7247bc56a872127d65b4200fcfc71ed255a401c801f1d5e0094b95884911c6211c41f884b121e05a47cd8e471e6a1b6c8048295206a18bc18184d10a2a4a649f08f970ac642acafa401f804a018c574807b003e3b0474e86db052a40d418194af03ad007e57480392e323bcc026819900c615bc0b4972b10863fe406294af064e14d419183cd0256128c1cd80ef083a007c15a874c818b00e4ae0407b95d200e4b8c8ef30332018c161911b1096212448788e300f6076ca5783270a6a0c8c15583cd0256128c1cd80f30462117c28a85e70efa4f8488f8ec080f72ba4b90803909aa0aa40eb406d89e217a41ea4055800a01549618d9e80ab001417d8f69000a015403692d704de5caa02ac05500db186c75f405582d206641748055058e01c202acaf505422b4a002c00500aa3ed403d806d1b4e368a036c07b018a01b46d38d7a80db03dc7c2894b121a238c461890b10be20fc48388d30db60b343c481f702ce45dc0e88c5b18ae105c6a381250a36009c89c819f11da16542f385f51b3a02dc00380b909c215a41ca81550f7a0fdc928806d086d059e0b38da71ab5059e3218da71a8d03de6d38da0818b5c746d0971d02cd01ee7c2807b1eda3f2c842803b108e217c07b8e730a3623b40628f9c81ef421442488e30f12348c692817f01ee3b0c976856922c64d5a07bd0851092238c0bf836a818b02dc888407b9ed23e145bc80c480ab3e1407b8055049a060c7a18da31f9639cc72491770f1205f403d8ec2849b366c25c8f9483073e140c18d7b1e4639347b59177005205f43c4807b1d41060e7c28183097200d479a8f9b052a252c485885f111638e472f41839f0a36846b88d471296049428d890b10be2f6a02acf8500c609a420b805503063d0c93c8e7280ab4b5c7b28f3b1cd6104c0358295024a212c423888d107e217c02a805a8307018c20b92d704d23e14035884b121e060c4a58f2324f239320c1c0631ce249e47a040f781ee5c746d08da302cf363cb8e8d9b1f0a) (ReplayFast.packedGroup 6 0x29600080a504f600d400682f3169a493c1988359024200d45af8f850722091c6f58673025e0b4c4b1400d80020032052c0010d4a0294053c58703450296052806301b9029616486db066600040fb80b3014a0bcc82888f906b23e1401a842f27420eba052c00106660a5416482270e3900060528001014e0b24014829525424024485883f1116095c00494b8805f00bc14a8121275a476a053d0ad074102063c085f9093648ba000c165081a029c00080a508c205940538f5d0a2a582c1d380810711029e2308587014a07dc05382f921f200d48f7816b88c21a942c3906b062d029e053968f255232aa0b2c16502d642b41cb416ba74a0e820b2c34908c202940bb82cd0452522411340a5814a00d49db81ba814b11840b283cb0b0e0d84052816b113202949468f5a86c30dec053968f195505ae230816b0f1215bc32c80a520920b0c01a84cf09063d7431786d70a2a59741b043cba15a0f2a0b2c3a508e606ec052846102ca15bc23c8899069111e623096cf118111ce1af94ad03751186031846088db1b64184446186d6067c1b3445d8e76523a229d50119dd10ee14788aa86d353cca8e936286c348e42c7416f86c204bc0b78127081a124c5099233291228221b0c12f081a3934791816f075a2dda07cc0b3025e1034a42836901f2124c72691e91e4503e6093840d142629d40b784191506216472f40c5881a204433982d3025e026409c80f907220d840b78eef052a049406240f9881a204433982d3025e026409c8e37193a327c7268127052a124c229806f087612fc91987db14862824219817714aa104c40e869501f110ee64f8c9d081a20445098a7502ee10cc2098a950b4a1a5421d8a9088a728fc1b48a5c86c30b4c0978099081a0e442298eef052a04945218a0f06c22962229c391024e5ba45bb42d386b20cc418282a9025e47a41698f2c88a340f496044438e7e33ea220cef31a0510ee2f88e6c82e705cc0bb8d9a886f11147c2443194b6507c52e442f89260a5451a834f1142218a058c673016100060008c26884700044904421800231aa20fc00118f110560008c80882300046414407800232120e6c001039910160008e0287fb00046fc43fb8002372a1f8c0011b990f860008dc087ab00046e143d3800231a21e5c0011ba90ebe0008dd6874f00046e943a58002376a1d1c0011bb10e860008df6873f0004646439d8002371a1cdc00118f50e660008c7c872f00046f44389800237121c2c00118e90dee0008dde86d7000469d4367800238421afc0011b9d0d760008dd086b300046e44357800238521aac0011c150d460008dfa869300046fe433f80023782198c0011bc90ca60008dfe864f000470943238002383a18bc0011c010c560008de2861f0004703430d80023862184c0011c350c160008dee85fb00046ee42fb800237b217ac0011be10bce0008e0485df000464542dd800231ba16cc00119210b160008c868583000463b42b7800231fa159c00118e10aa60008e0885370004644428d8002324a145c0011c190a260008c8e85070004636427b800237d2120c2cb0be2090213ac17b2d1109ce0db934a84e3100475d426f92a605c46a342678f46438a12ac481065e3f1436f8f6884a3146c61d424d8f7e13c42f988ea801b00042c386a5001908c62c38158840b161c80781591b4200847e18f9a80434f944249151004107a678388671f81075600e930282b30004197800c80db01b475d81591cd5073e55c87dd156d06ee0008de6834700040064199833213ba0cfc84f01b9066654781830bb9063638b857d03061d942ee41838afa4f9a0bec8dd120e58f42c492e282cf46e46a18720823700e408d930a8297179c5f04147830e57ccad3840105c2208c2e285b309da46e40a983a113bd01ee81382df00f504f69da869522b20944a8184cb1e7e4d8a099c6f915f103de383864481e702ec887919d002503be0008e168173223c7874081824a009c05c403f82fe313a006ce07000b0014006900f1f2a3ee401f8fb710ce4994782403f809a5a7c49190270bae4d6a006c005201e0014006803f016e020477d80cb9f3a219c7cd40b79ad636844338da2810300140408005001a02dc097805d007e3c3471b8f0b02f6049432c80cb1246078c3098f070bd215aca1e84f112a213aa065ce9b0f66032a05bc0b7010317dc0ba8080816f00fc0068f0d1e1602dc079958f01dd03ceb6d80251e0e17a42b58c4f01df5b4c7c240b79e1600e40d18e9b0ade032c42588431092243c47195351e1e03bc0798f85124634d47fc856f00723bcc1998387036e07a4940813d07ee02dc257831905b646441458b470f2a0812079c6590f120b5c87a40ef9e16032c4218e9b0346196478384f11b05032e0129276807f3e6401f80c7aaf2052c4914081824e5b7c9f2407b8ad22e7c92b403f80f600fc0858d8e807f003403d803f1ad6351c0938d5b0bee146c04040b98bee30ea03dcd9f001a01ec77d85f727ca212447184a71d5d01ee006803f804a068cabc892307ee06dc93b884310923fe48a892811d3600862fb91dc802305ec0b48e24801b49947cc40059f6a0014006801100423bbc7b585f7007e393428d812300f60b64040c027187501ee7778d7b0bee146c091802b18763a840b89451127650c201fc00d2c1600fa010c0050041))))) (q (q (q (ReplayFast.packedGroup 6 0x3074125849710da0d243cc938b26210036186800d00be03ba11ac1d10921015602a825a843b47ec224930283bb05b450c41db8dbe56520cdc7dd15590666050900d003a0c6404984ef2d0e56fa0cbc09d16d102be0578f54827f1ce4269413da30a2d0c9ec8ced09a5043e3b6902881cb05148cf40c38ad213b415d82bd003a0fdc09f8094815f145459140a3a02a1b1cb6640338b0e00c40ab80c3224a09ba018c0a3006200cc8cb836a8067028c09e8197021e00c4019860505360e7c95b82a1291201c460184f9263e0b1c60e83090dae212c07285f51142133c5bf94c700721fd4057835e827b04f40198031230606640b483a48333043c01883a103320b3c01980691092238c051813d2306181401883a52a6a4734184413d827a066601880ee827b00c418680330062196409e81970db64394b148348832f043c01883a0827b043c01883a100620e9409e80a300660b3c842884b121e402431784cb0c0a13e40f58587099e00e409b93b5002a136429790990e421d0c43884db23a6210c7fc88a10cb2009436b90f70f0200c40fb85b7070605a42b794890c9e522c1a782772e6e0c2c1ee84650846443c1e9413d80620c5a087c439014504268c181a28067065c01980a300620a6c18b917b0279028e018830e806700c405182f300660424018828b00620dac01893790552180415b915b053a0d6448e8436814700c430281970ae6450c99c80a307620eec38681eb051a428c3e99211020e085ca5f40a38c0a15cc8a18199267244549bc8ae5034204f4087853b01460f0c3e9419780620d9a087c64716e900ce17980330213452c1aa4031a2da043c084803105f215cc86c84ef0ee61f4c1e19113002a013485484cc821f00c41a981a2821309ac018810922b2068a084c10f02121c7c1df860703b6431c15689430a75043e084838703d608d4303810f287e53ac66e82c91a41043e08482350c0e00c41d883bd070e0ccc14f81eb287e53ac6918cdd1a420a5436d8b50821308d40ed86072bca00c41358197034615cc8a281dd213a09949bc8301021e0a1c10e94e702124ecc1e7819b1021042608483e724610876143823504d6076c01881a3228a42741329379021e0c047c2857303ba181c89f821d244a576400d92052be908760d1821d081d0a1e13581db0062068c2b981dd0c0e44fcaf284b514e648c454d93b0843b10741d5821d162a16ac1e7426583b600c413581a3032e08d40d087a7096211c4a7782652aca118c22f82ab1285043e09c810e84d7027c30384fa846b076c30395e5032e0bfc479809f2e924ec4675823521d608cc25481dd013e4f7400e8015003654ec9d881db2e921d54143812b064a414c1f3826b05560b8476381b285ff065c5e181db0c0e579401d82f9227e496c3e3810d2e320a72086c507021a42a41df804918990be601881a2832f076c303803127ea52f40d14031abc24424024804d03b65274b89803105f2181c0cb42f9865654ec04f910903b60124025804d002a006c9e582f90afe436c11285df065619b485484d1209e1b5217cd109003a47ec01882e1065654ec04f832f27961bf41894031865654ec04f910903b6012402682ff0af614ec17c803085ff0caca9d809f234a00c217cc60727a10bae83886b70f71095e37e82552c822c7a008c72f02c2004473541978f921782018d0c327960cbc7af8f9b1b1e3e7c0cb8f35210a009436f82951096211c4249035121e20fc47183032bea00f402d81250aba397c0188aa0837b29dc8a1402f852a048401382c702da06f44258847111a20fc42f805b005e002428a951304ad0b660939392830713b436481830bc90b4e574972109f2088445a8667055d0ad6283853921321f32157cef30c6a3fac3e6864f0e26250c1e0921f03dd0a26574850d0aee54b41108e94850704dc920427b8dd221fa114d1ad0afe176481c42279d8e12141ca419f83c63b1c80a82b501250616377915c82d7147499d4165824247420aecb7b0985046e026803b1106474a089c8d51ddd034602f80d1065e068c08981eb1eba4cb42d081011f31044e17580d1065e068c7ae932d0b56554a080cef31299035e02f803501ae0bfc3e595390136056206bc03500be586c7c240d1806a586c02f40b3a7f21f642448092815b073c55d407d971a2e243ee8b8a80bf02b433084ef00fa16048c2828f00be03440398f5c80fb02b41478bd7015a0a3c06b80ad051e01f43b682ae80fb02b414782af00fa02b4147805f01a202cc0898699212e50840d7954680fb0404056828f05fe50243d585250166044c1ad866109de519480a97092ada188c03e4101815a017c068815d015a0a3c17f94090f32198485c84ef24823d72056c0b30619017e02f811b0cc213bc056915921f604041fd40ad80be02b41f896210645017e0b280ad0166044c08d83f1295a10442c3805e82cb046c87d85870cc213bc0ae8101aa0e040208dc0ad01660d5c1ae80b321f60a2416c811a815b02cc186816506be07dc74985b7015905960b280b3022652b414190d300bd05960c283d482270cbc1aa40b381665104352839f02260c5a059d44102d502962c38063033d00ce00682a905e600cc99180b280670bcc006950b055100360008033014a0c1400689dd05e500ce00086a503460004052830500664474059c84f0661) (ReplayFast.packedGroup 6 0xc2409d845a81bb0c3c03180ab235103060dd80bd861a02f418b80a918a201c205fc037099902f62c381f701ba0c3c3058247062e13e405e84cb099a00541af84db024a188c36186932bfe0d2205ec0bd062e091c05480bf06be0e842c381f701ba049414a82470d860c3c30584f9054227ec37b834920f231540d08161141102fe18780bd0152045c1d0835f064e0a844fd830929120a9c83c81250f7e295a05ec42d061d02be0b6830d01de0c9c18485f3049a1efc22283a506920654b0a8891162502a62b991430015029e96785b8814b1b7c0bc81b91619014e2fb825080874dd40044041858e2c8a006c3170de60ccc005830d070e434c27c93b5154a22d483b863b0c6a3fac7f7864f13f648f43e683b507824b2c277868d0d1e59bc1b984bd032a06ec1af8309074a0934193400b861e00241b3800b00620c34052960480170024006800b06cd0036004830d000219641b3836b006217f40dd8333024e434ca818aa506be04bc36b804106d205b48688a5f0bf6286442383491556065442f855b0d460e92005d37901dd00262c381a3001600240068327008245e4184400d80160c9c186807b001a0dac012801327c605d44258849121e238cb1e8589273d010618486f50741004e01881ba8013002c186807b0cb200341b58025210a0b3c36d90e521ee212c42387870efe1e0448788a1111a20fc42f868104ca004c1eb94c7052a18c41a5830b05de0104129800900b6049c842884b11421b6ca638295108e20fc012805b07b60b3c1a5830b0cb222341eb826521ee1e04872849f119e047c4434041804a0f440208175015e22bc08e88a511d2355c28c80bd23b501061e8849f119e232c4548d570082101c01882dc8083221c0218118802701ec18686db001a0dac1678659210a212c48786810c5e210c7fc89191142009487b878121ca0ccc00580a7017e014c26386210c3a01c411f801302fa0b845ce80410606569c15c83f7015215bc0b4910507aa00c41f840a9828e3a6a020c6db0cb253541a6826b0d66232ca09401386d6421442582cf0db622841328659121e1a0431788471232009487b87810efe4394199805d0b0e07dc0ba80ab01520c0ca6a834d0d66123c3e1893f110e010400980ff004102a60548348817f0dac19985870e8e1d2420f8407070a1acc018830301560b740ba80a9ab4e0b845ce969480a70c34006800b06660dac03d82cf0cb21b6c87290851096210c7fc80a71142243c340862f004a43dc3c3805d03e61314029834f069a0a5c181830b049605f40bf80a9017e20d402181ec817f00341b5807b061a1b6c01282cf0cb243dc842884b121e1a0445082650f0e08ec10f40a9818202f412d4053801a0dac03d908510860c3432c81f30ada002c19982cf0db643944258ff9014e22841328847107e009487b805302ea123c24c80a90676061441b80af110e21d405f800703fa22f4ace8141039907f60ba8020817f15b4262802500ba016c41a81fd0a062f1a054c4c5059e1b6c842884b1142099432c890f0d02246401290f7108601741a5805704de02a447e8903106e02fc45c426f898a24f449f8837110e02fe05f883484d723ec49c80a880a700341b5807b210a0c3416786db109622841328659121e1a0448c802521ee1e1c029846708d619243594265860e0a4c1a5405380f60c3436d800d06d60094167865921ee07cc13588a7113e002c19990e5210a212c4218ff9014e243c3408847107e2464450883704ca233c46588ff127202a419d8053000e02fc02d83db110d014e186807b001600341b582cf0db6009432c908504ca232c872817d1086131402e83331ff2029c423884d002600f402183db00a5051e01882c50822051c1d1426580160c3403d86590db600341b590e502fa42141678847107e009487b8781109a127c1ed829704c909ae005830d00f6196436d800d06d643940be9085059e212c4878681108e20fc48c88a1004a43dc3c0884d127a23f446680a9093e0cec1ed83d104cb016c01e800700a5096ead38b9d07c1014e2b6851710c2141429684d907360bec1cc831500a60e720f9c30d001a002c199836b00f60b3c32c86db21ca421442588431ff2029c4878681004a43dc3bf8787107207b647a8632830b0cec08e417f85ea00c417e417d9f1a00c419f411d89322214057c11d298502a636d8659069a46dc1a540a786d60dfc1c1841505660b04210803105c2100405589c68017161c03d830d014e1b6c006836b059e1964842884b121e1a04317805d10864ddc262800b098e13c448c9617108e20fc44688a1004a43dc3c0877f0f0e439419985b7015e0a84a448071129202a40fb80aa815f3144865839b07320d4413f8cbd03e502a601283d7298e0a5441c805b0696232c1ed830b093d029e186807b001a0dac1d0856b0bd213c405387bf062e27eca07817c814f029c2c381a3061201c48b882d503765aa4057835e814f16dc628831680f703bc03d80a9062e16dc2c389fb292a199c174902708060afc28681ec80f700341b5834902fe029c05480ef256e01c445983090dde0dac01284fd09f2045c2f3807b015502a6077831701520c9c2c381a3001a0dac01880ab03760e840c2824b09360c22054c587034600341b583330de60e1c27c89fb09fa4ed405483270c06173c29781bb0612)) (q (ReplayFast.packedGroup 6 0x5b246c340b382ea3e8a055c0ff019a006c00e81270153000402386f5014213fc3078333070e491c00580dd015202ac2c6900f06320664b6480f709da02cc66a84a5079a0de41bb83f3056220ac0a982eb036903fe00080cd003a0284394858d0ca6011c37a84ff0c1e0ccc1c3800b01ba02a407f811721920c6407b82b901260ddc0598143091a129440f8213141a282c51186ab0cf634da08bc375000103fe00080cd003a006c050858d008e1bd427f860f06660e1c923800b01ba02a4055900f0632066416d80f701fe13b415880b302a606d4175811706f212342528cfd1a623354694922d1a59045e00a801b04f2153441540ff950a43241bc40fd9cca36547d396a91f4502be0938e3a808f000400580af01421bb4885801d008d02be00080a1001602bc18c809303a21854077d6af0001038e3c287811f1d0386a938000815f000405080e1015e3ec2070c00101423c9c2c380ab00161f5c3948faf1f4e000439487bf1e02049c000872912ea274409740dd800201240ef808e819b5ab400040afa4c60002055c00101420c7c0f0809281531e34000407f8c7e0a8203bc031008606b2006c001005e026c006803100ee023c00a944b2b9601d203bc001005e026c054944b002a024403b807f0b9a485a054c001006200bc04d800d11be06ba03fc001237e00ba01bd48912b900be018802f025e014c01b8031001a41f201bc031001a06b469e802f025e014c03f80a9142a00dc06640a9800201fc0178031001a34f40d6812f00a64ce405080a90c0613dc50f80ab1442153c50b974710e6288c3f88d848157000443889b315d2284c0708d68815300bc018800d1a7a06b40978053143215842a48a2110e2285a03fc001005e00c40068d3d035a04bc02991431ade09ec03f8a190bee17ec6d7407f800213dc2e591ac80a7049c0928d3e806f0004050860309ee287c6c08db70dba36e2006c0010062078c5cc857f230601ec00680010136067a017c00100fe00c40178f11000200bc01888c91d3600dc02980a3814202063948f0080a700940188e332642190a01bc031004601a4423885f0c8638f2017c00100c600c401785f702ea02040d6812f024e008412580531432256401b81b7009a250c30184f709b2287c2e485cf09de28943f68f7f068a0ab4505405382ea17dc0188025024e092c9f2812f006e21244ac8a1922a2238c30184f7143e014c72596091cd1014e2fb851b00a6165c3fc8eb8805f00bc040c00100ff00c4031918300f615fc5cc81e3001b06c4006402f80c600c446481ad1cee048c01780378002028499f402f9ee2000473b8d271f46013426c802f006e130a03dc0010afe13bc0f196cb0bca060c301848523d5017e000804d01465c82021c00100623b1cb5a9220801b402cb60400b8002010c0068049009a00c4005857f000a2efc85481c4801700040f1800a808700042bf81e3222e2e640218095002a171a021c319000100fe0008e371ce2219c739402d83c624aa006c0012d9a598419080a10345002e050892a8003000402f836b061e002c006828f053600e486984f9256e3d5426783670bce01c428a81c1005a0e94b95902b27c1003600680010ce601ec1b34013859e5c2a000c00106ce0036869800a8013056c032909123c10006077800d061e00241b58001061a002c187800906d652b40dd8013074a057c2b7829b2d1e0e84123812701020c5c187800b22f603f2009c39f0536091c004836b00160c5c82680fd1eaa1cfc4e2934e801b0c3c004836b0002002c186818100e10026006830f0026062c0044013801a0ccc005830f002600242c9840480270034199800b061e002400993e51092238c2c9830f0dda07ec194934100fe0d42009c03f0012009417e82d5062a0c3c00686ed06660e1c0058f550c56004a01fc0430019004e27c851502963a6a006c0ef001a00240dd83a100620c3c167916f001600e47aa84cf0a2a0c248338326801b0e8400681f700c6002c18780090156092c24d8039062e0c2485f8434801b17dc00680630b0e092c249800b00aa0d22006c0630b0e002c1fe800900aa00948a18f5b0ad200fa005c00d06ce02a401881bb01520c3c005835f02e20374077851b00260dac9f2884911c645ec9cf8308802702a406e80ef06be0484009830f267217dc28d8031025e05c40578f5d0c06547443983090f022ae455e87ff2b7903761af8121004e02a4005933100a60e92057c4f9061d004e1af80af002602a2057c0a9061e002c37683a1061e02a400586e9051e04840b891430ad202060778081061102a6006836700120d7c006914301520dac01a904d099a1cfc66c40a9a4020c9a023c31b2b4a4532006c317061e00349da80a900be1984147846f204a54b42ba85770d36114c023938a815302a48e986390076133400693b50536471a054c0a9001a013c7ae80ae809f02f400a804f099e4b2c94d80c18c96135a05ed3b509b2136c110864b238d02be187800d0152587460e84cb099a271400a84d909b6308c29c864b07864dec58580af017a1ddc05580e3061102f6187800d015204a2057c36b061e182ca7095ff04d20642006c30d047a030418780bd015e4adc006807106be00bc1d040af81de0c3c054830d0182049c05e812f01ba2a9407f835f064e0c2423680af0f7e13dc1b640ff864e) (q (ReplayFast.packedGroup 6 0x452c7ca4005807e0064012815b00ca212447180050bee042c65693e0802f000401f80190642018c06f8001003202ac01280a102b601944249151024e0c844a181b7040217ec2f3803f1096243c2208333070e018c0028047014602cc2b99159289a029c8e485af0cd2005c01c8b610f3606aa059c009007e3ef2053c57322b2513432b865c8147002401f80ab00320b5479e8b871e89011e199838716f500260048001014600fc05580190882011c16a80a6808f028401f80a30166397c05d8047024a006400281611f3a068c2b880ab004a2c243a5884b108e0fdc487885f0d62036c28a838d17863cd459c8f85095a0684238845f10163e7a059c03f008e434c0d140a380024994004c03f01423c2400c80250011028601f80051d7d011e0cb8000807f0004051804706660e1c01880a101c20e2c063803f0b1a04ac0008039014240340cc86710cde006c27680b6807f00040519171018e407c01c80b3007e00c409d80e1014216340558019004a00141dc87050e1e1c44a47858509de195c18c900d0126006c00e80cb05460334a7586d701de102c15c82c306ca03d4987815721ce343469440f58062006403180050412344c1ec898b0bde27c2077d6a300010336000821b041e0854b18930e8197000406380b30666028c1c382ed0701031e07780b3014645c407080ab018e3ec42f380e1006203d40658781019903d600086d90cb2179c05080e10032018c00287bf0a7e3e8c23a9199122a239400a890f253e58f2066c0051da220cc73f40cb80623e82063c0b30146038401f80310032018c0028bb31d6e3e947d58bb71ccd02ce05480a38166028a05bd3eb0a2603d48e540a381460002059c00101420c6404981b70002006407080a1004a001427d8eb30bce056ca0b8064815700047d695271f8902a68e78000814f0dc479a4099a93a000200cc0010032028439480ab1b29011e00080a1168100fe1368000805b1c5427740198002403c6cf400ba8461f62002c00124ce000400285790156011c09e8f850632450c005804d1286031c86991852d9a06dc05b8099024600fc32b80a70252389c52f80691e1621248a88e98801700142bc91430156011c77d80cb00020014023811906320ccc1c3969f2af20b7c333801908124aec8978166800b00040238005018e02ca002c047000a00b40058468805b011c0028fc9008e001409e80ab005a02a43db8d9f008e04f47c2800501563c2424b80510282009416b8aeb109621244629151034a080c1fb81b717b2185c1b140a98002011c09e8f85015605040668f0a805b04f400287b7008e3e14054802d1f9a4d447db40a98002001402385e7015211a2016c001008e00140a1802d0c2d050e0238005027a3e1402895c68283563c0b98d6a827b3a7c00096d9008e068a091d6511f8902660008005008e3c3c04c8fce823f5c84000411d93b2200c08e87fb0fe6303a08ec8031822200461c41198882000207bc02508a1027638087e28133219c7e640058002011c002809d03460c8404c80df80023e644a181b71f6a367c0fe8f0881935b8c78285e91e0d02660008333008e0e1c04e81a30dd60c843698119000a002c30980992a42526481d832d023a4df40f0811f01ed027677c80012702011c8698123024e0014903809d0af2002c19983870882032c09e84af032a1e9cb5581412b32250c4a78b450f764b3c1ff831d01be03241f48cb682833ba4000413d8252179c09e40cb8196000209ec0011f0a403c05b93191c4e21248a88201036e248c065412980023e1416193fd016e0b5c1688f9b02923d02091c005008e3c2207dc52308ed02769038579000a0ccc0238387013a03ec66484ef0b6216bc3cf847681f7011c0058005015615e404e955b014e17c486980fa81ff4b2c57440fb8002049c05b812f03ba00fa053c00103d23efa04ec001008e02740558579000a002c0c781951f0a029c07d8143011603fc96593cf022e35ac71b918124de3b8a07fc001008e002c00285790156055c0c781951f0a03ec0db8ae91df63e5c8ef887b108a363c72f83c9204e3e6a07dc001014e011c002818f025e02ac2bc800b06660e1c07f8155002e423408a8efb01f61d3c7ce8867027a3e6a08acae9000103fe00092cf124603ee29e8efb1f2e049c2f88a33155e16fc54e40a78002011c0ca8f85000a063c09780ab0af2002c19980fb076e01240ef80c9022a03fc96780a71df63e5c29b81270be21c2c2998a33155e2a9c1d481c30e8e29e418c902706fa29ac01f86af04fa0e3c18840a79246000204ec0050016011c04e818f000204bc9318efb15da3e5a04ec001000a002c1998387013a077c05383210dd6442ca4b832d07161b4c08e923f023f432467340a7800215e404e81df0016029c2c68001009a2c5c60d84ee814f000402381df000a002c9be8efb1f2e049c2f8896d026a0fd40fa409d800215e40058047125a1eec0a8801b0a1e442c0538f96800b0004023809d03a212dc82580050312183411941178002045c7e2411d8002012c043965e823300041db83c303be072208bc8671f8d03fe00081df2b5903de000923f039103361028fb6816708c47ca40aba01e0002054c1e301260c841134047800202845b480cd003600740548001019a007405580a1008e491c0ab905f0e5200040598d9102ee) (ReplayFast.packedGroup 6 0x5ce4a1800082d355c40004167a2ee00020afd41d00010576a64800082b744dc0004155800a53620a9d47b00010546a138000829f24b4000414b800a2bf20a4d2d10001051e1968000828b46b40004143a44200020a0d19f000102460488000816b001405a4095812a0002044c0890001012e025800080930124000413d800a3dea09dc0051ed504de0028f768257001437e4129800a3d9208bc0051d49042e0028cf4820b001472940ff800a1be207ac0050df503c60028eee811b023400040ef86560002076c005097d037e00284c081b700147b440cf800a0c02065c0050549031e002829e816f0014150409f813e000204bc0970001024e0498000811f023c00040b383c60002057c1d1000102ae0ec80008117022c00040a9800a35e204dc0051b01021e04d8000809b0134000408180022ba4011812703ee005c09784c314a6132403fc55b149100a6014889b113a2224a8b407b909654944234073800a50048688e428083049c4b340238002010404f8023297a02cc7ae40238002010404f80230e523652020c0010046010404d8d6e80830204000402f800a000427d80170e7e13f44c284ef0b321424068905f25362fa401780930082161419587028083005c39f898509de1424a5d852a805f17340a28714804700bc01180050002027c01880170e520e2c05480410c7e01fc2c59489136e40dc2a789be8083000404f87290002005c3178fad1f4652f405090850c1e212cadd8fb08047010478c80050002005c78097210c463bcc01780230c7e01fc31d948900e6434c0978cd1018e48f451f868f09dd01ce000802f002e18fca448f01009a008c012862f00e23c449c98ff30ac61574063823917c220c2020c073005e010478080010ce6005c31797210c964a6c0388f55018e4e4a039c02f0046009400b803b0c72010478084cd19aa33440298515238e3dcc0818f111e2e3a6c2f48be080a7000401d8ef315d25c640ae4041802e18bc01780131e3500be000802f013e0014778402f80021ca4070402d800a3dc200bd26b2d8a132c0008005008200bc00b85fd0ae6445405b809f025e014c01682a10d2a0efc1d88ceb1842031c06f402d8002148c28e85fd031a15cc88a80b7005a00ec055810d27ae01ec9fa808703ce033cb0340538ae64454148805313c21a52029c005291233cc34a4041800200bc00b85fd0ae644548ac802d2e42132c38980fa802f0004002802f016e027c097809b005a010477989fb2e42132c06d811b0442420c1db83c3078e2a7c610800b2dca13bc8c280730b3202bc00b8053029e032a057c00515c2032c09280ae8197294c2b08a4c802f005c09385f11432032c5264017802e16f40b08e3c8083000401780b7013e04bc04d802d1b2a3e9c78080051ec2049c7d78e6502da09042e88f811d6631540ca813b27363ec2017c001016e026c01780ef1b2a000405b809b013e560c8e98001004a02dc04d802f01de027c02080ec81df00b44fd82b50995010600080b7013600bc03880e11f4e01047d140ed9dfe067477e40e7955e066c35a40e5a426000205bd1d30002001405b87291ec103860028f60816f0014000948905421ca403880b71e02049c4ae812f020a04d48ea91cb20b2039c1f38fa31b2a05d412740b7800200b43948faf09f600c4307813b1f4e270c7d840b38002417c2d39049006245dc82d820f05061c8a053c00529123dea039c0fb00cf1684277404f8ef2502a016c001000a029c039804f013e53ac196872903d6019c1508ad520ba0a94865904507d6074411b8cb1005a0a1478f40678002013c04f900321fa0004027809f275e0004053804f013e01cc39490b1016600041c5844d00ce02dc0004067800a069c03380ec809f01cc8e6804e81bf292c529854b149902ae1de80aa817b533400040a1800a3eb41678f60809f0bdc02780a100021db403980a7009a132c05e846f1051036e00080ff0995013e000800500e6029c02780a12e42132c57484f90d7e4b2c3bb803e819b00141da83c10981028603980a7099e132c01c94ff025e2a8a027c43b014e02848e984cb009e3ec2050d6c5014e02cc05040b7aa3a02da065c005029e52242148016816f45a426940b3a4360002039c001243649ac00080730166027c8a340b380e602cc2ce9142816701cc0da81ad00021004072914280e7132c336851501661824374860f0fb6029c277850923a6133c01c812f00e62f3c29587430e6a02dc36580712b06011c7438db50d86283c51081f1143502de26780390dd204bcac180b7018f049c5ad40b79436287c33c8a228167000405380b309ee133c26580150072024435e84ef0b3204dc30a9439248102ce05984ca805b19a401640b3814e02cc07886148157001405540b38002029c04f9427161646b2053c0012436029a055c3b1054a5732053c0a724d617f401740a7a09a133c26584f9007207ac772802e814747ec00040a19b723f8478e80f71fb1011e78c8fd51b6a2c8c7ee403f87b200fc3f987e71002306201fc03f0fde1fec61f403f982a1f8460b40178ed2001600080050f1a005a00cc7df039d005e00080050a86068c26f8f98801300045749721283a24b42eb9094800b0004004803f000a00c49328f96800b001401f8f08800b001401f801900c6045a002c03f0142002400b8f97000a)))) (q (q (ReplayFast.packedGroup 6 0x2c40164085815e0212050c0ef23e1026e00b8e6e8107005c7384081802e39ca03fc0171cd501ee00b8d4680e7005c72f405f802e391202ec03101663a6a02bc04d09b90156051843d03c5014e03781930b56299c52c841b084e10c2023c017181500e63ab882c805f003433390272a86052a016c00d01b5008e0dd819c802f3e6401690d3002e0134011400380063f12016cf9921a6068c077803103ae0452011c0b50302068a010c2cf0351005e86981592c1641347c281a3034e0084078812902761e240bb8016804318bc7c281a71e123f140108fb4802f04c483a8139016e076459f4015827235247a0400f83760fb406f400d801a07cc00a400d801e00340548017001e00340cc809a801f00b40079489016e0034011801718ca319c6ca811f022a188c017852f163a043c5f4927125364d8c6de8080805f045408f8127291207dc0178623138a49c494d8c2300fe294a017c115023e0134333902703e2175c0e1402d801e005601a8087005e1332007c1f3002a003c00b863f004600343178db51b52008402a8d8a804317dc16681770f12311c456887a802b003c00b863f0046003400a81f31a9636d40418da8802b005404394a903723e0200ac0170c7200ec0068c651b16365408a84cd197a2caa007c00d21a6014c0f98d94801b00348698015002e00b400794890c7e0034011802500c607dc3178d271faa34a488c801310923f5c8a88fa31ee6040c7e8891f23c23b2200ac017005a003ca44863f0c721904006803900460094031862f0b0e05d49f1824b0042212c2498347068206dc4878047023e06447aa81730a2a1b047f586c717a20052023c0551f0100562c3806303ee011ca8c9248801f04dc006c017001e18fc31c803b004a003402980150bfa45642b9818d0cae44547d68d0701c2028488c93d71fea197200ac00f00a6008c00a816d1cc900560128065001e003402980170c7e008c424915101c23e9c73280a1172a0904b618fb11f023154759400d802e003c31f806300a6003405080fc801f00b400b9489070e003c08580150886015a00ac01500af00b40d29489020a003490081ce802b00b4a44810b002e003c31d8635070e008c0fb923d09de1a348a1868926c6083c070400f804600b4a4480a700e621248a8884710be212c446890f1086009400b8105001e145494d951f0c4a045c8c29015034a03dc0e7400f899a005403d802d2912005c317802300e2048405382d508f6067c0b6802500ba015c124800f0176096408b80d301c200b40118017023e017c31181cf26f603dcaa081a080f700b4053807105aa008c090816d2912005c31784e70d0a2414070877d0dae047c27c92710bce080410381b7091a1fe404a82f1033500b60118025002e18bc05f816b005a041409e816d02424344423883f10be016c00391db0a2a133401d807b00e1014e029811a80f70b5403d402d8046009405f80170c6a18ec0b793e3070e042ca1d802c82df005c0b580bf070e008c01281f7108e212441f885f22a205bc0f3805b000e042c082802d01c205b48ed844304e608120b7c8470046217c41f816b017e00940fb81e700b6001c8e2810482d702fc09bc13721a600b209bc039070e008c00b8175004203840db804d023e13349e180950a2a1cfc3638feb0d8203dc5e88136817f076c86980170046076c109862f02de01c401d86410c72133410a80bf1a5e34c40b542159d0e328c652801316f63a220b7c0170046076c109862f058e28b4743801302de3a24b0e8e8a842718bc31f86350c7601c45168ca3194a50ea104d3cf0f465a0a102c017276a047c0b982050d821b1c8a19717041211ba0edc01703b618fc011862f05b201c20edc21303b63f54743800d24023f72109c1db0046009400b862f1a5e3f54698812727c617dc125939310923eb4249807111c601349e18f551f1e14548cd93e11dad076e01180170c5e0b3c842801302de211c41f81db0072008c01280170c5e049c9c9805b00e200f4266851504263e8c7d88faf01ee45ec7d342138072133429090e9002e18e40118127276a047c08a8dbd2672308c84684d504ba097c51f41db802e18bc0098023017e3a2409393931cca014c03840bfa10a211c42f883f0046009400b862f02da0484516805b000e476c28a80be82df421481881da800308d4000403380660002061c0c300010016002816e81630014058420f85a60002104c289000104060808000840b3b3c0004203800a095a089c005022507560ea800083fb407400041fb845200020fac21d0001046e08d8000821b043400041f3a956000207cc00501f107c61578000826700140994045800a011200fc01f000104e600281388007001400141ed800a427a02ac00500a907ae7f6800083d3234400041d783ae00020f3c0051c39078e981800083c3001457c41df800a09520eed0b5000107660028af483a318dc00041cf800a2b820e6c00515990726002859e838b0e5400041c3a1c200020e0c0050eed06ee1b7800083731ca400041b1800a4c520d3d71d0001069600296d683430014b53419f800a3d6a0cec00522e9066e0028f7e83334eac0004197a52200020cad00300010646b8c8000831f0004002913c83174bdc0004189ae2600020c2d3b10001060e9b6800083034374000417fa46a00020becec70001) (ReplayFast.packedGroup 6 0xec0188f05093604844c1800f12b100ee002807f1f6e417c6cd80271f0a0b0c7d9800500fe01040fe8270804f0014206817900a21edc4c8401f800a0b0c01681570076007c6cd807f00d2212c45088c5009e3edc01380491f0a029406740498092009e002801f0076366c161815700d2212c450804f1f6e01fc3ed80f51f7211140138f84809f0014016832f1f721b7417482e51f0a415479d402f800a056200fc02f065e005c01d801f02ae00b417482e51f0a1254027830300a62c9c36e80811f824bac7a140538f0a00b424a807b1b3a368c6b885eb0dba1efc0e38807118e2512027c0050076005c01782e9036a06cc0578092805f001401d8017005e013c0d981b5015e03bc049404f805e0126223804183aa0602013c44f02ae009a017c7db02ae03d402080e3089e009e017802680831f6c07a812302ae079400287db01ea048c4f3403b800a00b43ed80d105c60b9c0ca8f850f6e048c07a84950076038c6088105029e3e6201dc00501a21edc7c280171f6e036c1d6805117dd00de057808e805f0014017877d08b207944c1953d0ffe034c4c7402f91be005c014801f131a260c3fc8990805300142ed401f800a00c400f402783be27940f287fb13e5004e0028d9b0f023682005c3b9078a037a004c009013a1fec3f78c3c8013027460987e11821001e0908006800b00340028009001602d40238017025e004c4af802d004e00a44ae82951ae20b3c7a04029800a002c05a8047002e04bc00980b7004f257c016815b004e25bc1a18345067225740878966804f002407f4013801600240168017025e011c00280b50026009c1708195035602ec05f80ff12dd009e00480cf081a1164227844708aa25cc4b3896512c61cac1e883f9117e22a41c98295016e2572009c00b1e12026c0058005002e04bc02380b512b205b46cf40058016011c00b812f005a00d4a698f8500260eb40148027006e00bc14a8113000a017a01bc00b0012009c82f8029002600d4a698f85002e03e47858ee3018a3d72017cf850012290c5048425086610645238a55148a03b450882b10fb645640f04029806a01e4013c02722b2004c004800b002e04bc01680b72912000c7ae85a1228603fc0238a50804f002c00b8013025e00b4023802700de02dc01b4027801600240238671006a534c0098015002e0eb47c2812f00ea014c7ae4013801600d4a698017025e496c8aa82e315e2064c14c8d550ce2004c5e180fd0b4e2a8a009c03529a645540c982e31aaa08fc026906f00ae05cc02782b88017009c006803b0232002c874801301f62f0c0134013804e2f0c03386f10016003408c80270a3a00ec874925b24fa5012005c00d0232002c013803b009a0124044808d1786340428e80fb01ca13bc2bb85990b4249d4117904501d1002e013925b0076004c02693b5032205240148153001603048e394428017004c0b980ab004e013492d800d0062002407f813300161d640f44013832e0034013802d1a0204645bd800d1b1e00ec00680091f363e7494f8012804f0034018802f014e065c016802700f6017c14a9035060601cc02680290229009e0169489001a065c0138d9e805300c404a8153029203da013c029024a009c0068031005e029c01682cf210a212c42388a1107e0d2c02d8303007a02540c581490422058405b8a0880530494013800d006200bc0538197005a05a401482cf210a0584423948b107e0c0c02d803d012100a60068031014e00b46b88d8f059204540a7815f21060c0c265834b0c5e00a2017c009001a3f12004c00d01a200bc05a80091f3100be06880eb005a009402086d7001a347c09587a30c1a556404d81611f3201c4181802f00d6212c95b88a129120d2a075c00d1b3d00be161802e80e31834018804d029205cc07b81148083074c3398587020e01c40fb800d002e034405a937901d61f6c02081cd024e04bc4b9896f0202209440b897112ea1c943b1878b126e24c4494893907be43044ae810f92c20fac086410183ee005c097812701a202d4104896d259615244b5404180e207dc006802d1f0a124c06880b5008103ae03881f7001a00b47c2849301a202d4076804080e3003403880eb00623ef2075c11700e300347c2801701a203ac2db8107256e55cc9868f091b3e026c038860d02f20e447e490370e4e169c197802d0c1a3f240ef849500e204041c8809a82032f9c5f18bed17de0404115855f003104065f18a7b17e103ae08384f92ae603ac7e48d1f1a3618ec31a8267247a04047cc4107821e1e8c088810701da00c47e480eb1f79041e088832f021e1e8c3cb8106822f4de478341079f0a53cc7e4802d092a077c0838c050fa217ec0188f08822313e4087c59b204d043614080ca800f009c249834f1136227442e883f00b6001c7ae8515152d042e1d883bb01bd01060fb8017025e010202bc6c700ad04161068154817702cc8c18031002e3e140d18047016a04bc049817d26f20aac05d895e820700340d140f387da04d2011c03112b2008c4c140f1816603c2029c40d00a5018603080f2805f50fc01740fd8ea6043200fc01f036903de0888b1680331df400c40f180622f62070c58704e9036e00b8412802b005401640d390121cc2036c01700d902fe348802c81772f7401640b181de3d22054c017082d004600b8010814f)) (q (ReplayFast.packedGroup 6 0x7c0f5815101de1dac173866b23f9002e0028fb5000600c4004cfbd001e0024197802d017a0082004d6a90135000e0068f0880030034002800100061f6c01787b680030034024840d0002000c3ed81f501de007404a86bb009d00060028031000600043ed80b501ae00d4a47845d027d000e00580010012085c00183eb01960434025809480171f6c004800b019a03b400183eb0382042c01b80c6801300140068159001a004c031805b000a006400687db0256004c031800900060004018801b007600440134019801a1f6c0958003208e115a009c00d00061f6c0098733209a367a009c00d03be1f6c09580290012000c436811d0bce004c05b801902fe32f43e94013800a003400480010fb6004c05a88e700360042014c00d0fb604ac00687db00520014006802d00060a443ed811d0e66413401e8c11180a3034009802b0f0219f403f9467069d00ae002802d1f6e49842f5802a807b00340ef402b9f7e00c47854029800a1864018861080330f041d980ca80130034002800900060a4400b802d1f0a125400c80a903662c1c3c2878300fe366c75d8fb700560b2cb94832f007d0066002802d1f0a125400b80010fb6025c0688ac7035e011402987831f6d002601e80190052002201fcfb910961b749e0403d800a006400480010fb6027c30a401980120034002803128b100260028009038a00043ed8019010e0f940784019800a0424004c0050012000c3ed80192112003400b805b1f0a11a438d803504c64b8201dc3f30eb6032c38383c10fa9006600187db208e00fa004c0010fb600c404f8019211204ac0044019800a000404b809f01523e14016801900760b2c01d8001005a125404f8003052201a442588a103be0d3a01dc0050002025c04f80311b3a17ac6cd4019800a0004016809f1f0a125404b80a9002e000c5818c090e3610ac13087371395000e00280010fb600ec00c8031013e1844001812b0239006e0578031030e006a001c0050002006404f81a3065e00c43ed90d50c22025c01d82170446000c095803d0cea02a4008801b810a42243e887d5029a006c0ee403d8002006404f87db025600ec01e8225045a080a01ec0190076000408e8223161d009e10182250239006600c803b0002009c01e805100aa2e3c40087ff170213dc5c5405580021fd43fc87fb037e2e22028c03b00022dbc5b887f10fe62db427b8b6a807b005c01380190076011c0978a5514a61fd45234027800a1f6c013800d0c31009e00c800d000a000400b802d016a068c097829502fe044c79d849b23fd006600c80270fb6070401d80f3007a014403e403d807600f402c80550fe21f7c5c8405580762e4a01ec03d15821f9455e403d8fe21f7c55f401980321f6c23f805501d9009e000803d003213dc36b87db038203b401d805f004e03cc02e805680bf1f6c23f805580aa036202ec05900b901560e1801d00a9017602e8ac10fe62afa02ec7e10fce2af202bc05901cd014602c80ac807b001400c87db01da000401e80b52a8e10fc0a081a2803300143ed800100a228ac02880570fb607b41f6803b00ba017c52b801914a9017e006804680bb014401d805900ae1f6c0f683ed0002022c056805d067a00b202eca6d14de1f7453840578fb6174c24540518fb607b41f683e30076014402c80010116015c5568a6b14f22aac0fc87dd0fe2298455780d51551015e000808b00ae2af453787fd0fce2ae456080d514ce0cd4016405780021fdc3f087f3156e29b455f8a7f01aa07e453240518076009c3ed847d03da0fb40e080510166122a028cccb03dd00ee00087db00a2015c10b803a80af00140008051001a015c10880970432082c057801100ba016430f8ad880bb288c50987fb1431015e00680010fb6058c05a40518fb6014402b90890282012202dc0b50001015e006800500621f6c0d1816301de063a029c0050fb606bc071804480a300343ed8049009f04ac0a24049800a040a01ec0010fb602d417380ec80770fbc0f64037847e0b840ae400980121b5c3f5809c804f27ac4d84001801a001400081a3003f028c00e8180801f00140d14001803e417c1618037007601a44218ff9108e007c4a38025001e000401687db0092263409186df030203bc3368041028a020c01e80932112009c030805c80931f6c095403b800a00dc007801f005a1f6c6d080130dbe00ec3db812b163d00ee016800f1b421b7c0098037003e1f6c01d80410892264201dc0f5131900de0028001003e02a4008803b00f605c46b580af080247cc01b403b800a00440548001001e0b0c0bd911b0106212c3c0890f2ba202042008040801f001400782e90151003e000801f005a1f6c007807b007600c46b585f9093604844c4898312b206ec0e4403b865e0ba47c282e500a5009e2fc81ca801f0ba416180691092238c1978001003e00b43ed8f85092a1e148038983132203b434b8031131a1b747e04001800a007c01687db00020cbc06882e91f0a02a424a8983001e00c4076400f800a3ee43ed8fb30f7e574c4c94001800a01fc00f80170fb63edc0d8905f1b36009c7c2800101ea3ee44c680112d16050c7828fb3010a1efc3e889fe800300143ed801f00fe3edc82f8d9b004e3e1468b8d15002e051c00780112d16050c06e8f0509461844000400f800a007c03f802d0fb6) (q (ReplayFast.packedGroup 4 0x3c1668009000605fc8a181fb0dae5224003809a801f00040058f8501a2000c004802d1f9a020c007918302fe02c47608f41002a1b5c217400b800a068c002800b0002000ca37806d00120b9caa393390026062407780a30142450c04c801d048609140de844b0af602540c18721036e17342ec81ff10f621a406180391d89004e0048031008d0046000800500c600240188017016a004c7828f0f01c200640d680470021004e0048031008e001400b968b001200c403180b50026006e00c81ad0021004e0058005000200940048031002e5a2c032884922a202e410340118016260c00481850062005c0118959095604b2004c00502b20004099801303a2367c005800900223c2404d8fbd0bda0592009c001000a04cc0168017001202d4023812f0c2605fc05b948901922932004c0110012004a008c0051f69002e005800d0135002e002800d001600b42498f8503ee004405a82e7002e04840d1812f02fe03bca4480b714820cdc51f4011801a002c01684931f0a237c0084019800a010a008c0050016003400b81f70346049c097801900ee460c00889588033001400581f7001a005c09781270d59002e00680038006002c0028159002700040188133002603bc6c780051b3601ec0268173031606dc4358d5a8027025c0b381470082) (ReplayFast.packedGroup 1 0x1a00040028017001200c400880030026001c6cd8da5016a00cc00d4007800a068c016800b1f0a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34698 : (runProg 6 (evenMask 217) (s34698,get4 s34698 0) p34698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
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
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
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
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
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
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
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
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h36 h38 h44 h68 h85 h98 h102 h103 h108 h116
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u35 := (R u44 (R u36 (R u4 Z1827 4) 36) 44)
  have u40 := (R u44 (R u36 (R u4 Z1836 4) 36) 44)
  have u52 := (R u44 (R u36 (R u4 Z1838 4) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s34698 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3283,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z799 u8 8),(R Z4901 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u85 Z1481 85),Z5699,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2465,(R (R (R Z7141 u35 35) u52 52) u116 116),Z2465,Z2465⟩⟩,⟨⟨(R Z323 u8 8),Z3473,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z967 91),Z4989,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1590 91),Z6149,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2776 u38 38),Z7284,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u27 Z531 27),Z3789,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1147,Z5136,Z1147,Z1147⟩,⟨(R (R Z2063 u100 100) u102 102),(R (R Z6570 u35 35) u40 40),(R (R Z2063 u100 100) u102 102),(R (R Z2063 u100 100) u102 102)⟩,⟨(R u57 Z2923 57),(R (R (R Z7457 u35 35) u52 52) u116 116),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z694,(R Z4756 u8 8),Z694,Z694⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5401,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2320 101),(R (R Z6978 u52 52) u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3172,(R (R (R Z7701 u35 35) u52 52) u116 116),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3307,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z816,Z4918,Z816,Z816⟩,⟨Z1510,Z5820,Z1510,Z1510⟩,⟨(R u57 Z2497 57),Z7177,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨Z389,Z3550,Z389,Z389⟩,⟨(R (R Z1038 u68 68) u116 116),Z5032,(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨Z1631,Z6214,Z1631,Z1631⟩,⟨(R Z2804 u102 102),(R Z7335 u40 40),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u4 Z576 4),Z3835,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨Z1184,Z5190,Z1184,Z1184⟩,⟨(R u98 Z2152 98),(R Z6618 u40 40),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u121 Z2945 121),(R Z7503 u35 35),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z713,(R Z4776 u8 8),Z713,Z713⟩,⟨Z1351,Z5443,Z1351,Z1351⟩,⟨Z2362,(R Z7013 u40 40),Z2362,Z2362⟩,⟨Z3197,(R Z7782 u35 35),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3355,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u65 Z866 65),Z4938,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1530,Z6030,Z1530,Z1530⟩,⟨(R u98 Z2587 98),Z7200,(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨(R u1 Z424 1),Z3596,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5056,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1657,(R Z6316 u35 35),Z1657,Z1657⟩,⟨Z2839,(R Z7374 u40 40),Z2839,Z2839⟩⟩,⟨⟨Z643,Z3886,Z643,Z643⟩,⟨Z1212,Z5293,Z1212,Z1212⟩,⟨(R u44 Z2224 44),Z6905,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2981 121),(R Z7543 u40 40),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z733,(R Z4797 u8 8),Z733,Z733⟩,⟨(R u91 Z1387 91),Z5525,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2403,Z7037,Z2403,Z2403⟩,⟨Z3233,(R Z7810 u40 40),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3417,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z920,Z4959,Z920,Z920⟩,⟨Z1550,Z6080,Z1550,Z1550⟩,⟨(R u101 Z2729 101),(R Z7259 u35 35),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z484,Z3745,Z484,Z484⟩,⟨(R u85 Z1126 85),Z5085,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1879 37),Z6377,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2880 u40 40) u52 52),Z7400,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨Z676,(R Z4737 u8 8),Z676,Z676⟩,⟨Z1239,Z5348,Z1239,Z1239⟩,⟨(R u44 (R u36 Z2240 36) 44),(R (R Z6928 u52 52) u116 116),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R (R Z3103 u108 108) u116 116),(R (R (R Z7656 u35 35) u52 52) u116 116),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z764,(R Z4847 u8 8),Z764,Z764⟩,⟨(R u27 Z1404 27),Z5603,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2432 u103 103),Z7071,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3267,(R (R Z7845 u52 52) u116 116),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3291,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z804,Z4905,Z804,Z804⟩,⟨(R u85 Z1493 85),Z5736,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2475,(R Z7149 u40 40),Z2475,Z2475⟩⟩,⟨⟨Z332,Z3489,Z332,Z332⟩,⟨(R u91 Z977 91),Z4996,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1597 91),(R (R Z6154 u52 52) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2780,(R (R Z7288 u52 52) u116 116),Z2780,Z2780⟩⟩,⟨⟨(R u91 Z548 91),Z3811,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1156,Z5170,Z1156,Z1156⟩,⟨(R u121 Z2096 121),(R (R (R Z6587 u35 35) u52 52) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2932 121),(R (R (R Z7464 u40 40) u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z701,(R Z4761 u8 8),Z701,Z701⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5412,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2341,Z6986,Z2341,Z2341⟩,⟨Z3178,Z7720,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3311,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z821,Z4922,Z821,Z821⟩,⟨Z1514,Z5847,Z1514,Z1514⟩,⟨(R u121 Z2525 121),Z7183,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z399,Z3566,Z399,Z399⟩,⟨(R u85 Z1069 85),Z5038,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1644,Z6230,Z1644,Z1644⟩,⟨Z2811,Z7347,Z2811,Z2811⟩⟩,⟨⟨Z592,Z3860,Z592,Z592⟩,⟨(R u85 Z1189 85),Z5205,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u98 Z2163 98),(R (R Z6660 u52 52) u116 116),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u57 Z2952 57),Z7509,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z717,(R Z4782 u8 8),Z717,Z717⟩,⟨Z1356,Z5462,Z1356,Z1356⟩,⟨Z2371,(R (R Z7023 u52 52) u116 116),Z2371,Z2371⟩,⟨Z3201,(R Z7788 u35 35),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3376,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z885,Z4943,Z885,Z885⟩,⟨Z1535,Z6042,Z1535,Z1535⟩,⟨(R (R Z2618 u35 35) u52 52),Z7213,(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3613,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1108,Z5062,Z1108,Z1108⟩,⟨(R u98 Z1758 98),(R Z6320 u40 40),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2847,(R (R Z7384 u52 52) u116 116),Z2847,Z2847⟩⟩,⟨⟨Z656,(R Z3987 u8 8),Z656,Z656⟩,⟨(R Z1222 u8 8),Z5304,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 (R u36 Z2228 36) 44),Z6911,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7553 u52 52) u116 116),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z747,(R Z4802 u8 8),Z747,Z747⟩,⟨(R u91 Z1391 91),Z5559,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2409,(R Z7045 u40 40),Z2409,Z2409⟩,⟨Z3245,(R (R (R Z7814 u40 40) u52 52) u116 116),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3443,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z928,Z4967,Z928,Z928⟩,⟨(R u27 Z1559 27),Z6103,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2738 101),(R Z7264 u35 35),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z501,Z3750,Z501,Z501⟩,⟨(R u85 Z1130 85),Z5090,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z1885 37),(R (R Z6387 u52 52) u116 116),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2893,(R (R Z7407 u52 52) u116 116),Z2893,Z2893⟩⟩,⟨⟨Z680,(R Z4742 u8 8),Z680,Z680⟩,⟨Z1244,Z5360,Z1244,Z1244⟩,⟨Z2276,(R Z6937 u35 35),Z2276,Z2276⟩,⟨(R u57 Z3123 57),(R (R (R Z7663 u40 40) u52 52) u116 116),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z770,(R Z4857 u8 8),Z770,Z770⟩,⟨(R u91 Z1424 91),Z5636,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2436 44),Z7083,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3271,Z7852,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3297,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z808,Z4909,Z808,Z808⟩,⟨Z1502,Z5748,Z1502,Z1502⟩,⟨(R Z2482 u108 108),(R (R Z7159 u52 52) u116 116),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z3512,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨Z989,Z5005,Z989,Z989⟩,⟨Z1618,Z6164,Z1618,Z1618⟩,⟨Z2788,Z7292,Z2788,Z2788⟩⟩,⟨⟨(R u91 Z557 91),Z3817,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1170 u21 21),Z5176,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u121 Z2109 121),(R Z6596 u35 35),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2937 121),(R (R Z7475 u52 52) u116 116),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z705,(R Z4766 u8 8),Z705,Z705⟩,⟨Z1324,Z5416,Z1324,Z1324⟩,⟨(R Z2351 u38 38),(R Z7003 u35 35),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3186,(R (R Z7728 u52 52) u116 116),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3315,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z826,Z4928,Z826,Z826⟩,⟨Z1518,Z5851,Z1518,Z1518⟩,⟨Z2548,Z7188,Z2548,Z2548⟩⟩,⟨⟨Z403,Z3574,Z403,Z403⟩,⟨(R u85 Z1077 85),Z5042,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1648,(R Z6262 u40 40),Z1648,Z1648⟩,⟨Z2827,(R Z7365 u35 35),Z2827,Z2827⟩⟩,⟨⟨(R Z614 u108 108),Z3873,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1199,Z5240,Z1199,Z1199⟩,⟨Z2209,(R (R Z6692 u52 52) u116 116),Z2209,Z2209⟩,⟨(R u121 Z2973 121),Z7519,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z721,(R Z4787 u8 8),Z721,Z721⟩,⟨(R u91 Z1378 91),Z5490,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2379 u102 102),(R (R Z7027 u52 52) u116 116),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3205,(R (R (R Z7793 u35 35) u52 52) u116 116),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3384,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z901,Z4948,Z901,Z901⟩,⟨Z1541,Z6060,Z1541,Z1541⟩,⟨(R Z2644 u116 116),Z7233,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z459,Z3620,Z459,Z459⟩,⟨Z1112,Z5071,Z1112,Z1112⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R Z6334 u52 52) u116 116),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R Z2856 u103 103),(R (R Z7388 u52 52) u116 116),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R Z668 u69 69),Z4095,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1230,Z5323,Z1230,Z1230⟩,⟨(R u44 (R u36 Z2232 36) 44),Z6916,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7558,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z752,(R Z4810 u8 8),Z752,Z752⟩,⟨(R u27 Z1395 27),Z5572,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2415,Z7051,Z2415,Z2415⟩,⟨Z3258,(R (R Z7833 u52 52) u116 116),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z290,Z3456,Z290,Z290⟩,⟨Z933,Z4978,Z933,Z933⟩,⟨(R u27 Z1566 27),Z6113,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7269 u40 40),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z507,Z3757,Z507,Z507⟩,⟨Z1134,Z5116,Z1134,Z1134⟩,⟨(R u37 Z1972 37),(R Z6464 u40 40),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2900,(R (R Z7430 u52 52) u116 116),Z2900,Z2900⟩⟩,⟨⟨Z684,(R Z4748 u8 8),Z684,Z684⟩,⟨Z1248,Z5371,Z1248,Z1248⟩,⟨(R u37 Z2291 37),(R Z6951 u40 40),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3138 121),(R (R Z7674 u52 52) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z774,(R Z4882 u8 8),Z774,Z774⟩,⟨(R u91 Z1428 91),Z5649,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2442 44),Z7090,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3303,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z812,Z4914,Z812,Z812⟩,⟨Z1506,Z5752,Z1506,Z1506⟩,⟨(R Z2487 u108 108),(R (R Z7168 u52 52) u116 116),(R Z2487 u108 108),(R Z2487 u108 108)⟩⟩,⟨⟨Z382,Z3545,Z382,Z382⟩,⟨(R Z1011 u52 52),Z5022,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1623,Z6190,Z1623,Z1623⟩,⟨Z2797,Z7301,Z2797,Z2797⟩⟩,⟨⟨(R u4 Z567 4),Z3824,(R u4 Z567 4),(R u4 Z567 4)⟩,⟨(R u85 Z1177 85),Z5185,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2124,(R (R (R Z6613 u40 40) u52 52) u116 116),Z2124,Z2124⟩,⟨(R u121 Z2941 121),(R (R Z7483 u52 52) u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z709,(R Z4771 u8 8),Z709,Z709⟩,⟨Z1344,Z5436,Z1344,Z1344⟩,⟨Z2356,(R Z7008 u35 35),Z2356,Z2356⟩,⟨Z3193,(R (R (R (R Z7772 u35 35) u40 40) u52 52) u116 116),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3341,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z830,Z4933,Z830,Z830⟩,⟨Z1525,Z5869,Z1525,Z1525⟩,⟨(R u98 Z2577 98),Z7196,(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨(R u1 Z408 1),Z3579,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5052,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1653,(R (R Z6280 u52 52) u116 116),Z1653,Z1653⟩,⟨Z2833,(R Z7369 u35 35),Z2833,Z2833⟩⟩,⟨⟨Z618,Z3880,Z618,Z618⟩,⟨Z1205,Z5252,Z1205,Z1205⟩,⟨(R Z2219 u108 108),Z6889,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2977 121),(R Z7536 u35 35),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z726,(R Z4792 u8 8),Z726,Z726⟩,⟨(R u91 Z1382 91),Z5496,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2388,(R (R Z7033 u52 52) u116 116),Z2388,Z2388⟩,⟨Z3209,(R Z7806 u40 40),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z161 4) 36),Z3390,(R u36 (R u4 Z161 4) 36),(R u36 (R u4 Z161 4) 36)⟩,⟨Z908,Z4953,Z908,Z908⟩,⟨Z1546,(R Z6070 u40 40),Z1546,Z1546⟩,⟨(R u37 Z2703 37),(R (R Z7244 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z478,Z3670,Z478,Z478⟩,⟨(R u85 Z1122 85),Z5077,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),Z6358,(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨Z2861,(R (R Z7393 u52 52) u116 116),Z2861,Z2861⟩⟩,⟨⟨Z672,(R Z4733 u8 8),Z672,Z672⟩,⟨Z1235,Z5327,Z1235,Z1235⟩,⟨(R u44 Z2236 44),(R Z6923 u35 35),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R (R Z3099 u108 108) u116 116),(R (R Z7563 u52 52) u116 116),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z758,(R Z4826 u8 8),Z758,Z758⟩,⟨(R u27 Z1399 27),Z5591,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2424,Z7063,Z2424,Z2424⟩,⟨Z3263,(R (R Z7839 u52 52) u116 116),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z3469,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u27 Z941 27),Z4984,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1580 91),Z6127,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2764,Z7280,Z2764,Z2764⟩⟩,⟨⟨Z511,Z3783,Z511,Z511⟩,⟨Z1138,Z5123,Z1138,Z1138⟩,⟨(R (R (R Z2058 u100 100) u102 102) u103 103),Z6512,(R (R (R Z2058 u100 100) u102 102) u103 103),(R (R (R Z2058 u100 100) u102 102) u103 103)⟩,⟨(R Z2908 u116 116),Z7442,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z688,(R Z4752 u8 8),Z688,Z688⟩,⟨Z1252,Z5393,Z1252,Z1252⟩,⟨(R u101 Z2311 101),(R Z6973 u35 35),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3149 121),Z7680,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z778,(R Z4888 u8 8),Z778,Z778⟩,⟨(R Z1469 u21 21),Z5688,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2451,Z7115,Z2451,Z2451⟩,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3284,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z801 u8 8),(R Z4902 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u85 Z1482 85),Z5727,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2469,(R Z7142 u35 35),Z2469,Z2469⟩⟩,⟨⟨(R Z324 u8 8),Z3475,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z970 91),Z4991,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1591 91),Z6150,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2777 u38 38),Z7285,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u91 Z541 91),Z3792,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1148,Z5141,Z1148,Z1148⟩,⟨(R u57 Z2074 57),(R (R Z6572 u35 35) u40 40),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2929 57),(R Z7459 u35 35),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z698,(R Z4757 u8 8),Z698,Z698⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5402,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2322 101),Z6979,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3173,(R Z7703 u35 35),Z3173,Z3173⟩⟩⟩,⟨⟨⟨Z35,Z3308,Z35,Z35⟩,⟨Z817,Z4919,Z817,Z817⟩,⟨Z1511,Z5829,Z1511,Z1511⟩,⟨(R u121 Z2516 121),(R Z7179 u35 35),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z393,Z3551,Z393,Z393⟩,⟨(R (R Z1039 u68 68) u116 116),Z5033,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨Z1635,(R (R Z6218 u52 52) u116 116),Z1635,Z1635⟩,⟨(R Z2805 u102 102),Z7338,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u44 Z578 44),Z3841,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u85 Z1186 85),Z5191,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u98 Z2160 98),(R Z6622 u40 40),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2946,(R Z7504 u40 40),Z2946,Z2946⟩⟩,⟨⟨Z714,(R Z4777 u8 8),Z714,Z714⟩,⟨Z1352,Z5452,Z1352,Z1352⟩,⟨Z2365,(R Z7014 u40 40),Z2365,Z2365⟩,⟨Z3198,(R (R (R Z7783 u35 35) u52 52) u116 116),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3372,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4939,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1531,Z6034,Z1531,Z1531⟩,⟨(R Z2589 u116 116),Z7203,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3602,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1095,Z5057,Z1095,Z1095⟩,⟨Z1658,(R Z6317 u40 40),Z1658,Z1658⟩,⟨Z2841,(R Z7375 u40 40),Z2841,Z2841⟩⟩,⟨⟨Z647,Z3890,Z647,Z647⟩,⟨Z1214,Z5296,Z1214,Z1214⟩,⟨(R u44 (R u36 Z2225 36) 44),Z6906,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u121 Z2982 121),(R Z7544 u40 40),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z734,(R Z4798 u8 8),Z734,Z734⟩,⟨(R u91 Z1388 91),Z5529,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2404,Z7038,Z2404,Z2404⟩,⟨Z3234,(R Z7811 u40 40),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z247,Z3418,Z247,Z247⟩,⟨Z924,Z4962,Z924,Z924⟩,⟨Z1552,Z6082,Z1552,Z1552⟩,⟨(R u101 Z2732 101),(R Z7260 u35 35),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z485,Z3746,Z485,Z485⟩,⟨(R u85 Z1127 85),Z5086,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1880 37),Z6379,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2887,(R Z7403 u40 40),Z2887,Z2887⟩⟩,⟨⟨Z677,(R Z4738 u8 8),Z677,Z677⟩,⟨Z1241,Z5349,Z1241,Z1241⟩,⟨(R u44 (R u36 Z2241 36) 44),Z6930,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u57 Z3106 57),(R Z7658 u35 35),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z765,(R Z4852 u8 8),Z765,Z765⟩,⟨(R u91 Z1421 91),Z5604,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2433 u103 103),(R Z7073 u35 35),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3268,Z7846,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3292,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z805,Z4906,Z805,Z805⟩,⟨Z1496,Z5737,Z1496,Z1496⟩,⟨Z2476,(R Z7150 u40 40),Z2476,Z2476⟩⟩,⟨⟨Z334,Z3491,Z334,Z334⟩,⟨(R u91 Z979 91),Z4997,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1598 91),(R (R Z6155 u52 52) u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2781,(R (R Z7289 u52 52) u116 116),Z2781,Z2781⟩⟩,⟨⟨(R u91 Z550 91),Z3813,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1157,Z5173,Z1157,Z1157⟩,⟨(R u121 Z2100 121),(R (R (R Z6588 u35 35) u52 52) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2933 121),(R Z7465 u40 40),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z702,(R Z4762 u8 8),Z702,Z702⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5413,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2342,(R (R Z6988 u52 52) u116 116),Z2342,Z2342⟩,⟨Z3179,Z7721,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3312,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z822,Z4924,Z822,Z822⟩,⟨Z1515,Z5848,Z1515,Z1515⟩,⟨(R u121 Z2529 121),(R (R Z7184 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z400 u68 68),Z3568,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u85 Z1070 85),Z5039,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1645,Z6234,Z1645,Z1645⟩,⟨Z2813,(R (R Z7349 u52 52) u116 116),Z2813,Z2813⟩⟩,⟨⟨Z603,Z3861,Z603,Z603⟩,⟨(R u85 Z1190 85),Z5228,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2166 u108 108),(R (R Z6674 u52 52) u116 116),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2953 57),Z7510,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z718,(R Z4783 u8 8),Z718,Z718⟩,⟨Z1357,Z5474,Z1357,Z1357⟩,⟨Z2374,Z7024,Z2374,Z2374⟩,⟨Z3202,(R Z7789 u35 35),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3378,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z894,Z4944,Z894,Z894⟩,⟨Z1536,Z6044,Z1536,Z1536⟩,⟨Z2632,(R Z7229 u35 35),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z447 65),Z3614,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1109,Z5066,Z1109,Z1109⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),Z6326,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨Z2850,Z7385,Z2850,Z2850⟩⟩,⟨⟨Z660,(R Z3991 u8 8),Z660,Z660⟩,⟨(R Z1224 u8 8),Z5305,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2229 44),(R (R Z6913 u52 52) u116 116),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7554,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z749,(R Z4805 u8 8),Z749,Z749⟩,⟨(R u91 Z1392 91),Z5563,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2411,Z7047,Z2411,Z2411⟩,⟨Z3246,(R Z7815 u40 40),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3445,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z930,Z4972,Z930,Z930⟩,⟨(R u27 Z1560 27),Z6105,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 Z2740 101),(R Z7266 u40 40),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z504,Z3752,Z504,Z504⟩,⟨(R u85 Z1131 85),Z5091,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6388 u52 52) u116 116),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2894,Z7408,Z2894,Z2894⟩⟩,⟨⟨Z681,(R Z4743 u8 8),Z681,Z681⟩,⟨Z1245,Z5366,Z1245,Z1245⟩,⟨(R u37 Z2278 37),(R Z6938 u40 40),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3132 121),(R Z7664 u40 40),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z771,(R Z4858 u8 8),Z771,Z771⟩,⟨(R u91 Z1425 91),Z5644,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2438,Z7084,Z2438,Z2438⟩,Z3272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3298,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z809,Z4910,Z809,Z809⟩,⟨Z1503,Z5749,Z1503,Z1503⟩,⟨(R Z2483 u108 108),(R (R Z7163 u52 52) u116 116),(R Z2483 u108 108),(R Z2483 u108 108)⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z3536,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨(R u4 Z995 4),Z5008,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨Z1620,Z6166,Z1620,Z1620⟩,⟨Z2790,Z7293,Z2790,Z2790⟩⟩,⟨⟨(R u91 Z558 91),Z3818,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1174 u21 21),Z5177,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R Z2112 u97 97),(R Z6600 u35 35),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2938 121),Z7476,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z706,(R Z4767 u8 8),Z706,Z706⟩,⟨Z1329,Z5417,Z1329,Z1329⟩,⟨(R Z2353 u38 38),(R Z7004 u35 35),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3187,(R (R Z7729 u52 52) u116 116),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3316,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z827,Z4930,Z827,Z827⟩,⟨Z1519,Z5852,Z1519,Z1519⟩,⟨(R (R Z2565 u34 34) u52 52),Z7190,(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩⟩,⟨⟨(R Z404 u68 68),Z3575,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u85 Z1079 85),Z5048,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1650,Z6272,Z1650,Z1650⟩,⟨Z2828,(R (R (R Z7366 u35 35) u52 52) u116 116),Z2828,Z2828⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3874,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1201,Z5241,Z1201,Z1201⟩,⟨Z2211,(R (R Z6694 u52 52) u116 116),Z2211,Z2211⟩,⟨(R u121 Z2974 121),Z7520,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z722,(R Z4788 u8 8),Z722,Z722⟩,⟨(R u91 Z1379 91),Z5491,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2380 u102 102),Z7029,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3206,(R Z7803 u40 40),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3385,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z904,Z4949,Z904,Z904⟩,⟨Z1542,(R Z6066 u35 35),Z1542,Z1542⟩,⟨(R Z2645 u116 116),(R (R Z7234 u52 52) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z469,Z3661,Z469,Z469⟩,⟨Z1113,Z5073,Z1113,Z1113⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R Z6335 u52 52) u116 116),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R Z2857 u103 103),Z7389,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R Z669 u69 69),Z4131,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1231,Z5324,Z1231,Z1231⟩,⟨(R u44 Z2233 44),Z6917,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7559,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z753,(R Z4811 u8 8),Z753,Z753⟩,⟨(R u27 Z1396 27),Z5578,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2418,Z7054,Z2418,Z2418⟩,⟨Z3259,Z7835,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z3460,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z934,Z4979,Z934,Z934⟩,⟨(R u27 Z1570 27),Z6114,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2753,(R Z7270 u40 40),Z2753,Z2753⟩⟩,⟨⟨Z508,Z3763,Z508,Z508⟩,⟨Z1135,Z5119,Z1135,Z1135⟩,⟨(R u37 Z1973 37),(R (R Z6478 u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2901,Z7438,Z2901,Z2901⟩⟩,⟨⟨Z685,(R Z4749 u8 8),Z685,Z685⟩,⟨Z1249,Z5383,Z1249,Z1249⟩,⟨(R u101 Z2304 101),(R (R Z6955 u52 52) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3142 121),Z7675,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z775,(R Z4885 u8 8),Z775,Z775⟩,⟨(R u91 Z1429 91),Z5656,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2445,(R (R Z7091 u52 52) u116 116),Z2445,Z2445⟩,Z3276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3304,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z813,Z4915,Z813,Z813⟩,⟨Z1507,Z5789,Z1507,Z1507⟩,⟨Z2488,(R (R Z7169 u52 52) u116 116),Z2488,Z2488⟩⟩,⟨⟨Z383,Z3546,Z383,Z383⟩,⟨Z1016,Z5026,Z1016,Z1016⟩,⟨Z1626,(R Z6200 u35 35),Z1626,Z1626⟩,⟨(R Z2800 u102 102),(R (R Z7303 u52 52) u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u44 Z569 44),Z3826,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u85 Z1178 85),Z5186,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u44 Z2130 44),(R (R (R Z6614 u40 40) u52 52) u116 116),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u121 Z2942 121),(R (R Z7484 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z710,(R Z4772 u8 8),Z710,Z710⟩,⟨Z1345,Z5440,Z1345,Z1345⟩,⟨Z2358,(R Z7010 u40 40),Z2358,Z2358⟩,⟨Z3194,(R (R Z7773 u35 35) u40 40),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3351,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z852 u21 21),Z4934,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1526,Z5870,Z1526,Z1526⟩,⟨(R u98 Z2584 98),Z7197,(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨(R u1 Z411 1),Z3589,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5053,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1654,Z6294,Z1654,Z1654⟩,⟨Z2834,(R Z7371 u40 40),Z2834,Z2834⟩⟩,⟨⟨Z621,Z3881,Z621,Z621⟩,⟨Z1206,Z5255,Z1206,Z1206⟩,⟨(R Z2220 u108 108),(R (R Z6897 u52 52) u116 116),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2978 121),(R Z7540 u40 40),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z728,(R Z4793 u8 8),Z728,Z728⟩,⟨(R u91 Z1383 91),Z5498,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2389,Z7034,Z2389,Z2389⟩,⟨Z3210,(R Z7807 u40 40),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),Z3412,(R (R u4 Z162 4) u8 8),(R (R u4 Z162 4) u8 8)⟩,⟨Z909,Z4954,Z909,Z909⟩,⟨Z1547,(R Z6071 u40 40),Z1547,Z1547⟩,⟨(R u37 Z2706 37),Z7245,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z480,Z3706,Z480,Z480⟩,⟨(R u85 Z1123 85),Z5081,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),(R Z6369 u40 40),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨Z2863,(R (R Z7394 u52 52) u116 116),Z2863,Z2863⟩⟩,⟨⟨Z673,(R Z4734 u8 8),Z673,Z673⟩,⟨Z1236,Z5333,Z1236,Z1236⟩,⟨(R u44 (R u36 Z2237 36) 44),(R Z6924 u40 40),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R Z3100 u116 116),(R (R Z7639 u52 52) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z759,(R Z4827 u8 8),Z759,Z759⟩,⟨(R u27 Z1400 27),Z5595,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2427,(R (R Z7064 u52 52) u116 116),Z2427,Z2427⟩,⟨Z3264,Z7840,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z300,Z3470,Z300,Z300⟩,⟨(R u27 Z945 27),Z4985,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1584 91),(R Z6134 u35 35),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2768,Z7281,Z2768,Z2768⟩⟩,⟨⟨Z512,Z3784,Z512,Z512⟩,⟨Z1139,Z5124,Z1139,Z1139⟩,⟨(R (R (R Z2059 u100 100) u102 102) u103 103),(R (R Z6518 u52 52) u116 116),(R (R (R Z2059 u100 100) u102 102) u103 103),(R (R (R Z2059 u100 100) u102 102) u103 103)⟩,⟨Z2909,(R (R Z7453 u35 35) u40 40),Z2909,Z2909⟩⟩,⟨⟨Z689,(R Z4753 u8 8),Z689,Z689⟩,⟨Z1253,Z5398,Z1253,Z1253⟩,⟨(R u101 Z2313 101),(R Z6974 u40 40),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3150 121),(R (R Z7682 u52 52) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z793,(R Z4892 u8 8),Z793,Z793⟩,⟨Z1470,Z5690,Z1470,Z1470⟩,⟨(R u44 Z2454 44),(R Z7119 u35 35),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3286,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z802 u8 8),(R Z4903 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1483,Z5734,Z1483,Z1483⟩,⟨Z2470,(R Z7146 u40 40),Z2470,Z2470⟩⟩,⟨⟨Z326,Z3479,Z326,Z326⟩,⟨(R u91 Z971 91),Z4994,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1592 91),Z6151,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2778 u38 38),Z7286,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u91 Z544 91),Z3801,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1154,Z5144,Z1154,Z1154⟩,⟨Z2086,(R (R (R Z6585 u35 35) u52 52) u116 116),Z2086,Z2086⟩,⟨(R u121 Z2930 121),(R Z7462 u40 40),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z699,(R Z4759 u8 8),Z699,Z699⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5406,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2325,Z6981,Z2325,Z2325⟩,⟨Z3174,(R (R (R Z7708 u40 40) u52 52) u116 116),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3309,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z818,Z4920,Z818,Z818⟩,⟨Z1512,Z5832,Z1512,Z1512⟩,⟨(R u121 Z2519 121),(R Z7180 u40 40),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z394,Z3563,Z394,Z394⟩,⟨(R (R Z1040 u68 68) u116 116),Z5036,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨Z1641,(R (R Z6220 u52 52) u116 116),Z1641,Z1641⟩,⟨Z2806,(R (R Z7339 u52 52) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u44 (R u4 Z580 4) 44),Z3854,(R u44 (R u4 Z580 4) 44),(R u44 (R u4 Z580 4) 44)⟩,⟨(R u85 Z1187 85),Z5192,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u98 Z2161 98),(R Z6624 u40 40),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u57 Z2947 57),Z7506,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z715,(R Z4780 u8 8),Z715,Z715⟩,⟨Z1354,Z5457,Z1354,Z1354⟩,⟨Z2367,(R Z7015 u40 40),Z2367,Z2367⟩,⟨Z3199,(R Z7785 u35 35),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3373,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4940,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1533,Z6038,Z1533,Z1533⟩,⟨Z2594,(R Z7207 u40 40),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z437 65),Z3603,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1106,Z5060,Z1106,Z1106⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6318 u40 40),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2843,(R Z7376 u40 40),Z2843,Z2843⟩⟩,⟨⟨Z648,Z3892,Z648,Z648⟩,⟨Z1216,Z5297,Z1216,Z1216⟩,⟨(R u44 Z2226 44),(R Z6908 u35 35),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7545 u40 40),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z735,(R Z4800 u8 8),Z735,Z735⟩,⟨(R u91 Z1389 91),Z5535,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2405,Z7039,Z2405,Z2405⟩,⟨Z3239,(R (R (R Z7812 u40 40) u52 52) u116 116),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3420,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z925,Z4963,Z925,Z925⟩,⟨(R u27 Z1554 27),(R (R Z6086 u52 52) u116 116),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u101 Z2734 101),(R (R (R Z7261 u35 35) u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z497,Z3747,Z497,Z497⟩,⟨(R u85 Z1128 85),Z5087,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 Z1881 37),(R (R Z6385 u52 52) u116 116),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2888,Z7405,Z2888,Z2888⟩⟩,⟨⟨Z678,(R Z4739 u8 8),Z678,Z678⟩,⟨Z1242,Z5356,Z1242,Z1242⟩,⟨(R u44 Z2242 44),Z6931,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z3112 57),(R Z7661 u40 40),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z766,(R Z4855 u8 8),Z766,Z766⟩,⟨(R u91 Z1422 91),Z5606,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2434 u103 103),(R Z7074 u40 40),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3269,(R (R Z7849 u52 52) u116 116),Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3293,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z806,Z4907,Z806,Z806⟩,⟨Z1500,Z5739,Z1500,Z1500⟩,⟨Z2477,(R Z7151 u40 40),Z2477,Z2477⟩⟩,⟨⟨Z343,Z3495,Z343,Z343⟩,⟨(R u91 Z980 91),Z4999,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1606,(R (R Z6156 u52 52) u116 116),Z1606,Z1606⟩,⟨Z2784,Z7290,Z2784,Z2784⟩⟩,⟨⟨(R u91 Z554 91),Z3814,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1158,Z5174,Z1158,Z1158⟩,⟨(R u121 Z2102 121),(R Z6590 u35 35),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2934 121),(R Z7466 u40 40),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z703,(R Z4764 u8 8),Z703,Z703⟩,⟨Z1307,Z5414,Z1307,Z1307⟩,⟨Z2345,Z6990,Z2345,Z2345⟩,⟨Z3180,(R (R Z7723 u52 52) u116 116),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3313,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z823,Z4925,Z823,Z823⟩,⟨Z1516,Z5849,Z1516,Z1516⟩,⟨(R Z2537 u97 97),Z7185,(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨(R Z401 u68 68),Z3569,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R u85 Z1072 85),Z5040,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1646,Z6238,Z1646,Z1646⟩,⟨Z2815,Z7351,Z2815,Z2815⟩⟩,⟨⟨(R Z612 u68 68),Z3866,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1193,Z5232,Z1193,Z1193⟩,⟨Z2170,(R (R Z6676 u52 52) u116 116),Z2170,Z2170⟩,⟨(R u57 Z2954 57),Z7516,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z719,(R Z4784 u8 8),Z719,Z719⟩,⟨Z1358,Z5478,Z1358,Z1358⟩,⟨(R Z2376 u102 102),Z7025,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3203,(R (R (R Z7791 u35 35) u52 52) u116 116),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3380,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z896,Z4945,Z896,Z896⟩,⟨Z1537,Z6046,Z1537,Z1537⟩,⟨Z2639,(R Z7230 u40 40),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z450 65),Z3615,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1110,Z5067,Z1110,Z1110⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),Z6328,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨(R Z2853 u103 103),Z7386,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4043 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1225 u8 8),Z5310,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2230 44),Z6914,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7555,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z750,(R Z4806 u8 8),Z750,Z750⟩,⟨(R u91 Z1393 91),Z5567,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2412,Z7048,Z2412,Z2412⟩,⟨Z3247,(R Z7816 u40 40),Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z285,Z3446,Z285,Z285⟩,⟨Z931,Z4976,Z931,Z931⟩,⟨(R u27 Z1564 27),Z6110,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7267 u40 40),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z505,Z3754,Z505,Z505⟩,⟨Z1132,Z5104,Z1132,Z1132⟩,⟨(R u101 Z1901 101),Z6390,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2895,Z7410,Z2895,Z2895⟩⟩,⟨⟨Z682,(R Z4744 u8 8),Z682,Z682⟩,⟨Z1246,Z5369,Z1246,Z1246⟩,⟨(R u37 Z2281 37),Z6940,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3136 121),(R Z7665 u40 40),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z772,(R Z4874 u8 8),Z772,Z772⟩,⟨(R u91 Z1426 91),Z5647,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2439,(R Z7086 u35 35),Z2439,Z2439⟩,Z3273⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3299,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z810,Z4912,Z810,Z810⟩,⟨Z1504,Z5750,Z1504,Z1504⟩,⟨(R Z2484 u108 108),Z7165,(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3539,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u4 Z1001 4),Z5010,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1621,Z6185,Z1621,Z1621⟩,⟨Z2792,Z7296,Z2792,Z2792⟩⟩,⟨⟨Z560,Z3822,Z560,Z560⟩,⟨(R u85 Z1175 85),Z5178,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2117,(R Z6606 u40 40),Z2117,Z2117⟩,⟨(R u121 Z2939 121),Z7477,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z707,(R Z4769 u8 8),Z707,Z707⟩,⟨Z1330,Z5431,Z1330,Z1330⟩,⟨(R Z2354 u38 38),(R (R (R Z7005 u35 35) u52 52) u116 116),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3188,(R (R Z7770 u35 35) u40 40),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3317,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z828,Z4931,Z828,Z828⟩,⟨Z1521,Z5854,Z1521,Z1521⟩,⟨(R u98 Z2573 98),Z7191,(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨(R Z405 u68 68),Z3577,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u85 Z1083 85),Z5049,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1651,Z6276,Z1651,Z1651⟩,⟨Z2829,(R Z7367 u35 35),Z2829,Z2829⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3875,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1202,Z5244,Z1202,Z1202⟩,⟨Z2214,(R (R Z6698 u52 52) u116 116),Z2214,Z2214⟩,⟨(R u121 Z2975 121),(R (R Z7531 u35 35) u40 40),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z723,(R Z4790 u8 8),Z723,Z723⟩,⟨(R u91 Z1380 91),Z5492,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2381 u102 102),(R (R Z7031 u52 52) u116 116),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3207,(R (R (R Z7804 u40 40) u52 52) u116 116),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3386,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z905,Z4950,Z905,Z905⟩,⟨Z1543,(R Z6068 u35 35),Z1543,Z1543⟩,⟨Z2646,Z7236,Z2646,Z2646⟩⟩,⟨⟨Z471,Z3663,Z471,Z471⟩,⟨Z1114,Z5074,Z1114,Z1114⟩,⟨Z1811,(R (R Z6336 u52 52) u116 116),Z1811,Z1811⟩,⟨(R Z2858 u103 103),Z7390,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R Z670 u69 69),Z4187,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1233,Z5325,Z1233,Z1233⟩,⟨(R u44 (R u36 Z2234 36) 44),Z6920,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R Z3074 u52 52),(R (R Z7561 u52 52) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z754,(R Z4812 u8 8),Z754,Z754⟩,⟨(R u27 Z1397 27),Z5579,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2420,Z7056,Z2420,Z2420⟩,⟨Z3260,(R (R Z7837 u52 52) u116 116),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z3463,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z935,Z4980,Z935,Z935⟩,⟨(R u27 Z1571 27),Z6115,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2755,Z7278,Z2755,Z2755⟩⟩,⟨⟨Z509,Z3775,Z509,Z509⟩,⟨Z1136,Z5120,Z1136,Z1136⟩,⟨(R u37 Z1974 37),(R (R Z6480 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2905,(R (R Z7440 u52 52) u116 116),Z2905,Z2905⟩⟩,⟨⟨Z686,(R Z4750 u8 8),Z686,Z686⟩,⟨Z1250,Z5386,Z1250,Z1250⟩,⟨(R u101 Z2307 101),Z6956,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3143 121),Z7676,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z776,(R Z4886 u8 8),Z776,Z776⟩,⟨(R u91 Z1430 91),Z5661,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2447 44),(R Z7110 u40 40),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3305,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z814,Z4916,Z814,Z814⟩,⟨Z1508,Z5793,Z1508,Z1508⟩,⟨(R u57 Z2490 57),Z7173,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z387,Z3547,Z387,Z387⟩,⟨Z1026,Z5029,Z1026,Z1026⟩,⟨Z1628,(R Z6202 u40 40),Z1628,Z1628⟩,⟨(R Z2802 u102 102),(R Z7312 u40 40),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u4 Z570 4),Z3830,(R u4 Z570 4),(R u4 Z570 4)⟩,⟨Z1180,Z5187,Z1180,Z1180⟩,⟨(R u98 Z2148 98),(R (R (R Z6615 u40 40) u52 52) u116 116),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2943 121),(R (R Z7485 u52 52) u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z711,(R Z4773 u8 8),Z711,Z711⟩,⟨Z1347,Z5441,Z1347,Z1347⟩,⟨Z2359,(R Z7011 u40 40),Z2359,Z2359⟩,⟨Z3195,(R (R Z7774 u35 35) u40 40),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z88,Z3352,Z88,Z88⟩,⟨(R u65 Z859 65),Z4935,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1528,Z5871,Z1528,Z1528⟩,⟨Z2585,(R (R Z7198 u52 52) u116 116),Z2585,Z2585⟩⟩,⟨⟨(R u1 Z415 1),Z3591,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5054,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1655,Z6296,Z1655,Z1655⟩,⟨Z2836,(R Z7372 u40 40),Z2836,Z2836⟩⟩,⟨⟨Z640,Z3882,Z640,Z640⟩,⟨Z1208,Z5261,Z1208,Z1208⟩,⟨(R Z2221 u108 108),Z6901,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2979 121),(R Z7541 u40 40),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z729,(R Z4795 u8 8),Z729,Z729⟩,⟨(R u91 Z1384 91),Z5514,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2392,Z7035,Z2392,Z2392⟩,⟨Z3211,(R (R (R Z7808 u40 40) u52 52) u116 116),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3413,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z913,Z4955,Z913,Z913⟩,⟨Z1548,(R Z6072 u40 40),Z1548,Z1548⟩,⟨(R u37 Z2708 37),Z7246,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z481,Z3742,Z481,Z481⟩,⟨(R u85 Z1124 85),Z5082,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z6370 u40 40),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2868,Z7395,Z2868,Z2868⟩⟩,⟨⟨Z674,(R Z4735 u8 8),Z674,Z674⟩,⟨Z1237,Z5337,Z1237,Z1237⟩,⟨(R u44 (R u36 Z2238 36) 44),Z6926,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R Z3101 u108 108),Z7640,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z760,(R Z4836 u8 8),Z760,Z760⟩,⟨(R u27 Z1401 27),Z5596,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2429 u103 103),Z7068,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3265,(R (R Z7843 u52 52) u116 116),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3471,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u27 Z954 27),Z4986,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1585 91),(R Z6136 u35 35),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2771,Z7282,Z2771,Z2771⟩⟩,⟨⟨(R u27 Z518 27),Z3786,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1140,Z5125,Z1140,Z1140⟩,⟨(R (R (R Z2060 u100 100) u102 102) u103 103),(R (R Z6520 u52 52) u116 116),(R (R (R Z2060 u100 100) u102 102) u103 103),(R (R (R Z2060 u100 100) u102 102) u103 103)⟩,⟨(R Z2910 u116 116),(R Z7455 u35 35),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z690,(R Z4754 u8 8),Z690,Z690⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5399,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2316 101),Z6976,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3158,(R (R Z7683 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z796,(R Z4899 u8 8),Z796,Z796⟩,⟨(R u85 Z1475 85),Z5691,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2463,(R (R Z7124 u52 52) u116 116),Z2463,Z2463⟩,Z3281⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3288,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z803 u8 8),Z4904,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u85 Z1487 85),Z5735,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2471,(R (R (R Z7148 u40 40) u52 52) u116 116),Z2471,Z2471⟩⟩,⟨⟨Z331,Z3486,Z331,Z331⟩,⟨(R u91 Z973 91),Z4995,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1596 91),Z6152,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2779 u38 38),(R (R Z7287 u52 52) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u91 Z546 91),Z3810,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1155,Z5146,Z1155,Z1155⟩,⟨(R u121 Z2093 121),(R (R (R Z6586 u35 35) u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2931 121),(R Z7463 u40 40),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z700,(R Z4760 u8 8),Z700,Z700⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5409,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2329,(R Z6983 u35 35),Z2329,Z2329⟩,⟨Z3175,(R (R Z7719 u52 52) u116 116),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3310,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z820,Z4921,Z820,Z820⟩,⟨Z1513,Z5844,Z1513,Z1513⟩,⟨(R u121 Z2523 121),Z7182,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z395,Z3564,Z395,Z395⟩,⟨(R (R Z1041 u68 68) u116 116),Z5037,(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨Z1642,Z6228,Z1642,Z1642⟩,⟨Z2810,Z7341,Z2810,Z2810⟩⟩,⟨⟨(R u44 (R u4 Z583 4) 44),Z3859,(R u44 (R u4 Z583 4) 44),(R u44 (R u4 Z583 4) 44)⟩,⟨(R u85 Z1188 85),Z5201,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2162,(R (R Z6658 u52 52) u116 116),Z2162,Z2162⟩,⟨(R u57 Z2950 57),(R (R Z7508 u52 52) u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z716,(R Z4781 u8 8),Z716,Z716⟩,⟨Z1355,Z5460,Z1355,Z1355⟩,⟨Z2368,Z7022,Z2368,Z2368⟩,⟨Z3200,(R (R (R Z7787 u35 35) u52 52) u116 116),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3375,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z883,Z4941,Z883,Z883⟩,⟨Z1534,Z6040,Z1534,Z1534⟩,⟨(R Z2616 u52 52),(R (R Z7211 u52 52) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u65 Z441 65),Z3604,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1107,Z5061,Z1107,Z1107⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6319 u40 40),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2845,Z7383,Z2845,Z2845⟩⟩,⟨⟨Z654,(R Z3979 u8 8),Z654,Z654⟩,⟨Z1219,Z5300,Z1219,Z1219⟩,⟨(R u44 Z2227 44),(R Z6909 u40 40),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7552,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z739,(R Z4801 u8 8),Z739,Z739⟩,⟨(R u91 Z1390 91),Z5539,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2406,(R Z7044 u35 35),Z2406,Z2406⟩,⟨Z3240,(R (R (R Z7813 u40 40) u52 52) u116 116),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3441,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z927,Z4964,Z927,Z927⟩,⟨(R u27 Z1558 27),(R (R Z6088 u52 52) u116 116),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7263 u35 35),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z498,Z3749,Z498,Z498⟩,⟨(R u85 Z1129 85),Z5089,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1883 37),(R (R Z6386 u52 52) u116 116),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2889,Z7406,Z2889,Z2889⟩⟩,⟨⟨Z679,(R Z4740 u8 8),Z679,Z679⟩,⟨Z1243,Z5359,Z1243,Z1243⟩,⟨(R u44 (R u36 Z2243 36) 44),Z6935,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u57 Z3118 57),(R Z7662 u40 40),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z768,(R Z4856 u8 8),Z768,Z768⟩,⟨(R u91 Z1423 91),Z5621,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2435,(R (R Z7078 u52 52) u116 116),Z2435,Z2435⟩,⟨Z3270,(R (R Z7850 u52 52) u116 116),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3294,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z807,Z4908,Z807,Z807⟩,⟨Z1501,Z5747,Z1501,Z1501⟩,⟨Z2481,Z7158,Z2481,Z2481⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z3508,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨(R u91 Z982 91),Z5000,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1614,Z6162,Z1614,Z1614⟩,⟨Z2786,Z7291,Z2786,Z2786⟩⟩,⟨⟨(R u91 Z555 91),Z3816,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1167,Z5175,Z1167,Z1167⟩,⟨(R u121 Z2106 121),(R Z6592 u35 35),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2935 121),(R Z7467 u40 40),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z704,(R Z4765 u8 8),Z704,Z704⟩,⟨Z1319,Z5415,Z1319,Z1319⟩,⟨(R Z2350 u38 38),(R (R Z7001 u35 35) u40 40),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3181,(R (R Z7727 u52 52) u116 116),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3314,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z825,Z4926,Z825,Z825⟩,⟨Z1517,Z5850,Z1517,Z1517⟩,⟨Z2541,Z7186,Z2541,Z2541⟩⟩,⟨⟨(R Z402 u68 68),Z3572,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨(R u85 Z1073 85),Z5041,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1647,Z6251,Z1647,Z1647⟩,⟨Z2824,(R (R Z7362 u35 35) u40 40),Z2824,Z2824⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3868,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1194,Z5235,Z1194,Z1194⟩,⟨Z2207,(R (R Z6690 u52 52) u116 116),Z2207,Z2207⟩,⟨(R u57 Z2955 57),(R (R Z7518 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z720,(R Z4785 u8 8),Z720,Z720⟩,⟨(R u27 Z1377 27),Z5488,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2377 u102 102),Z7026,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3204,(R (R (R Z7792 u35 35) u52 52) u116 116),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3382,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z898,Z4947,Z898,Z898⟩,⟨Z1540,Z6058,Z1540,Z1540⟩,⟨(R Z2642 u116 116),Z7232,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z455,Z3616,Z455,Z455⟩,⟨Z1111,Z5070,Z1111,Z1111⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R Z6333 u52 52) u116 116),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨(R Z2855 u103 103),Z7387,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R Z666 u69 69),Z4093,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1227 u8 8),Z5320,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 (R u36 Z2231 36) 44),Z6915,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7557 u52 52) u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z751,(R Z4809 u8 8),Z751,Z751⟩,⟨Z1394,Z5569,Z1394,Z1394⟩,⟨Z2414,(R (R Z7049 u52 52) u116 116),Z2414,Z2414⟩,⟨Z3251,(R Z7817 u40 40),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z287,Z3449,Z287,Z287⟩,⟨Z932,Z4977,Z932,Z932⟩,⟨(R u27 Z1565 27),Z6111,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R (R Z7268 u40 40) u52 52) u116 116),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z506,Z3756,Z506,Z506⟩,⟨Z1133,Z5115,Z1133,Z1133⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z6398,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨Z2899,(R Z7426 u40 40),Z2899,Z2899⟩⟩,⟨⟨Z683,(R Z4747 u8 8),Z683,Z683⟩,⟨Z1247,Z5370,Z1247,Z1247⟩,⟨(R u37 Z2285 37),(R (R Z6942 u52 52) u116 116),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3137 121),Z7673,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z773,(R Z4876 u8 8),Z773,Z773⟩,⟨(R u91 Z1427 91),Z5648,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2441 44),(R Z7087 u40 40),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3300,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,Z4913,Z811,Z811⟩,⟨Z1505,Z5751,Z1505,Z1505⟩,⟨Z2485,(R (R Z7167 u52 52) u116 116),Z2485,Z2485⟩⟩,⟨⟨Z381,Z3543,Z381,Z381⟩,⟨(R u4 Z1006 4),Z5021,(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨Z1622,Z6187,Z1622,Z1622⟩,⟨Z2794,(R Z7299 u40 40),Z2794,Z2794⟩⟩,⟨⟨Z565,Z3823,Z565,Z565⟩,⟨(R u85 Z1176 85),Z5184,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u44 Z2118 44),(R Z6608 u40 40),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2940 121),(R (R Z7479 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z708,(R Z4770 u8 8),Z708,Z708⟩,⟨Z1331,Z5432,Z1331,Z1331⟩,⟨(R Z2355 u38 38),(R Z7007 u35 35),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3192,(R (R Z7771 u35 35) u40 40),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3321,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z829,Z4932,Z829,Z829⟩,⟨Z1524,Z5866,Z1524,Z1524⟩,⟨Z2574,(R Z7194 u40 40),Z2574,Z2574⟩⟩,⟨⟨Z406,Z3578,Z406,Z406⟩,⟨(R u85 Z1086 85),Z5051,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨Z1652,(R (R Z6278 u52 52) u116 116),Z1652,Z1652⟩,⟨Z2830,(R Z7368 u35 35),Z2830,Z2830⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3876,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1203,Z5245,Z1203,Z1203⟩,⟨(R Z2217 u108 108),Z6704,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2976 121),(R (R (R Z7535 u35 35) u52 52) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z724,(R Z4791 u8 8),Z724,Z724⟩,⟨(R u91 Z1381 91),Z5493,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2382,(R (R Z7032 u52 52) u116 116),Z2382,Z2382⟩,⟨Z3208,(R Z7805 u40 40),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z151 4) 36),Z3388,(R u36 (R u4 Z151 4) 36),(R u36 (R u4 Z151 4) 36)⟩,⟨Z906,Z4951,Z906,Z906⟩,⟨Z1544,(R Z6069 u40 40),Z1544,Z1544⟩,⟨Z2700,Z7242,Z2700,Z2700⟩⟩,⟨⟨Z475,Z3666,Z475,Z475⟩,⟨Z1115,Z5075,Z1115,Z1115⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z6342,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨Z2859,(R (R Z7392 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨Z671,Z4707,Z671,Z671⟩,⟨Z1234,Z5326,Z1234,Z1234⟩,⟨(R u44 Z2235 44),Z6921,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3091,(R (R Z7562 u52 52) u116 116),Z3091,Z3091⟩⟩,⟨⟨Z755,(R Z4824 u8 8),Z755,Z755⟩,⟨(R u27 Z1398 27),Z5587,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2421,(R Z7060 u40 40),Z2421,Z2421⟩,⟨Z3262,(R (R Z7838 u52 52) u116 116),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z3465,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z936,Z4983,Z936,Z936⟩,⟨(R u27 Z1572 27),Z6125,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2758,(R (R Z7279 u52 52) u116 116),Z2758,Z2758⟩⟩,⟨⟨Z510,Z3776,Z510,Z510⟩,⟨Z1137,Z5122,Z1137,Z1137⟩,⟨Z2057,Z6510,Z2057,Z2057⟩,⟨(R Z2907 u116 116),Z7441,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z687,(R Z4751 u8 8),Z687,Z687⟩,⟨Z1251,Z5392,Z1251,Z1251⟩,⟨(R u101 Z2310 101),Z6971,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3144 121),(R (R Z7678 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z777,(R Z4887 u8 8),Z777,Z777⟩,⟨Z1447,Z5687,Z1447,Z1447⟩,⟨(R u44 Z2448 44),(R (R Z7114 u52 52) u116 116),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3306,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z815,Z4917,Z815,Z815⟩,⟨Z1509,Z5799,Z1509,Z1509⟩,⟨(R u57 Z2493 57),Z7176,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨Z388,Z3548,Z388,Z388⟩,⟨(R Z1036 u68 68),Z5030,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1629,(R Z6204 u40 40),Z1629,Z1629⟩,⟨(R Z2803 u102 102),(R (R Z7316 u52 52) u116 116),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u44 (R u4 Z574 4) 44),Z3833,(R u44 (R u4 Z574 4) 44),(R u44 (R u4 Z574 4) 44)⟩,⟨Z1182,Z5188,Z1182,Z1182⟩,⟨Z2150,(R (R (R Z6616 u40 40) u52 52) u116 116),Z2150,Z2150⟩,⟨(R u121 Z2944 121),Z7501,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z712,(R Z4775 u8 8),Z712,Z712⟩,⟨Z1350,Z5442,Z1350,Z1350⟩,⟨Z2361,(R (R (R Z7012 u40 40) u52 52) u116 116),Z2361,Z2361⟩,⟨Z3196,(R (R Z7775 u35 35) u40 40),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3353,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4937,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1529,Z5872,Z1529,Z1529⟩,⟨(R u98 Z2586 98),Z7199,(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨(R u1 Z421 1),Z3593,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5055,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1656,Z6308,Z1656,Z1656⟩,⟨Z2837,(R (R (R Z7373 u40 40) u52 52) u116 116),Z2837,Z2837⟩⟩,⟨⟨Z642,Z3883,Z642,Z642⟩,⟨Z1210,Z5292,Z1210,Z1210⟩,⟨Z2222,Z6902,Z2222,Z2222⟩,⟨(R u121 Z2980 121),(R (R (R Z7542 u40 40) u52 52) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z732,(R Z4796 u8 8),Z732,Z732⟩,⟨(R u91 Z1385 91),Z5516,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2401,Z7036,Z2401,Z2401⟩,⟨Z3219,(R Z7809 u40 40),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3415,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z916,Z4957,Z916,Z916⟩,⟨Z1549,Z6078,Z1549,Z1549⟩,⟨(R Z2722 u21 21),(R (R Z7257 u35 35) u40 40),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z482,Z3743,Z482,Z482⟩,⟨(R u85 Z1125 85),Z5084,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6371 u40 40),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2874,Z7397,Z2874,Z2874⟩⟩,⟨⟨Z675,(R Z4736 u8 8),Z675,Z675⟩,⟨Z1238,Z5347,Z1238,Z1238⟩,⟨(R u44 Z2239 44),Z6927,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R (R Z3102 u108 108) u116 116),(R (R Z7652 u35 35) u40 40),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z761,(R Z4838 u8 8),Z761,Z761⟩,⟨(R u27 Z1403 27),Z5601,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2430 u103 103),Z7070,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3266,(R (R Z7844 u52 52) u116 116),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3472,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z964 91),Z4988,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1586 91),(R Z6138 u40 40),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2774 u38 38),(R (R Z7283 u52 52) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u27 Z524 27),Z3787,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1141,Z5127,Z1141,Z1141⟩,⟨(R (R Z2061 u102 102) u103 103),Z6526,(R (R Z2061 u102 102) u103 103),(R (R Z2061 u102 102) u103 103)⟩,⟨(R Z2911 u116 116),(R Z7456 u35 35),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z691,(R Z4755 u8 8),Z691,Z691⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5400,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2317 101),Z6977,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3166,(R (R Z7684 u52 52) u116 116),Z3166,Z3166⟩⟩,⟨⟨(R Z798 u8 8),(R Z4900 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1476,Z5695,Z1476,Z1476⟩,⟨Z2464,(R Z7140 u35 35),Z2464,Z2464⟩,Z3282⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34698 ok34698)
