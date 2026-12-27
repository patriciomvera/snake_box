import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s29294 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 57349) (lf 57349)) (node (lf 91277957943850287122169894) (lf 1135017070347386952) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6241755205) (lf 9372081013107238862932) (lf 6241755205) (lf 6241755205)) (node (lf 139104127590573) (lf 122058944790596) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1171471) (lf 3473785) (lf 1171471) (lf 1171471)) (node (lf 417815) (lf 7084252369413516525592) (lf 417815) (lf 417815)) (node (lf 134705007206597) (lf 16577593424) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566549) (lf 8191291226307494019142) (lf 8389566549) (lf 8389566549))) (node (node (lf 153935386189844) (lf 756691608145297438) (lf 153935386189844) (lf 153935386189844)) (node (lf 106115557187757) (lf 783713204097630238) (lf 106115557187757) (lf 106115557187757)) (node (lf 105181121531399715324264476) (lf 114358739402766) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 141304224719037)) (node (node (lf 95119098552483) (lf 1116988374428614702) (lf 95119098552483) (lf 95119098552483)) (node (lf 565315) (lf 1135017068803883080) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 8191291198819703324692) (lf 6778560549) (lf 6778560549)) (lf 1157564759124213952))) (node (node (node (lf 1335431) (lf 3195211) (lf 1335431) (lf 1335431)) (node (lf 3288719401) (lf 1144030866671910996) (lf 3288719401) (lf 3288719401)) (node (lf 6375989319) (lf 9298276032309361573990) (lf 6375989319) (lf 6375989319)) (node (lf 110621361574202983892762670) (lf 129757136912476) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (node (lf 2023575) (lf 756690506821730332) (lf 2023575) (lf 2023575)) (node (lf 14430150809) (lf 17181892736) (lf 14430150809) (lf 14430150809)) (lf 1040503)) (node (node (lf 102815008776339) (lf 107213927809064) (lf 102815008776339) (lf 102815008776339)) (node (lf 139100905906333) (lf 94569275195432) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332690001951) (lf 7231970431693979353102) (lf 53332690001951) (lf 53332690001951)) (lf 115457138711704186634747966)) (node (node (lf 8412526040113757855876) (lf 1116999922052169780) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630687899719) (lf 1135030262943416416) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 936833390257455130) (lf 131407143297191) (lf 131407143297191)) (lf 3244301))) (node (node (node (lf 1351813) (lf 3178845) (lf 1351813) (lf 1351813)) (node (lf 105564995961004) (lf 1117015862219309152) (lf 105564995961004) (lf 105564995961004)) (node (lf 1712209) (lf 738671706172063764) (lf 1712209) (lf 1712209)) (node (lf 8657969261) (lf 8117504231320823922724) (lf 8657969261) (lf 8657969261))) (node (node (lf 83418980840616371454885892) (lf 83572212760600) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16711622837) (lf 7084360458003596869660) (lf 16711622837) (lf 16711622837)) (node (lf 16711753881) (lf 936856486645727300) (lf 16711753881) (lf 16711753881)) (lf 8389615675)) (node (node (lf 103914386186389) (lf 1134999474403246120) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953575611) (lf 9298167911833444024360) (lf 12953575611) (lf 12953575611)) (node (lf 9371954918370892693662) (lf 9445795893325266255886) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70927023841393)) (node (node (lf 3288670245) (lf 1116999922454822970) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 8412616113201252728878) (lf 13490512069) (lf 13490512069)) (node (lf 8121098341) (lf 129753378816036) (lf 8121098341) (lf 8121098341)) (lf 3244315))) (node (node (node (lf 13355901063) (lf 3211631) (lf 13355901063) (lf 13355901063)) (node (lf 93091568025198314593337380) (lf 126456924340326) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 417834) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 8117504237917893689392) (lf 2007219) (lf 2007219))) (node (node (lf 5838725143) (lf 878307490923020316) (lf 5838725143) (lf 5838725143)) (node (lf 9224227824150620029082) (lf 9298185919634883772444) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14698569883) (lf 6493920524759159963662) (lf 14698569883) (lf 14698569883)) (lf 70926889492541)) (node (node (lf 999886538786652302) (lf 13087637616) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11806492703664705568816) (lf 954865387127341114) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 17248821469) (lf 130851816718356) (lf 17248821469) (lf 17248821469)) (lf 70926621089857)) (node (node (lf 103915728511141) (lf 1116999922857476160) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925325) (lf 1144019866925006912) (lf 1925325) (lf 1925325)) (node (lf 16040960235) (lf 114361021104176) (lf 16040960235) (lf 16040960235)) (lf 3375413)))) (node (node (node (node (lf 286727) (lf 3178821) (lf 286727) (lf 286727)) (node (lf 131404458762415) (lf 1008922877850550356) (lf 131404458762415) (lf 131404458762415)) (node (lf 761933) (lf 1117015860944175200) (lf 761933) (lf 761933)) (node (lf 1135037413930401964) (lf 114362497499206) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 9961593105864873598982) (lf 3219847) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1564857) (lf 7379409283991684235292) (lf 1564857) (lf 1564857)) (node (lf 52232641372183) (lf 14898937907) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852433461) (lf 8781641085360360095824) (lf 7852433461) (lf 7852433461))) (node (node (lf 1253525) (lf 864777999202385950) (lf 1253525) (lf 1253525)) (node (lf 103916399599773) (lf 9298113863140357341214) (lf 103916399599773) (lf 103916399599773)) (node (lf 139103322218653) (lf 130851414065166) (lf 139103322218653) (lf 139103322218653)) (lf 139104664527069)) (node (node (lf 125906229436579) (lf 878304193998700596) (lf 125906229436579) (lf 125906229436579)) (node (lf 1728707) (lf 1026937274816561236) (lf 1728707) (lf 1728707)) (node (lf 134706081079493) (lf 10335109146) (lf 134706081079493) (lf 134706081079493)) (lf 3195139))) (node (node (node (lf 1597579) (lf 3342667) (lf 1597579) (lf 1597579)) (node (lf 7583703087) (lf 1035945575126450262) (lf 7583703087) (lf 7583703087)) (node (lf 6375989263) (lf 9372081032898448162936) (lf 6375989263) (lf 6375989263)) (node (lf 1076488969238724782) (lf 130856782774366) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10403111059) (lf 878287699444989976) (lf 10403111059) (lf 10403111059)) (node (lf 3825639465) (lf 864785696924631068) (lf 3825639465) (lf 3825639465)) (node (lf 16711868617) (lf 990882084149420068) (lf 16711868617) (lf 16711868617)) (lf 2089207)) (node (node (lf 8043618171440365453450) (lf 878307491728326696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9298010295745849426076) (lf 8412499016312405999656) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 69825364418591) (lf 8117450176030667472910) (lf 69825364418591) (lf 69825364418591)) (lf 141304358887647)) (node (node (lf 6912598055) (lf 1144021519816441908) (lf 6912598055) (lf 6912598055)) (node (lf 8486466157489772093634) (lf 1135032461966671972) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1108016365720617126) (lf 7231970438291049119770) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3211535))) (node (node (node (lf 13221798021) (lf 3162463) (lf 13221798021) (lf 13221798021)) (node (lf 434227) (lf 1144037459983581280) (lf 434227) (lf 434227)) (node (lf 7584096337) (lf 891794094777851924) (lf 7584096337) (lf 7584096337)) (node (lf 8657969233) (lf 891820483057057834) (lf 8657969233) (lf 8657969233))) (node (node (lf 99516071190661) (lf 1134990678310223896) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416524441) (lf 8412616103305648078876) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 1112519962998456388) (lf 1794139) (lf 1794139)) (lf 16980599019)) (node (node (lf 103364630364308) (lf 107214464712756) (lf 103364630364308) (lf 103364630364308)) (node (lf 12819325103) (lf 1035920280788975656) (lf 12819325103) (lf 12819325103)) (node (lf 70925010329693) (lf 7674539170375017906196) (lf 70925010329693) (lf 70925010329693)) (lf 70927023808609)) (node (node (lf 11342766245) (lf 954868683447631936) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 7822284277342989189172) (lf 14027399365) (lf 14027399365)) (node (lf 8120999977) (lf 12616957994) (lf 8120999977) (lf 8120999977)) (lf 3227941))) (node (node (node (lf 11342651525) (lf 3342703) (lf 11342651525) (lf 11342651525)) (node (lf 103916265447573) (lf 1144040762276560998) (lf 103916265447573) (lf 103916265447573)) (node (lf 51132995510293) (lf 12013928496) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023603) (lf 8191345257408394657840) (lf 2023603) (lf 2023603))) (node (node (lf 14429659287) (lf 963877533110681628) (lf 14429659287) (lf 14429659287)) (node (lf 35738222026805) (lf 9298275991627431346204) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555816989) (lf 8707529813608332689422) (lf 53332555816989) (lf 53332555816989)) (lf 114852675792889672658288700)) (node (node (lf 1335331) (lf 139649520590974) (lf 1335331) (lf 1335331)) (node (lf 141300197744817) (lf 1144016571477246010) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504023779) (lf 7674584206371291693076) (lf 15504023779) (lf 15504023779)) (lf 141304359002337)) (node (node (lf 103365905588388) (lf 1144021520621748288) (lf 103365905588388) (lf 103365905588388)) (node (lf 1925327) (lf 9298113886230101524552) (lf 1925327) (lf 1925327)) (node (lf 16846282987) (lf 130853695766576) (lf 16846282987) (lf 16846282987)) (lf 3522869)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293509) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 855780697969049742) (lf 1035944475614822484) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 15906513101) (lf 9372063005305799114848) (lf 15906513101) (lf 15906513101)) (node (lf 69826572574823) (lf 130855172161606) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 927837190347636870) (lf 3441021) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1564851) (lf 711654510547943452) (lf 1564851) (lf 1564851)) (node (lf 14430134471) (lf 15839158380) (lf 14430134471) (lf 14430134471)) (lf 16712114357)) (node (node (lf 50031738724379) (lf 1035935127282958366) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557138589) (lf 1134993975838375966) (lf 106115557138589) (lf 106115557138589)) (node (lf 9298167940976811344028) (lf 882783596853936142) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9445872513900345131228)) (node (node (lf 99517413499013) (lf 1008905281906409524) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926090784102505085681668) (lf 1144030865128407124) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099008066820260004) (lf 108861986488346) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 3293521) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583834161) (lf 1117010368419266646) (lf 7583834161) (lf 7583834161)) (node (lf 16040730831) (lf 12013649934) (lf 16040730831) (lf 16040730831)) (node (lf 70926084202605) (lf 140753461313646) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 29139004465171) (lf 878304192119652376) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362543129) (lf 1026915283510263836) (lf 4362543129) (lf 4362543129)) (node (lf 16711950549) (lf 846773490995847216) (lf 16711950549) (lf 16711950549)) (lf 13872528070710259515448)) (node (node (lf 33537051025429) (lf 1008913530189774888) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362592303) (lf 8412616109902717845544) (lf 4362592303) (lf 4362592303)) (node (lf 105785658228184424395685918) (lf 8191246159524894654478) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 140203773386943)) (node (node (lf 15503532199) (lf 1008908580441292858) (lf 15503532199) (lf 15503532199)) (node (lf 8486466157489704943750) (lf 1135033561478299750) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6913040457) (lf 11006197796) (lf 6913040457) (lf 6913040457)) (lf 3227925))) (node (node (node (lf 4764852231) (lf 3539297) (lf 4764852231) (lf 4764852231)) (node (lf 1482931) (lf 125353654616164) (lf 1482931) (lf 1482931)) (node (lf 114912791199944) (lf 12013748250) (lf 114912791199944) (lf 114912791199944)) (node (lf 1007733) (lf 999913472794427434) (lf 1007733) (lf 1007733))) (node (node (lf 7822122132367603810436) (lf 756690508633669660) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 33539064422427) (lf 8412670146501176623132) (lf 33539064422427) (lf 33539064422427)) (node (lf 8255168603) (lf 990906273405468723) (lf 8255168603) (lf 8255168603)) (lf 17114816699)) (node (node (lf 1302559) (lf 116561320181844) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 1008901985586118702) (lf 17114325167) (lf 17114325167)) (node (lf 1585337444088905808) (lf 96766955749396) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 70927023611969)) (node (node (lf 12416524453) (lf 1008911878976176192) (lf 12416524453) (lf 12416524453)) (node (lf 745549) (lf 9298276008120105762874) (lf 745549) (lf 745549)) (node (lf 7583899689) (lf 14764703786) (lf 7583899689) (lf 7583899689)) (lf 3457321))) (node (node (node (lf 109961364422788) (lf 3391859) (lf 109961364422788) (lf 109961364422788)) (node (lf 6936804533563976614036) (lf 138551552344176) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832804051) (lf 16577429564) (lf 14832804051) (lf 14832804051)) (node (lf 1859795) (lf 8781532987974186729532) (lf 1859795) (lf 1859795))) (node (node (lf 14429708439) (lf 1026927927893983260) (lf 14429708439) (lf 14429708439)) (node (lf 68723570860085) (lf 954857689606422558) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555767837) (lf 6493947546356924235790) (lf 53332555767837) (lf 53332555767837)) (lf 141304224768237)) (node (node (lf 1017911383462019235) (lf 878307492130979886) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197695665) (lf 1144019870012129344) (lf 141300197695665) (lf 141300197695665)) (node (lf 8634112179769926238370) (lf 7231970434992514236436) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304358772929)) (node (node (lf 1433647) (lf 1026930675532202056) (lf 1433647) (lf 1433647)) (node (lf 1925339) (lf 9150611991234194735176) (lf 1925339) (lf 1925339)) (node (lf 13429788193594314408036) (lf 120958896275516) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359035)))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 1335429) (lf 1335429)) (node (lf 8781505959783715618958) (lf 1117009268907638868) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695823) (lf 1117018059967430756) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332567834702) (lf 129756331606096) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 663567) (lf 3383707) (lf 663567) (lf 663567)) (node (lf 1564823) (lf 7822176177757792567324) (lf 1564823) (lf 1564823)) (node (lf 9076798001593970114710) (lf 15973376110) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16443547861)) (node (node (lf 10404369013426501156891) (lf 1116999920575774750) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 139101174472861) (lf 954857690277511208) (lf 139101174472861) (lf 139101174472861)) (node (lf 1826911) (lf 7674638246268285353998) (lf 1826911) (lf 1826911)) (lf 9335178535360133824700)) (node (node (lf 8412526040113757855906) (lf 1035935128759353396) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412634141899923931268) (lf 1026943871886327904) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099008066820014244) (lf 129752707727386) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 3539285) (lf 2483200005) (lf 2483200005)) (node (lf 106114751766697) (lf 1026943873429831776) (lf 106114751766697) (lf 106114751766697)) (node (lf 13893165199) (lf 936847138313863182) (lf 13893165199) (lf 13893165199)) (node (lf 7584211025) (lf 7305793448880598712356) (lf 7584211025) (lf 7584211025))) (node (node (lf 46732801187861) (lf 1008913529116033048) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639513) (lf 1144008873822109724) (lf 8120639513) (lf 8120639513)) (node (lf 16711852185) (lf 1062946276330856496) (lf 16711852185) (lf 16711852185)) (lf 1153058410315284664)) (node (node (lf 51131384569883) (lf 92368305782824) (lf 51131384569883) (lf 51131384569883)) (node (lf 4228341791) (lf 8265096200508301541416) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161194702) (lf 8781587005880947834894) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445881518900173848766)) (node (node (lf 15503581351) (lf 1035935129162006586) (lf 15503581351) (lf 15503581351)) (node (lf 5436416071) (lf 1135043457082949752) (lf 5436416071) (lf 5436416071)) (node (lf 7584145449) (lf 108862657576996) (lf 7584145449) (lf 7584145449)) (lf 3424537))) (node (node (node (lf 1630343) (lf 3244397) (lf 1630343) (lf 1630343)) (node (lf 1482805) (lf 1135032459752079460) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 1153006175593095194) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 7674728336952530599984) (lf 2023669) (lf 2023669))) (node (node (lf 7822230220957885309060) (lf 878297595318222876) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 138001528627387) (lf 8412724189696705167388) (lf 138001528627387) (lf 138001528627387)) (node (lf 16846135515) (lf 1153035862406725683) (lf 16846135515) (lf 16846135515)) (lf 2072701)) (node (node (lf 122606218076303) (lf 125357413204068) (lf 122606218076303) (lf 122606218076303)) (node (lf 11806208975238779568176) (lf 900818893063913524) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101321425) (lf 114359142055956) (lf 15101321425) (lf 15101321425)) (lf 70926889525345)) (node (node (lf 1342130966160039970) (lf 1035935129564659776) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 12175328519692063703106) (lf 9298167925027583557696) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 7449976939) (lf 17180917802) (lf 7449976939) (lf 7449976939)) (lf 3260715))) (node (node (node (lf 109962438312068) (lf 3375481) (lf 109962438312068) (lf 109962438312068)) (node (lf 9002857884217955877012) (lf 1135043458626453624) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443482325) (lf 13289021510) (lf 16443482325) (lf 16443482325)) (node (lf 8389599349) (lf 8707854102468317904964) (lf 8389599349) (lf 8389599349))) (node (node (lf 153933305790484) (lf 1116999920441557020) (lf 153933305790484) (lf 153933305790484)) (node (lf 68723839311901) (lf 1035922482899238942) (lf 68723839311901) (lf 68723839311901)) (node (lf 105180088500219139439820828) (lf 96766553096206) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 139105067180221)) (node (node (lf 10773348927599102173218) (lf 1026916381881040942) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1153027620231151792) (lf 1026930677746794568) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 59930162520101) (lf 8781532965983954173972) (lf 59930162520101) (lf 59930162520101)) (lf 141303956119745)) (node (node (lf 61026049810471) (lf 109964249923656) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436448837) (lf 1144024264971518024) (lf 5436448837) (lf 5436448837)) (node (lf 13429788193594314358860) (lf 140750105870396) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3178813))))) (node (node (node (node (node (lf 155653) (lf 3473729) (lf 155653) (lf 155653)) (node (lf 97318524477583) (lf 1144024265844047944) (lf 97318524477583) (lf 97318524477583)) (node (lf 7315497029) (lf 9150611998930776129622) (lf 7315497029) (lf 7315497029)) (node (lf 1135037413930598604) (lf 129755526299716) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 3154239495) (lf 3506553) (lf 3154239495) (lf 3154239495)) (node (lf 516119) (lf 810742501127651352) (lf 516119) (lf 516119)) (node (lf 121510330671253) (lf 14764703795) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566517) (lf 8707800060372300988486) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893333) (lf 878294296917508126) (lf 10268893333) (lf 10268893333)) (node (lf 139101174472891) (lf 9297942726354516951070) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103322218715) (lf 120955809267726) (lf 139103322218715) (lf 139103322218715)) (lf 141304224653533)) (node (node (lf 99517145063587) (lf 1116999921649516590) (lf 99517145063587) (lf 99517145063587)) (node (lf 581699) (lf 1144024268058640456) (lf 581699) (lf 581699)) (node (lf 59930162274341) (lf 8781587009179482718228) (lf 59930162274341) (lf 59930162274341)) (lf 1157564758855778496))) (node (node (node (lf 1597575) (lf 3244363) (lf 1597575) (lf 1597575)) (node (lf 62125695688745) (lf 1008923973604081750) (lf 62125695688745) (lf 62125695688745)) (node (lf 7449731143) (lf 1135043453861691504) (lf 7449731143) (lf 7449731143)) (node (lf 131407411994799) (lf 130856648556636) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1812111379) (lf 3539327) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361316282518) (lf 9150341751067296202780) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101255881) (lf 846766893926080548) (lf 15101255881) (lf 15101255881)) (lf 974951)) (node (node (lf 6862900449933387776138) (lf 878297596123529256) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9298023808194401697964) (lf 1116987276863143976) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 69825498701855) (lf 9445579720543152078862) (lf 69825498701855) (lf 69825498701855)) (lf 115457138711704186634616894)) (node (node (lf 1368103) (lf 1135006071473012788) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848834) (lf 1144037462198173792) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1108016365720846534) (lf 7674638252865355120666) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3260685))) (node (node (node (lf 1613957) (lf 3277149) (lf 1613957) (lf 1613957)) (node (lf 105564995961000) (lf 1117015865977405536) (lf 105564995961000) (lf 105564995961000)) (node (lf 62128917192777) (lf 792714901700608020) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194641) (lf 8781587017975575740452) (lf 7584194641) (lf 7584194641))) (node (node (lf 99516071190675) (lf 107212585173016) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526441) (lf 7379508363183486566428) (lf 12953526441) (lf 12953526441)) (node (lf 1117015867253227720) (lf 1112511166905303108) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 8523833435)) (node (node (lf 121506572230805) (lf 1135014319756378152) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953575599) (lf 8486529186987256873000) (lf 12953575599) (lf 12953575599)) (node (lf 9371950412022486253726) (lf 84672327663636) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023841377)) (node (node (lf 3825541157) (lf 1144021520219095098) (lf 3825541157) (lf 3825541157)) (node (lf 14027399367) (lf 1035923579323858990) (lf 14027399367) (lf 14027399367)) (node (lf 7584129097) (lf 130852890460196) (lf 7584129097) (lf 7584129097)) (lf 3277083))) (node (node (node (lf 13356032135) (lf 3244399) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337364) (lf 1117019160754192486) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698569875) (lf 1466410) (lf 14698569875) (lf 14698569875)) (node (lf 2056439) (lf 8191291214212866113584) (lf 2056439) (lf 2056439))) (node (node (lf 10268893331) (lf 900805696709787676) (lf 10268893331) (lf 10268893331)) (node (lf 1126003273486450842) (lf 1035913683719208988) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16846119067) (lf 6936642382528994508814) (lf 16846119067) (lf 16846119067)) (lf 70926889361469)) (node (node (lf 999903581552459926) (lf 136350985707640) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11806492703664571351088) (lf 1026922981165400122) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 141302345474257) (lf 140747421515796) (lf 141302345474257) (lf 141302345474257)) (lf 70926620958785)) (node (node (lf 130304007577765) (lf 1135012668542779456) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679499) (lf 9298276011418640646208) (lf 1679499) (lf 1679499)) (node (lf 15906726115) (lf 120958090969136) (lf 15906726115) (lf 15906726115)) (lf 3391797)))) (node (node (node (node (lf 286739) (lf 3195205) (lf 286739) (lf 286739)) (node (lf 131403519221903) (lf 1026937272601968724) (lf 131403519221903) (lf 131403519221903)) (node (lf 893005) (lf 1135030259722092640) (lf 893005) (lf 893005)) (node (lf 9298226494919463764140) (lf 120959567364166) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 113811198828687) (lf 3375485) (lf 113811198828687) (lf 113811198828687)) (node (lf 1515687) (lf 7895918118056491204636) (lf 1515687) (lf 1515687)) (node (lf 12618104422856248672278) (lf 14899634270) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980582645) (lf 8781650092559614853200) (lf 16980582645) (lf 16980582645))) (node (node (lf 1515673) (lf 954870333990141982) (lf 1515673) (lf 1515673)) (node (lf 139100906021037) (lf 9150611968144450551838) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103053717661) (lf 140747018862606) (lf 139103053717661) (lf 139103053717661)) (lf 139104664527037)) (node (node (lf 99517413531813) (lf 864790093830291508) (lf 99517413531813) (lf 99517413531813)) (node (lf 1859779) (lf 116559776186452) (lf 1859779) (lf 1859779)) (node (lf 134706081079461) (lf 96767358402586) (lf 134706081079461) (lf 134706081079461)) (lf 3227907))) (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (node (lf 4362477609) (lf 117657073221718) (lf 4362477609) (lf 4362477609)) (node (lf 7449731087) (lf 2023475) (lf 7449731087) (lf 7449731087)) (node (lf 1144045712696787118) (lf 140752387571806) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 14161240211) (lf 107213927677976) (lf 14161240211) (lf 14161240211)) (node (lf 3825639449) (lf 900814493943660572) (lf 3825639449) (lf 3825639449)) (node (lf 14430052505) (lf 1062939679261089828) (lf 14430052505) (lf 14430052505)) (lf 2023655)) (node (node (lf 8043618172539877081226) (lf 954870334661230632) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9298023808193998979228) (lf 9297942731852075089960) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 105785658228184424664186958) (lf 8191237152325639897102) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304358887615)) (node (node (lf 11342766243) (lf 878307492936286266) (lf 11342766243) (lf 11342766243)) (node (lf 7896134315035445444742) (lf 1144039661221429348) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870067985174806694) (lf 8117414153830718210074) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326223))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 483379) (lf 1144037463741677664) (lf 483379) (lf 483379)) (node (lf 101553901350691461298487368) (lf 936830091722645524) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 8657969201) (lf 1071964470836232234) (lf 8657969201) (lf 8657969201))) (node (node (lf 117110136316053) (lf 1135014318682636312) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622825) (lf 8486403079600620503068) (lf 16711622825) (lf 16711622825)) (node (lf 6376104027) (lf 936857579513495603) (lf 6376104027) (lf 6376104027)) (lf 16980598971)) (node (node (lf 120956816408724) (lf 107214867365946) (lf 120956816408724) (lf 120956816408724)) (node (lf 12819325087) (lf 9150620980841263448104) (lf 12819325087) (lf 12819325087)) (node (lf 70925010329681) (lf 8117261028144852451348) (lf 70925010329681) (lf 70925010329681)) (lf 70927023808577)) (node (node (lf 11879653543) (lf 954870336271843392) (lf 11879653543) (lf 11879653543)) (node (lf 14027399365) (lf 1035926877858742324) (lf 14027399365) (lf 14027399365)) (node (lf 6778593321) (lf 13153894442) (lf 6778593321) (lf 6778593321)) (lf 3309861))) (node (node (node (lf 13490266245) (lf 3457393) (lf 13490266245) (lf 13490266245)) (node (lf 103915996881045) (lf 136348770959472) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262509879364) (lf 16577331248) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056419) (lf 8781713125362212110384) (lf 2056419) (lf 2056419))) (node (node (lf 10671546515) (lf 1008892087766876188) (lf 10671546515) (lf 10671546515)) (node (lf 35738222026781) (lf 774711505487986718) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718605909) (lf 8781316789903305113614) (lf 68725718605909) (lf 68725718605909)) (lf 114852675792889672121417788)) (node (node (lf 2885984291) (lf 139651064365182) (lf 2885984291) (lf 2885984291)) (node (lf 106115557171377) (lf 105564659908672) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789603) (lf 8117306064141126238228) (lf 15369789603) (lf 15369789603)) (lf 141304359002305)) (node (node (lf 129754184655012) (lf 954873085252239432) (lf 129754184655012) (lf 129754184655012)) (node (lf 1695883) (lf 8486511190180933402696) (lf 1695883) (lf 1695883)) (node (lf 1941613) (lf 140749300564016) (lf 1941613) (lf 1941613)) (lf 3359031)))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 1106053) (lf 1106053)) (node (lf 1071961176731410598) (lf 116557561593940) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14832738501) (lf 9372081019704308629600) (lf 14832738501) (lf 14832738501)) (node (lf 62129856897071) (lf 140750776959046) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 927837191354310794) (lf 3506557) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1466535) (lf 9371657643955939688476) (lf 1466535) (lf 1466535)) (node (lf 14967038151) (lf 15838666860) (lf 14967038151) (lf 14967038151)) (lf 16980549861)) (node (node (lf 50031738740763) (lf 86870747643934) (lf 50031738740763) (lf 50031738740763)) (node (lf 139101174472885) (lf 9372080983420424912926) (lf 139101174472885) (lf 139101174472885)) (node (lf 9298167940976811278492) (lf 936826793187688462) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 9445872513900345131196)) (node (node (lf 125906229502117) (lf 1008913530995081268) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 1008923975818674262) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1062975421309026468) (lf 114359544709146) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3326211))) (node (node (node (lf 172037) (lf 3375445) (lf 172037) (lf 172037)) (node (lf 97318524526761) (lf 1135024763170685014) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027448463) (lf 16577052686) (lf 14027448463) (lf 14027448463)) (node (lf 62129856946257) (lf 936838887815594020) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 29139004497941) (lf 864774700667502616) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120705081) (lf 94568469889052) (lf 8120705081) (lf 8120705081)) (node (lf 15101239449) (lf 882803945067020336) (lf 15101239449) (lf 15101239449)) (lf 17249018101)) (node (node (lf 51129237069845) (lf 1026913083346157608) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362592287) (lf 8486403086197690269736) (lf 4362592287) (lf 4362592287)) (node (lf 140202833862815) (lf 8707754993589701623822) (lf 140202833862815) (lf 140202833862815)) (lf 9445881521099734106334)) (node (node (lf 11745419427) (lf 1008913531397734458) (lf 11745419427) (lf 11745419427)) (node (lf 1646665) (lf 136350985551984) (lf 1646665) (lf 1646665)) (node (lf 6913040425) (lf 96768029491236) (lf 6913040425) (lf 6913040425)) (lf 3277077))) (node (node (node (lf 1171591) (lf 3309929) (lf 1171591) (lf 1171591)) (node (lf 1532083) (lf 125357412712548) (lf 1532083) (lf 1532083)) (node (lf 123159329751244) (lf 16577151002) (lf 123159329751244) (lf 123159329751244)) (node (lf 958515) (lf 1071971067906097194) (lf 958515) (lf 958515))) (node (node (lf 7822230220957885309074) (lf 878294296783290396) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 67623924883483) (lf 9298113862040845713436) (lf 67623924883483) (lf 67623924883483)) (node (lf 6376087579) (lf 1112510068198965328) (lf 6376087579) (lf 6376087579)) (lf 16846250171)) (node (node (lf 52228882915343) (lf 123156846174304) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325151) (lf 95669055258670) (lf 17114325151) (lf 17114325151)) (node (lf 15101321437) (lf 103364025614356) (lf 15101321437) (lf 15101321437)) (lf 70926889590897)) (node (node (lf 12416589993) (lf 1008913531800387648) (lf 12416589993) (lf 12416589993)) (node (lf 876621) (lf 8412616123096857378880) (lf 876621) (lf 876621)) (node (lf 8120770601) (lf 14898937898) (lf 8120770601) (lf 8120770601)) (lf 3162411))) (node (node (node (lf 109962438164612) (lf 3424627) (lf 109962438164612) (lf 109962438164612)) (node (lf 9002857885867424759972) (lf 139647305891952) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916741) (lf 13154803780) (lf 14295916741) (lf 14295916741)) (node (lf 1859763) (lf 9445615774628938547260) (lf 1859763) (lf 1859763))) (node (node (lf 14429642887) (lf 85771236016156) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860061) (lf 963864888861179934) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057693) (lf 9445426598155821203470) (lf 68725987057693) (lf 68725987057693)) (lf 141304224768221)) (node (node (lf 1351717) (lf 900827139535339566) (lf 1351717) (lf 1351717)) (node (lf 869299194305118384) (lf 954873083708735560) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876069) (lf 8117414150532183326740) (lf 1876069) (lf 1876069)) (lf 141304224751841)) (node (node (lf 26941189349391) (lf 1026930679290298440) (lf 26941189349391) (lf 26941189349391)) (node (lf 1794187) (lf 1035937872975020104) (lf 1794187) (lf 1794187)) (node (lf 13429734148749317144652) (lf 122058407919676) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3391803)))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 1597573) (lf 1597573)) (node (lf 1071961176664227982) (lf 1135023663659057236) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465223) (lf 9298276031209849946212) (lf 5436465223) (lf 5436465223)) (node (lf 110620845065368920025317422) (lf 130855843250256) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5436219407) (lf 3408255) (lf 5436219407) (lf 5436219407)) (node (lf 2023615) (lf 8264898035527627112476) (lf 2023615) (lf 2023615)) (node (lf 15101255893) (lf 16577839214) (lf 15101255893) (lf 15101255893)) (lf 16443547829)) (node (node (lf 10404369013426366930962) (lf 1134993976845107230) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 103915996946589) (lf 1008900885806055464) (lf 103915996946589) (lf 103915996946589)) (node (lf 53332690034775) (lf 8191147080333092323342) (lf 53332690034775) (lf 53332690034775)) (lf 9445872510601273245884)) (node (node (lf 8412490009117514285188) (lf 98965375549492) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670170696942895236) (lf 1035951071141085280) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 130852219371546) (lf 1892455) (lf 1892455)) (lf 3383707))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (node (lf 864788446912544936) (lf 1035951072684589152) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16040845519) (lf 9932529684) (lf 16040845519) (lf 16040845519)) (node (lf 7584210993) (lf 8117450188125295378468) (lf 7584210993) (lf 7584210993))) (node (node (lf 83417800140907063963435012) (lf 1026904287253135384) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953526453) (lf 7822203199355556839452) (lf 12953526453) (lf 12953526453)) (node (lf 16711950537) (lf 891816085010481203) (lf 16711950537) (lf 16711950537)) (lf 2056315)) (node (node (lf 4093878293) (lf 107213658914856) (lf 4093878293) (lf 4093878293)) (node (lf 8523341883) (lf 8412670153098246389800) (lf 8523341883) (lf 8523341883)) (node (lf 8265145767599913156766) (lf 8781641049076476379150) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9408965512754617893054)) (node (node (lf 15503515783) (lf 102263910432826) (lf 15503515783) (lf 15503515783)) (node (lf 5436416069) (lf 1144050656337707128) (lf 5436416069) (lf 5436416069)) (node (lf 8121016393) (lf 114360215797796) (lf 8121016393) (lf 8121016393)) (lf 3490073))) (node (node (node (lf 10134610055) (lf 3309933) (lf 10134610055) (lf 10134610055)) (node (lf 31339638464533) (lf 1135032463510175844) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107603027) (lf 11006271524) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 8707746005082144538672) (lf 2056437) (lf 2056437))) (node (node (lf 1237015) (lf 878300893853155356) (lf 1237015) (lf 1237015)) (node (lf 138001394393243) (lf 9371954881531346681884) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832853147) (lf 1153057308252569680) (lf 14832853147) (lf 14832853147)) (lf 70926889607277)) (node (node (lf 122606218043535) (lf 126456924831846) (lf 122606218043535) (lf 122606218043535)) (node (lf 96718788228421268288241712) (lf 98967590142004) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 17248821471) (lf 120956211920916) (lf 17248821471) (lf 17248821471)) (lf 70926889525313)) (node (node (lf 1342130966965370923) (lf 105562445316160) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1695949) (lf 9371954901322555981888) (lf 1695949) (lf 1695949)) (node (lf 7315742763) (lf 103365904662576) (lf 7315742763) (lf 7315742763)) (lf 3309867))) (node (node (node (lf 1171595) (lf 3408249) (lf 1171595) (lf 1171595)) (node (lf 466995) (lf 1144050654123114616) (lf 466995) (lf 466995)) (node (lf 14832803989) (lf 16577511494) (lf 14832803989) (lf 14832803989)) (node (lf 8121131093) (lf 8781713136357328388164) (lf 8121131093) (lf 8121131093))) (node (node (lf 1261038683667218452) (lf 1135014318951071772) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 68723570810909) (lf 1116987276192055326) (lf 68723570810909) (lf 68723570810909)) (node (lf 105181121531399715726983196) (lf 103363622961166) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 139105067049149)) (node (node (lf 10773348921001831055364) (lf 1026927929101942830) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1153027620231119024) (lf 1035937877001551944) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 55531981545509) (lf 8707754996888236507156) (lf 55531981545509) (lf 55531981545509)) (lf 1157564759124410592)) (node (node (lf 34637770743823) (lf 1117002668079775816) (lf 34637770743823) (lf 34637770743823)) (node (lf 6241787981) (lf 8412724220483030745172) (lf 6241787981) (lf 6241787981)) (node (lf 130307900350637) (lf 108864805060676) (lf 130307900350637) (lf 130307900350637)) (lf 3350935))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 286725) (lf 286725)) (node (lf 131403519221927) (lf 963886881576763476) (lf 131403519221927) (lf 131403519221927)) (node (lf 630853) (lf 9150612004428334268512) (lf 630853) (lf 630853)) (node (lf 1135037413930598572) (lf 130855037943876) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3154370575) (lf 3539321) (lf 3154370575) (lf 3154370575)) (node (lf 93696104730989123072213014) (lf 7084360455804573614104) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9003002017000365523092) (lf 14765416540) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852564565) (lf 8781587036667273412678) (lf 7852564565) (lf 7852564565))) (node (node (lf 1253527) (lf 878297595452440606) (lf 1253527) (lf 1253527)) (node (lf 103916399665325) (lf 9371729702649489375262) (lf 103916399665325) (lf 103916399665325)) (node (lf 139103322218709) (lf 122055320911886) (lf 139103322218709) (lf 139103322218709)) (lf 141304224653501)) (node (node (lf 125905424130211) (lf 1135014320159031342) (lf 125905424130211) (lf 125905424130211)) (node (lf 1614019) (lf 963886880033259604) (lf 1614019) (lf 1614019)) (node (lf 130307497681093) (lf 8707854076080038838292) (lf 130307497681093) (lf 130307497681093)) (lf 1157563659344150720))) (node (node (node (lf 1204363) (lf 3260747) (lf 1204363) (lf 1204363)) (node (lf 4362477615) (lf 1026938372113596502) (lf 4362477615) (lf 4362477615)) (node (lf 5302181903) (lf 1144050653250650224) (lf 5302181903) (lf 5302181903)) (node (lf 140203773452463) (lf 140752253354076) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10134659219) (lf 125353654517827) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 9297915703657241051164) (lf 1515577) (lf 1515577)) (node (lf 16711950551) (lf 882803944261713956) (lf 16711950551) (lf 16711950551)) (lf 974935)) (node (node (lf 8043492070650799079562) (lf 878300894658461736) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9298023808194401697948) (lf 1135001675372658728) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 69825364451415) (lf 7305793436785970806798) (lf 69825364451415) (lf 69825364451415)) (lf 141304358985967)) (node (node (lf 3154452519) (lf 1135014320561684532) (lf 3154452519) (lf 3154452519)) (node (lf 98531217785703672605851654) (lf 125355869208676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846502) (lf 8191147086930162090010) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3293453))) (node (node (node (lf 11074183301) (lf 3293533) (lf 11074183301) (lf 11074183301)) (node (lf 105564995944616) (lf 1135030260728823904) (lf 105564995944616) (lf 105564995944616)) (node (lf 6510223433) (lf 882803943187972116) (lf 6510223433) (lf 6510223433)) (node (lf 7584194609) (lf 882802288551657514) (lf 7584194609) (lf 7584194609))) (node (node (lf 99516339658901) (lf 1116976279800709144) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526425) (lf 810733702350274588) (lf 12953526425) (lf 12953526425)) (node (lf 1117015867253227672) (lf 1062957276212330564) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 8523833403)) (node (node (lf 121508719730843) (lf 1144021519011135528) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953575583) (lf 1026913081534218280) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 6936669407425293664276) (lf 1843297) (lf 1843297)) (lf 70927023841345)) (node (node (lf 10920724719606218145828) (lf 900825487919087680) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14027399367) (lf 1144009971320356910) (lf 14027399367) (lf 14027399367)) (node (lf 7584129065) (lf 140748495257636) (lf 7584129065) (lf 7584129065)) (lf 3293467))) (node (node (node (lf 11342651527) (lf 3285391) (lf 11342651527) (lf 11342651527)) (node (lf 93091568007182266614972436) (lf 1117019164512288870) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8043744303020015894674) (lf 2023466) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023651) (lf 8707800048277673082928) (lf 2023651) (lf 2023651))) (node (node (lf 10671562903) (lf 900827138327379996) (lf 10671562903) (lf 10671562903)) (node (lf 1126004372998078618) (lf 9150620974244193681436) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810525) (lf 7231790287708884205582) (lf 1810525) (lf 1810525)) (lf 68726792364093)) (node (node (lf 999903581552459918) (lf 136352529481848) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115691421873) (lf 102266125025338) (lf 106115691421873) (lf 106115691421873)) (node (lf 17248821457) (lf 7231862348601457147924) (lf 17248821457) (lf 17248821457)) (lf 70926084087873)) (node (node (lf 130304812916909) (lf 1135014321366990912) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695939) (lf 9372062987713613070400) (lf 1695939) (lf 1695939)) (node (lf 16846266603) (lf 122057602613296) (lf 16846266603) (lf 16846266603)) (lf 3424565)))) (node (node (node (node (lf 548883) (lf 3227973) (lf 548883) (lf 548883)) (node (lf 131403384938639) (lf 1026937276360065108) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432133) (lf 1144037459111051360) (lf 14027432133) (lf 14027432133)) (node (lf 1135037413527748780) (lf 122059079008326) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 783713206178758790) (lf 3391869) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1515671) (lf 8264852999531353325596) (lf 1515671) (lf 1515671)) (node (lf 12618104419007622332438) (lf 16577708126) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712114405) (lf 8781713142954398154832) (lf 16712114405) (lf 16712114405))) (node (node (lf 1269787) (lf 1026907585788018718) (lf 1269787) (lf 1269787)) (node (lf 139100906021021) (lf 1035914783230836766) (lf 139100906021021) (lf 139100906021021)) (node (lf 9298167940976811344076) (lf 7305649321597894688782) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 139104664395965)) (node (node (lf 125905692598437) (lf 878307492533633076) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 1117009267364134996) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 103364428267546) (lf 130307497435301) (lf 130307497435301)) (lf 3252619))) (node (node (node (lf 1597587) (lf 3211601) (lf 1597587) (lf 1597587)) (node (lf 62126769446953) (lf 117660831318102) (lf 62126769446953) (lf 62126769446953)) (node (lf 14027448519) (lf 1112470481350590478) (lf 14027448519) (lf 14027448519)) (node (lf 9372022478413690945710) (lf 130857722298476) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7748434236364146507923) (lf 878297595049787416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639541) (lf 954857689472204828) (lf 8120639541) (lf 8120639541)) (node (lf 16711868569) (lf 103358119960618) (lf 16711868569) (lf 16711868569)) (lf 2023639)) (node (node (lf 1286173) (lf 963877533915988008) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 810740299420041256) (lf 1564735) (lf 1564735)) (node (lf 105784551419033653416149022) (lf 8707745986390446866446) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304358756543)) (node (node (lf 11745435815) (lf 954865384912748602) (lf 11745435815) (lf 11745435815)) (node (lf 8486430125394151096454) (lf 126455380836454) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584145509) (lf 9445579727140221845530) (lf 7584145509) (lf 7584145509)) (lf 3408145))) (node (node (node (lf 1543626759) (lf 3490145) (lf 1543626759) (lf 1543626759)) (node (lf 417827) (lf 1035953267949748324) (lf 417827) (lf 417827)) (node (lf 1008921229322191048) (lf 1062930883168067604) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7583965233) (lf 936857579513495594) (lf 7583965233) (lf 7583965233))) (node (node (lf 117110136348821) (lf 1143997877564981272) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622809) (lf 900805694897848348) (lf 16711622809) (lf 16711622809)) (node (lf 6241869851) (lf 1112503470458011718) (lf 6241869851) (lf 6241869851)) (lf 17114816747)) (node (node (lf 120958896808090) (lf 107215270019136) (lf 120958896808090) (lf 120958896808090)) (node (lf 17114325179) (lf 1116985074618597416) (lf 17114325179) (lf 17114325179)) (node (lf 70925010313297) (lf 90169885884436) (lf 70925010313297) (lf 70925010313297)) (lf 70927023743073)) (node (node (lf 101716705222821) (lf 963875882702389312) (lf 101716705222821) (lf 101716705222821)) (node (lf 1646789) (lf 9298113878533520130106) (lf 1646789) (lf 1646789)) (node (lf 8121098313) (lf 13288128554) (lf 8121098313) (lf 8121098313)) (lf 3326245))) (node (node (node (lf 13490266265) (lf 3482023) (lf 13490266265) (lf 13490266265)) (node (lf 134702859460773) (lf 136352529055856) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308438262509879316) (lf 12616958003) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056403) (lf 7305793462074738245692) (lf 2056403) (lf 2056403))) (node (node (lf 14429642899) (lf 1008913529384468508) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311931) (lf 8412471989217083588638) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605853) (lf 9445399576558056931342) (lf 68725718605853) (lf 68725718605853)) (lf 114852565098911132447113276)) (node (node (lf 11208532131) (lf 878300895061114926) (lf 11208532131) (lf 11208532131)) (node (lf 141300197728441) (lf 1116998272247857216) (lf 141300197728441) (lf 141300197728441)) (node (lf 15772475619) (lf 891794094777778196) (lf 15772475619) (lf 15772475619)) (lf 141304358969569)) (node (node (lf 129754989985965) (lf 1008916277022687304) (lf 129754989985965) (lf 129754989985965)) (node (lf 1794243) (lf 8486529204579442917448) (lf 1794243) (lf 1794243)) (node (lf 68727060930661) (lf 107764756545596) (lf 68727060930661) (lf 68727060930661)) (lf 3408183)))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 1138821) (lf 1138821)) (node (lf 1071953480082833550) (lf 116561319690324) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15906480325) (lf 1035953266137808996) (lf 15906480325) (lf 15906480325)) (node (lf 69826572574767) (lf 120960238452816) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7600842271574514024582) (lf 3539325) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1466519) (lf 774711505353768988) (lf 1466519) (lf 1466519)) (node (lf 14967038103) (lf 16577822828) (lf 14967038103) (lf 14967038103)) (lf 16980549845)) (node (node (lf 10404224882845128286226) (lf 107212987826206) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115557073053) (lf 837764099965665320) (lf 106115557073053) (lf 106115557073053)) (node (lf 9298154428528259072156) (lf 7231916388498450808846) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 9445872513900345000124)) (node (node (lf 125906229436549) (lf 1026919680415924276) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115943859833552900) (lf 1035945573582946390) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1099004218327990436) (lf 120956614574106) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3416479))) (node (node (node (lf 303109) (lf 3391829) (lf 303109) (lf 303109)) (node (lf 106114751783085) (lf 1135024766928781398) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972615) (lf 806241099852414990) (lf 14966972615) (lf 14966972615)) (node (lf 62129856946225) (lf 7231970443788607258660) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46731190542357) (lf 878307490654584856) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825541145) (lf 1116987276057837596) (lf 3825541145) (lf 3825541145)) (node (lf 16711852233) (lf 1112496871911751728) (lf 16711852233) (lf 16711852233)) (lf 16712114361)) (node (node (lf 4093878299) (lf 1026927928699289640) (lf 4093878299) (lf 4093878299)) (node (lf 8523358271) (lf 900812291967615016) (lf 8523358271) (lf 8523358271)) (node (lf 140202699612319) (lf 8117504219226196017166) (lf 140202699612319) (lf 140202699612319)) (lf 9445881521099734106302)) (node (node (lf 15503515811) (lf 1026922978950807610) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453701) (lf 138550008840304) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121098343) (lf 103365099356196) (lf 8121098343) (lf 8121098343)) (lf 3375385))) (node (node (node (lf 1237127) (lf 3178861) (lf 1237127) (lf 1237127)) (node (lf 1466531) (lf 1117018061242564708) (lf 1466531) (lf 1466531)) (node (lf 123159329751240) (lf 846761396367941658) (lf 123159329751240) (lf 123159329751240)) (node (lf 1007667) (lf 7674692308155511570480) (lf 1007667) (lf 1007667))) (node (node (lf 7822230218758660702340) (lf 94568470110236) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 94905178124558541550665770) (lf 8265105201110486532124) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14967087323) (lf 999913472794427443) (lf 14967087323) (lf 14967087323)) (lf 16846119099)) (node (node (lf 87421577519247) (lf 123158389948512) (lf 87421577519247) (lf 87421577519247)) (node (lf 1581121) (lf 1116988376643207214) (lf 1581121) (lf 1581121)) (node (lf 123710025212113) (lf 107762072190996) (lf 123710025212113) (lf 123710025212113)) (lf 70926889590881)) (node (node (lf 828759099802173604) (lf 1026926277485690944) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 876623) (lf 1008911877164236864) (lf 876623) (lf 876623)) (node (lf 13282160192310947151912) (lf 15838576682) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3195179))) (node (node (node (lf 900812294652477572) (lf 3539315) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 9002857885867424759956) (lf 139651063988336) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330785989) (lf 16577495108) (lf 121510330785989) (lf 121510330785989)) (node (lf 9224480056518695862450) (lf 8117504248913009967172) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 107212853608476) (lf 1253401) (lf 1253401)) (node (lf 35738221977629) (lf 1008900885134966814) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718556701) (lf 90169483231246) (lf 68725718556701) (lf 68725718556701)) (lf 141304224768189)) (node (node (lf 55528894308389) (lf 954858787842981934) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602264933595545776) (lf 963880282963492936) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315693667) (lf 8117450179329202356244) (lf 7315693667) (lf 7315693667)) (lf 141304224751809)) (node (node (lf 61026184060971) (lf 1035937878545055816) (lf 61026184060971) (lf 61026184060971)) (node (lf 1925259) (lf 9150620998433449492552) (lf 1925259) (lf 1925259)) (node (lf 13429788193594314408012) (lf 129754989428796) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3440955)))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 1138823) (lf 1138823)) (node (lf 1450033) (lf 1135023667417153620) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 1117019159479058534) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332567638062) (lf 140751448047696) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 663601) (lf 3441023) (lf 663601) (lf 663601)) (node (lf 1368215) (lf 8412471988117571960860) (lf 1368215) (lf 1368215)) (node (lf 14430150857) (lf 17180917811) (lf 14430150857) (lf 14430150857)) (lf 16443416757)) (node (node (lf 87421711769747) (lf 1135014319085289502) (lf 87421711769747) (lf 87421711769747)) (node (lf 139100905971885) (lf 1026915284315570216) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825498701915) (lf 8707655914397899292686) (lf 69825498701915) (lf 69825498701915)) (lf 2089087)) (node (node (lf 8412526037914533249156) (lf 107214464221236) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172895966150788) (lf 123156845953120) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927751) (lf 140747824168986) (lf 7449927751) (lf 7449927751)) (lf 3178765))) (node (node (node (lf 4630814725) (lf 3408215) (lf 4630814725) (lf 4630814725)) (node (lf 864788446912544936) (lf 123154631360608) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14966972559) (lf 12013699092) (lf 14966972559) (lf 14966972559)) (node (lf 70926084202577) (lf 8707745998485074772004) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 83418980732527781374738436) (lf 1026927927625547800) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416622761) (lf 8412499009715336232988) (lf 12416622761) (lf 12416622761)) (node (lf 15101141145) (lf 990895278289027123) (lf 15101141145) (lf 15101141145)) (lf 8523849851)) (node (node (lf 6241361941) (lf 1116985075893731368) (lf 6241361941) (lf 6241361941)) (node (lf 8523341871) (lf 9298113868637915480104) (lf 8523341871) (lf 8523341871)) (node (lf 9371954918371161194654) (lf 9445723835731228196878) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 2105473)) (node (node (lf 8486285992611741450374) (lf 107214866874426) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912455614661) (lf 1144052855360962684) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121016361) (lf 120957285662756) (lf 8121016361) (lf 8121016361)) (lf 3522841))) (node (node (node (lf 11208351879) (lf 3342701) (lf 11208351879) (lf 11208351879)) (node (lf 33538661720085) (lf 1144039659006836836) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430150867) (lf 12013830180) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 8781532981377116962864) (lf 2007267) (lf 2007267))) (node (node (lf 2080579607) (lf 878304192388087836) (lf 2080579607) (lf 2080579607)) (node (lf 855787295844221082) (lf 1026906484464451612) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16846151899) (lf 81373390077966) (lf 16846151899) (lf 16846151899)) (lf 70926889607261)) (node (node (lf 122608365592719) (lf 11543863408) (lf 122608365592719) (lf 122608365592719)) (node (lf 11806492703664705601592) (lf 1135006073687605300) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 141302345490641) (lf 122055723565076) (lf 141302345490641) (lf 141302345490641)) (lf 70926889394241)) (node (node (lf 1342130966965346338) (lf 107215269527616) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1679555) (lf 1116998268758130752) (lf 1679555) (lf 1679555)) (node (lf 8255299691) (lf 107763951239216) (lf 8255299691) (lf 8255299691)) (lf 3326251))) (node (node (node (lf 1269899) (lf 3424633) (lf 1269899) (lf 1269899)) (node (lf 516153) (lf 1144050657881211000) (lf 516153) (lf 516153)) (node (lf 16443416773) (lf 13959299123) (lf 16443416773) (lf 16443416773)) (node (lf 8121131061) (lf 9445795923012080205892) (lf 8121131061) (lf 8121131061))) (node (node (lf 1261038683667218452) (lf 1144000076588236828) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 11658900736126696767540) (lf 1144008873956327454) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 105181121531399715726917660) (lf 107761669537806) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 141304224719085)) (node (node (lf 10773348927598900822020) (lf 1035935128356700206) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1153027620096901296) (lf 109962706419784) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7315693637) (lf 8781541973183208931348) (lf 7315693637) (lf 7315693637)) (lf 1157564759124410560)) (node (node (lf 61027123585067) (lf 1117002671837872200) (lf 61027123585067) (lf 61027123585067)) (node (lf 7315529805) (lf 9298185950421209350228) (lf 7315529805) (lf 7315529805)) (node (lf 139104127639725) (lf 114362363281476) (lf 139104127639725) (lf 139104127639725)) (lf 3375425))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 155655) (lf 155655)) (node (lf 105015240155279) (lf 1008922874092453972) (lf 105015240155279) (lf 105015240155279)) (node (lf 7315628109) (lf 9298185957018279116896) (lf 7315628109) (lf 7315628109)) (node (lf 1067481769849749676) (lf 140750642741316) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5301985295) (lf 3187075) (lf 5301985295) (lf 5301985295)) (node (lf 1515699) (lf 7822284261949826400280) (lf 1515699) (lf 1515699)) (node (lf 1761367) (lf 16577691740) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 8781650087062056714310) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393365) (lf 878300893987373086) (lf 12416393365) (lf 12416393365)) (node (lf 139100906021045) (lf 900806794409476126) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709890928797) (lf 129751902421006) (lf 123709890928797) (lf 123709890928797)) (lf 141304224522429)) (node (node (lf 99517413499043) (lf 1144021519413788718) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630403) (lf 1008922876307046484) (lf 1630403) (lf 1630403)) (node (lf 130307497681061) (lf 90170288537626) (lf 130307497681061) (lf 130307497681061)) (lf 3162371))) (node (node (node (lf 1335435) (lf 3293515) (lf 1335435) (lf 1335435)) (node (lf 62126769446959) (lf 1026938375871692886) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449862223) (lf 1144052852273938544) (lf 7449862223) (lf 7449862223)) (node (lf 1144045712696983758) (lf 129757271130206) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10403094675) (lf 136348770959427) (lf 10403094675) (lf 10403094675)) (node (lf 4362543157) (lf 783720903631814684) (lf 4362543157) (lf 4362543157)) (node (lf 15101255833) (lf 882795694904606756) (lf 15101255833) (lf 15101255833)) (lf 2040055)) (node (node (lf 8043618172539944263818) (lf 864783496760524840) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9298023808194401632412) (lf 1144008874627416104) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 69825364451359) (lf 7674728318260832927758) (lf 69825364451359) (lf 69825364451359)) (lf 141304358985919)) (node (node (lf 6912548903) (lf 1144013270727770164) (lf 6912548903) (lf 6912548903)) (node (lf 127008023060679) (lf 1117018063457157220) (lf 127008023060679) (lf 127008023060679)) (node (lf 1108012517094375590) (lf 8781442897289941483546) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3326221))) (node (node (node (lf 13221666949) (lf 3342685) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 1135030264486920288) (lf 1466419) (lf 1466419)) (node (lf 7583965257) (lf 1112496870032703508) (lf 7583965257) (lf 7583965257)) (node (lf 70926084186161) (lf 936845484885409834) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 117108525703317) (lf 1116999920173121560) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711688377) (lf 7822284264148849655836) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867118911640) (lf 1071964475467087940) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 17114833147)) (node (node (lf 121508719730837) (lf 107214062059566) (lf 121508719730837) (lf 121508719730837)) (node (lf 17114341567) (lf 9150611973642008690728) (lf 17114341567) (lf 17114341567)) (node (lf 53332690051153) (lf 7231817312605183361044) (lf 53332690051153) (lf 53332690051153)) (lf 70927023808625)) (node (node (lf 97318121824421) (lf 900827140743299136) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646791) (lf 9298276001523035996206) (lf 1646791) (lf 1646791)) (node (lf 8121000009) (lf 11811553322) (lf 8121000009) (lf 8121000009)) (lf 3178789))) (node (node (node (lf 13490135175) (lf 3309935) (lf 13490135175) (lf 13490135175)) (node (lf 103916265447589) (lf 1135033563021803622) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 11811577904) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 8781587024572645507120) (lf 2023635) (lf 2023635))) (node (node (lf 10268893319) (lf 954870333855924252) (lf 10268893319) (lf 10268893319)) (node (lf 1548349) (lf 1116978477548830748) (lf 1548349) (lf 1548349)) (node (lf 68725987057755) (lf 7305577264003856629774) (lf 68725987057755) (lf 68725987057755)) (lf 114852675792889672658419772)) (node (node (lf 999903581552427150) (lf 138551552737404) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 141300197744829) (lf 1116994973712973882) (lf 141300197744829) (lf 141300197744829)) (node (lf 1153045214564942032) (lf 7305649324896429572116) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304359002361)) (node (node (lf 130304812884133) (lf 1144019867797536832) (lf 130304812884133) (lf 130304812884133)) (node (lf 1794255) (lf 9372081002112122585152) (lf 1794255) (lf 1794255)) (node (lf 16040943843) (lf 129754184122416) (lf 16040943843) (lf 16040943843)) (lf 3506485)))) (node (node (node (node (lf 548899) (lf 3260741) (lf 548899) (lf 548899)) (node (lf 131404458745999) (lf 1035944471856726100) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832771277) (lf 9298276029010826690656) (lf 14832771277) (lf 14832771277)) (node (lf 1957999) (lf 129755660517446) (lf 1957999) (lf 1957999))) (node (node (lf 927828394254614662) (lf 3416479) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 2023609) (lf 8412426952121298173980) (lf 2023609) (lf 2023609)) (node (lf 14967038163) (lf 15838576691) (lf 14967038163) (lf 14967038163)) (node (lf 16712114389) (lf 9445795929609149972560) (lf 16712114389) (lf 16712114389))) (node (node (lf 32437673631771) (lf 1035914785042776094) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115557138605) (lf 9298194927933650157598) (lf 106115557138605) (lf 106115557138605)) (node (lf 8265136760400524181660) (lf 792711602964348942) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 139104127525053)) (node (node (lf 125906229469349) (lf 954870335466537012) (lf 125906229469349) (lf 125906229469349)) (node (lf 55531042054213) (lf 1135023665873649748) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820260036) (lf 107762474844186) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3260675))) (node (node (node (lf 1597603) (lf 3244369) (lf 1597603) (lf 1597603)) (node (lf 7583703081) (lf 1117010364661170262) (lf 7583703081) (lf 7583703081)) (node (lf 14966989007) (lf 9529876494) (lf 14966989007) (lf 14966989007)) (node (lf 7584211053) (lf 140753327095916) (lf 7584211053) (lf 7584211053))) (node (node (lf 1220629) (lf 878300893584719896) (lf 1220629) (lf 1220629)) (node (lf 4362543145) (lf 1008900885000749084) (lf 4362543145) (lf 4362543145)) (node (lf 15101239497) (lf 135803645329450) (lf 15101239497) (lf 15101239497)) (lf 2039929)) (node (node (lf 1946378261) (lf 1008898684836642856) (lf 1946378261) (lf 1946378261)) (node (lf 4362592315) (lf 9297996775047603634216) (lf 4362592315) (lf 4362592315)) (node (lf 105785658228184424664121374) (lf 8781532962685419290638) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 140204578824383)) (node (node (lf 11342766215) (lf 954870335869190202) (lf 11342766215) (lf 11342766215)) (node (lf 8486466154191170060422) (lf 1117019162968784998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121016421) (lf 9445795899922336022554) (lf 8121016421) (lf 8121016421)) (lf 3440913))) (node (node (node (lf 2617368583) (lf 3514795) (lf 2617368583) (lf 2617368583)) (node (lf 417811) (lf 1035953271707844708) (lf 417811) (lf 417811)) (node (lf 1008921229322191048) (lf 10335182874) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 111225898279995991998988336) (lf 990906273405468714) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 6641530511650192507012) (lf 878288799225069596) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1531963) (lf 9150485866255372320796) (lf 1531963) (lf 1531963)) (node (lf 6376087635) (lf 990900775847247923) (lf 6376087635) (lf 6376087635)) (lf 17114816731)) (node (node (lf 120958896808084) (lf 109964250415176) (lf 120958896808084) (lf 120958896808084)) (node (lf 12819226783) (lf 1144006672785473576) (lf 12819226783) (lf 12819226783)) (node (lf 1585337444088922192) (lf 9932455956) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 70927023743041)) (node (node (lf 11879653541) (lf 963877535526600768) (lf 11879653541) (lf 11879653541)) (node (lf 1712329) (lf 9150611983537613340730) (lf 1712329) (lf 1712329)) (node (lf 8121098281) (lf 13959299114) (lf 8121098281) (lf 8121098281)) (lf 3375401))) (node (node (node (lf 92369178378372) (lf 3359091) (lf 92369178378372) (lf 92369178378372)) (node (lf 134702322458773) (lf 138547794247792) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308434414017740820) (lf 12617932860) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056371) (lf 8117450201319434911804) (lf 2056371) (lf 2056371))) (node (node (lf 10671546503) (lf 1026906486276390940) (lf 10671546503) (lf 10671546503)) (node (lf 33539064504349) (lf 900814494077878302) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057749) (lf 84671925010446) (lf 68725987057749) (lf 68725987057749)) (lf 114852675792886373586534460)) (node (node (lf 15235063971) (lf 878304193596047406) (lf 15235063971) (lf 15235063971)) (node (lf 141300197728433) (lf 1135012670757371968) (lf 141300197728433) (lf 141300197728433)) (node (lf 15504007331) (lf 8191147083631627206676) (lf 15504007331) (lf 15504007331)) (lf 141304358969537)) (node (node (lf 129754989961380) (lf 1008916280780783688) (lf 129754989961380) (lf 129754989961380)) (node (lf 1925315) (lf 1026930673720262728) (lf 1925315) (lf 1925315)) (node (lf 110016824881924623630630988) (lf 114361826410556) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3424567)))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (node (lf 1071961176731410574) (lf 1117009265149542484) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 15906611405) (lf 9150621013826612281444) (lf 15906611405) (lf 15906611405)) (node (lf 69826438291503) (lf 122059750096976) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 401423) (lf 3359103) (lf 401423) (lf 401423)) (node (lf 1564839) (lf 7379454319987958022172) (lf 1564839) (lf 1564839)) (node (lf 14430036119) (lf 15972810803) (lf 14430036119) (lf 14430036119)) (lf 16980549813)) (node (node (lf 10404368998033204142098) (lf 1116979578335592478) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 139101174472877) (lf 900814494748966952) (lf 139101174472877) (lf 139101174472877)) (node (lf 9298167940976408625308) (lf 7305703364793423233038) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9445872513899808129212)) (node (node (lf 6641602578041397330052) (lf 1026927929504596020) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7822338331541218279556) (lf 1144031964640034902) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074083391570215076) (lf 122056126218266) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3514795))) (node (node (node (lf 565253) (lf 3490133) (lf 565253) (lf 565253)) (node (lf 106114751783081) (lf 1026943869671735392) (lf 106114751783081) (lf 106114751783081)) (node (lf 16040714439) (lf 1112496869630050318) (lf 16040714439) (lf 16040714439)) (node (lf 8657969263) (lf 9445579732637779984420) (lf 8657969263) (lf 8657969263))) (node (node (lf 46732801155093) (lf 1008889888743620632) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639529) (lf 1135001674567352348) (lf 8120639529) (lf 8120639529)) (node (lf 14295834777) (lf 936847140595564592) (lf 14295834777) (lf 14295834777)) (lf 17249018041)) (node (node (lf 6241361947) (lf 1035935127954047016) (lf 6241361947) (lf 6241361947)) (node (lf 4228341807) (lf 9150485872852442087464) (lf 4228341807) (lf 4228341807)) (node (lf 140202699579551) (lf 8707800029585975410702) (lf 140202699579551) (lf 140202699579551)) (lf 9445881521099733975230)) (node (node (lf 11745419399) (lf 1026927929907249210) (lf 11745419399) (lf 11745419399)) (node (lf 4899528773) (lf 139649520484464) (lf 4899528773) (lf 4899528773)) (node (lf 7584145481) (lf 107763145932836) (lf 7584145481) (lf 7584145481)) (lf 3408153))) (node (node (node (lf 1368199) (lf 3195245) (lf 1368199) (lf 1368199)) (node (lf 1466515) (lf 1117018065000661092) (lf 1466515) (lf 1466515)) (node (lf 123159329734856) (lf 882803943590625306) (lf 123159329734856) (lf 123159329734856)) (node (lf 111830139851395718072385586) (lf 7305793455477668479024) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7822230220957683957892) (lf 107213927710748) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 94905178124558541550665754) (lf 9371909845535072895004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853203) (lf 1112519963803762768) (lf 14832853203) (lf 14832853203)) (lf 9372081034554964132026)) (node (node (lf 105014032031887) (lf 125355869429860) (lf 105014032031887) (lf 105014032031887)) (node (lf 70922862567473) (lf 1135002775152721966) (lf 70922862567473) (lf 70922862567473)) (node (lf 141302345490653) (lf 108861583835156) (lf 141302345490653) (lf 141302345490653)) (lf 70926889590849)) (node (node (lf 1342104577880973346) (lf 1026927930309902400) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 876635) (lf 9150593972437638709312) (lf 876635) (lf 876635)) (node (lf 1925227) (lf 15972810794) (lf 1925227) (lf 1925227)) (lf 3244331))) (node (node (node (lf 109962438312070) (lf 3252619) (lf 109962438312070) (lf 109962438312070)) (node (lf 9002839869819446395028) (lf 1135043454868357240) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832804037) (lf 13288128563) (lf 14832804037) (lf 14832804037)) (node (lf 2007157) (lf 8707800059272789360708) (lf 2007157) (lf 2007157))) (node (node (lf 1261038683667218452) (lf 1116978478823964700) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 68723839311925) (lf 1026915283644481566) (lf 68723839311925) (lf 68723839311925)) (node (lf 105181121531399715726983244) (lf 9529802766) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 139105067180253)) (node (node (lf 10773132748219717271556) (lf 1008913530592428078) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1153027620231151800) (lf 1008916279237279816) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778806341) (lf 8707745989688981749780) (lf 6778806341) (lf 6778806341)) (lf 141304224555201)) (node (node (lf 61026184060943) (lf 109960491827272) (lf 61026184060943) (lf 61026184060943)) (node (lf 8634058124478226382986) (lf 1117002666804641864) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 13429788191944845590604) (lf 130854501072956) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3522875)))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (node (lf 35737416622121) (lf 1144030862913814612) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449747535) (lf 1144040757645934694) (lf 7449747535) (lf 7449747535)) (node (lf 110621361578709332299202606) (lf 122060555403356) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 149538950479886) (lf 3473791) (lf 149538950479886) (lf 149538950479886)) (node (lf 2023591) (lf 8486258964412544385052) (lf 2023591) (lf 2023591)) (node (lf 16711868629) (lf 17181335680) (lf 16711868629) (lf 16711868629)) (lf 991351)) (node (node (lf 102815008792731) (lf 1144001176099864606) (lf 102815008792731) (lf 102815008792731)) (node (lf 139100905971869) (lf 1035922483570327592) (lf 139100905971869) (lf 139100905971869)) (node (lf 69825498701911) (lf 8781442890692871716878) (lf 69825498701911) (lf 69825498701911)) (lf 70927023726687)) (node (node (lf 8412526040113556504708) (lf 1116991672963498036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 1117015864433901664) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 9445471640749164757018) (lf 131407143526599) (lf 131407143526599)) (lf 3195149))) (node (node (node (lf 1220741) (lf 3539287) (lf 1220741) (lf 1220741)) (node (lf 97318457409704) (lf 123158389456992) (lf 97318457409704) (lf 97318457409704)) (node (lf 16040714383) (lf 16577101844) (lf 16040714383) (lf 16040714383)) (node (lf 70926084202545) (lf 7674737337554715590692) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 83418980840614172431630340) (lf 1035935126880305176) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416622745) (lf 9297942725255005323292) (lf 12416622745) (lf 12416622745)) (node (lf 16711950489) (lf 1112497972765573188) (lf 16711950489) (lf 16711950489)) (lf 8389615707)) (node (node (lf 6241624093) (lf 1116999921246863400) (lf 6241624093) (lf 6241624093)) (node (lf 8523341855) (lf 8412724196293774934056) (lf 8523341855) (lf 8523341855)) (node (lf 9371954918371161129118) (lf 8781713106670514438158) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70927023841401)) (node (node (lf 1384489) (lf 1116994971498381370) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 864786793483468846) (lf 13490512069) (lf 13490512069)) (node (lf 6912811049) (lf 122056797306916) (lf 6912811049) (lf 6912811049)) (lf 3162395))) (node (node (node (lf 13355835527) (lf 3162479) (lf 13355835527) (lf 13355835527)) (node (lf 64324987297813) (lf 1144039662764933220) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 16577232932) (lf 14295916691) (lf 14295916691)) (node (lf 2007251) (lf 9445615768031868780592) (lf 2007251) (lf 2007251))) (node (node (lf 5838675991) (lf 864776899690758172) (lf 5838675991) (lf 5838675991)) (node (lf 1126004373065261234) (lf 9150611967044938924060) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14967070875) (lf 6051198666989325418510) (lf 14967070875) (lf 14967070875)) (lf 70926889492573)) (node (node (lf 855771350710796430) (lf 11543642179) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11806492703664705601584) (lf 900822191598796858) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15101305041) (lf 129752305074196) (lf 15101305041) (lf 15101305041)) (lf 70926621089889)) (node (node (lf 10994736881380318601250) (lf 1116998270033264704) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1794253) (lf 1135012667536048192) (lf 1794253) (lf 1794253)) (node (lf 7449960491) (lf 108863462883376) (lf 7449960491) (lf 7449960491)) (lf 3457327))) (node (node (node (lf 147339658625028) (lf 3449251) (lf 147339658625028) (lf 147339658625028)) (node (lf 466967) (lf 1144052856904466556) (lf 466967) (lf 466967)) (node (lf 14295802005) (lf 13960110160) (lf 14295802005) (lf 14295802005)) (node (lf 8389566565) (lf 8117504250012521594950) (lf 8389566565) (lf 8389566565))) (node (node (lf 153935386189846) (lf 1144021518205829148) (lf 153935386189846) (lf 153935386189846)) (node (lf 106115557187765) (lf 8486285987109820284958) (lf 106115557187765) (lf 106115557187765)) (node (lf 105181121517887267174711324) (lf 108861181181966) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 141304224719069)) (node (node (lf 10773348927599102173188) (lf 107214061568046) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1597507) (lf 1117002670294368328) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 8117504222524730900500) (lf 7315693605) (lf 7315693605)) (lf 9482770506747171569856)) (node (node (lf 61026049810447) (lf 1135017066589290568) (lf 61026049810447) (lf 61026049810447)) (node (lf 663629) (lf 9298276022413756923988) (lf 663629) (lf 663629)) (node (lf 139104127590605) (lf 120959433146436) (lf 139104127590605) (lf 139104127590605)) (lf 3408193))))))
set_option maxRecDepth 524288 in
private def p29294 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34210bc12d01c6085c4fd88b7142e0fcc1f189cd0a1e145425e88c5016a278c09a8d53063a258a4f1c07d1a85268e03e89a2936301f44d849cd81c6085c4fd88b7142e01f44c889b189e2290425e88c5016a26b678c8d4293473c646a5499180fa356c0978d9493170ecc039493d87e60f8c2af850e919b174453547b990fe1ee245bc01d002a22dc25984af00e923261a082dc916f038c5358a410d3a09443ac874d1e3629dc53d82bb06261b1c13a847b0e29038e0718f39059a264435388b70d720b1c7a0898a916f1a2c4d1875913351ede353868d1e8a0a2c35c42cd8d4e1a4416086b881c7007400a8f23004e096400a86a7059a1ae4346819d0d1e1a2c33b8927139a22dc0718a1b0eb2284a071c927139a1a9c16686b90cee1a34345868f004e096400a819d116e1edc32d80e314b21d6452840e387c60fcc28684870d4e172c46484c113fe1d0c501834701c523260ba82a904b2009400a80d5119a23243ac88c0919b092435280df016e09946b587e10a921e6c46648b787c60fcc2868029002a0e74154825904921a940128a07146e291422c81750b9627b426080d5116e02dc1328d6b1aca1f8436e857710dd1ede1548249127a26b45038a37148a05d417b82610fc61e543db85cb13da130478580df016e03f24d6c93d05521d745198a5902ea26b478584c10b9627fa4d6c24901be02dc78f4975911e1eda49ec3e307e614340148015073a096401289c913a227544f1817509de38ec1c789c50982035478580b71ad521be3cd886f0cad233641d848a8fd73bf43da42cd939a121c01483f31e1e12d425d82cd058e0a34144892705521a9c1f5807d00f6007449e83b11e2a1fac78588b70ea223343638f250e6d1fae1458289050e0aa412486a500fa037c4d88a0712ea28cc3a880ff143e1ed4363879b05ca1fac4d6832f050926c606f82490d4a01f422c8689016e03f43da87b70f361e5441d87e3106a122c131846d05ce0ba42a48ef313613c5635289c913a222cc22c8689016e037c07e87b50f6e1e6c3ca883b106a122c2a4846c927b3c3c25a84bb059a1ad4163828b124e0aa412c8249139a1a9c78a893d139222cc4ea8689016e037c0ba8f1f81fa099479087b6927b24f406f8f1f147a171451b4f1f855209243b280ff142629443db8689016e05d43ca87e304c93c5601380151e8a15a41df85950b1e065c3008f1f14de3c544ed4f458ad2169a7a1c7ff1e43223c3f14a0f8da21cda4bac1a7034a283c4ba85a90c4a284c3a78a1e94471e6c3f58284939b1a9c00e801514461ae41668f210d4e288c35c82c71e8612a44e64f438d4e288c35c8f0f859a3c3a519ca1b0eba2722511c015003a288c25484ad00e9288e3458a331e72288c3ac8a2a939b2734511876514553d063b2899a9e7f098c79ec7e30f2a1edc07d493d916e1d944604927927a249c49c4f3b8f7221fc4004927924e24bc79cc4bf1e05249e35387650eb2249c4a082c71e6f1a2c35c486b90da21aa79ac3470d8e038e07187369e67007400a8f31897a01ca797c5211c2d3cb618c814c9e5719bc1514f298d8e19d2071c3f307d601f403d8029004e007400a853b01c6057a793c69b04ed3c960af853a9e4712fc790c4bb00e93c7e78f87650eb2278a78fc9d10eb6291278ec6c70e22079438a4f1b93be1d945204f19826e356a78bc3a11af93c563ae8a3c8f771e5c3dd4f1394ee3bd44df4f1184a61aa436886749e1f007400a80749e1b0944139427784a209da785c8b711921d744594f09803a0054783c10900e93c1636082d584960b52781c01d002a01ba780c40b1dff176c2fa4efd913220ea77dc6c70e69085e00e83b3002a01ca10ac215052e085a77cc80f0f6721943d94ef789b6049238dc25305be198c151427184a209c238bc71b0cb61c5a77ac2530d960b8a779c25305b93bc634a87188b330cc41b082851d6e1ff22c9c6ab036a15bc2d2437d8b2619742cc437986fa0a241bc4eef97b630343b08c1098472f7461187451849214e34c858e8f231dc41a3873686e30dc41b482a28927124c1d545d5902217543c888529ddb2164775c87710193ba614b8374875b0e1c1d647df90da1f7a773c1b10b51038e07280e30a760fcc0184ee580f60242771c07b011e0244039807101e20d3c1648e9e9dc3221c3e94edf87021e74404839108ce01fc76ec12d0a293b6e201857d0be53b6615d83769daf13f476ac7a31da721944214ed18702160c1c94ecf8702100c2c1803d07251f6e3c887da9d9b17841fb4ecb807a0e041c9817d1d9320443e5c84b0f951f5644487d48f531ea43ea4ec788661142762c4df07ed3b0e2ef81f503b13b0601e81c10b0205ea75fc2c903a9205644388149d7b008400c80729d7718d42f94eb98bb617ca75bc8990fd53ad60e780729d671f4c443879c9d631044757c43108a13ab62ce8b7a9d430d4c3638ea09d57221c3df47a991121ea2754c85b10961e92753c7a10f9321dc3e44ea58866024222bc57f0be5115622a83db08ad3a8e27786810dd12136427884c891711642454ea18d5214cc3b487369d3f1aac0d882a29d3b0d3436882e09d370ccc1b04e998d52189474bc1b90b55080630981a904013a5674a8c1d0b8a2d2a74ac5ad0b662d32749c5ad0b622fda263c1b10b4903a624c80e9098d3a4615382e906b5) (ReplayFast.packedGroup 6 0x3c2447e8025002a0c4c06789908fd31aa436383470e2a1c444b18efb062e181c31481b11e891e4607183590586085c7848025002a1fa435486c7068e1e442a98377062e0c4c06b88d5932223523f4c0e306b20b0c10b8f0907ea0fac1f18029004a007400a89ed0fd2094434b83131e1622cc13980d1031612f4253860707560de41bb8713038e0a6c33585a712d21d1c51e47e99e1223f403e807b004a005406b89410aa605844c087470fd235cc48f498180fa01ec0b08a17133e3c3c48b4941804a005478480d7132223f647b874711f922ce34982c304a20c4c0c7827286b30d6410b80e313da277c3a389e711661a4c2e089d4918b038422c848c91671b1c35489ed13be22cc14482c90e6e154c6cb85cd11be12bc4e248b393da277c45985cd138922ce25784bd1166154c46f8d96916712bc014802507e6128c23284bd0d8e1aa41fa83e30e6e272414882970cea15a4531850911650d6610b80e307e600a4012876112821aa436387e313a226fc19789fb095e12f42518a17118a28bc23282b101be1a9422c8a070e6e272414b835306a2245c4c08a6f044e197434b85a7133e0e7c17483590919281e03e855311be281a537c6a913a2231450b86c707ea0f8c01280150e6e27241448291052e19d42b48a630a1223dc0688efe94c71b1c38a8a630e2127ee35489d1147a06c44fd4a638c0e079c78e81d493f728f44fd86c70d520fac0148025003a00546a2891714c6124c1d587371076126c25384910522167c50b88c50cea1a5c4cf80d5016e35ca531cf450b86295251ec9fb0b6e298a4e4c6c70d520fd41f589c893473cf478949418e9e1d8407189ed14f5085e071821713da268a10bc0e30586085c349892f147a29ac5378940947b038c16182170d2624bc5378941147929be1fa83eb00f600a400e86a90d8e0d1c39b8efb12c618a40d88f45078e124a4b1c1ad046e084210bc21701c60c5c161895d12c629063538f3692c7258c3af85c1146d28f653d874d1481287e1e7844e842f038c10b89ed8d4e27461658f3693931cdc41d893986a218a210bc0e313460b0c4e4821714821d3449c8a7a842f038c4d182c3042d272607189a3058629ac10bc941068e0dd411c82169347268c51e8a6b0ec6276a4d1cf1b13461d7c4e84217842e258a4d1c7610ec628f24a9c10901a925064a0875f0e9229ca49cc34706ea08e44b146b98d4e0b2c35c492f8d4e1ae210bc95d0ebe254a071c0e3125e1d8c3a4875f042e3c7c78189db127229cc4e484ab134524be10b8f1f1e06038c4978a1f1282268c25585d313d9287e0718f1f13a21d8451e47cf850a3adc3e749a78d2e09da3f4c9a70172287a10bc0e31e3e085a3f1c34d14dd098e124807d0fc620d4131846d05ce13940a647998f321fa2789c24904c520ee35486c70e651e6e070869f00fa01ec33d845908da20cc3cd883b091a3c4c78a8d8f076a364a78fcf331e053c56070815309153c4e68083b519f93c3e05c8d729e1314247844f0b84a20c4c15d869704e93c2603e8f2c9393173c2e989f692131aac7a248df80fa009400a80d101aa0c7c0a648b3804a0054068807d00f6058446f89c91166242477fc0b51ae5365e03e814b1322237a6b9c07d00f633746ae81531a8535ae79d80fa9a8b01f403d8a778a660582537c07d1493094c36882e4948b200443ec87f10f926c63498714928328f43a38a48927b03fc464c7bb110509e61288278910301f412988c890db1b1c38947d18fa221b4440492784a20aec13a478d9a8604d46a94217842e24bc3aa8940893b3c8443d42178b9e29bc3aa8a3c81c701f449380e3042e267c154849d0f1a24f45228a41136211ec285814914ee1d744ef831512c526c61f983e300fa009400a80d50a1a26c40a44a45918a267c124807d00f6009400a85530a12141c0b08a77142e035448b8683016e052406e82e71e7d24f63c6807d127a038c4b1878d062a038c5228a7713be1d6c5354a4581c61e344d8807d0f1a24f608481488f1b127410b878d004a0054466c47b01ad05961a2815e82c3058414c81648f1b038c47b849d042e267c493807b148a33743c6893d114f02646ac478d933e23dc522807d1a8604d46a98d4f114e0fcc1f1846708ee35542028037119a27ec1c884af101a144c3c686d90e1e21646af86411dfd29161f5807d0052007405c80b3142e231423b84a1096e0eac4fd812f1467363c1db8d90893b038c03e849d140f052c47b8991940e04f44c84a0780fa26b224ec49d1e11268e3548f34893b02bc4d1892701c6085c4cf82a9049201f40128015096e127446280cf145e053406f82e7140e0c6453b86831e7d281e2578a069347249c07182171466267c1548a17134601f4012801501ae05345228a7713630c844b149a380fa052c47b80b91362268a522c99f142e1a24124807d004a0054522814b029a02bc06a82e7097a12ac1318a41145e1f9c27784590f2e20dc2364a45942e267c012801511ee035c05c84f5134528ce49380e3119a27ea503cf1b14d5280e47b899f00fa280c17d82ef1e25280e47b899f00fa009400a88c5019e02cc41fcd45026e35ca10bc83f01c6085c47b807d02920c6c4b149ff9be6278e6cb82d11ba520fe071821711ee03147814359907e0d6445bc7991009085e45b8025002a04b410b89cd8212)) (q (ReplayFast.packedGroup 6 0x21c2424c88f11191fce44787f28f1721dc3c5481990ee20623f6c8870fd91e1e4438786904f221c42f4825910e212232bc8750cad208e439865687b320941ec482190460f6240fc82107b11fbe41383d88fdb207c1ec42858fde0a123c7c7ed050900463c780108f131e2400847938f2600423c5c78b00211e1e3c380109e9301f403d81608ac7100c2b14efb80860e6248fc385123d246e19e891a84c71aac1314ee78d523bea752c6ab1dcd049e03e8126824701f4091412980fa04a2095c07d02550ec61c383b087530e1c1d4408d80f6023204ac07b01291cce354873285cb094c17242e384a60b8a39dc6a90e751cd63548734824b01f40924465871211921cbc385072d1ce63548738815b095c056427584a209d22d3c6ab0b4d3a5e3558e968b571aac2d545a38d56168a263c6ab098d169635585a48b531aac2d443af870e0eba1d5c387075515c61c58570873b0e141ce439b870a0e6a1ccc385073105c612a8170811f01ec04749f780f63a9224cc6ad0931024621f80908cd319a44fb4a0f8866283a10bc73d042d038e39e80e2918304bc05188c100fd3d1e21b83f69e6f136479b486784060a8a425c84b10cd3d162ed89c49e871c7c30e4ef78086104c1c284771ded3d06022819a9e7f015402b82a2901b203443b87a100fd158e1c980799dda17ca03bc077002601e20d0c40f0ac6114a0ccc1a100320662048c07b00ba08340484f3d85760b140674f3982aa0a8a79bc4d70ce935166a2842108463a2a79ac01b07ed3cce09a8d928f8b1f6c3e24a738f0229cc3c14f2d9c2a04e46c94f25870a10341cb4e8180f6137c0ac8e809e4737c409b8d8c8f3f22243cf4f1f87120fda739c38500920e62737ce6f0dbe39ca74ec2531d3921964e989e90e922782421c84310ca203a743c03700fd3a0674381248d9f1b3c39b47d39d021f4a78ec053007e01ba78dc72b041e18aa78aca6f0a253c3e09f81351b293c2609f8e2285c3094c1704f0388f6143216fc25305bd117622e86749dff0744083806e90e321c432b4ef7879a0e5a75bc46712a53aa6010819a9d0f007c0474e858ae617ca42bc857111220b23d8c8770f611efe3df8e81910e20226cbc0531dc935ce2f485e70ce9024e03d80929a8b25d474284271d0125d620f841d1d0d20d64ba883495f30f3c22a4a7b805a0fda539c68b0e3129be36582de94d70e2c33a4a63879e01ca51ec2c506e51fe63e988870ff128be2a484fc94573b8442a47a78ff61e9a50bc4d50a7d284e03e80a71ded283e03d8053011d281e35686a90a85280e1ef83db13f71ab43548538874f2bbc1d38af893ef0a4c33985a48bab17541c947c390ca1f0a37ac6f50e0219d24f3c05907820eb24efc47f01a1276e1ee83e313a3095c12a803093933aa42fa485b9096216c2fa49c5881600cc03f8ea90be51506425885a8a7b15041f3853c93371aa41a68a0e8e6f1aa439b491f80860f341cd491b8d7a1a843a086150e41245e12880c5057e09d216ec07d04a60b72134c269020e033a489c4050b023b2a414c82907b1243e405882c85bb0d2c16e490180f6258a46fc07d00f6237c1688cf10132368a46fc07b1a1e026472348c5938a23143bc8c6b00f633e403e8d8b07c60fac04c8de10aba11440b08de5078a054c48989170b9e16d42e0890111be243a462c9c5133637ac46289c91236247c3a08912939301ec67c80991bc201f46c581530ab237924cdc3470ee2266c1bd49c580f633e41f183eb0132287c6f049bf9112215a4ddcf431e25267e03e807b068a03c40af416587e601f41f5807b0a7e14e424a81649337005400e82c513030b0c037496985160dea16bc24b021e0b5a4aec24b05ad231603e807b118925060c681ea91331ff444bc899112d23f62698153022d202e444880a91bf06c47a2890c918b0d141bd828d02bd230608b883d9d561e72402c7a70ff6204a3f8c805100e22523f4c10900e11f9643f87e48f3702dc789479791321fc23caccfd0f2302646fe466d9bfe04dc6c743599aea04dc6a3427399fa054c6c742638362169a10bc21701c601f4139835913b6098c25886950966141424d8a6b118228ac15c874b01be29cc363871505ce19b418f899b0cfa052c05789a28cdb3a8448987e31376141425789f711e6043c4c8849b07d6007401484af075601f423f8a3284c709cc071821707c601f403d8029004a0054509826309ca157c2a9850902c223cc489866d015e034425f84bd094e29ac1cb89f70f3628aa336c07d00f605844898a1307c600a400a8d73016a02e4460899b059212f44d3839713ee063c528812f071e363a131c07d0cda052c336827301c6085c1ac89db015e284c03e814d11be0b9c18f84bf097a129c4cd8a6b13ee28ac15386891e261a7c3a5845904c61f9c53987950f2e3a8441e8837122623141db846e8cdb09cc071821706b2276c1f583e300fa00a4012801d002a23cc4c880d1097e12f42538a6b072e0eac4fb874b14e61f8c75089bb1226043c519435986b20de411c895c86b30c5c4ae4273842e038c1fa83eb07c601ec0148025003a00541ac8f090f2212c434a84b30a0a12bc24d83ab0fd223f438a87170cda19bc13980cf1281258e1a1896284e70b0c45982730316181a4a0cf090a0a1a541f18029002a3c2c2428a0307321d1c300896891fb) (ReplayFast.packedGroup 6 0x14441ef851681df03bc0728070a12b01c403981ad1d7d424e0388073035a4012848c12920860492847c433089d272620589c900fd423602183c1110d422e7a580c105e213fa7b9c4cd1ee542261e78eb0a10f07c44fb5085878a113a841c2d110521f740ed50818f3a01fa83fc3cf00ed41f61c8884309f141ee2ed81dca0f3157c227507780e201cc07288c090a310fc772460d80a63a42302c60507c218323dec0ff0a9e1ef4428507589be049a839c03113a206cc151507181ba03fa19ec33d0e4141be0fa81daa0db1b1c3b48710a0d71b144ae42e186820b82834c68109ea1ba2833c31106ed3e8602f8fa0a0cb1af439050639bfe418636f8e02a0bf01641d584a700e1232607d88c90d6141763a2833506b90cce199835ca0b7103477d5059863e245a7ddc67b0e963eec35850578d2e245a82ad055166e2ccc2d78b30a0ab41542e485bd17d941565fa85b317e1414e3ab82b30d6229141ae50518bc21822827c6c70e6d28be2658a2ea09b135421d83f6a097151c22547938f262072824c54d0c7a112a823c561207d139e27385eea08b17843015013a0263a4a821c34b10e13eee522835a9eeb11c423c8fbc89ef10ec7ba43d987b23b4c27b46c98c1a181c3648fba890305ac03f878b0f4111d62f285e3090211d433a50418fda20aa3e6c3fd0c86176c2bf85f320761f3442e503f8e06143281ec58d03c60e747c58606a07705ac0bd4ed1807a1f4c7684ec9807a16047608ec90725158e1c0857d0c8a158a81cc01f00e940de15e8076a06b137c0b34ed188063b427f6cfed07ed407e2f0862a9e9f1a6c80f47ef9e9e1fba819c6cb05c140660b59018a063042478e5019807a4062817cec902f53ebe2118faea05b219c815c15b011d40a62a087eea04f10f40475025807a160c1ca50238bb61fb2810c4970755407e0c98f0ca03b176c0ec501b878e221e21c8059110d10d602c8387078e10d280ccf9f1d923b0280bc57d0ac540563c988130725404e1a581289f2b00ec7ca47a983fe1ea2270c4e309c240462c285890ce9403e1678128877f0efc1cb500d8f42119c7758390a013014c43388c12011402e2a9850ca013041c78e4ebb8bb23aea803c07302aa055c4604fc589f23f144235005821604141515003806a01fa800c7a700fd3ffe21387ec910f0eac44383ac90cf023c4338ee49ffb3efc03f4ffb879a3fc27fcc10b04e93fde0298ede9feb154c2874ff382b605741514867869e219a7f8c04100a63ad27f7c143014e04a27f6c1290da60b7a7f5c0a10016035c12c817c9fd306240184fe78ac214327f2c5df03b13f8e21f808e9fa710547e94f3982ae3ce27f0c0a71d261454094815710e11b461a686d105bd3f7e023841508fe0e5a7eec1071e7d3d1e1c38f469e0f00fc7834fdb808201c27ecc10305453f5e03182a29fab029c4e6c03f08f62732762c07d1d893f4e2c68fa29fa306b41094f478bc23d1a7e7c7b10f813f360a9887e9f970b0c0ea4fc9830600c27e3c0cf0d3a03427e2c7a71ea53f0e2ce8bac9d2310fc7484fc1884616741d14fbf900a0e4a7dec5e51f77178c33a4fb9819e034434e8f0c9f6f1a6c13c4fb5832e066c2c582749eb3177c0b58f589f671a5c3054fb19e6e19d42f283f69f5f177c40f4fad8b8e2a8a7d5c57307253ea61c2841507ed3e062118f809f4f124423249df808e277a7ccc4151f313d06015819a81b33d0413a40d381b2005c06945718ae23e9620b86031e3f1c2437b8f371e3e19d27d1c5e103c6181a7cac4011f293e8621c8ee49f3f0edc7cb4f7780863dda78cc4231e313e761e680709f37105c38186029f33163477d4f978b020e4a7cac46907213e4e1ed8f9187d2181a7c7c47f07393e362f086069f1717942f18f8988e611f433a4f87899a046a7c0c581076e3e027c2c81510113e0e1d983929f030e4c2ce8809102a0e927bfc3c700e53df60b6821a9ecf010c23f8f669ef71a5438a4f79882a01242c683cd07313d7601d8f5c9eef0f0402c80709eeb1ca429c4f73814604cc08b4f71854603ac07780308f5302243d481d89edf101c36f86470bf13db600f80709ed705ac0ec4ec588763b127b4c57307313d9e1e683969ecb01640184f6389420eaa7adcf5b03b13d8642084f89ebf3cfc0374f5d8be63bb47a84f5b8fba20a23fdc7230ff622727acc1ff03b13d5e26588289eab05b40184f53827a00cc03f4f5188d20e527a7c84b0c353d360218059078201ca006ceab099a045c00687ec9e97133478dc0a302353c662ce83a49e2b0e9430d8ee39096206a76fc041039e01ba749c0a702493a461058ee49d03134c43f4d45886e0eaa537c43f012525d621c805f012923060e581d30545223e21c805f011d22361298f149113101476f45d587021752443c0531dc503a635680e890ff00cc4604877887e3c6a249c12f1e3110d621a849287230e041c8439587020e521c9c3810725122e352848a8d631a7c358448d8d4a1232391c6a10e451c86350872087470e0c1d143a587060e9243ac5af1d250986124826084cb09241324873865e3a42438c25314dd213e4038d44904710f47404807883625d23fbc8070fed1ef640387bc8ff721fc411428590fe0a123c9c7fb0f251f763fd87dc8f9b1fec3e647ab8ff61eaa40fc889103d1e264448788906f213c41b485f911e))) (q (q (ReplayFast.packedGroup 6 0x295416084b9093e09dc45d8a25015e0ac46a048a5843a0d7a3fdc04d132a08744ab807d1b5a0c741828a59136a1b044ae87f30ffe0d7a026c355043a37644ab88a500fa01ec12482a706b620043fe87e50f2e1fec62c8dad1b3e33cc0f2803502d601346d785db0816450c47790eb14b217dc89e8855136a1e1c4ae80b10ca23c4a875c2590db21a0c1928f13059e02c4875514386120c844da914314b13a3e25c80ce8ff70874153835b10021ee43f287fb025e3c4c33e868914aa282c25c849f117628946a0c0df01f51fee10e82a706b61ffc424880310d620043f28dd912ae01ec4778d41037e08cc4bc8a511d1e348c0f787fb03fe17ac3274e8f92ae0c2419089b514b20b4c34182610dce3c4c374803508163d4c753903a9a8323bc10e82a706b61ffc42488010fca0d546ec895700f624cc8908a510b9e29548ad914d03ca0c2419089b514b2350416986830816098478986e902d63d4c759901c9a83350404c8e8ea2b70f8c1f584510976114a8acc5cf059a2952013c027002a26540ce87cf047227528abc7970fc1291633e8a448f9f0ba43e751558d063c4a8a9c3210a12454603e814d11de0bac79147f1856619e417686c106ba1fc43735145936a1f8c52e4e558ffa225c8a2872112f2183c10a48df94a224041f183eb146e114c22488df1ca9453e33e8260a29b1fec6f7514b8d2e3c324cfc5cf14a11fee03d80991a451f3e17b89b5227a296219bc0c502910ad6499807d004e005403d914902e60674187911d03da26d410e8235049625e40d28337229624344cf834502be289406d80e50d4a22ec15a87cf0ff5452e88e89b5010a01f403d8cf719f60b44677514980fa01ec0f581ef046a0c3c1808365062a25e44ca89b511de069419b9149121a02140878ceea2930aa4124807d00f6267c0af8a2501b603943528a2311761ed405980f69faf19f47eb5147839e066a8a2c6150e9e1b1419e511980fa44628a1c6c112b945061a88738a27f1d1435e8722920308a4118822f12f227544808932948b29147eb4f699ed240ea89ec07d06163bd20edc7fd112e1c8208dcee11d56076c0eb83d70016046a79dcf3b01f144ee424887aa2733a9c0be50538cf2414a89bc351209d44d603e807b02c20fcc1f5899f0eee1dac29c513388ce0e52898c7070a2544be1f983e300fa05240a680cd0a1944b63628722a2570af434d818f04ed013e36285230e450136026804f050944a61a283769ad735ac1b05127858209d2892c2c10d223c32891c3f507c60af40c581ef1e1a1a6c34b8602a24307c4121511f8d3a0334493511d85fe220288dc7050c1144661a48ef2a22f01f40a451158e1e1822889c40b00fd44460b58ecaa21f15f47a2510d87861152849c34f21251fa601f87e8a217133416881390f8a41ba884c2c90545441e18a8378a20b396c04e8e76a207010413381d1032d44060b58ec2a1ef1bfc87b50ff8e1a19d287ec05f006143ee24b85a1054543e60ab80a71fd922364468128a0df177c83750878096421a87bc6f30ce914b621c805f111e0eac0a884870a5943d615f8270a1e7177c0b5861b0fba0762297c05f106214bc42583d70c3143c602c8072a1df014478c50ed87de00c2820d041089543ae3c587d703b93aa608480768027004c75450e98042164c1d648698c361f763ee8868a1cf10b41e290e580b20eb2871c5690b45438602989f6a1bf1f6c0ee413985a204e408d50dd84d6065a86dc1c902da065a86cc0a502060352864c5df2191187e2c585870ce914be21c88311056212c412852f0a5605442438095076207c42cd861ea093010c1cd4e738dca17644e44a7b883e0fe47ca890f20911fee15a81c485b701f427182db14f51b0e2068e72867f1b0c19f85270ff5435e0cd819902de09b433a50c38ab2430a42bc8570be5435620290d3806e0e4283cc40f20f14346216855f2109433e2b28454a133426403f50cd8e0a1812865c36b039a0912823c4d5207f105c8234101882e40fa07cc10104fe03e27ebc2ad0d6101860308fd6950b2a146fa50c98e3e18625e4c13b1be92b0622c846c950f0d1c8624a8586ae379a540cac1150202d40598bc895032a0454280b9150d431e02f843907554316162837694f729ec09450c3885e113a24ec49d04c9104e2098ac780860e72560ca81158202dc56350c18cf61ac285fc5050d2a1c42856c5331ccb0d4c39c4b3780920e72599d0ad166e16d45994c3983c64142466c25104ae233241ec83d00fd17e60658e648be317c41e985f8986b30e461a50bd880615f41dd8392996f1acc3c24c35996e026461a4c39812e027461c50bb8f9642e63d2807e81db03b40184e658d3a09da69bcd371cca026468e4d37813a025c69b50b781d600c2832c6bd20ca1ba4424889a8caf1e6432b50b58a3e122a044c051084a0222852c0971a4d2cc68528b30a1672acc55885ed156d42c62de8ae2a15f1e5c44550ad8b9e16e45fa50ab8b6e17342e88b4aa1531aac3548626a14f011406750a5a14a429c2e885c3168d429e8528b4d0b963062852c5cd0ba6171c5a250a39e7e01d2598cb3121462fbc2e48bf6a14717142e78bf096632cd459b85c1166142862ec841f0fd9427e394862a8a6305442438530a13b0564507509b826e133408b50999daa13e284bc80b1f29145e02883a48a23) (ReplayFast.packedGroup 6 0xfe420f86391f3e243c22547fb881e43423f1c4051d0d1f3e2aa84528f273bac86a467d88221142327c0411d6918b61a78212895b401403a449f8b3a175224dc42d075511363e487d68887030c01843eb871229aa1dec42d077a11421dfc7931e310d761c184cb08421fb21adc0471f1d0cce26584fe860b010c1df42e3a05e0e4a16ec4cb1ffd0b4e1c09016856b0ee478c427f87961034757421f80a6283c84990e0842f029c0914165870e018c7aa40ff9b1a054c6f940e38d821ba206ec6871e25013e03e804d9e1e3c8a013c69d01963fe2012c0c5222d005600a8956803b0ae48604015804e0b9c00a8a59004a1cf402689d50eea294452a801d113a21f42e7893322463f5c4ca401d80fa005452c802705ce3bd400e89b4809b005452c802705ce01f477a89b505d2265417588ef20ae22ec02782b1224624cc34b8355009a297419d80250e7a294411687830d6e0d8413a8801015e1ee407c404f80fa005452c802705ce3bd44da82eb22a623ba026c07d002a296401382e71dea26d4012873d0ed61d9c4ea8a5514a20cbc17481650566255c4ca8885224622dc499822d06c1009e00a8a59004a1cf407189d5004e013452e87e30ece26d452a80dd0566200443e86b10cfa013a026c01514b203fc02689b481ff255c07f89790d8a009439e80e313aa0cd401380dd0ffa225c390860f0f2e41ac00a8a5900f60c8452888ef0c22043c526890d03720d3c10d40ff8d8a009439e80e313aa0cd401380dd0ffa225c390861514a1009e00a8a59004a01f477a89b501fe009c52e876911bd009e07f80e313aa01f400a8a591dea26d419780250e7a01ec3628a51042e395401342179202294207fc0e313aa087407f802682cb005452c80250e7a0fd41f187670d8e295452882b30d6219dc33e867b0b9e26545058933057a09d4891847b0c0e3bc207fc7fd112e200443e807d002a296477a89b5065e009439e91510dfe158451b80ff14ba1d9c52a8a5105661ac433e867b0b9e26545058933057a11ec13a40ff804a1cf489685190a463d2448640e3802a296401287770ed628dc52e80e3226a059448685231be5038e00a8a59062e255a06ec32f002a2964012873d06ba0a9c027c995063a255a026d13d12ad009e03e801514b23bd44da80250e7a0cbc1ad80e305660ac452a804d1175007600a8a59004a1cf43bb876b226a28dc52e890d0676013a00ac0250e7a009c00a89d50ede2954528867901ba0074448887d0d620ae415b85cd117624cc03689f081bb1b640138025002a27543b887e3136a0b9c17882f3132a44bc477401d804e009400a89d50ede295433c8771146e1f8c4da86c10e7a01f437484e509e623bc4ab83150299005601387e3136a1b04012873d05da0cbc06e8a37002a22ec158835d20a620043ff80ff14a9005606e80270fc626d419782ed002a414c52a4015946e1b641f983e3002a00741f584b9095a1304528839d141614341d589f1089a13bc2218e75076e39fa07fc7b910923a8c505849f144a037c07f40dd804e1f8c4da82ed004a1cf43b6827f01c62954400867910fa1ac2026ca51146e0f8c1f584c113e211342218dee804f009c4ea80dd12f2085c17382ed0099085e01386d9004a1e0406e897914ba009c4ea83350d7a009439e807b0ab609fc7a4890d01c61ff444b8721227e183c2948215144a087424d84a514163eec52a40e3804a156c7a4890d04fe1cf419940dd94ba009c4ea80dd043e085c13f80e320b909fe15982b114aa12fc45d421f843e255a10bc025004e1b643bf8a3713aa297435e873d042e09fc15888bb097212b45058a251d4642d477e888a842f009c4ea8225042d087e17382f72246265210bc025004e1b643bf8a3714ba275419a86bd0e7a085c50582b506b63a6c10f42b594ba009c4ea83350d7a009439e87fd0ffe225c424913f1d46148c10fc2e705da243416e89b4842f28dc52e89d5066a009439e849f144a147c1b088990e45037649982b511de009c4ea821f055e297419a86d9004a1cf406e82e7042d0ad601389d5043e0abc52e8335004a1cf417c821786b6038e3fe88971236294206ec3f307c601f40a681490ac23c0a013c6d907ea0f8c5288603004e0b4c48088c4804f0ad44ab402587ea005400e83eb004a01ec01380e3042e296406e8a5d0e8a1cfc3a189d514aa28dc4b182c3059a12fc25d84b1094a25e44ca892f117627c450580d5144a0eac32e80b704c6293431686171e2d037601380e301ba0b0c1a3837b004e038c06e82d38472255a06ec027042e29644ea875b14a1013688c89b4804f01ec6858027012e37aa013c02712ae01340f08df8804f255c02681e1043a01f4013818b12660b4c4da913d223a3bcc17182dd14b22754144832d0cb6243417c82af04ea23bc05780c5117603746b542d39bb20b4403e8d9c809b255c02682e705a627543e78995224624cc8ac8a5085a7255c0268dd900fa0b4c4da82d11b3901364ab804d13aa08e4499830503ca4522182d14d22b6267c52a42d386022202026c04d065e0cd48a2404d843a37644ab807b009a265416988ef0636348c71b81ef224600d40b585eb126605f415787c706b63b844018f59013221ac3278a5085a71fec02689951bb2255c45288010ffe1ee44248df9063a0c1452c89b505a641a4505869d20a6)) (q (ReplayFast.packedGroup 6 0x31f487081f1141e0d3c125824d080a00dc0aa8e9b1d6b3184753cccb03ad3a8e202803721763b0274dc053185601ec123812d027a30ec053803f189241cc151802f035a08340cd8cd49cff00fc73f4e8783be319a73fc3cf212539561d98eb09c6f04fc6364daf814e0504022826b01ad36b61ef83f10c15367e03d88df028643e26cec01b005e065a133c267033135ae053812a9a471a6c7864cd98cb619ac2ca4cd5992e318464e8c5a99731ab407882a2995b0c8c08f832a993b093412480370b0232b41df41df83be00446174c89884e3d0a512c3bb0ffd077e0ef83db07d2182421e84330c1a325c51286f70e061ccc6448cd519b218dc65c4c898c72322464e8cb98e3e2eda512ca2518f9077e0ef8cb899e743141224cd18b3a18dc38f8c1e999f014c03d88c100d642da665c7db2171077e0298ee503e2023c1a781df0c1a289420b824b049a101401b838118c2325c2ef83bf083e0eec31c8f5b1dc22d942648cbd90e2222265dc6930b29077e0ef8cbb086631f265dc1df197331f4658c3cf0cf9077e0298cb1144a0eec20b870f1226182462d83e9039e023c7728245069e07c4101836f06d6077a512c3bb144a244c62d81091fed244e1268249122532c63068c96995b1f5c3e4817c944b320c5128c3a9957040c78e41df848e092c126841f193a3184615863d0bbe077c15187d510c2187438f8c89087a40aa654c26b03310b8e01e82e2890300d42404ca3880e3d723f8c7570fe131de21390c898b3134c7e64c5587fa4282626c3c720bd312e01e8f808273133409c4b33a1562cca624c03f04d1310e15d9066988300ec7a843bd881a0ef2535c3452189297601f90d894170ab48a749b58082436a28bc4250a2d25e619d912c9267100c8124869867641aa410c4091ea51fe60998f4a80f3100c03c83928f170c4488f45f9857e17e2275c69720b10bf634686b880230bf427581e50021175e1f4860880230bf4008809919061c3c3fc860920a20fa42eb8c9712f2068433e83c5193a318463b86370b3a1e2a3fcc411082e33423e7c5df03b91e2e215824b049a07fc43481de8f13105c88a42fd85fa13aa06cc0d9033113ae04b8c6685fb0bf40f184ea877f177c4da42fd92661f3c01b84050702093c1268789082e026427581cf077e318417e8c970bbe26d43eb87db0f161e94025807f027630ec4108c7685fb092c1268249187208fc12286d903e20d540eb87f905f913ae63084eb1416316a1dfc037080a0e04127824d00a21e1c4048a5d077e325a52ecf8d0ae629661db8392877f00dc1c0824f049a0efa51bc3b71e3127c602c83c50c9d26563d285df21bd1e260088789013226523c4c011006e10141c0824f049a01441db80990f0e1e2466887c71012205c2088a0b07263c6465485731f46325a4dac24b049a0772499c037049a09246568097196224cc0f184eb13e2328a499ccad012e32c40088cbd0f9e315426d807d082e00dc202824b049a28dc65d8f47192e177c0ff81df0fae3bac4da83b3126529560a18fd4936b00dc20283930ae6160465189630b26439c4da4a37882e0e04127824d00a21e2c3eb8a370ae6295251bc24b049a181c7c685d7146e325a52ac381049e0934028878710120e4c1d983b51bde29362af8454936b02646f74995999e294466848fd885a0f1422847cf92ae026400880370702093c1268c7d190610444ca8c7700a21e2c3e088fd191210bc3e749958132294463e4957826a31b2499c09918fa10b433e421986860862480c70f100523be31a861a89d700dc1c0824f049609343e38ee10f0e020c0eb4011812e0044275880f0f6624cc1c08037049e0934404878700a2312402588110f96026462583c5085a255c33e89010b063132410cc7d078a2082008c01109d620247558a13070200dc127824d0f0e012c028809910420f3c4ca4821807e31f46278c7700fa029c1c3842d21d200c2275c037080a25e404b84eb149a20842be8c8f0ae616042088c6718b619f40f18f90904300fc1c9810900e20edc02c8c7689d713ac09e8c3a89d7025c4bc8011192e10ac01b84050702093c12688ef14aa1e1c3c5878910aa205c2758c4d10420e4c78c8581189226d402c895690430ecc1db867d085a3122275c3810bb215f43178821072a13ac2f74a55806e10140258051189210b41e289570cfa31342c1807f1d4e2402477c037080a23bc3d987a31ea5294621683c50cf9267e01b8c3b189e04f44cf8fcf11dd29361e78978877f01441db83be946f07fc0ef493388d224ca008c979079e0042512c037027a3e5477c88ee92af310c3278c40802325e404b8eb1002228dc5128957191d28de0288a258862115461d8c77007e417a008c037080a04f447780110f66012c4078f510afa160465c864f1955284e09b899e941700dc126824913e316040be49d58d36163a4dac3c71891267e127824b1f0d265604c83c7199525e604c8c7c927324e431349638082451a4abc40b0706093c12680370afa0edc80a44c78ad2131a499c24f049200cc09e80c092370f1c783490d808a4372480c24d049200d40be4011849e09341c088ef0f660042477c24f049211a406048df8286284a462c0330276444a45dc3c11df522961e5905a913b103c2af908e9133105c387880302c621ae26a900a9007136c0a285148fff) (ReplayFast.packedGroup 6 0x1641d743d98dbe176420283810a92132c16e83d910aa0e3c87d51158c823b6a87dc5d90c6217ba87cc5d90c5e17ba875c6410dc217c286fc5f307aa112a86ec3e707be114285bcf4b216e40ea7ddc5831f763b3a2fac6310be932a60f08ca8a1b7016432750d98d4e1aa43c150d1886e1e143c086b70e5601841d590fb0759432609d900089cf176441e84e718a913b64088809102615043f687a70bee13b403f50bb8bb218cc2f94e73827e39ca85cc2d1026a046c84050b7837e448285ac3e507ba114a641c0370a1a144c233812d190542ae26d81450a25415e01f821e911f09ac4474fe18286136c7f04f1d82863c727a4c6331e913efe03f85731f7d40be097902f21013bd609a8df49ca317643178eda9b03415c77a8de094b3101401b857d14b135266c0902f1a913686728902f1b4142861a0830310e1421e09e8f078dbe2722764c16b1d913bd682b8e190c8a15f463f9087078e0e34783837d1dea2e92783cc7f1e0d421e82b85dd1c1200dc2be8645076e01e42ed8dcea0df0e2c0b780308bbb415c70c44d18bba13443f6506b837216a2833c4db0255415e1dd9056a0bf1a4c2cb5025883e409282ec2bb0545416e2c082e2a0b33bac7c75057813a379c01b8dc72097176c169c64305a518b602f8439075a3e840dc862ca05f109c3e0502d85a241ba815c053011940962ec861aa02f07d480ac5df02d63d6a805c5df0fdd207e40f8860a01310748254fff8ed63b9a28ec51d08953fe601382750d2e14427f7c34306e9034e8a580d29fd30d0c1094eed88060e4c77685f69fcb02940184fd986ae38727e7c5610a253f361a387388beb17642fa45578aae143277cc29d052e05b477c4ed19da23d2a7ddc8110a8217c27d8c59d1b9902a605480309f3f094412a819c9f2312f425b850c84e3062c15e831b04e11dfe2ce877e9f0f1ca47c34f8f807a3e5a7c3c55b0f053e0e12882550cc219cc2c7819c9f0307440e482a29ebb10f47724f5581ca0a8a7a9c8151e313d468718bf29e97176c7b54f498bb201e2781c3490425056e020805302b63d2277fc04100a63bfc79c477f8bbe3c0a29bc5370efd3d2677f82a2841f083c4ba4cab887232aa111c5410bb6088c75c41df887a05640ef812a84471f6c3e5903b04463daa7a1c855104e18627a0c00b01810a0621e805305013c8e01f8109014e05040684f1d89b6145278bc7f30f1d3c2638f8be0911f029c0a090a68c5b223c3168fa09e0f01044434f0383ea186a77cc163023a00c277ac887008207aa6cfc4db1b3d3b0626d8fee9d6b04ec6ac4ea780f6014c02089d0935b0f9c1ed8515095e144a249c493135a04f46ca4e9b832a3fa20ccc1991e160912743c0171e8139fe1288255033d39562c08dba9c6f04fc70a4d6b829e35ac0a64cd5880a00dc09b8cd51c573b5403f4df180b640aa66ac4cd026e13f2667c3df07e2182265ec05d10cd32ae35586ad00be0ec264ecc9d027e04f46a94c9d9be204ec6ad4c979e1237da641c07f100a0e424cac405006e04d4168899500fd31f661580768f7f3e543df8f7298db0794387860498cf3e54402882098c3151c2a68e2a98b7370c6eb8c4f8b0230ee0b582e2820f30ac7d082070406223c21c838700a601ec01f8cab1e3a27440839009197230be35583b098573e84103888f0872183402981d3185601ac1d683ab0cd203c474f4c2b83a63e841038203111e10e41c3860d00a601ec4e8888719720ec43558593199d1e260f2878896bb326464d9004950736f46e88e23142705ac7f2499f882e3ec24abc4170c060fc4286491398ca318c80245d787b6175a41ec41f0c72112a3e0c4d30fd90efe26585df1ffd099e0e6826684f73fdc085824c849f042478e81d3049b10f4029902c848f095c129812881ef023c0aa88668023004407b8c2e83af21c409440f781ee09ec20b87c1077e087441e8c6103d200dc2028381049a092c127891300fe04b41238c6d1856255c09d8053141e43840208c4f187607c41a7909309b6029c0eb83b302523b8465e483d907a1f02489c7a50f3a1f6c3c3908703ad1f063e083bf98c203dc63381e30c1a316c64e8c9684f70efc64190e103e220f471b827a907b03dc0f38cd518b6395448943bf877e1f0604e8c7c877f03dc127824d080a00dc1c08c6703ca320c71b807f0f4a1e743ed878700963a4464b83bf18c1195621e828182b2023a07bc01101ee30ba0efc01f011d03de07b824f0496101401b8e87013a31f4507815103be313c4ab883c83bf3a1c04e8c7d21c207c407b81df04f631b4096813b1faa30ea0efc0f703be319c04e8c7d190638dc87081f104f503de3e0870f082e13942f58e87013a31f40298a0f21c207c45098c4f01ee09ee4cf8c6081ef0d3c61582e7050209ec32a8653048e09341248405025a04bc61d803f21260ecc7648c5b04d60cac4da8b5d0dda22443dc80f715060b147ec483d907a0452509c14509b6157c289499f8496093420280371d4d1f061238405006e39fc2b98e87013a30ac63e8c8300a6283c8708e9b189e267c509803f0f82424c7758f829d37027463e90e103e2283c1a7824b049a101401b81551d6a014c615807b048e0924096813d1876029c01f8c4920e60a8c4a4820d04d6335273fc2471d0e02746158c7d1906014c50790e11d3639fc4cf4e9b813a)))) (q (q (q (ReplayFast.packedGroup 6 0x3eac4f8844103c201e42078e0f17920f3c02b8eaf0b523ab47164fab80f23742624c079080a00dc7dd8dd120963e3c2c0881110261f2c3ed87a700fe04b464a8c911f5638840d08c671abe029c6248dd51eb240ec7df8e2d037e040c2738243047e0d94180821720e740d40944fab9f1e202440a840f0ff60f3c7078eaf1f55412e03c8dc09fbb0c6c06a4fbf807e05ac81d8ecb037e0964037801f019d3eee03c8d0685a70b4c1c94faba1de38b27bec05118952f268b38e18839b2f246af41c7839a071c1514f499bea04fc7104199839e066224dc059078a126a789d00500ed3bb67708f6a958709745614e2ba0e606dc1514df9827633ea6e8c0991c31354e03c8d5e949b0f3c5264c97885a4212636cdf90a9637ca5e9c16b1329237e09f8cfa8f5b101401b86bf827e38ac3718a2e8be3105c76088df069631b416f88710bca180a2aec1e52199097e1f885148417258c7c68f7c8343388409b8d98810f040c7af40838e1e105c3054079841601e401b84050882448435f4079806e10142be839310261e9c03f88110a8244bc105807901063274043813b1ac210c40d0825e810f082c03c8037080a15f41c988130f4e01fc0418c9d081e44bc2ae8df68107082c03c857d006e44bc20283931022150440987a700fe17c41ea8037080a15f41c988130f4e01fc897820b00f2021c64e840f010604ec2ae8d60810701e401b84050afa0e4c40987a700fe021c6a98db501063722043c5eb071a0df401b84050afa0e4c40987a700fe202440a88110f9601e40578087027e2f4c28b8c971b7a07bc3d68dd0992f00dc202857d0726204c3d3807f00f2082c89780af010e04d4096840f0aba325a3d6c7ad2075325e7ea8d9a97a700dc105857d080a0e4c40887cb10261e9c03f85eb071a0df401f8079225e02bc043813f17a6382c0e18e1097a743c41e2842d037e2de411c8bd308a20bd4207817f1b79021e6da80871b9117c667d8d09027e10c468181a121d6342a2aec3cf1d5d0f560e78ea885a73d4c404420b806e3bb4306855d1dda014c3068079080a00dc2be912f217a190c169881110263bac1ea85db0a821e9c417820b0be201fc2258ee50db204b464b854507b60f9c2894eed80f2101401b916b1bde15f41c988130f4e01fc09684ed1e663f5471b4edb807e01cc7ee80769da345a411f824506860dc48624eb5813234226ecc3470c55374e632824d1ba532a609481250696059a3d7c09919f513b675a8dee89cf08148b1407989da01e47f8860d006e139c1e7855c89cf13b40f08079039e01048b48ff71fe2101401b84412096139a276c079080a00dc27686be8f5b16e45d246bf8c1a15f41c988110fb61574870912f22b515768978e1a89db01e4029860d080a00dc2be83931e9220444098eeb1b8615043ed87a7105e190c8a6807f1f76437c77286d90a8a13cc1ed83e71906388a088c455097e01da04fc1e1080a00dc1c68fab195204b47df407980f207840e7804122d217ac2028037071a027c04c857d0726204440985410f4e01fc0968fab0222432c122836506de097c63383cf0c9e115479f855f190d097e6a78d630bb64452088cdcf0bb63b6c320824506de387204fc07903c2073c20280370afa0e4c408854119ee176c76d8641048a0dbc6854079822242dc22082e7080a00dc10e857d0726204c3d3807f00f213b4897809f18ce020c6eb8dd1038710c48ac40b1879e1142041c39310120e04041409f810e353a041ced102d6020c76580b10f0d01e601b84050afa0e4c40887db19ea027c67b81c30f5a176c0b58c6710923bb403c8ecb20f6190412f80e283f705047494111815e42dc22082e7080a00dc10e857d0726204c3d3807f038613b404383cf223e115432085651bb1021e1c988110fb61f2c40483811da2176c0b5903b010e07ec77687ed1d9641ec35f82a90d063c4c088915689db00dc202857d07260e046d8912f0bb6370c03c84310c8237140d08dbd09da10942148db91b7e0f142ae8454838715f41c988110f9633d404f8cf70f5e176c0b5903b0fca3bb476581c322a9455e8ab895ca2db0d9479f50b7880a00dc2be8393102215043e587db22d636ec6e790b70bb60dbc76d86411c3945ae01b8099209633da87cc36f0489139e029860d0702373c6328dd70afa18bc85e841f0bb220444048eeb0a821fb441790f909ce132436c8dd1020a3e4408583db10cd45a61288255032d3aa61e78ea8a1e30f148785167879e193a8b2c3cf218545868b08cf6a2c7082415151618132373a8afc09919e945761bb82428417082c6eb423b86d608ea8adc20b229a370a8acc40f22a7157c2295151993a01fa406cc9d1019453e00b801b1fd945360f8820b1e96375a8a4cc671b79451e2ac8454a087237c76090431e394176128905c89ef156c27b4fab808a09ac654890d005605bc42980d69ca73bac7d54da19ca617646d042678ae6099a8a2c16b1b9d450e0948162a27f202c7d5513d86de0902515cf4b1456394289ac44d207544be2ec857d0c5e01e2864c3bf027e42026a4c809102643246a4512d8fa6284a891c59d204944861e78ff0a23f17ac1c6837d0afa2fba133c1e104cd44762a5844a900b101441088051881446621487ec87b3109c1ec45f58dbe17d288bc2cd033908f60f0823ca1f7008400c8070875f) (ReplayFast.packedGroup 6 0x22c0fc807f025a2d6443881270f1922261f3808b0255203603d8163011e0f944e882a318be319464d8c5317a631c23e7cb7d1506319c3e74525882e10141fb85fd19050b3e2028037193a2df403f87a50f421f6c7758a831f2a1f3a0eec81110261f6c3d3807f134e1f3c6a640d380a63b9421e83e707ca0f6c04680bb113a01e42028037070218340698ff70082073c75381dd2062042c25b84bd1abe319c03d8dd5192a38b47138e210bbe40bc2878d991df23ce20eec0d3039e078c11f414594564012069cfa1113a01e420280370c1a07740df80d3028a096a0ebc70f1359034e7d080bb03ba01b40e581d3037e075c01f8053011a0544772843d113a101401b860d18b6096c244810d01a607941208f930bae0d1418c88b302c603ac067423b83ca44f2069c3e7080a00dc11d84e508f607e403f812d01a626b211dc10d080a00dc0a6804d1f7201fc050879d03f23aac84d41dda062075e0298ee5087a0f9c0468fa1113a01e430681d7037e074c0e582cf099e07720ebcfa10176183444e80531dca106421e8525011a203414682890216058c037801703ae079411d41d787ce101401b81d700fe1e8477583931caa222427281f883af0f9c09681d716b12036406823e96fb45246a64a2b987e319c643480d9f4202ec306889d00a63b9420c843d0a4a10140f2880d052e28ac6e78d591b7639546f7825d222128ae0f283e7080a00dc44484e503f201fc5ac870322b922262028037193a01fc3d081f91dd6319c7c78d4c901b183444e80bb1f42014c7728419087a14940f2808d080a00dc1c0880d18fe373c6408e1b1b7637bc79c85df1a923e3a406c1e500a63b9421e808d1f4222743068a2b02ae0554406888896b304b44d68c9c91130fa41f383db080a00dc121860306ee1c0c4448c9d048e01fc1b881f918ce30fa406c1e5080a00dc2b9880d0726090c40983770f4e15848a84a2b83ca0fa41ed81491456090c5ac834501ca058a5acc405006e090c301834506ee1c0c3ba877702c60134078807f201a1312515c405006e15cc3008393135a204c0269000901b0f9c1ed8405006e15cc3008393190620323c6c78d134f04bc09d8d8c91130fa41ed8405006e04b40a7807f0e061e8472986028a4b01e420283811baa38646e08e2d1c1e389c2ef8f8f0c7216744088809109620543f686190a4a3f020a2cdc10b0238b40a28e0e90bf41643d047ff8d563caa3e7cd611426353a2bdce1b1b76373c0e6d12d1f1d02ee05d820704063fc444e840500a618343f4857b0f9e07340df823316fa18e462d41cd83e201dc1c681cd200a1aac32c86650d4e165482a47cf880a1e3c03b81bf04b51e3e6408c7f200915ee306889d00f23fc405d8207040615ec0df8c2b03b915ee03b849f992a324480241458c72127a05dcfa10c1a05140e581d3037e02ec02987e91dca10f41f3808d1fe2227416784cf880a00dc62d8489099e3534268c6390749133e202803718ce04bc0fc807e891318e41d28c5f18ba3ce46c343a58b020b8c2ea816b1f610b3e202825b9b9e36ec72a8c3a83fb1c3c85541458176014c3f48ee5087a0f9c1ed8fa11fe2227420280370c1a05146ac8d611aae35346ae87ff0a8a151c2a58d5b04b6358a0a2c0bb00a601cc00b80770fd23b9421e83e707b63e847f8889d080a00dc3068c67028a07e403f812f02760e941678df71c4607f46cd43a59b7a361c6da81fd8e1e07f440142cf880a3e3c775882f107a0b3c0f2823e859f15142028c6d193a096e3818c8283fb12cc85541f98f4a1e844258eeb07260e4423385811b6236e46de8dbf1b8640fc31c859d18ee37120a2cc67080a00dc1c08dcf1c3636ec70a8e171caa177c0b58f8f1d9640bc408825d1b261f6c6f78145201e1f3a05dcfa11fe2227403c860d017606fc0eec4051b8238b470781dd0012312a0eed05b1b8102ee7f880530fd2227403c860d00ee01cc07a810b002e0064772843d07ce0f6c20c808d1f42357c1c6837d192a370405d8581178107362028037070230f44898b5d18fe31742ef816b083e3dac7ad8c670fb63b842648c850f4a105c444807f0e1e04ec63740bb98ce101401b8381192237547078dc11c5a324c6478e271c42177c0b581fd03f240bc6cc8f39037a166c05d812d039a04a416781dd0fae3b8477588890722269c18580b916b102ee2028037070201fc3ce87a1102a13443f687b11dd60e8c1d284cf07260e4424480070d0a15ec05d885f04b61e3a44ec3b31e924384103820303e210cc33e8ff100a6183444e87e9145632ac63e8f2b21cd28ae1db8ca31af635f46b68a2b1acd328e6e68e0f1c1638442ef857d0c5e328a7a4cfab040e080c1db83bb0766014c3068f491c113eae1db83bb1f4238224e2c5d90c5e27127a4ccab087231f41d68f2b8cd2401237dc6fb21fd3bd66c8812f1aad3ab63318f2a9aa7136c0a44bf78b02201259acacd159616d456748df91be340a08ccb3317ee2fcc2de8b34813f01e42028037013e3eec6a983cf023201fc3ce87a1102a3bac1c98f8f0ae6370402081cf13e2459c75480771c1e00840858517033a09d42cd869120a9046609681cd1e923f546244115822a046400583d703b9354e7d58fba9237016448d4c499dea36625e4cacd0b8a2a5a04fc07918923eec0e7809f1792354c6338e209793)) (q (ReplayFast.packedGroup 6 0x77480441d7801e096c03581d707fe37f20ebc00f00d6014c3f4824f206206fc1038dcb1c02177c2ce83b3070637f431c851d1b6e18e42ce8423006a43cc3e6807f03e204b47018d8f1dca04dc09a8dff03ae37b2103c1cb03a600fc029807b014e3ce407b808d07ca0f9c444820700623a4c0b881410cd60b7a10fc7c51e35022e1e7821e801f022c0bd8433001e01ac1e7867d1c05055e1dc859d0c720f340398ea517e5022e0ab83ff011642340218053083e0b3c772808d087a05446ab8e0d1d020e946c8441f82ae022c846804300a618341678ee507b618e41dc859d079a3d441cc41d98bbe1e943ce87db102a07620abc05301160b3c04681511dca10f40218d591c2e0f3477b90771c2a055c2048e811b250b3e0298203040e055602183cd0fa5022e0358db7001e1e3c0aa8fa103e210e420f806b0ad6014c1ff86391aaa380c6e585df1ed61f6c3ea87a510c2208403f861b1bfe04ec097859b1bda363c04583ac82ab1e3c035856b001e1f3c6fd863900a602340a88ee5087a0ffc0358383077216746aa8e031c023a046c7815702aa2304167851d0bbe372a167c82100fe37fc09d82cf1bd9147620f87a50f3a1e7c42587ed105a147430c47cf83e237ec31c841f0b3a43cc6e5478f80d637f20bbc5c502ed15ee2e185d12075003e2bd800f02f7010c1e5821e801f15ec007817b1b750e960ab83cd20ed07660ec80091e3105ee1fe908d00861764029817b1dca023421e8db90086014c1c18d4d1b7e00cc81783cd200e361a0bdc05303e2080c10387ef1b7218bc2ec859d204a218443187d510323c6400481d91b61003e2bd85d900a618343e781bf03a6072c6158ea50c5e15fc00783fd0be6215442c885d1dc220543e487a7074a023479c803500fe05ec77a800905690e960f882331ed60e946e6400f8afe18bc306857b0f9e074c12681cb037e1764029878f011a3ce401a840b0be6215442c87c9207605ec0078da08f1f07c43c747ef87661f4e80280708f9f010c02983cd00e51e3e2bf862f0bb2102c2f988551dc23dac6e7457b80d617ac1be857b03a630ac12687cf1bfa43841198db70c5e15fc5d2457b80d61e3c6fe857b1b6e3e840f883fd0bb201ac2bf90bb10aa3b847b58dca8af701ac3c78dfd0c660ff43e7843d1b2e07c46db857f217621547708827224615ea3e7c3fd074642ec28dc57f1b6d0e8e1fe841f10aa150440a88311c0237ec1c183b918aa20f42ce851b07451e3e8708203040e0f3c789478d929205d44ac45fd8afe27122d4c25d02f915ee71c8a131c9115ae01a80331ac9149609d825d227201fa268c3b30fd1133e1dd83b71d05131621e8df0893f0e2c1ee83ef0c1232ec3034489808245a21d2c6391f850e56775839483fb3fc47fb84b703c6073c20b83e71f2240fc38781fd19e50b3e20b870f2156226404584b300ed07f60298207011a0d1412140a5825e36aa035c06b00a6459c44e807903fa183403590e103e2029212dc3cf20ad07f60358433196107e6324911c83bb0efc41540d3907e04d409f8d4a80d707747fb806b01a6081c101889d00f2127a0eec06b01a607c444e80790c1a02920a2c147139902962028dc10b52029205dcc91192a0a8a052cdd51b82284c716408b8e1e105c40184af03f901ae0698207040607c405d889d080a00dc1c680530c1a01ec0a281bf039e074c615806b00da08cc11b825b18b60e94052808b03f20774267808f091232e408682cf0ace134436c89ed098a119c1c888110fb62a0c6308cd489a3181466c82fd05ca131419380cd06450b3e382855d19b21cec3c084bb0ef9077620285fc814b22742028519049a374c6278c5e8117077401b840504b6316c1d2838d00a601ec04582cf099e023c244810d029a20340528fb8899f0f947c985d70d261654332856b1fca0a8a1d2c4d118b90b3e20b8053011611ec7f08a5d10190776691914b0c09022e202825b18b600dc045808f02a212242678639074a132443f8d4c828b034c1038203113a07747fb804103c645a4167903102890b3e0ee81e3008245a47fb80d3040e080c167843d09aa154c4fd9004859f07740f1804122d23fdc0698207040607c405d8405070218341e387ff0f1e12f4255900516ba244c4278c7b191a18e42ce85df17362e5428d87ee83bb034c0f8889d080a00dc029860d0a4a10f4047815903ba0b3c81887cf0926332a167c89d080a105c26a870f0aa6320a0eec52500a610f4047815901a607c444e8405006e183481882cf0292077420b84d50722119c7fa452581a607c405d889d080a1834818857b0a4a07e42fecb7d0b521f3a0fcc3c703ca2274306870f199e105c2728405006e07e4641807f095e3b722d4c7d31f1d15c60f290f88a4b1834202889d01a607c42bd9031040e080c05d803700a601ec16784170116023c1e385a90a4a15c41f884db03ba0e4c2b986068ae30f1c167841709ca101401b81f900fe04b42fe850f0ae209122fec405006e119c25b839100de453c0ee4571895e12f42b0851500de44a44388017051a450a292c1f1059e101401b852507e2136c0b1828d052a0a840828f5f003207741c985730ae114961e3841709ca101401b81f900fe04b42fe85250a1e006c25b806e8bfb105c25784bd0a2a01bc2fe8f34811707c416784e5080a15ec01b83e70872) (ReplayFast.packedGroup 6 0x138c77981210cb609d4064816504a2198c0e386d30cd61b4422181af037a0f9431585a281b30afc1a082df1d5a196c13a825106e6198c0e386d30cd621c42218881046a06dc06c81af070a0f74545c6090b1d14a66a4891689c70afc1a082df1de6196c27182748a43321c09f8c7089c73a4c1f383ed07be138a101c2030a422b542948ada8a43148c2908ad684072a34545851f1525023602e820301190b8636582e09a93196c16f4d219a4202748524d219cb2026468a4aad955e2adc2778aac99e712ac1d684988e370afc13a869b12c5110e0b6871a835f032422141ab835e06aa665c4cb0a8e332a66ac3cf1bdd332e09e83ff00660ed4234907c998f10141c94cbb8afa201265cc43f00a6024403880730fde03948844cb19bde32c400780991a4132c66f7807907720eec73646eb83161baa0d5c1ab00611b3636687329947160c0fe43bf870210041df4c9b806e04fc7fe4c6d876a01e2611c07b087e3b320bfc99b06a605840b386cf01d604a20bcc50906321c5a002c17f000a05e25cbc3cf219d1ea62ef87a896270e3428d4b058cb619ac2cb4b0396222c0c30a8b12960316e45a34aff83fe2c1457f861116012e4e5c98b97168a16bc5a44b978b9216f460a4b938b9e16d42e08b428a37146c6e085811c0503fe07f8cfa8a3715f428d44e39de60b7c05384e318d92bf61e490c290bf217c801486b88f221aa4aec07700e6015c802420d841a3ce2377c6c10dce42bc4ae46eb857a452a328c6eb0ca21bba1b1c34502cd0d7e19c8f0484fb0d8c13e835e95eb1d3c6094af395e62e4c57a852917452bce5cb8af30a3e2bf25cbc5210a462e5a4e2c9cd184627145f04c9580b20f040218f7700e6128426383ae9927010c1e0805900e92e561fc8b94939b1c744e641fd880a07f212ac255203500061db8000893f0e1424f4c8f87f6402263fc1e121951fc619787f098fb0e0c7d7488784aa221a63dc0a720250996344826485ab0cec16a417b827205ea2b5c0370ad531de09c908c874b0ffc1d24c4188023102637c5a918fd31b603e8fec8a5f109c2974c659f3e435a62fc415207931760018fea98b71b341fb4c55876e027a61dc4a70a8530ae1e387e891df176421388ee985310ec84f4841917641241ed8f62801b176c42288410fb600340428f4a984f0c141e084371ec63dda5f1c5d920523aea5efc1c10802313a5e9c3e90c052f064048b9b902a28da311c0470c452e561da90d296fb010c7ce4b5d802e3db25acc13d1dae20825a8cb511cfa192c72d4b518c8a190472f4b2da1de3b8c317859d0bb2108c30d4b1b86a21cd2541c017003e01ca515c9c51846284e4e28a12939b28ac61189c5139928ae3a3874f0e822f8a509c75b185127163b0874b138927363a3873f17bd27163ab8c26935b1d1c3a78b6c934f2dac5da8745176d07f601b81fd00fd188e1e4847f1e490e8e31181b90745244e3818fce916735ac83a489d80b20eb42638072911305447b948678caa05640ef805d1e06024a431c1590a7d215e38290508adf06d42b785a684cb0aac05b8264907f1634452480d901a20fc5eb874f182120fe3a6876517c920363b0875f0e8e2f6a073c04504d6067a072c0e501ce023a3ffcb1b04422d423f7cee5069e023a16ac6c505a902a6020819b057a3e0479f80a88fab105c38190508fa7158489844538866114a3e7c3c121b51f1640a85168f1f0974596425580f6095412b838721f918362f08417209917d60078d80827301ec09c45a9813a16a404c8c308b53003c6344593876a027a2c8c16b007216a2123c291052a094c12b8123206a091a244c1e3039e12222b6c4171e8d155e12a8257070e3d920efc4df03bd04e60298106801700dc202807f132a1e740058eab02710e9620484051ce90e8e2b685a4872b1a6c33a42cf8ae63d12000d12f1ca200047a9885484f73a9487185930335099e1f38514849f0afc7fc424d82b202520fec3950f4107762b08703082e255c7ba860283af13542ab41579aa6144207bc4df02b20492035c4070be9003e0078ff1079a075c0078ffb059e003c7f883cd01ee003c7f8806b078e37ea07bc00f1fe20f3407b40839f7a020a07bc06b18e60e0c007806b01ee055c13d8e0082af01ac701806b1b96055c1ff800f1fe20ecc7fb80530216041431c886703fa07746ff40f782ae0ffc007806b00a618cc07b8e011b9610f432a824d049e365c6c78d5503e204bc01990b91e8a099c6f640f7801e073c818806b02ae372c28c86330bb20e0c1cf83ff001e3fc41d98ff700a63554019902f1b1e042c25e80f70b3a0e8c1ed851d1e02208403f86d91bfe42ac5ac4157801e3fc41e6800f00d6014c8b38dfc801f18340078c9b001e32ac63d8591074a014c0078cab0c1a010c0ab4591801e0e94640800f0cca196421983cb114a19f42c843a5801e0b3e0358c74840f1674879400f80d6014c306807b001e081c0838cc6840f014c1678207001e18346e1800f0c1a3584306800f059e00d40218053074a0f3477b807300e2388c0df81d3020a208443387a507b61f2c7b4441f8bb615fc321885708950e96007860d1bad0b3e00781d78c1a01ac702400f80d6014c03d800f18e6041e1c2804313a1003e007810700d6014c0eb87e9079a37ea12dc1352005075e007805303ae081e1e687e883bb))) (q (q (ReplayFast.packedGroup 6 0x2a40b6c1c902d902a600a8311062614442fc80cb061e11c425b80a907e60fb426d80ad035e14a2054c01506220c4c28880cb096e11c423b84a1004a17e4127830f05fe094428983db07c60f7420785390dc204a4093802b068a059c4b180a91b0231d2370c015061e02b429485d187ba0f8c0d7c04100ca3f220b8c26b02e206ba2d2c2770a5301041f8c01300e50e762088a1e818b124c062433787ba0fbc30542f3813a026467c42d7882a0e72127c01506260c3c302401995c22b442778ad8802b0afc00c8015052e0dca04dc33905ad009e17980e2802b0afc1f8824f01361b8419b8019004e0afc0ea806900ca01b40c78183042e00542e388f911ee00c200ac8f1002a00c210bc8e311ca00c2013c09b066e1b8412788f30536234401382bf042e1a6c2948d22842f2cc410b8025003212f43bd83788a530094128818f032224242b48a930b4912ae30a833c87e31a4429443e78cf61a0457443a7856e430210bc1091e15061e54e8ac90ba22b72074c5c30b962a82062c0c507cd03660c384aa818b03142e58fac818b2b7c2e98a9c813723cc1a2801901b2009c04d83e107e2049c27583791fce1c6a04dc8f3068a2344012801901b2009c10b83db07be049c0958917018a007c05583790d221a6c87a8095123e053c2b0903f081e285c0f68e8700da130c0748cf30b3607b46908d370afa0e9c5cc809b17552b561318aca842f006456a821695af151c6f043a795e22bdc1c783a695ab0de456a85610e352b562758027157a1c6a04dc5231c2e379404d8d04959b169c56b4abd89b614321f3cb011591085e46880d911e60d1409383e70246007c15f821704ea1a6c348865d1e16009400c862b06f21dec25e84a71599093e479834511a2009400c80d9057e04b412783790ef22af410b8123024e09d4253801f07ce0fc432e869b097a18ac566c3ab0b562b2e43a8ad4957b093c00c83790eee23440128027057e04b4026825f04ce18ac55e8f9b1e9e105c304426787b6099a55ec1ed18922b2c55e81351b112af609a8d9b157a362a565cddb1b9237dc55ec63503ea2d4a551caa309e213cc5fe4aa397f613d4603424f8212093a54fcde31c2a026c681424f825a093c64e4a97967213d45a04a8d87b60f7c29f48f3857e00641b948d180320afc1a183728fa308447f182128dc70d140b141b7868606dc82e46e1857e030c56d4465801e0472221c1351b1d05b60b6819a81a70f741f6850e814b2c74069813d0149097e1f0825e84df3ccc6f741c791823b6a0ddca8f010a2af20b2c6a70d521dea0afc1cf03c62d0a027c04f1cde37d2027c6e30dc239e200cc0d9004e0afc1288a8d00321a9c34882cd098212fc13a891706d20dc43ba85110186071c027815f009a04a40da83e71979057e0af8acd152e23942dc81651595057e0af88f5154205942df8ae282bf17442db88d302ca2a7a027c04f11e6238c2e888d08233057c08c8b330b76174c5a44191832206ec54f85b5154106ee2e790b083232a8c57385b915c904761a2811c830f061c2dd85d3153d061e54b85bd1595023623286d70ce90096354834720b900665a58025168e00645468173043a0afc11f81870326064400a8b3108862fb40d1829703761f440d782751e1619dc32e8bef011a09bc38d90c5149a158439e81c5168a2ca45768b3f010a11246804bef94d612f41e3800f0ef6168c59dc72902cd09be00c8b47004a2a345a5823f03260afc2218187032200545988bed03761f440d7826f04e91f4649a85cf14a509be546826f0cee00645a38025169608fc0c98bef030e064400a8b3108862fb414b81a302e6087401390c50e7a12f41e7824f038a2d1459d8b3f089213c470a41c5856e07143e886b097df2b742e78a9c97db2a3415f806717da09d432e83c70b4d2fb6061906f035e2f3e1c385a6969700945a38235159e2d2c2e78b4d8b7a2eb25a5cb21161716d458f4acf86861aac0dc905c82bf04645998c1d0b7e2d3208ec1b502bd009615f8019004a04745d3869b0a53042413a44ab959e2a8c2df8ae4823b2d1c00c8a8d030e064c0f1801514ae2b7c5988c190a52006406c8bcf1e16306c1798df50c863352012cb4700322a342758917018a009434d8a5700822e9c0c381490e362cc460c8a4d09b63e4425e84ab00ce0f6c6028c030062112408e8b0b0a763cba00cc019168f073c5464a93886e18ac1f88fa71ae521d643a8a9317ea17045f940198ae6009c48f80188e3703140a7452980ce06ba271c5730a52138a00cc019168e0f3c54681e30766003c04f8794808b026467e4019951a2d2c00c80450e352d2e5468573033605b45a590c505363b425c9c14f20ce05225a5c57304a20dc43558442968f15cc5984b438026193a58ec13b01a52c0654b85c9159d2b5e56b905495b709d432f80ac95af2b5c2d885cb0b8e2d2a56bcad70b7616fc5a34ad79686174c60b4ad595aa2b5c60a85cd182d2b5e2dd85b718312b565f88bed0b6a2fba549c5c30b8e3072546c10921e9220628d8ba7163a174c5bc41b5a0e6048a0b2c1b502c914a62e485c11275138e49f8a6d0b8a295a06cc2bf068203646a48f0c88872e4c74a8c191602305a0dec4f509e628220b2c1bb035d03661a082bf04a20b7c3318f3f01b104863728cb081b3036444082bf06820b7c75683730a52) (ReplayFast.packedGroup 6 0x174c25e8aee81931b0439f80c920d10316259802b002a0c3c17f831305ce2c645c68b61056e1b041278b910e7e05c433380c50fe9093e259801505fe0c3c5b0824b00562e3434f806505ce0afc01284a70356068c5c28af10672026c0708f1682e312cc00a82ff061e2d840158b8d0cf20c4c01380c99122031643e85d0818712cc0158015061e030c15f801505ce0bfc187802b096601940b880c90d0203140d5824f0ea6173c58a841315d5093e340802b002a0c3c17f82e716ce1b0457d809b0fee225401386410dd906ae299825e818b1a040158015061e0bfc17380c516ce2eec3a0833b20ca185430884f2818b1d4c062888b0f2e225c2e78b27162a1af41f8809b15d505c60158015061e0c4c59285cf1771032627a80c280cb19ec12785c700ca13d42fc8015096600ac18780c39632173c5c64065802a0d9c25980190626154450d8a1d04ce2cf489580c9018606ac82e866500ca05c2133c01505ce0c4c259873d0b8e154417f8bcd0ee230041338879005617445ff45518bf2005401582ff062615445e8867b0b9e2cba33dc0190cbf042489545518ee2154400a8313061e2ef22a8c5f90b8e093c3b8801506ce1cf4173833b0d8a154443c865f0e42226c3f98667826e21a232fc02b002a0c4c30a86110cbe0e9c5e38acf1841197e00a830f06260afc5d88251159e3a7c59545518f2e225c2a845f98b8e093c00a84b3061e0c4c5c584f51769174615b84bd0d6219ec33c85d317d1171e00a830f06222acc12882bf002a0c44187802b06ce2ad42e78a951d3e12f42e68b348aa3005418982e706761b1404d886912f21c8408685190dc62c0c5888acf0c222c3a133c6c50f2e225c04d886912f2099c58443f190d225e4133c10d0a321b8a127c771002a1cf4259802b00320c3c18882ff06260b9c084912b097a15841278493021a099c58c8b25162a0fc4593426784ce2e342e78b8a84cf124c086826716ca2ed45db83f1818a42bc4344267892604341f880c504ce173c5b343f197720e6e2e98b80818b1a04062426791161e5c2e788691775093e55a8ab30b9e2a52015c109005506be1a38736805700642608015057e00ac79340cb868e1dbc1bd402b832a44ac353825112ba0d9c1664019803217e400a830f005601040e784b707e100ae00a830f003217e40b680cb0d3a00ac0d7905d0cce121445281c798d6027464041af802a00640d780cb049e0d9c2d281c705e615444528de0838f0bcc04b8551114a34020d7c015061e00642fc802b02da321c82e85a503bd05b6020816c81c744ec07140c5804e41a435e8b6880d337fc09e8d54803303140d780190212247c0e380691661071e15f824f002a09441cd826700a601cc0e385a5868a0d0c815426784ce15462d280971a16337467e8d0719ee191c2a845a59bd635446f38ddd1b8e19042a8c13d221d0e6e187825106ca169413b865911822572133c3671662071e74f8aca818b0064015824f002a094406280c904d60e6c0e38dff03be014c6c0909513ed077e1338de2838f0d9464381c6818b00642a881af0056093c00a830f06220bfc15f8251123e171c13b865903be0d94460800f150606d406241df8b8e36f46ff8e211bc6160c04b809d1562340c70a849303be159412f8a0e8b8f16942948c871bc63e0404b8345068640ac6814551802a0c441878313015a06bc00c82ff0b8e2de45d48b8916c62e9c5cc8ab10eaa1a0422280270aa2213444945c7802a0c441878313015a06bc00c82ff05ce0afc12885c716ee2aac5af8b7317022dfc36086850eaa1ba4448888b10fa1e5c1d3809b0b5e2c5c5778b7b068a3a7a2e3c01506220c3c18980ad035e006401585c7171a0e3c8248dfe8b4b073c29444138d82026c8578026835f1a443538019002a0c3c15f8251059a0d9c08482771f0214a200cc4c1002a0c4c18884bd00320c3c056401980320ecc015824f123e0f3c007809f07e9006600a830f0622104c25e802b049e0c4c036891f079e06bc00c8dff1b022a7a0d7c5a5035e37fc2be85dc8b4b08842d985c909e72d545678bae882712f40158de3002a0c44187831301590fd63c88d2880332a8c00c40ad955a0fd40568ba087eb13d42798b86835f0fd40d784f309de2a621facb3d168213c455243af8ffe0ebc209875507e9104e591822116a90fd6592822116ad0ebe04b8d3c84cf025c68141af952e2a6a056c4f1171d02a61fa90ec812b0fcc1f68030811b014c1a180948057005418780a909660c4c188826705fe0afc0468017003e00ac06184bf094e12f42b08553075606bc12f8127015a197c338827715aa066a12fc34506c6003c1bd41af89b6135c056408d8152129c00a8313062202a425986e1011a097c1ee81ae84bf005418980a909660c4404686e10a2a0fb40d7c6a70cca196414f86ab057e042425e8277075e06bc566408d802a02a40468347057e1dc41bd85d104a2230418782bf021212f42d2408d802a02a42598413049e0afc046869104da097a2e8c01504da0afc12780a90966104c348825f897a1584187825104be0d94460888084bf0dec14b81d51661023600a8313062202a4259825f061e0bfc15f8251011a174408482768dc30f8c37045d18cd60e2c338804118ca17440d786e187e61452046cf37011902a600a8311062614442fc830f0082)) (q (ReplayFast.packedGroup 6 0x3e3c0b5858110263b2c3d382fb20050cee1c28cfd070e0edc67f43398df21c2c1f5430d814613342348f951012203c75587b31da6422a169c58120750b062ed8562850b132c88c426787f6151c265904081371b0404d4261862a0dda105c7ef042503be07781668117082c6c58261050a099c6c9843301160ecc51990c700be283c21a84970fde058a045c20b1b160a146c78d89080a3b246c382671b26314c628804101150ade1e98eed0f8d0a161338d9318a605ec10582611b15018e03185a1075909de3ee8ec284cf082c04e8d8a84c3025c677425f80b230aa105c00f19de082c04c8d92848f01641e3864e844317843c4420b879e091c6c78623041636641238d8f04fe366c0218f250442361c6a185fd08ee124a123c20b1b32091c1278d90848f0ef46c7820b1b3208846c38583078a016447e840f1b2a20143f48d428443091c1058d990442366c127827f1b1d093e1db807884430884123c9f11b2108862ce84230416366431785d9081600046c48d8f001e33bc0ff861b165a21841d989bf1d0a1b0a105d0891b36082c219842d19de364402882211b0e078c41f8f931b1e28cc2b98405006e0b4a110c20b086633bc2168d91083242246cd80350b3a36247ac81ff0fae43cc3e488190af643ba105c20b1b0e19f48448d9b0822003c47e83cb19de36440568d8e84371014625420b8cfa0ecc8448d9b0822078c007883f13e2073c6778d8f1b2208fc1228405006e43bc1a18817227e082a103d093011d080e6c082f2838b00dc09b84cd20f906d63b3904e83570b1c497412786ee44a41a08126834b1ebc6f74195869e3dc20c8c34f1ea9062634182f704c1048e22c80b708dd047622287bc81f70cd43a880fb0e46225c3da40fd8d22449a079c691058209da076c0f301d903d611c910681c7037c22c80b7091a1fac07e40d9861a40ca064c6cd10761822061c60f0e7a18dc38f883b17f2307c2dd85bf184a1ae45a740bf8c06078c2ca40bb8bbe108c414406780ce31ba056c4051ef902562028c4e80cf0f3c033860f0cd219cc330802b012a165414390cf125e2b2a033c06718de02a61e7914680cf019c6454095805631a424481cf00823e0a033c067052a31a4007829102ce00ac129825718de30c463c8c7300b20f1486e840502561fa46288c591879019e14a8c69001e0a440b3802b191632646398c63001e30c42128c6f07060a4c1488287052a094c12b8037080a019c86e8eaf1d6204ac20780bb18a232142ed81370f824202033c3cf18dd00ae6348c6f001e19cc149840d04fe0f2c1de845121ba16ac2178a4d00560a44149821b048e0a540b38c310cde0a4439d8c8b18a23264631815315fd019620683c91d8d00ae148829504a6095c31181670256052a013c9cd14562f9a012c1ff040d007e2fa8139198100663148734802b009c0158019002a0c3c18882ff062600940c8826b003e019c03283e307e61f4c46a4067831e09ac39e869b05ce00b41ee83ed0fa6030c09484930152239c47c88fb11ba234c1f383a709de038a032c01f002a064400c8195031e00941b780270056019403384b700e5019e35684c3079e071a032c01506260c4400c8027004a0dbc0c8826b003e06240ca8031014215cc07a825900ce0ecc25b83cd079e144404a80651a41025600a83110626009c0c8801900ce0f1c012836720ba0c3c015836f031e024487184b70a22025405f80ad1bc502fe1178b4d176502565908b0b1645019e00c8191003e06540c7807280af379456b8de2803f0afc00a819104d600640ca818f004a0d9c013802b06220bfc1898251003e019c0298f3f036a1aac02b80d8804b009415f8015032209ac33d802700320c3c18882ff0626069405f829b068a0d1c1b28095003e048c2498511094214f457980c901c3025c68240c99b4a04bc6b74095832a15cc07a825900e60ecc25b83cd079e14440648069012a028403240bf857e069400a8311032200941358019032a19ec013857305fe0c4c07a825904a20dec02b81b5003e02845419167076612dc1e6851100d2019620281a300760e4c40787b3017e11a470a80991a05015e2498511096e03844ae4025857e00540c88019032a19ec013830f06220bfc1288065094212dc0d280731506047402b80250a7a080c0d58365191a25720d5c37b0686379454a8221154d030e1c4838507ba144c24240a991da23ac74d4095832a062434d82511d3602a404a817080cb005433d802b0622030c15f81a5002a06440b9867b004e00ac03241a5801e16941bd4065861e0c441898aaf156a019428881ab015a2a5455b83af034906ae55f8abb0eaa13bc71241a5834a1d540e241a3914e33720c8c019057e042479341718dae0faa013c0190cbe009a070cc53025e30fa064c6e1132103161c283dd0c12165a061cacf032101961f3867915a5009e00a8311061e009c0158065097a2aaa032cab50ba62a52013c015061e0c4c0138b25002a0c4c187802b177212f41cd4027818600ac00a830f1766005418782ff004e2c542e984bd16bd009e06280c3002a0c3c59086c104961a7c34084f5002a0c3c17382b700ca0ce404d87f50fee2254013873f0ba6032401284a703460a1407084bd16e9032600a830f097a2e0a032c4b3002a0c3c18982e700ca03245db406580ca005418782bf0356) (ReplayFast.packedGroup 6 0x249e1438661125d20d61f283ef106a166c31489270b7216d449f823312c9249e1f288350b360fbc3148a6d0b7a24ec1198960906b0f941f790a908ca08b41c58387106a298413185a709c60a4c49e483588ca087403383e507de42a4116838b070e20d413185a709c60a2c14b859f1292249c52b483587ca0fbc85483dd0c4e20d482888f31f19252611687530b9e24d44798942927b0a2c14b859f14a6249e4798377112523ce1f783dd071600a41f28f1f0d8e26c2232c22d07de0e141f288f308ca42a46644465870a0e1c65f86a90d4e0a8435583ed07ca00b42ce8a6514d21cfc3a5871f14ce276466183030632119450348fd91fa299a48bc96512b616f449048fd94ca1d5c4ec48f7a00a3b7a479c21d00ce0c32449c89314e229b43ab89dc91d7008c1f282351dc9238e4718a43148e1d4c51f48e591f623d43a988f891c7238c538875f14f1238e3ac875514d923564f78a010eb227e2468c9930ea226a2464c96b12c21d1c4b24895912a1d3c3b08a7c915722ac3a7875b14fd22ae53a874514e122564f4874713c1224e44989e50ea62782449c7610eb629e2445c7611485220624f86c70c3d0f9e1f783dd07cd047e161811e90d3006c01180708f6b0fb43da481987160e1443489370b8a173c527881914c921a61c583850b6a16e42d6893f103224d2431c5b50b7224fa41ac3ef07ca18a453282331053173c49b48198d1a1ba22d5c4bd118508b6116880e836306c42d5480f9c3a1ffe04c8d0b001e02746f547f7931a0bc44d547f38046006c53147eb94a624d42e78a56861b0fbc1ee81e507cd04c6098840100760c323e9c6930b1d1f1e2028c828f83037c15c88c88f7b04ec801456d80fa136c2b647b5805a0494184812a819b1434066851284af0f1c7ed40ab84ae02ac30f4275851609d44da47b3883a44720fcc41d03f11dee3248dea86b304bc1ac473b8b4610c439ac59f1212189a38dc6ab0d4e046238cc7190e362e8c3a38b9e8e4739740f98d2e8e371d343af8bba8e332ecc5db874917391c2e14b85a712711bb61588f3b06c11bae06a82e322491ba62ca81e30b1d1b8e02183cd12b91b862118f1483230b240c846cd8d8e1a2c3b387128d87142c7bd46c1868a0dca2d2c0b70b4919ee36587188cd31a342c742838cf2414c358828312790afe0e8804100ee3af415f81968ccf137c21e8862811b0d14046427d937609f2237c4591a8220d4237411f8686047a17dc2ab01661a0c17d89a286230c44493434b8eea06aa08fc23706f5036608f834b01b1197e18e86ea8bf3282c0b981d48663089419883608ba30b0c11c83728a2311dc28845c78d1e06aa2d2c2ab22a916860978d548b3f189c0dc862a8adf10541cb45638ade169c1c580308aa339e42bf8e3a8a8f1c0c20b81e303ba1824667858b1f7a11c481f453d80fa04ac09283f70da20c2424f44f5812e3772279d1352201130e04b8e6a891b025c6f34419812e377a169c03d05a507ce0f981f71c95104e6ee8403812e33f21fdc3b717bd0cee0218f24866f0cec19b4191835a06421f9c1e70c09020e0f3808287e3136428a43d39812302c3ab8bd487530f1c2cf90e4825f04bc04543a78d5a1aac1d44365851a0a240b3433b86762dbc39f8b6c86771d2c3a28bb8866f2ef45b8875717750b8e7ee80d0858310b41e2889c844f0e1467e822705810ade1b98a3d1301089e1c28cfd070e33fc1db8227045b0f741f280b0844f089c2b98223070a33f41f783dd186630c43038603062e0eb41bc81e307a5089e1c28cfd080a00dc11183ef07ba0e2c01483e5186630c41c988130f4e089c30386031f4a0c5c46f807e844f0e1467e8405006e0e4c775882f1a02089c1c38cff08360e1467e840507160e246198c31075a1a4c68586750dee1924681854d0895089e1c28cfd080a00dc1c988130f4e340411183ef07da0f7400d80230c12027403f8cf90472079403780731f22237a111ccf704460fc419d838519fa0cdc67a803d06ca05ac1d3822719f210141c98ecb1026127c3d381e500fe0bd467d422782d600f4116822720760adc17143e7867218221d3c38519fa101419b8cf502d6088c1f8833b06ca0e1467e82e31d9606fc52989610c0229c417b8cfb03ca0f9a111ccf7070a33f419d833719ea341c767881108060fc401e8223074e33e21f8c38519fa0cdc1e9c58119e90ebe00d802300e50cde19b83af031a0f4c1f3ccf90036008c04e8a631a010f4e0f183a6875f0cdc1b2833b075e15cc1c28cfd080a00dc1c988130f4e00b40c7894f129201fc036812d1156429c0598cdc875f0ebc1228cf8875f08ac490433786ca0ebc1f383ef07ba00bc00d833703c63ecc0cf4337986230cc19b83d319f50f9e1d78c3118660cdc67d83e703c60f4e67c83d306ae342a1f3c3dd07121b2219bc33903ce0cda1e9c3ef07ba30cc61883ad0c050ef60f380e6875f0e1467e8d07074e33e42be864514a50e9e1c28cfd0676027a1b2c365070a33f4160cd07070e33fc1db8037013e33e41608cf686cb25341c28cfd074e33e419d81e503c633ec67a83650b02279430089d6874f0e9c1c28cfd070e33fc0f38cf519ee101480c43a7843a30cc61881e9074e27741d6864b1a150eb637886fd07d50e9e1f783dd0c0627740c6822f12510e6e25d89c686cb078c67b8cf5080a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x98c50085b114cd21164d280190d12296c4a18175070a36da3cbc8cb070a006c0168a1d0dd62572344c38b070a1a22091c01907160e14334817314b60b344d286870f2e291c2588a1d097e232c13287e7106e12940918a348f2f08b43b28a708d131a342cb44fd92ce0b561538019045a1c5c16a874f0642258216ac2a700321c5c190868b0e221b1c4b542a78136006411688e1126a2a4c47c82a70eba1d4447d88ff0d161b1c38842a7952623e415382cd11b50a9e4768a9311f224d404d88e1003208b41f783dd070a006c1c483e5005a09641538a951152033c54b88fb0e2e1a2c17384850e2241b447382db0d9623fc34480b70f3623743a78d771aea351c3f08407099a1e5c27e82d5108a176c42d4a9784b22a4c47c89350136238400c822d07160e141c486d90e8a013c47f83251c063c4436f868f1aea02dc4734a95952612fc47c4a9381362384549822c84470214111493581362384116893511f22a4e3b088f4926b026c470822d126a23b43b288f4926b026c4708a930d161a9c1c5838500360e240168505097e034447388a918e61bec1f580fd0d96236c49a88dc952708b41f683dd0a2623ec28a8757096223e2541ca6d14ea1cfc5384a778e9229b2531c75911d9292662286fa94830c4c76c4a1f8036008c0374a178472287a4acc3ef07ca0d0c6ec470b8bda25620a1c14102860ddc89483411ad516864b2875312c10c06087808a8137026c4b08019045a0e143208e0281bb14cc4cd409b942e1c2c1738019045a0fb41c58385003600b4187831506020c5c09488e50b4202bc06780d7058a214c04d8b5104721faa04dc22d11c626745388a6d137a294c39f82ad01ba29d43f083470f2e0dec04d88eb14ee24522d0c3850b4128ce00d802d019e12cc06b4a178e16006411683ed07ba0e1400d802d059a06ac1638a410d1e285c18a83010a2a04a406b835908a2289c47a445187ba0f942284a17859a06ac346802f0036067c1638a4112ce285c4ac4451a16a12ec2284a1783561a3c1638a41003208b41f683dd070a006c0118e030dbe154428684bf097601c2385c019045a0f741c5838507ca0e1c1bc8a17144e42d4228870b04c608e425d89650b6a256a385c22d00320e1450b801b0046190431b8e7b0e16287e862806e942f0de44b0823504720e2c1c38a1714c2287c2d14a2b8d261faa50bca17106a294c34681aa943f0fbc1c583e5070e1c2c3148a1f06ed289e32086491ced172e4a18a010b96296a3f5c4e30fd509b61c58385005e006c1be858f04da065a4a4c38b070e0a2c16185a71291287e14585a694370b1403a4a07943228543a38a20938f043c6d449bf93ca08b41c3889313ba1edc3ac89d913a60e8425289ce937726ec53f8751148d26ee3ae8745149524f61a68a488d6b1ad453c8763148d24d617480b71ae123ce2578a14910329f43a28a788e470d4c77341f38e4622040f981ff1c89220668881f51a2920a64b8823112fd1d5649d82c313b91b263aa89d28d6b1d5c3ae8a4287cf0a2c774433987160e1c4ec8263125102fe1c58387149e098c49a4019803202fc11683ef07160e141f2838713760f9c32586371966397419c893d05160b1c35a85a707d6189c4ec86c70eb6299a19cc385017e08b41f3864b196626ec00c838b070e1b244498895067223cc40c826309c622044eb481994ca170452746c9817e0e1411683e70c9618dc72e870b00320e2c1c386c905160b0c2d3882914c91c2e1f7838b07ca0e1c38546c9817e0dea1f3c019017e0e2c1c38a6104c6169c1458297127a138c440837b13b9006636489c7137e08b44dd86c9138e20d42cd80bf07de0e141f280190c9616d4659881913c2295c49c862905860dd40d683e710c706340ea40198d92271c41a859b017e294c53689dd0586218c11683ef07ba0e141f2860914e2063439f8cd903aa29d414b81ad003126ee1f783e5215226ea431c60112c120d6431883514d9271e49e89c7058e27742dc89288d9308b450386a7059a249c49e89c70d6a1b2450b8a1b0b721d6c49a86011285286e50b8a53127618042df8a7113f21d7425d8a3e942f16b42d9893a940f22044dfc5af0b5a29b2440c355017e08b44df8880938f0b2c49e4881870a0e24536889314ae192c44a8601196632d444049bf86aa08b41c283890d5e1d843b1874b1126294c51f8a750c021aa4363849f0c3e0a442d48cc10ab21cda4c8c6a90d8e0faa0c4c2a7031111be4cb8a0d117a289c155846e92bb02dc6b2446f816e11ba40cc385070e39742ce8e568c0f0e141c38e6d0b3a39c2232c4c100dd02fe10e80bf00ce0e1c1c585a307de0f7423286070c06257440c8a530b5e16cc53689ed127520662d688190b6a27b452b495d87de0f7410e80bf00ce1194303860307160e1c2d18a61149e20642e089ed14c911961f783dd045a02fc4ae860913761194479899093770e1c1c585a3070a32fc664859d0c6e29824c8c22d017e257424f8991136300bc00d82cd13470bf40cb4991845a02fc4ae88c892c716d453e495d870e0e2c2d183850dd2180434688930472253e40c894994da298441ac5bd127502fe41a83e507de42a41ee838b070a0e1c1668927127a0a2c16586b50b4e0fac36486270d8e02fa364c3dd07160e141c48d9d0b2a1b2249ec3ef07ba2904497868d0c05) (ReplayFast.packedGroup 6 0xb5217ac10f009e04b41f683dd003600b409282f50972145406b85ca85eb013c096810f024a006c01680cf054e172a16ac99d0166230a153c3ed07ba144c258851482eb02cc6aa4125859a043a091c12314e21d9452341238eb61d7451f410f813608b4449831d009e049417a89c105d60b54016812d07da04a411683850cd205d47508919021e315c4c882a70d2e048a17ac31d05aa1e5c17a857504a21a5c4c8431d813608b4449809b13c20b5400c822d0db6264434989d70b9216bc19c42f5809e04b400d802d063a11ea16ac02d009e04b41f681250252026c116838505aa27844f4873f13ca0bd418f84fd06b10c7e04d82d505ea26344f0822d13d21cfc4f2846f009e04b400d802d0a0a035c34342f5845a026c16a89e113d21cfc18e89e485ab08b404d889505aa1d2c53a42d5845a026c44a8a6c824704b41c2838902461a545198484854f013c096838b070a006c1c4802d054e141437d89a101ae286405c8c4682eb013c0968019070a006c0168717054e14144d080d7143202e46b84125809e04b404d8019045a0e1400d802d024a11bc35a84430d960b5485f80d70aea28644d080b905ea05d418f8d708d6b08b404d812508de013c0968019003600b44f089e90e7e279436582d5217e263406b86870e2e0c2c4a6446f88de2192092c09b045a0e2c1c48f11024a1c3435a89e10d922792386c04f025a00641f683dd070a006c01682d50d2a035c2878068824b013c096893d01bb0fb4016812901ba0492221c8810eae1d2c53f431d80320b54027809b045a00b409683ed02521c34221831d1299110e1c28443070a37b2386c2510d2e26441c2874b13860bac6f682510d2e264418e896a88f7035c23d84fd809e04b400d802d01ae1a5404d8019045a1c4451986c708de13f44e94687845a006404d804f0db60e1434389e90e92274c28289cb0172355236dc385198a277432380668d0f1b1c354812d07da0f741c58385071200b437d83eb0d2a272c28780b91d4235c409282ef1d3a26aa2bac22d070a0e243b1874b0ec215d434a84850a0a28fa2bac5750b970e14034804e8aeb013c09683ed07ba0e1428785751aaa04b41f68385005a142475081251d3a172c3438989017226ba343c2eb138d172e48380b9121515d61f683dd025a143c1c58385071200b4386831f0a121aa47508f110df6049462b8915021e26f2284ca21017226a218fc38b070a0e246238a48854f013c04d89e100320a9c16ac6970d960c1c38942a7870a27041758ded063a2592091c12d003600b406b812282eb006438b804f025a006c01687110d2e035c091830b12c9048e1c2812d07da00b40948358809f048c04d8019045a0e2c1c2804f0b1e1a4c449404f863e048c0ba82d5009e0a9c04d822d071600bc00d8387033a098c2e58757108a1d8c1c5838704c614242ba885a8b97048c16a804f054e08b42e585090cd319bc52145cb82461e5a2bcc89304590c7e091831e8a0f0e2c1c289d4824705d400c802f0036048c88b838b070a19a2235c5cb0eca1d3c5254123859a08b416a81bf0af20bf40ba8173009e139415381230eb61d744ce8a3f14a61a1c0c48507094a1f9c50a8a2d106e116423546cd805e006c4d1819e82eb013c15381750d9a44940a380f28d9b05d418fc2d5009e0a9c04d8019045a224c1168509063e1a5c436846e82eb026c1168175112605d416a804f054e08b428486b98cde1a3e4458a3e8cdf1d943b18a6c8aeb16bc51d446f88de292c3a58a4288df1d8c3a88a7c82eb0b5402782a7003208b42ba85090d1605d423786cd0d7224c43a889448af30a9c027850905aa08b44f685788b9729d43a88a3e8af324ec3b2893088df1a9c027838b07120c8649386fa82eb15d434582a7009e1424237857305aa0064116838502ea19bc652871306421e320bac68b0d4e0e2c1c283890df60fac36686cb11a205d471a82e913661d444e1457588de15cc2ba85790b961a3c0274579809e0fb41ee84b5097614322bac46f05aa013c1538019045a15d42bc46a5837e0eba2bac67f0eba1d6c1c2899d147e129412481750a0e28b471e8ca70312285422c86db0fc215d4437457988de19fc16a822d0eba013c27282a700320e1470186db0d1e249449882490a0e1294495892d0d4a11642358833107221bc3cc857903111a3e1f683dd0d721a3c28688698976154625f886888df0b5402782a7003208b4237838b070a14242a8905f10b728e43b18a568aa31a2451c876514a511be16a804f054e08b42a88a5b132e1d5c3ae868314ae28e428384a5097e11ba2a8c019070a0df227ec74913d10b5602782a70136006411689dd05aa2794449809b045a27743ac89d300320e141f284bb20f2289a16ac50913a61d343af89e913c213f4366404f854e0b5404d804f13ca006438b84fd86422532027c09b003208b41c2804f06fa275c8308550809f013c11686d909f9013e1168019070a013c166809b13ba00641c2802f00362d440f089b1033d0b5616a8385045a006483142d5854e0b5442d80190e2e0c8411689650ec2258242dc2d50f2d211652d85af11f9165e34d85968f2f08b427ec09b11250b5615382d509fa048c3cb831b22491e5e09189a5108a1ae400c868914b60e1400d802d0d1e287442d88cb0f2e1bac05b857f1aed216e1c583870982)) (q (ReplayFast.packedGroup 6 0x25da090c2f705da2622082c5ed1d190336090834b01360fb41ee801b004624ec007807300de1fcc08284c1097a12dc0848f910f0a24c4495836f002a112427789251bde35fc12e8921019a3902090c3ef07ba00bc00d839b0242066c0cb86090a0d04861a5809b024205fe2b290b482430e6c00780cd83c607841a5809b070a0e1c09083ed07ba0e2c1c2802f003615841d4851310a60674066878b01fa1e12090c3af024205fc1fa43af870a0e1c70184cf013d0ea61f683dd1fcd0e6e1a5809b07360fbc1ee838507520ebc1be8359129e18221d7ca530b72293a1d4c34b01360fbc1f683dd07160e141c483e5005a0e1c35585a70b460a741498297037202443158c2902ce090c3b8872506de1dbc85a86750fd61a641be850d0da214f40d28d6b1e1e0e8647c85cf11e90e6e1f7838b07ca0e1c2d985c509c629842d385a3037218ac3b782428697250c1a58a5b0b8a29c21a5c34b14f20fbc1ee838b070a1a343748a8a86b31a341c583850b290d2e4a185cf14e10cee01c8524864300f45124049891201220b8c34702e10c762a2831c863f079488d40bb870602ea188c411192d0c363a78a12861300dc6634301886e0ea2065c2c7019505e63bb817885f7103457e42d58d160d2a154c3cb0675018e21b8062854f0d1c7ff409b8db2026a006c4070019057686c90d082b705740ad4265806640ba130c3fd083d06f6200907c836b102486441af8066421a024c04918bd069e2048b58801704d4005417f875e0ecc04f40b387160e1c131409b845a026c05988e281c704a424940b38136038c092822d004602cc1a381bd0ea609840d3899d04ca310c4de88e501ba0c0448a90ad0a663a440bf41a7837a06d411687530b5606f40da822d024a026c05984a30ea628b413086a90032087403380e3068e0aa41bb830d05ce19e434f838b070a037c15387e10fce3bf441b84af142a116405b848b08da146436e81af034e196c2c78a52855306f4116809b0ea6252407142a78b4a23ca130c22d0ea6038c092809b01660d1c4a4837a837b038c1168125013602cc1a381bd06f60a2c161838b070e20d42d38a64837b0874033822d0136038c09280b3068e1aa41f783dd0036008c0de8609061a285a0dec1b50766006401181bd07ca0aa20dec09b045a049405980e307160e1c74c8a65037a08dc41a41bd8136038c116812501660d1c1bd838707163a6453282c3106906d604d80e3024a08b400d802301660d1c0da837b0586286a0dac09b036a038c11686a5037a24fa0dac01b004601cc071822d01361d4c4fc81b5037b08e42d041b5845a1d4c0718125013602cc1a3812306f6174c3aa40b394fa1d4c53a409b813612ec2a8809b81c6171c11681bd11aa038c1638125036a032c353834706ee0874033830d07da0f74017850d01361a240f082fd121a1b3434683ed07160e240168f11062204a42498a6311e9026e00c822d01361d640598a08837b130425a822d037a0b344c98759133906f612c80e3058e08b409281b501961a9c1a38377043a019c18682e707da0f7400d802d0a1a035416a8a09117228fc05b82fb037a23b413082a685f719046c242d58d061d6450a88c309de169405b87e7106e12a45608a2c85533b9404f40e3824608b407189d30eb22772071c57902460b544c6839b024612944e784b1139600641c789d705fa26fc49484bf0552038c45a42f582a6022a16ac2cd0af10a9e4aa875912c106d653a875914950496116871d024a06d4541426585760d0417f837682e30fbc1f6829b068205c2125c4af0036008c124c4b300e106d63a3874114f1049638e822d024a092c2588265036a0a9c4d28019070e129425d84bf146a2804465838f0556296c3db824914cd06d6258825103690a9e1168741049612c41328019070e267425284bb097e28b44fc88c301360aac3db824914c1099650e87411429092e12587410e8628fa125ca710e9a291a124c3a101c506d635383ef07da006c01684bf0d220fac36b834105fe310c06880fc834f09242c085770cae0992092c123045a27943a089dc824704940d3838702460bf43db894314ce16e45384123834e00641168a5b024612ec500838f096228720d3c22d0246049425881a7045a1d6c00c809b0369069e116875b07160e241c382fd0d1a1edc25f88ab142a24ec4618a61094a3c4434082af0d46069c51689bd01be092c19782ed14461f843cd82cd133906d625d89f882eb0c243684125845a0d54449410f81be0bea059c38f1471026e529838f1429013e50a80b91339006611683850032026c027812d021e06d409282d505ea0a9c18f8e03016629fc36f8d7509621422059c22d05ea02cc1c2804f05aa04943a289a5064205d44654321821e08b40da82f5013612fc18f40b3809e04b408782f505aa0a9c092809b003208b41c289e5131a380c36f8d75016602e445a84b913950c7e4dd89e913ca1d0c4e9431d88d627a43a689dc85eb0bd408786a707160e24190810f0d160b54027812d00320fb41c2802d0e261b2c094812f1ae204d46a342f5821e1a2c16a804f025a00641f783dd070a0f9438b871105b60d6216ac125021e013c096801b005a3a3c06b41b585ea043c027812d003208b41f683dd070a006c34586c713221c441288291198a06d4466855300ce311428786470972) (ReplayFast.packedGroup 6 0x6b41f7838b07ca0e1c08f81f78b4e189a08fc3870716041474c8a6707ca0fbc0b890a914e2047c033838b07121c9433a86b303e506a61c58bce823f047c0914171820a0e2c1c38e9714ce29c40b8835903e505c6082838b070e3a5c0fb410587de0f940d4862b036205c41ac81f707de0f740b883590c060f940d4862b0362033408282b905ee29d4534898706fe297a17bc1a907ca0fbc31581b102e20d6408282b907ba180c066838505ee0be45308a530c2e39742be8e6a85f303341f283ef035218ac0d8817106b20f74301810505720bdc09286151cd6190c0bf8e6685ef25fc4be897b0c220cb2082c3ef07ba180c09283e50c56008c77280cd0ef242d417b82f912fe25dc4be897b0c22112408242f9a16a0f940118ee5019a0be4530861708c90bde1f283ef0c5629d452583af130d05c60d4812507ca0fbc31581b1019a0f743be81710c0607dc17b8a7514d2261c52f822906ff184c19642f787ca008c77282f712fe25f44bd86110bda130c69f42f785ee298452782290c2a0cb62f68e6a85ef088c178ca6d04e316bc52942238b5a16d452b41f794e2299c2d68a5a82e30f941f781a90c5606c40b88a7114ce07ce2da8a7882e306a439e83e507de18ac0d880231dca03340f98291052e0cb40b8834106ce0d1434d846d03ee29d44b18a6883ef06c40fb8a61122208a430a8201810a347a0fbc6bd0586185c17b889b113e3c843ef81f714da26f44ce82f10bf107de161841f045216d41008ddb1b4e0b444e041f38e7a0f941f7862b036211b41f283ef0c5606c40f98a6114da29d433c86bd05ee226c42482c306e60b9c37385eb128225820f9c1b1045207cc3098de883e708a453486151bd106a60d483470246088c3b685450e5a1cac1a6802d07da0d4c09583e500463b9406682b903ee07cc4b8897f130a260c4b786430fe107ce1c38807036200b41f6812b070a0dfc0f983f904e2021468d8d1f1a1e345c67885df076a134c82086130c66299c4ec8a650fe226e2138c1b1122a24442da891883ef0ae41f280231dca05fc6d18e671a32398c0a981f71209088e35481a905220e2c1c4834702461c9c65b867483530fbc1c583e5070e0cc40d4809b04e21dc43b7847b0362088c85a83e500463b940668465013a02641c383f488f706c485a83e500463b94066846d03ee1192236c97f130616d44be43f58b3a345a0fbc1f71a3207d468941f783ee0fd2232c4651cce025c69c44658132027468f42f987ca008c77280cd04520ebc51d861305f10ebe11484491cce0fd468c41b187160e1c0d8427184e20ae406683ae87eb07fc72343af87ca008c77283ef07160e1c1138dc703fe37a4198c2630c5109c615c80cd070e377c4b882b9035203341c28ddd12fe026c0bf8de1076a11244b9897700da1db41388982857320a4112822913b9088e1d78a6083530f940118ee5130a0ae44f281230e7a29c411480cd070e088c48e817f1bc2111c2248a01148e128c3b6853300da28d453c81671196037c2e0829d0352296c4848a66857326145388229019a0ae43b890b5148e11246f042b9858603341bd41a985721a8c0d4822506621664400865310fa0fd222cc0b70f81110e1b381ec855b0ab424e8fd681e30e241c380f10931107e1f6802d0d8204aa1fac2b90d610fae341867913410ea670b839b813a379219ec2071dc90be668f80991ccd0bde30b833c84e3026c39e82b30cf21ac444188850f7622dc19888ad050603e417c82f7015e251c46c827112d9082e105821484fb048c1c4838701e212642ad85368467082c77241238246026c4f241258136049453f40cd819a06fc1f783dd07160e141c3826307d608cc0e783a9073601b413e8a671032299445f8753083d09f610e83ef07ba0e2c1c285b50b5a29e44638a5701360df42ca873d0c1219dc34c869b047228644d0827d13c108ce06681cf019a0d6411983eb07de0f7430183870716098c0df83a907e909f6158827c87d708cc1c3838b019a098c1f783dd14c20fac53683590c06294c2d883f5801e027a1acc3ef07ba0e2c1c283590d1a063454543eb94e2026c39e8387071603341318a6107de0f741c285bb0b5e27e452981cf07e908ce1c3838b019a098c1f783dd070a006439e81cf046629c453083eb14da16ec2d789f914a60fd6036837d0b2a230c304869b057208e44ce83f513b90fae1c3838b019a098c1198a6114e2073c00c873d043a006c016835914a616c433f89f900da12d44618a1512c208e437589dd01e60ac44ce827d85ee02dc13e4233819a073c1c3838b04c606fc1f783dd070a0ea41cd806d07d616d42d6844306b212d430182330696380a119ca0d117a0fbc1c2801b07ca00b411986eb0c5225ec0798613132e02dc6bc444380320e1c1c5826307de0f741c283e514f2295c1be8595063e182434d8239046626844f0862905ee181a1f5c0cd070e0e2c13181cf037e0ea41cd806d00321cf41f783dd070a299c45f83eb1032299420fc37d0b2a0ae4304869b047226644ec83f585ee0a0a1f5c0cd070e0e2c13181cf037e0ea41cd8a6700320fbc1ee83590c0602fc2f6817f070a39dc25d83af889228ea1d4c5b70b9a170c5328359017d0e6e4fa85b50b5a27f41ac89f28697259c385896085db006c011846500e508d600d819d80463cc450f419b846a))) (q (q (ReplayFast.packedGroup 6 0x146428f80f11409040e34a804e81a7285453a86c70d85013e1c283890a16121200ac10f037e006c011804f003a0054275806e802b00740278f0b08ce006c01680d102060052027c01b08ce00b40b980d702ea034c08f88f5009e28fc0bfc4f11ab505ce0b9801d02ea42d43ba810f037e31bc091417382fe007418c802d02e60b14535837706822e4a0b9c173021d05fe00d802d1d6d05d600d810f037e06720b9c1bf143d05c637d8492824b1ddc520412387160e2409087eb0d5604343498f28823f048c087822f00ce06fc00e811f1456264208fc123021e06fc08f410d87160e1c08685a28247043c0df82ec821f0fbc1c583e5070e043c39e8123024a05c411b833082e32564161837a824b1cf409281710d5e06c400e82a711920c5c0f6860103ed05c6357801d054e08e44644125803a049411c89ed12c9049600e8125062e25944f6801c824b06c400e82a70586008c1f28fef06ea3b941a289ed14da299453e89831232184411482008247043c11a893112761d7c176893e821f007411687750ed60e2c1c28387021a168c087836f06d2047c2e881cf03e6127c3e9411f870e0e2c08685a30241043e1168387071600743b5810d0b461ddc85a8775070a0e2409081f305861a4c2c785950de21c140e3861f05220dca066c2c3143d026e1158de2803b026c091801d0036008c039806f05da05c2065c193021d026e04d80cd0576032c85a811f068e1dc41bd411f819605fc09240cb87de026c08f830f05fe0fb40b980cd01961b5c1ee83ef0c120e140dc81c702ea0d2a065c09b023e0334065801d061e258449085cf12c9047e04d82bb019a0dcc14c8015023d06e62ee8e5a82e7026c00e80cd07de0f7408282bb037205cc49041b98136007408282bb019a0fbc1ee822f12c205ce1878f4f0c0607b2059c0371ff9026e059801d0fd602cc00e80cd07de0fb41ee838b00360e2401183e5005a0e1c0dc81050426026c03781210d56169c2d1829d05260a5c2cf87290e4a024451e87710cea0d8c0b9820b0a261a643da821101ae124a109c01d128608bc538420b862a05ca0dcc20b019a019c059801d07de0e2c00d838907ca00b41c3812104221aac2d385a3037202442cf821314e2026c10a87250cea1a6406b804f19c1084e10c83ef07160e1c00e80b30242169c1f285a30b3e0244355820b04220334033801b071200b42e782131286249404d87250cea1a6406b892b0172338210cc3ef07160e1c00e80b30242169c1f285a30b3e0244355820b0422006c0338389005a29e44d0809b0e4a19d434c80d7143205fc05c81a2842b0fbc1f2859f01220a5c14e8a7112fe021404d8b3b1229084e1f7838b070e007409085a707ca168c2cf809103720a5c14e85cf1286248c042809b1676240a108c3a111a5082e2b9812d003a03341c28ddd0036008c202803700fe1e84775898b061105ce1f783dd0c1209b20b8c4bd0f09048641a893714c2173c532411f803a287a086c3ef003600a401183e5005a0e1c2cf85630c4d0416082893b04562772082c22f046224a2059c2ed003b03341f783e5020a06b408f809b0242082c1a1801d031a0434059876f0c4e084a086c38b070e0396072826302e103961c5838714da031613181f6803b04141058343058604840b980c5021a17ac178811f01361cf40d680cd07de0e2c1c283e5070e0d2c1ac8211042a088c4ce8a6d14163c842c788530e6a21ec32c8661142a3e0410c801d01ca230a111c3ef07ca0e1c32286430c5e1cd4733421585ce0dca108c38b070e0842105c10d023e026c082838b070e082c1a583590efa084674c895b12c216d44b2420b824204140d680cd07de0f940c680b30316189c082811f013606b4066818b0e4a041408f837f01360cb4178838b07121acc63786748317008c1f2820a824304342f580cd070a07ac1be834a818b043408281ad019a0af4062818b03a9043e1c583850b2d03161f7838b0696063c34d80c4821b0fbc1ee82150c061824086810f057a3d3a087c3dd07de085408f809b05f2180c1ac877d021a1b4409082f1021a03346ed811f07de0f7410a860306b20fac17c810f020a026c3be8351065a1cf40d6838b0712008c3e88fd105ee09f439286750d32088c11883ae821f094412985a9024237ba086c105023e026c17c83ef07ba085430183590efa0d441c3838b1d321e14304832d04221cf40d680cd0712008c3e88fd104fa1c94086817507d60c941298f1105ee1a64111827114622684463810f11f105d61c5838904a20e52086c53302ea075418d83eb05ce026c39e838b07120a3414382a50592058c33a810d0d320ebc1fa89c1050622c21fac32f0ddd0ebe45a898d13c2273c22c89ca824304843fb42f9842204140d680cd1f9508461ee83ef04220634304821585e2033417c8d3684230fbc1ee860305e204140d680cd07ca0854059893905f208421bfc09b07160e1c3be8e9903e50cb635386a90ef9085610a82f9870a360488242f7835a0fbc01183e50fa23f44854819085e3047c0bf809a84e316d451489991422116445f422394da28b4461899d08b228520f9c17103e507de0b8827114c107ce1788a6082e3088c40c411f94e20e1c1c5810502e23a6453380cd023e08c44f280cb03e505c608283e507de05c40d6838b070e07da08fc171020a) (ReplayFast.packedGroup 6 0x2d6045801511c20ac41c2838900460f941c380f10932023c46780db01fe148c05a80fa819b0ac447f83ed070a0f9429c88e901be147c07d8df3016b380408e81311c3d026e1f683e50d5a27ec646851f11d100be026804f003a0e2c1c2809b0d560a3c14f86a70a42321c09b87050116163c017409b87160e2437a809a814b0134027801d07160e2447680d30a42026e0668674809b0054027801d045a01344e9809b132211aa04dc01d0d1603d2026c22d0032007400d802d009a026c06880a50d1619ba052c751002a0294027801d0cde264405a88ff144214240bf40b587de0f741c5838907ca094407e89910cea0b6c24988fe813701341168019003a0e1400d8389005a1a54242866f059a033a026c22d002a006400e838500360e24016804d01361214067825113220b34237409b916a238400d802d01a2272c27880b51ab5013600a88e1003a006c01686950d2e3f1c540817f1395006600a801d003600b402680190d2a1c043458697045a035c07a866f11c2272c4c684f10172356a00cc04d0136034c116801901ea12e42608a0913de0e3c51c82fd05d903d600a868f13a503763b08a3e81a700741c5838507121c1402786f50d561a9c51d8a430b5e163c51c409b809a005400e838b0712026c0368015045a034c06cc9e10ebe2772069c22d002a00741ee83e501a5026e00a801d07ba0f9404d822d0cde034e260844f18de264418e40a58d4e1aa4237409b809a005400e838b071201b602790d90de900be1f6802f003600b409483070616067c0ea8916809f42d4637404d809a00b400e83ed21210136027806d076600541c2804d11c2234c115809b1bb63774045813102123542027c01507ba00bc00d802307ca00b4227804d11c223b410b81c7088a31bc6f08225012e23641038226802b0054027802d07da034c1a08129068e0d1401183e50fde0a64052801d07120e1c1bc8777023e42d429f81a50932252c57989e2802b034c148829b0036013c00a801d07160e141c4802d06260c5c37d89510d2a121408480ce81a70294027801d07da0e2c1c4802d01b20c0c18b812901ba0dec147828701a61bec24988d681bb0364052801d07160e243bb8705216a071c37a8c350b52007a06cc0a50036008c15b40d3803600b479e40cd87da00b436586f302520132052c01d014a1ddc85a836f06d21dd400d8385004603342e888eb00e60ecc1138791013e18043f540cd803a02943bb8955003a02943bb90b506de0da402788d707da0f740168961089237bc137888d1c6d0296052822d01b20334069874d0e8e290a069ca77147d0336066801b0046034a06cc0a5043a019c00e80cd0d2a2644116801b0046292c53a875f14fa034e25c84b500e10336052821d00ce08b400a801d141228543a6875f14422864063c68b1321029610e80670036013c00a801d07160e24011802d018e092c51088e70d520d1c153904f01ba049474880d7131e05c417080a5135e155417781a4818f1c7410e8067045a006c0278015003a0fb41c58389005a03343a380c706260c0c18b812901a61bec06c84b1097e239c06a849281b323e4519849281a71c7435388c8818f03341168015003a0e141c4802301a621a40638a0681a7013c00a801d07da141450c88e7058e114425d89eb024e111c13740cd802a00741c283890046285428280c78d2a121425787e8809f007400d80230632013c10e80d300ce031c0bc8121218a0362063c04f043a034c03380cd003a0c6400a801b0046282428580c70e2e048406cc98106ed034e02780cd003a0c6400a873d0ed61ddc3ba8369147e292c5048a430f16264c7eb8879112e034c43889b281a71b14255819b12a9013e066801d063200541bc873d0eee1dd45048a430f161a5402780c7132602bc45c8fd711061eec07c40cd803a0c6407a8103019a0de43b5896a819b151485a821d00ce043c0668103002a00741d680d308923202066c01d043a019c087812101b20c64066837682430c641f783ed07ba0e2c01483e505360d041a28f1f1ad5043e081801d06320054090810f06d20d1c38b850b1441048606c80cc821f040c06c801d063200541bb876b0eea288453e850b02e63bc2081c0d901ea007418c81030a160534087877502421bc40b3896502e70e1400d802300de3b7c0e581a9160a07da0b3c01d02060c6428583ed02e635ac1a280d90036008c4c0837282430074081850b06320fb40b98d6b068a1a540a6810f0eea3bc40908373051e0a1c1d64121868a15141f6838b0712008c1f2821d00ce19d435582a113f6059c7728237024105ce00e81030632142c34a838901b203d41c5802304a61b2c1a0867b0cea0a3c1b98edf093d043e34a804f07da08b40a1874d0e920b1c5364103802a03d44a840d98a8a007418c801509d6031c4c78103144205cc39e8775216a285450c84491fae043c43c889701b105ce510854507da0f940168a6b218a14fc48583410a4604ac4ff89ae82071dac54340f5803a005407a817302ea1dd406381931429031e0638102832724ac2e78a1882eb05cc2a2801d063242d400a83ed14d643141a083471ad6142c5108a150892043a0b9c01d143e03d618c80f50472174408fc29b05220eb422140d3863229d43b580d2821f1c742a283ed07ca242c29f85231c2d036606c89af12f2)) (q (ReplayFast.packedGroup 6 0x36e1da81cf001e01040f183f9088209ec04c81a51a121674066864f1dbe042426081a302762c7c05985c9175d03361da804b00260ad42b9881710160c22005c441009a00541fc800b019a105c06d82f3013a014c21f8c231aa2023c26484db02a221fc04540db802a033420b803707f20bcc04e8053087e376c6e38d9f1dca022c0f890b8819b0ed4066809d1aa2319c6f140cd806e0fe42d48441038e0bcc04e809100a610fc6ed8dc71dca023c0f88eff2172022a005c037076a0fe400582f3013a014c6ed8d511bd204ec6e386390b3a0e0c2ef807f03b214740f88f5d1bc9002e0058037076a0fe420d82f3013a014c6ed8de91b8e177c0668817105a21842ce86391e3220f47e0861b0c3200240f8851f01ca40ac6f281590115033601b83f90f3e202c03f8b95026a119c036808a801700dc1c182f3013a376c6f48de31b8e002c0da80cc81b307fc2ef86e0816b110406c80f101b202d422083f9076a036c04c800f034637e442f40d981ba02d406c83b507f202746ed8d510276217a05ac441016a03c406f80b501b60ed41fc8441001e3e3c40987a7034a096c52a808a81bf02d422080df01e3003c3ca40df876a0ffc05a80db0132003c46f885e81b7003c8af40d79f1e416c40485b90f8902d606b80d902d6036c05a82f301ba014c1fc803d14aa022c06f80e5a17226540f888511bd1037e1fc901881b7036406d83b9016a0ffc06e85811935037604e8ddc81b702746f140d9813a36ca06bc09d1b8d034e1fe864308ad03460bb8590819f11a427c40cd81160a046f240cb88c6187a063cd050a96342a062c55d0e521cd205fc15102b23dcc04540b78f623d02052c69908b9026e24d90e7114a0aa426384a1192501b620b90430e1e3c72027c2bd031e348a026c04d013a025c6fe8d811a0101366f082031bb900be00a86cf18b61cda016c68d08fa4122014c033025e01fa011c059086e0f1c1d5401d8a6a1b3a00dcf2d1bdd006626582dd1ec1005600a804d13ba007400c804d14da013c017822d002a006c0148023005a0e1c3a58a7513220a1c14980670ac6087408280cf10c607ca027c38b070e198434980c50245013600c802f045a005400e838b070e192c44a80671322048c34980e4803321a400c402f803a00643b9804f005e1a5c2cd838b070a20d40f9818f0b2900be036804f003200743b4802f0b6a29d2017c01d0032013400a8105043a0f941f78769009e166c313802f0571013604d804d066a01b4159873d148a0d8204dc06d009e16d44ce406d809e013400c801d0ed21dcc39e8a6d14fa08c4308833500da268404d89c10d8a076c439409b803200743b9804f0b360e2c1c482530d962594185809b0cea1a4c0f9406d803200743b4877314fa013c5368611009a08c439e838b0712094434b806d13821b2c183867501370a6c16f406d866a1b1439088a3116e0d84157893f0cbe2592027c019003a1da43b9804f021a2992027c019003a1da4027810d14c1013e00c801d0ed20e2c1c285c10b9e043405f86930b1e18044ad404d803200743b9801513ba27842da85cf0671006600e8019009a08b437986ff002a0e2c1c490d900d90136027804c80db013c33a402f835a062a00cc01d00320874033804d045a005405b802f0f061a2c03689dd07160e14086858f13b216b44eb406d803200bc10e838500ce01341168015016e0e2400e838b21b21bd453986cb0f061a2c03689bd021a163c4dc85ad136d01b600c821d070a42d4033804d045a005405b8389003a0e2c86c86f5070e01b46588df480db0064017821d00ce01341168015016e0e2400e838b21b21bd453986cb01361e0c17582e900da029447a406d803200bc10e8067009a08b400a80b7071200741c590d90dea29cc35d86cb0136031c46d806d115e0ac41b087fd112e26a41c5838709561c844b6860f0c223a5c4cc40c780320874033804d045a02dc00e80c709d6235c32f80cb11a6171447840c780320874033804d045a00540178783071200741c590d90dea44940118ede805f007400c821d00ce264434b869307120134116838b002a436437a80b70d8e3bc43b3801b005a00bc00d802d01ae327447a88f90b8223c2036c109029d013600a801d00da031c02640b7802a007486c83ac816b02746ed40a5933a13ac07e88c3015e1bb204dc335065e270a026c6b901b2274a00cc04d0032005400e90b518de2644036c31d08d6274a00cc015003a0e2c1c4822d00da0064026809b014a42d463780b5016e0334067c23112c103366f0844912c102de00a894c816b005411690d9003a0eb40f640a5802a00741c5801b0712008c4e98a430d4e28fc11880671bb619d436589b305d2264c4aa84eb0cbe01ba04dc04d002a0074357809b045a013c4c8878281371abc00a80a501e9013600e868b009a026c00a822d016a03744e940b5845a0054052c75f0ec6277204dc015045a19a44f0404d8032007434b801b005a1a54380802f92a6053a00cc01d070a006c0168019009a1cf401786770d2a1c04349868b0d2e3f1c37e8c9d1152239c47888f911b602dc6aa8d5f0b060ab2017c0a5002a0064027801d1322013439e83ed07160e24016802f11c222a447f82b1066a026c37a83ad0cea19ec35d812911ba022c06680b50a3225e445088a3109a22dc2a7809d06c1) (ReplayFast.packedGroup 6 0x78c24481cf047e091410482051902073c020812711ed00e61cf81dd0336077468081dd1b7600e42f0878901421e441db8581080a02cc036826e81433bdc01cc1dd1a0203441cf81dd033607946dd80390f2210148b080d7007e028206bc0d103ba36ec01c8791076e10147c788130f4e07b40d140a1876e3e3c40488150a2e20443e58581007a01441c1816b189e035c3c381d91d9616f4050812d04b22ecc7478c5c80730e7c0cd81e50bc2105418f90510db245840f9841500a20e0c2f080391c2a3874204813d00fe12043d180a31da6022c51781da83e73d9c0d140d181a207746f78dbb03ee349c1db81f283ef1e441db8def03e738dc0ec419b832e066a068c4151ece03420edc0c51c2d03468b081dd1bde068c0a78c9d03b636ec06887cb0f4a07b64108e1481a309740688ac483bb0e7c003403b8a92132c01d41bd921e07e201dc469007606f2068c16b04ba00e406841db882a09e434e8589158d02de12e87bd067602dc3d04115810a04520ecc581038b101405941b98a9a192422541b7908e1e9c41041b18812133409b90988353105c26d80f0834b0b1403b419f9c2a1efc6ac419d9c2e3a046ac419b800e3402043c03f010d065e04b8de0832b1024199406d89b604b427685f11d8231ec03682df090633620c9c035006635a20c5c07d014e00c20bfc07d09c202d20bccdef1fb237820bbc58d02e505a610e8067039e01040f0836f047a07c41028209203a05a48029103214505d616c86d682e71c3c1f94171882e24020b3c70f028e079c135832906560d041724165a12e205a0a2c5e50289056e233856e824710ec091414589ba02d209ac43d049904c6312877c824f008402a81b7032d049626f84f6824713742f480b4824331ec151411f8e0605940ee411d89aa10f405a410f8fba3222086c70910d5041608480a70282277a081c5e71f1103fe696800f1cb503f6029833c81f7005c81c40d387763e5a003c0070032003c04c8cfe81570f3402180aa8033001c04e8dde800f0e0c20d80070032026407d83b901fa03fc6838ef70c86026461984411a06034c67a81cf22c2176c1338d050b5211041e686e300ee0a6414b87310212068c019813d035e27243ff86d90ab60dc43c040d38132340c22080d322c103fe007801881a7176c06940fd80320ee407d8007001e010c7e9809919ea30cc20a85a908823bdc1e68f671a0615bc77d81a30d3211cc09e901101f2069413c814f158503ee2208019001e0ee404c8d090c7216740038ef7079a340c07d8d0722c217641dc809908360e0c22080d319ea073c32780770096042478c81a3102e1e7c41040d387fe00d413080d310aa21743f687a709d2444a07dc3cd01f5036602880d881f710547a88efa81f3079437c90508033006417940ab88fe042448f807716ba063c06a4019803210fc00385a9013a31ac0218053079a0cf200cc2f3000e0e0c22080ab038e02746f485d900a6010c1ff85a908823bdc1e687e91bc60cf46a883db087a04f41cb8de500ae119c00c4015802a065207ac0151c5503b600a80ec81e3005461140eb802a1832072c0151d35037e00a8ea681b700544cf40cd802a2742062c0151d8902d600a83f68063005401840ab800e11040e3809d1bce37a41dc859d00a6010c2d484411dee0f345be856f067a01cc259843d1d4a015c5f5400b826e022a003c0070882002c63680f0801717ac220804c800f1104003800b0156380a005c00b000e1104078400b8016001c0f2841b0b520ed404c800f186602d40628cf50082073c63f823f041208148028f5e818b02641ff84411f1e3bac41780c50c921ffc063c571037e313c8b040c58bc21e24681844b191e153468287ff0876031205ac007001602640078c3303ca16a468480b51a06105c38780c722be073c0668edf0c9e3e4426b84d90c3e36b2063c70f082e18e42ce8099006e0ed41ff8581064217542a281bf0ae2031c26a87c6816b0ed404c800f1a1200dc0f283ff088202d48af81cf0ae203346858edf14f604240d140b58c7216741da8581064217542a681bf0ae21ffa009cc611c49001e220804d002a0ffc00582f301ba027403d8053000e105c009843f0c1a308c04787ef1bca136c0a88163011603ac74081451aa1004e00580dd000e1c3c20b8037076a027417983ff1bd2167431c80131b6616047c783210baa204c2a281bf0f4e42ac81880291aa1004e04e8de900160bcc06e80070c7216741da81e7008209ec02081e70e1e105c0298bf30bae333c3f78ee51f223f440374007876a0bcc029809d0882071c1ff85a91bc602d46a8803f021201bc0df80071bd2024421f8dc7011e1fbc6278db304d6223c7c0815b0116297402b84670389001e6f180b51aa20ed431c8007002636ca05ac3b500a63e5466588091bca3aac14090271112022a009c04103ce014c20d83830b5209ac08489b500de371c0e885df04ce37947f99026800f378c1da805307fe11047c78c4b0642202400380571d560a04813808b02a2426a005c441001603c406e400b816a11040058013015717d42c94013802a00dc1da83f90882078c00781cf01b602640d29161047e091461981f1041242e4045807d0026105c3ea84db0c1a3e8c61c837706ca1bdc85080ab0255004e00781cf11be340c0598c670ae6068c00981091dbd)))) (q (q (q (ReplayFast.packedGroup 6 0x6600c8e17030600641cd41838032385c022c099001e341200cc0190e7a005470d871f084e065c0228de10c7e060c0bc81871b9d060e20b80151c36373c0fa81830316079c6dd404580321cf400a8e1b0e3e065c0228427002a386c0cf81e31b76373c0c2819c833f105c0d4419d801e34020cbc73d0ace004c00a8e1b0e3e0554022c0150c6e386a00cc09d002a0ffc0228197033a003c6f4800700320eec3d940198872017c38f841d0a9600620cec045001e377200cc82b003214bc41281f10b3625d429883b0832f011400a863d033901160cf8649032e011417980370e3e105c1ff873d013206a40f180d319e906a600a818a833f152c39e80150ace067c38f863d02ab30347e6883b01f3055407c419f802a065c0cec00f1bd1065e00a8eb4830f08740fa818722822f841f381968337393c720819983ea060a0cbc21d03ea3fa45e2418f8c7e109c2ef81f5103e322200cc43900be18f42a584270e3e20c4415852f109620942cd8c8907620f5c00c418b81922eda067c13d10423b540674187978a3f345df41838bbe060c880410f8bbe07fc0878f58830b177c0ff8f5903071f7430e40d3877606f40694181806a1afa016c02d035502d65d9874b16d5015e4068057016a1d8c3a88c24816b015c4068be10e922f72036c06d016905d601b81b482db3a242a48e8a816b18dc3258e668037006c779807d0169055639c87330512196c497415387b62f4a067c401019d04c604b8d00823f18ec3bf410d8ac2047a075c75b01d5034e1fc80d2820f105c48940e9882e0432016c3cd0059031e2b283108187146406140a18ad21cea03ac42b0f5101862048c9a807b061c0748bc8802b005405040318cba19ac38a4015802a10dc02c8031020e073c0634031802a00f4018804103ce39fc0b6843702aa07440304031802a01d401e81e710ae00c408381cf03a20dec1a2820f0165004e009813102a6385a0b7c2731c01055600a803d03ce01048b4843700b203441e38063095900c600a803d03ce01d408381cf031e06140aa816f006201ec059416f8df20b641914155802a073c0aa81c903a210dc030415581be30d2030c05901a20f1c03041279812049c6054075802a00f403a804100b2276c2ff83df086e03442f083c700c601846a284910c3e1cbc0ba4075802a0a24145804100b2276c1f1843701a20f1c80280748027004c70e41538a923852098cc610a96387a076c0ed0a92153473140ed9cd2152c73040cb981a302c3a28bd480c3018481082a2807b005401e804104aa02ca018c43700b2034402085570062032c7a34075886e0164068804100ea35140c280ed1f01049e39f8c0c820f016400a80411efd03e61e980f9181e1d845ec40f98eb61d643a98bd681d71d043ac8bda81bb0d4c01740d18d5a30ba063c7ef01670bcc06840a586a60d3c3154057901a3bbc604874b17a900f600a80a50b16015c21b803d0bc242a40f1821d00ce09d4802805904ad029602b801503c60664302403d802a078c01e4027939a009c4e2830d0ea62f9202bc015039e246a01ec209203e0d1c12040398b02021a00dc6d505bd0066243852a802b005400c801b001e00f40d480391b76378420281c100ae003c6f0812f228a3a8a01ec0191b76005400c801b007a00e42028e150382160440280579ab200fc8a2905b0766221a01cc01b0032005400780391bf900f60078de0802b006400a8e088033006c00c809d001e36ca00cc019086a027402b83ff00360064655803d0b52014c007843f0bc20f1c8728d4500c6125c0458de507763e3c4098eeb0f4e20bc12d81f91bb637ac38288770546058c1b686b7026229ba02bc09d003600640078c771bb9006600d800f003100f600d81a9087e178400380a5086a003c06e803d000e0ffc00780d3101202744128de31bca015c20e84cb078e14b200dc0a1086a031c0598dfd080a02840638d01003615b40458e1702a6134c12f887f1ab103460cb8d00814b01f402c8415020e03ac7d440878802021a00dc0c71c2a006c6fe80a11b761604402825f1ab1006e0638e151b7631bc64080a1086e178420a8305117603442338573014a006c01a84091bde02dc23f8d5881d722ec1e083a709c1031e05080c70ada0264075803707f233d404580d310261e9c04e825b19f2088467d40c7814210d4075809907f233d46818d05007a034c1dd841d10263bac3d3882f013a06e467c8d0b018e237c80140eb813202cc67e40d7807e062a052c0a1086e016420a830511760f042c28d4500c60e9c05280f91eee3afc7a640b38142016405940d1882a05fc45d40b3882a309a050c0150123001c70440879882210c067406f827a00ea036c64d0ef500e61e08f771e9a018c75f401580da00e4048843f00f61784020800f01be014c0e38ee5011e1fbc802806f03a200540b78181030a021c20b8f1f0c15021e03680410072014c06f800f038e024421f87ef067a0e7c050900500de3b94047807b03a200540c1820d1f020ecc0a88007011638546fe8409026e00dc0cf807f14ba1e84233879280db00e421f8053011e05443f7806d03ba024403d81c7014202cc0d480eb02c60a3414a81d5010e37f40458405033902ce6dd8e151bc237f41fd8dce814300e421f80530fde01b40e3813901220552036c00f00730e7c01c81dd0336) (ReplayFast.packedGroup 6 0x380c7038dff1b6e372c831800d0329080e0408c550116383c6dc8e0b026e328a0efca4d03771e440408063013d06861e780ec82fb0e042008f5681a30a140684023804605be844801482bb176c0c640d190aa084a05cc729087618ac2cf84e706e21adc7c3402380461e440e183cf0152433c22a8dff1aaa381c700854520c6132c0d340698bb60842011c02300d2080c0408c551aad01a603480230172123405c8081038632ec0ef40b98102027c1d98eaf081e31547078cbb1c1501a60268081013e008c031c4cf049e024201dcdeb1bbe37941db803a8047008c10a806306fa13d43fd849b086e016406883c501020874757806721ba11541f08435092e433c62684a700d2005c03b81d31182139c052862b133604ac0b7814b15122a3c2e18a9080c7008c10a8063091a0854011821700c7101421b805901a2126c1e2856b043a019c757845521ba0f842078063086a125c8678c4d094e005c03b81d31182139c052862b133604ac0d0807f0f423bac7108b131882357a031c3c51d5e103c1f090dd08aa0874033843700b203441be849b0afa10d424b90cf189a129c00b807703a6230427380a50c56266c0958493029606ea011c7911ba2013410a88a7043a019c011849709220c041e3857d086e016406880b900c620140cd40b98afa15ac07f880f0c8206342028f4502d602e2031c0630ac20dc487b815c81733ae442c87c91dd605f405c8932842b091c27a8215048e123410bc097042e32ec6a842178ff6378a10ac247009901860308dda84271b7c32085ee8227022c0e3818d10fe176c08942118c8206ba0fdc0971bd104563208b06822710941c1812f00521e743f68113022903b60a0803f21ba03b40fd40b783c202da103cd571aaa081c6a6420f9bbe36cc1038ddc8417020405940c183ca0302012c0ff031a071c0128090826701445e040bd826602f20c2c42b030900b628c802c823f108c08f40f183f203c2104ceb10029081e02884011895081628083d109f5043e0878f588407025c6a84201835202b404841798bae05e20fcc411002907de218801482f30f2c33e4025885618bc012407980f214ea003c00702f107ce00384ec83db001c71b41dd800e37ba0edc0071c3507660038cda83a3001c66b41c9800e32020e3c0071c3106f60038e168353001c6fe41a3800e35620cfc0071d1106760038e628337001c70a4193800e32ba0c7c0071c9906360038dce82db001c71f4117800e333207fc0071b75034e0038e32813b001c68040999aaa33f46db8ded031a372a03cc7230a71015e1e88116808b3784003c007008a003c2208057002a02746f44045800e0264220816d00ad001e0038045078e11040078057002a18b2022c09d01320114003824719f101160c98007086a0bcc12f83bb006e0ffc04c80570882457c2c09161034601140b581cd01a60cec0f88d0b04761eba02bc44100f2015c2fa818e80af027402b8079013203fa03cc44100ae01340cd83bb00f1066e04e81928333003c02641938132015c6ee800f19f902de0c5824480af015c05b411b812e378a02bc44100ae0054007811b031f0264683411b800e1f3c04c8007001e33dc67a80350f9a06fc7a640b7816e001a08aceab1dc2045408d418d9eb211342c8405780ae001a0c5c36b22d9039e07384c71219015e1e080431eee062c44e8c9500ad062e02c83c11081061e265818e8307177c2699082830310f4433417f882a16240bf401b85be1b4c00d417f9f7a05fa0b6c0151a11055626f88b28263408c3ce911280db00cc036412787a2087a087ceb3104103f638f819881831be430440bd899a028c7b987f909fe02f4060835f05561fd43dc907081f3134c80b40c9876e3e547c290ee810f15f4043401f81f2007c033804d008602cc00384390782032207cc01f1bc103be3178e7281db31ec077401f803e0132065c91b098e279a05bcc7705e5007e04e801f1c31015e1ed8304803f007c63b8130803f04c41e68043003e015c029801f01960f3402183a9109e02dc77d80eb87b6032205bcef708fe386c32283cd008615cc70a84cb080e02dc039818d12be2f8a065c131079a010c1cb83db003e03260e380fc816f02dc09e8d58816f3aec42e87a70326444a036c13b016d015e0e38cb8809310240c0402d833a005439e804900da062c016871f084e03e42a4873d01da005403680570e7a00540648def06ae061c72740c983ce066a02bc019082a1cf40d4402d802a1cf4024806d03163a240b684cb005a1b6400a816d1d12006420a81a7173a360c300835a805b005439e806d005a0062024c0191dee015c00c818b0192152466980490c6e3904727810f001e34d2064c0570e3e005431b80f880af062c00c84150e7a0054744816d01d60324065805705aa1c6202bc73d0306015a075c409002a07940f18def0302390a065c6050b12105439e80c901d6032c0d5812681d718142c484150e7a03240cf80eb035605520cfc4150e7a032430280eb182616243a981ab1821062e0c5819f003106e60f48604833f02cc63b8006832f180c23a82d68317152c00a864903161c7c0cb80f8833b3bdc00c419780321cf477b856682ab1d043a38c0e81f31cf40aa402d8e7a032c7e6802d024d032e39e80f9019503ae0758af517b1062e00a8099001e34220c1c9ed0489)) (q (ReplayFast.packedGroup 6 0x345cb8031007a01440308d571aaa29444f883811abe146c05d4061801a0f3c1ea87e904be012c6fd8db9006e01d46e640519c26097c6b1403d80a20034018803d172e358c70383d50436371201ec061007a0e7c00683cf006202046aa820702be315201ec39f172e0f3c0118ea91d4a00f2030c71f0c6e16741cf800d172e0f3c011803121c601841ea8cd90e66307a030cd55076e2fca02ccb97079e008c01880430c46229417d82c121c601646b18d5d1aae00f601e8454802301442ef81ff080a00dc215808118aa0edc2ce8a3700221b8440b881b103a18dc4058c7d10961eac1c990d50c420224342857708b61a8419f400d801a01aa02cc0311ac1003604080b304be0164030838d001a025c5268de3041e37a202cc06900b20f1c03581091fb501a6035809704160264030838d001a37a46ed8dc700d210441e78061006e0e0452690c31bca06d408d4099810202cc04b83cf00d2042404c90fb077902660308573080a00dc1c6800d083201441db839310122e6c6f44085a1ce10b487480e680d3025c246808500d60184034825f1bbd0216030838d001a07ea035c09700623542030c0310416025c6a886231bb900e620b814702ce1c3c1f8403180460184018842d22b200c4030809b007201ac6db89f109e901ae0308031007201ac6de8cbb14a23702035c03100c227c40358cbb023501ae018806113e210141c090e70b3610d4035842b012e379c6f28de3018e132c6f58dc70c6e07fc805406b807201840188dc313e207ea01cc03100c2026c0308031085a00e47028dcb021e45646ff40398062018421a8a510062018401c8e2d19761fec7114039806201848738b970b361fec01c8e2700d6387a01cc42b010a04f465d84cb0072152471740859c4238942ec862f1ca21c7c7a140638046384201dc00d1c0900c604b80310832008c6f4806309ea02e404b841900c613d403083cf0822430c042855f0aca378c09e803a810b2be40304063804637a40308ef705f6378c6f280631bce20fc6d9810f1b8d018e265813d0066018c6e3406f87b2027a018c06100de00c4027c3cf219e013c52680a908aa382c7128e1f007a41ac2d190e31d4a090c32e81ab166100f631b859d19a242b48a08b0d010a2f0a018c061079e433c037804f0102102409e80a921ba11542a280310ae6438c04c81cf007a0aa402184b316ba01c405780c5021e17f46ea40af80aa0184154846709ca00cc0578081018607940d8814f1952022a061c0610552119c09e81790db206dc102403d8ae604f4061837d0cfa00f42eb40c38ae61b6434980c308d2310442182048187381c0618e00813301dc25f8118807b02bc0f281e3100a0262018c13d09ca018402780af114a0344064867d1f26054c0f2814f006200f42d189ed1595034603088a500d720843d285411ca201ac70340c99c1e032470140c59b7237046e28dbf070602ee2ec80d080df01840278e11079e433c718806f1c0a0aa477b82fb08ce388c7148409027a132c2a48fc480df0edc1e790cf1c6229340548e2300de38a205cc09700d2379a03ec0e91f79018604b802303b6019c022807d00a202440c68061035210ac01981ff048e03fc7ac87d70f9210140e6857b05a616fc879407d80c206a4019807d012210d40de818d00ea091c07f407583fe10141c0842b1eb240540b587d7039a01d429387c90af6061203ec39f00c206a40e48081040231542ce83b700fa03fc0cd8547101e18dc06c818c80c301847bc80ff01723bdc0cd810f031902e601181da80c3374401181db00c2082c09e83cd017218bc2fe80ff03c2073c29482cf031902e601980ef03b901f651b83b702c901a60998a58808f36bc07f4035899a01fc3d380ba8057440475990028007076c045818d03ea102488580032171008e023800d05f6082c023800d05f60054015808b0046066c09b84cd086a02440e3840b031a044c01a806388160e0c21281308057003402382fb039200540e3821d00563bdc0cd806307c201f440780b903ba04fc0c686410dbe176c03489c9006b068c01a80ab01fd02e600a81c7020a063403481a280fb02e40924063879a010c03e80c5072e048c0814047808e013e13f800c808f0034023808b009e04dc030cef70335013e02381bd009e022c2698015038e102c214800d0102097c055809101fe0e0c01a813122c1011e006804f014e011a027c1a3001a3bdc0cd813d002a071c20581bd009e077446286e50f4a1e8c2a08ed3032a119c48f857302ba17da027c00d002a072404080b31dee066c09e81c7081600cc1e691612226176c03487a50f3a0d7440787cb0fb602440b48f4d01fe06fc2bf903a808f11fc0238109079a247c08280d5009e01da011cef7001b003412f8022801b05bc006809700cd003604b800d1bba008c006814300c6106424680ed0afa0edc04b80611bc503b61e78081012e02a486780ed1bca0edc6f5816105ea04520a1c1c300c7082c006c063001a02a43c840638102003404f80a900c502e624a80b8801b077c011803f021200340dd8431079e0f5475790dd219e3aa43f48b5d07c2074c02a90a91f72139c0f7814d02860902006c023021200fc0ef8081037610c41e783d503423abc8678ea90fd22d741f081d300aa42a4273818b04820b8c23382031bf619b4212808b1c02) (ReplayFast.packedGroup 6 0x3dbc42c8eeb04be2964034409b809202c204bc0750002013c3118412811300040278623080501d60378075010f00040278623015901d6000825f0209019e1c884f9076e132c0444049972e013a01cce0318aa034a000c0010152013a000c0670092020401c803b000201d42108383099602ac2048033027a01bc05c8e0280df422402740498076020c05380c48073000402783c3041200e402783c30076019c06290cf016201bc024841280df03846f24049827a132c0658549010d00e601c80670002013c1e18431074e043c528849b13e23abc24b837d0a36443486e83e1189a129400b8b3103a6230427380a50c560d34095814b09262b2456e85cd15bd000608780010106019c01c809b00de029c0278b971c0e025c0108e030bb218c40d74021809e2e5c70383cf012e035c2088a51004219f403a8db707d201240508dec814f013c2658b97019e1524058406f8136020c03380390156013c5cb80c9079e029c05d806f0822008433e8a5101660fa405b80490186028606081e50e663e4c0508cd080df01bc063409b8106019c04d80c5082604f40658103013d026e04180670136031201ac4090069026e209804f079e04f42048411099611a408a80d909f1019e03380828077043c01d406780ce013c089809b00d1019e033811384fe013a033c1130072019a08ac54500a2113a033c06708420e0c087803b018a032c2658409006604f4098809480cf013c20683c900860e642108383021e163400080630812132c2b98473009e119c02280c5013e3e2c808806d0132019c05790170129044e154804e807300e4027410f949a013a082cc5500d1040e21385d9081600dc800817c81fb2dac5a9834312d23fa207bc63b0013177c0fa859d001102760bb80188003000404e40ed8bb63c1a033c411018100c6168813b006607d481681272171002601880090dc1019605480398ce61984032806701da03dc0fc858f01fa07e401c8c9081fb03b4639403983f20874322857d174a00e406f81ea81ef0f3c757806481db09fc032caf90072019464580ed0aca327a076c55f00ce321464c8c7301da318a05cc13101710146028843301fa2e5c0584051809e03ec028800f003d014607d81bd081203ec07b8103009e10e404881f70996063402881da82072b5c0ce40fd81f6152407e8433010503f607d873d09ca004a07dc43d085e013a017c351005d03e621e814481ef003c02740ef80d2047c04a40ed88020e040c340eb9956045a001c04f000617d423b81a881d311fc00140e780f6047206cc8470f4e1f8a006c00d11bd035e0068c3681a7003469940d1801a3472065c00d1a0d03260068cec818f003467440c5801a3372061c00d19c502ee0068c2c8173003468840b7801a339a059c00d19bd02c60068d0a815f003467c40ad801a33f2055c00d19c9029e0068cea813f0034684409d801a34ea04cc00d19f5025e0068d2e812b003467b4089801a34c2041c00d1a0902060068d2a80eb00346924069801a33fa031c00d19e901360068d0c808b00346194039801a30c2001c069009e000c00a819880070634027800f008a076c01c880f009e01a40d485f503ea0064001804f00d206a42fa8037080a014c21e8655098a409c3f7808b217222640ee403980d2013c007804d000600e426d903e8073000c0348063208e00e40d481db01fe022c0de8381080a109c07c403980d2018c00181a903b6022c0de8381080a177c0fa8427030609940ee80390345018e0cc804e808f109c31f80fc8007000c03483a50096006c023802b03b5011e00581ed00d63c8c0ee401b809e003c0224003809e003c022804b00d20e9400181dd03b6006c03a81a9006e011c3ce83bf0379011e03f804700d5014663e80508037076c034804b074a002c00d81a9037a00dc01ac3bf2101006e0058069074a10d40d4808b012200dc01a400383b6006c001804a80370b9c025804f001e014c04081bd087a056409a84df02aa0d2478186d100363f440d986670a86018c06b84a3029e03ec07b408183520e040ba40758502013a035c13d034501a602781390086003c1e680eb072d018e1ef83db18762a32030c7071006075c0b14059825e068a028c861023d013e006809c8097067c000c001007b00f46f14021879e0f5432781cf0082078c01080b7057e3ed201ec00d001e340a000c19b0002104401d8433016100060008e2080770034681403184ee047a000c00d1a06066c0008c8702f500060cd80311c1600046ff4031881643840f890e70b3637fc31a85d90afa17cc42a882711de10d470f40258ce219742c38082804718fc7844011814e05041348120801b00ec01181db004a00c401e803b04be0034069804b1b950036018825f004a00ec100803104be0034012803d007636dc008816c809702b40c74025804600c4025803b079a3f7c01e802480973d9c1ed847f0196247a018c03b0062229a01ec03d001a073c01d80311236229a01ec03d0076024201ec03b031a00ec01881a3001a02ac00881a8807729340118031007a00ec12f8d60807700f401180311ac200f4031800d1d5206fc1ea803d00b2008c01d8dc3076e02546eb403d806200f40258d5b04be382a025c03d001a0e7c027403d80b202a40068031007a0f3c6ae8e0107aa1fa412f8dbf0096086c706403d8812))) (q (q (ReplayFast.packedGroup 6 0x34002806501020082007c003079e026a006c0010cb2198c388400b8002003c00140058006011439e800b0002000c0228053009e1cf404a8005003a1aa4026806500220f3c040801900e6003c00b802f1336015489b873708222c14006801302962aa4859832700f5004e0008073002e00640948097029e042c81b8322801b000409680e2800b00140098ab900062dc400083cf0032003403340138002000c009800f00ca01142ac80a1079e280c059401380060f3c0098019821200fc03840138002000c0228053009e053c0a5801900061cf4002801317460f3c5b8802317761d845db4023897e27b403b401980ca0cdc65686a7010203ca009c001002600f42a4806880272dc4006c231176d00160028003008a1cf4005c05f058a02bc83f400580060f3c00580050222000a005c001000a1a9c0018065008a00dc1658053009e02241e780b30296124c559874f155100164d680b4800700140048053009201ac4108003000f1e740498eab014900160008005002a012a002c0010336071c024801b0c8e0024019806b01da0632001c0010e7a000c0de80490336208420484cb0f46069c0678ed30dbe06a427c81c700860f340ad4003802600060008a4d0005000620b808f000e203c024818d002a076c00d80150c7e07d400080ff008e44040de87d90fb6002c02987c30f4a016404580930052028c0a880568003001c00a80010e1e105c0f3809d01562d4c00283551636269a003c0010e1e001c196873d002a006c17384170bd613940068573031a01240ed8c6f006607d400c81a9004603fc0f3858b0c123ef431d8b5316d62ed402983a30ca22eb4448859d0fca02440c4803b16b611840434023880a006c880802b0fae0164775913302e100660008049006606340bb801901fd0036637810c800f0054000870f082e0d9c1b68c6f039206340248033000e03fc0068043032e006600a81db003607d42ef8f6b0fae1f242b981c120750036000801503b6006c0c6836706da31bc0e4800701fe06a4202802b025a016426d8106800f014c000870f082e079c01281730b1601042eb8083007201bc027806108be027a000ca4d0012005400d80070002105c0de81db016202a431d85fb156602b40a440078002001c20b9045149a006c0ee8049037a076c0c68031015a022a000c00d0abe003428c800100321584407400180023e6420b80070046014c0218075072e11d402e860880470a3c14f805b0e35000600a801b076600b4011819303a203dc000402d8012077400a858d1f6e006c02481db01fe00b412e863b098e0f045e5859d012100b600d804903b603fc31d81c10f1d008e00384170c06029c0168b36801b105c0508023001900b604284748047002400384170a2211dc55e8148801b00b40048007004615cc407800d08ce06a405881fc804700b420b860312ae17942f1847108f231bc33a810d03b1001e20b800701421c0c4078007005a0054381841718de07240de80a909aa01e4247807c800f1bdc38185030132154c399855f0036018c00381bd03b6008c407405f811a017a057c08d015d0206022805301020f3c0208073009d019e033803c8167014c01f804f00de01ce039819100e101e607d8078804b1994012405980120162058c00903e501c6029807080e7014c03940498012068a01dc03b00920ec2057c2c300bd019e09e8066811f01148a940559cca450402a40098012097c0484009801203a40d44009811e00540ed801b015e18ec004818c815f014c268400d82021c0c0ab400b801a002a000c0eb000102b614080008157003407e40a981ce0002002c00501f20002053c00d0371007e006801e800f003400340a5817e0002050c453000102360468000813f001407a409b9d8e000204cc0f10001025e1068000812b1fbc0004093a04e0002047c5f50001022679c8000810f0014072408581be0002041c00501b50206870800080f700345424075800a0332037cee5000101a60068de480cf00346a84063801a0de202fc00d06f5017600681e880b700340ea405380a6000202ac0930001013e0478000809b27dc000404988720002022c433000100ee02f800080230f2c00840398002003414e805b046500de000805d035a27da017c005000203740178092804300340f540118002010c029840d05520924847400f8002003c0008559087a0e74000801105f6146c1be80211046124c0f58ab08043052c84e8000802300042ac806500a6283c870916500820f3c5019092801b003c000400b83020002002c07b00030004002800b04be021c2f581048017012400280af01120284058400580c600e4057804f082200ec03783cf0002042401f80490c46019405483d514a201dc5ae87e9022a43740df81cb1d4a0154005800500420202005c001007e013c01d84e500ca003400580450021001601b8409000201fc3d287a10f461f2c7758ed300ce119c06a8259059a21d40e28005076e013201cc001009e188c068825f0071018e0658089006e01a4037809f00c616040e084f3012901a604480370702013c01d840900de0f3c00081090092139404f80b100d2003404c807f0f5a1e94041884b086a03ba034c09f0812000402781e7111e021404a808b00d203bc2ef84cd0846207a037c06f0196026c04b8075015e02862be803b0002) (ReplayFast.packedGroup 3 0x6c63780490392076c0358033104210243d2879d0f421e8c3ed8eab0f623b4c00781a9082a010c1e6800d073215bc7cc800508ce11cc07f817f220202f4045400f8012007c00a80130092076c019806b001d004e000819a801f06f401a818c801b00040cd8409009210547cc856f073203fc233857300d90016000819b009220843d18ed3081203ec1ed8051037a132c06784f90352119c02183968007000c002800b879e0062002c00500060194022873d001a002c1e7800f002e004c04086a7004d005e02f80af0349004e0018005079e0084208809a801f019402286a9005e02042088020801b1cf4001800f0822)) (q (ReplayFast.packedGroup 2 0xa000c001001a0022000c005000e00040078bf700210016005800480130024040800480270f3c0024003a19e0012000c00300023892003c0070006381a008c0031ac5003e0018dc4801b000c650400980ca0012003c011000b0004002800900a6066c024840900d600cc003807e800b007c00a80090026) (ReplayFast.packedGroup 0 0x10026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29294 : (runProg 6 (evenMask 217) (s29294,get4 s29294 0) p29294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h16 h22 h52 h68 h70 h80 h85 h108 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s29294 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1170,Z4584,Z1170,Z1170⟩,⟨(R u37 Z1910 37),Z5816,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2797,(R (R Z7448 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨Z300,Z3862,Z300,Z300⟩,⟨(R u27 Z1369 27),Z4910,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2160,(R (R Z6320 u16 16) u80 80),Z2160,Z2160⟩,⟨(R u57 Z2952 57),Z7771,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R (R Z591 u4 4) u16 16) u44 44),Z4190,(R (R (R Z591 u4 4) u16 16) u44 44),(R (R (R Z591 u4 4) u16 16) u44 44)⟩,⟨Z1528,(R Z5231 u120 120),Z1528,Z1528⟩,⟨Z2355,(R (R Z7074 u16 16) u80 80),Z2355,Z2355⟩,Z3197⟩,⟨⟨Z910,Z4410,Z910,Z910⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5471 u22 22),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2557 52),Z7267,(R u52 Z2557 52),(R u52 Z2557 52)⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3663,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u8 Z1207 8),Z4620,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u37 Z1969 37),Z5866,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2832,(R (R Z7476 u16 16) u80 80),Z2832,Z2832⟩⟩,⟨⟨Z406,Z3885,Z406,Z406⟩,⟨(R u91 Z1392 91),(R Z5084 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2253 108),(R (R Z6348 u16 16) u80 80),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z656,(R Z4256 u22 22),Z656,Z656⟩,⟨Z1546,(R (R Z5323 u22 22) u120 120),Z1546,Z1546⟩,⟨Z2389,Z7118,Z2389,Z2389⟩,Z3233⟩,⟨⟨Z935,Z4460,Z935,Z935⟩,⟨Z1773,(R Z5492 u22 22),Z1773,Z1773⟩,⟨Z2639,(R Z7324 u85 85),Z2639,Z2639⟩,Z3375⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3742,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z1251 u72 72) u120 120),Z4662,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2011,Z6177,Z2011,Z2011⟩,⟨(R u52 Z2870 52),Z7540,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z484,(R Z4106 u120 120),Z484,Z484⟩,⟨(R u91 Z1424 91),Z5116,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2269 108),Z6538,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z703,Z4306,Z703,Z703⟩,⟨(R u91 Z1580 91),Z5401,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2433,Z7171,Z2433,Z2433⟩,Z3266⟩,⟨⟨(R u52 Z1002 52),Z4504,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u68 Z1848 68),Z5545,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u52 Z2658 52),(R (R Z7408 u16 16) u80 80),(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3820,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1329,(R Z4696 u120 120),Z1329,Z1329⟩,⟨(R u121 Z2106 121),(R (R (R Z6297 u16 16) u80 80) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2934 121),Z7661,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4148,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1496,Z5181,Z1496,Z1496⟩,⟨(R u101 Z2320 101),Z7041,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3173⟩,⟨⟨(R Z772 u80 80),(R (R Z4356 u22 22) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1631 u16 16),(R Z5445 u22 22),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u108 Z2473 108),(R (R Z7200 u16 16) u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3282⟩,⟨⟨Z1132,Z4544,Z1132,Z1132⟩,⟨(R u101 Z1892 101),(R Z5749 u120 120),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2729 101),(R (R Z7426 u16 16) u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3632,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1183,Z4596,Z1183,Z1183⟩,⟨(R u37 (R u6 Z1914 6) 37),(R Z5847 u120 120),(R u37 (R u6 Z1914 6) 37),(R u37 (R u6 Z1914 6) 37)⟩,⟨(R Z2803 u120 120),(R (R Z7453 u16 16) u80 80),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R Z326 u5 5),Z3868,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1379 91),Z5063,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2188,(R (R Z6329 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u57 Z2956 57),Z7806,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4210,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨Z1534,Z5283,Z1534,Z1534⟩,⟨Z2371,(R (R Z7080 u16 16) u80 80),Z2371,Z2371⟩,Z3201⟩,⟨⟨Z918,Z4424,Z918,Z918⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5475 u22 22),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2584,(R (R (R Z7294 u16 16) u80 80) u85 85),Z2584,Z2584⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u8 Z1211 8),Z4632,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u37 Z1973 37),Z5872,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2855 u120 120),(R (R Z7481 u16 16) u80 80),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u65 Z443 65),Z4052,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1396 27),(R Z5091 u22 22),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2257 108),Z6377,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z669,Z4272,Z669,Z669⟩,⟨Z1551,Z5334,Z1551,Z1551⟩,⟨Z2401,Z7131,Z2401,Z2401⟩,Z3245⟩,⟨⟨(R u27 Z954 27),Z4468,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1812,(R Z5497 u22 22),Z1812,Z1812⟩,⟨(R Z2645 u116 116),Z7343,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3750,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4670,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u8 Z2031 8),Z6197,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨(R u52 Z2876 52),(R Z7588 u85 85),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z499,Z4114,Z499,Z499⟩,⟨(R u91 Z1428 91),Z5151,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2276,Z6564,Z2276,Z2276⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R Z4320 u22 22),(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨(R u91 Z1590 91),(R Z5408 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2438,Z7180,Z2438,Z2438⟩,Z3270⟩,⟨⟨(R u68 Z1018 68),Z4518,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u108 Z1855 108),Z5599,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u52 Z2662 52),(R (R (R Z7412 u16 16) u80 80) u85 85),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3825,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1345,Z4708,Z1345,Z1345⟩,⟨Z2135,(R (R Z6302 u16 16) u80 80),Z2135,Z2135⟩,⟨(R u121 Z2938 121),Z7673,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4160,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1501,Z5190,Z1501,Z1501⟩,⟨Z2333,Z7050,Z2333,Z2333⟩,Z3181⟩,⟨⟨Z830,(R Z4366 u22 22),Z830,Z830⟩,⟨Z1641,(R Z5453 u22 22),Z1641,Z1641⟩,⟨(R u121 Z2516 121),Z7207,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3293⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z4552,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u101 Z1896 101),Z5759,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2740 101),(R (R Z7432 u16 16) u80 80),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3639,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1195 u85 85),Z4604,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1934 101),Z5851,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2811,(R (R Z7459 u16 16) u80 80),Z2811,Z2811⟩⟩,⟨⟨(R Z349 u72 72),Z3876,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u91 Z1383 91),(R Z5069 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2198 108),(R (R Z6338 u16 16) u80 80),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z2976 121)⟩,⟨⟨Z628,Z4236,Z628,Z628⟩,⟨Z1538,(R Z5308 u120 120),Z1538,Z1538⟩,⟨Z2378,(R Z7097 u85 85),Z2378,Z2378⟩,Z3205⟩,⟨⟨Z926,Z4442,Z926,Z926⟩,⟨Z1734,(R Z5480 u22 22),Z1734,Z1734⟩,⟨(R Z2589 u116 116),(R (R Z7298 u16 16) u80 80),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3694,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u8 Z1221 8),Z4640,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u101 Z1987 101),(R (R Z6110 u16 16) u80 80),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2861,(R (R Z7488 u16 16) u80 80),Z2861,Z2861⟩⟩,⟨⟨Z465,Z4076,Z465,Z465⟩,⟨(R u27 Z1400 27),(R Z5096 u22 22),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2261 108),Z6449,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R Z3075 u44 44)⟩,⟨⟨Z677,Z4288,Z677,Z677⟩,⟨(R u27 Z1558 27),Z5376,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2407,Z7140,Z2407,Z2407⟩,Z3257⟩,⟨⟨(R u91 Z971 91),Z4486,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1817,(R Z5501 u22 22),Z1817,Z1817⟩,⟨(R u52 Z2650 52),(R (R (R Z7398 u16 16) u80 80) u85 85),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3764,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4678 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2060 u72 72) u120 120),(R (R Z6234 u16 16) u80 80),(R (R Z2060 u72 72) u120 120),(R (R Z2060 u72 72) u120 120)⟩,⟨(R u57 Z2915 57),(R Z7607 u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z507,Z4126,Z507,Z507⟩,⟨Z1455,Z5159,Z1455,Z1455⟩,⟨(R u37 Z2290 37),Z6605,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z3144 121)⟩,⟨⟨Z724,(R Z4336 u22 22),Z724,Z724⟩,⟨(R u91 Z1597 91),(R Z5424 u22 22),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2461 u16 16) u44 44),(R (R Z7190 u16 16) u80 80),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3274⟩,⟨⟨(R u68 Z1029 68),Z4526,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 Z1875 37),Z5705,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u52 Z2666 52),(R (R (R Z7417 u16 16) u80 80) u85 85),(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3512⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3835,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨Z1354,(R Z4716 u120 120),Z1354,Z1354⟩,⟨(R u108 Z2144 108),(R (R Z6308 u16 16) u80 80),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2942 121),Z7695,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4168,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1507,(R Z5213 u22 22),Z1507,Z1507⟩,⟨Z2342,Z7056,Z2342,Z2342⟩,Z3186⟩,⟨⟨(R Z878 u85 85),Z4380,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1650,(R Z5463 u22 22),Z1650,Z1650⟩,⟨Z2537,Z7238,Z2537,Z2537⟩,Z3300⟩,⟨⟨Z1148,Z4566,Z1148,Z1148⟩,⟨(R u101 Z1901 101),Z5776,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2775 u22 22),(R (R Z7438 u16 16) u80 80),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1199,Z4612,Z1199,Z1199⟩,⟨Z1958,(R Z5857 u120 120),Z1958,Z1958⟩,⟨Z2827,(R (R Z7465 u16 16) u80 80),Z2827,Z2827⟩⟩,⟨⟨(R u8 (R u6 Z357 6) 8),Z3881,(R u8 (R u6 Z357 6) 8),(R u8 (R u6 Z357 6) 8)⟩,⟨(R u91 Z1388 91),Z5079,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2222,(R (R Z6342 u16 16) u80 80),Z2222,Z2222⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z642 u5 5),Z4244,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1542,(R Z5318 u22 22),Z1542,Z1542⟩,⟨Z2382,Z7110,Z2382,Z2382⟩,Z3209⟩,⟨⟨Z931,Z4452,Z931,Z931⟩,⟨Z1761,(R Z5488 u22 22),Z1761,Z1761⟩,⟨(R Z2593 u116 116),(R (R Z7304 u16 16) u80 80),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1238,Z4652,Z1238,Z1238⟩,⟨(R u101 Z1997 101),Z6138,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u52 Z2865 52),Z7522,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z478,Z4096,Z478,Z478⟩,⟨(R u27 Z1404 27),(R Z5101 u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2265 108),Z6481,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R Z3100 u116 116)⟩,⟨⟨Z681,(R Z4298 u120 120),Z681,Z681⟩,⟨(R u27 Z1565 27),Z5383,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2429,Z7150,Z2429,Z2429⟩,Z3262⟩,⟨⟨(R u91 Z980 91),Z4496,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u52 Z1824 52),(R Z5506 u22 22),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2654 52),(R (R Z7402 u16 16) u80 80),(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3434⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3813,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1307,Z4686,Z1307,Z1307⟩,⟨(R u57 Z2067 57),Z6291,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2930 121),Z7644,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z511,Z4136,Z511,Z511⟩,⟨Z1477,Z5172,Z1477,Z1477⟩,⟨(R u101 Z2310 101),Z6625,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3158⟩,⟨⟨Z765,(R Z4348 u22 22),Z765,Z765⟩,⟨(R Z1627 u16 16),(R Z5433 u22 22),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u108 Z2466 108),(R (R Z7194 u16 16) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3278⟩,⟨⟨(R (R Z1065 u5 5) u22 22),Z4536,(R (R Z1065 u5 5) u22 22),(R (R Z1065 u5 5) u22 22)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5736,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R u37 Z2703 37),(R (R (R Z7422 u16 16) u80 80) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3522⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u72 72),Z3858,(R (R u68 Z193 68) u72 72),(R (R u68 Z193 68) u72 72)⟩,⟨Z1358,Z4724,Z1358,Z1358⟩,⟨(R u108 Z2155 108),(R (R Z6314 u16 16) u80 80),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2947 57),Z7756,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z587 u4 4) u16 16) u44 44),Z4180,(R (R (R Z587 u4 4) u16 16) u44 44),(R (R (R Z587 u4 4) u16 16) u44 44)⟩,⟨Z1516,(R Z5217 u22 22),Z1516,Z1516⟩,⟨Z2351,(R (R Z7070 u16 16) u80 80),Z2351,Z2351⟩,Z3193⟩,⟨⟨(R Z905 u22 22),Z4398,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R Z1656 u80 80),(R Z5467 u22 22),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2548,Z7255,Z2548,Z2548⟩,Z3309⟩,⟨⟨Z1161,(R Z4576 u120 120),Z1161,Z1161⟩,⟨(R u37 Z1906 37),(R Z5785 u120 120),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R Z2779 u22 22),(R (R Z7443 u16 16) u80 80),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3617,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1180,Z4586,Z1180,Z1180⟩,⟨(R u37 Z1911 37),Z5825,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R Z2800 u120 120),(R (R Z7450 u16 16) u80 80),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u8 Z306 8),Z3863,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u27 Z1372 27),(R Z4953 u22 22),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2161,(R (R Z6325 u16 16) u80 80),Z2161,Z2161⟩,⟨(R u57 Z2953 57),Z7773,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z593 68),Z4192,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1530,Z5233,Z1530,Z1530⟩,⟨Z2358,(R (R Z7076 u16 16) u80 80),Z2358,Z2358⟩,Z3198⟩,⟨⟨Z911,Z4412,Z911,Z911⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5472 u22 22),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2560,Z7270,Z2560,Z2560⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3665,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1208,Z4622,Z1208,Z1208⟩,⟨(R u37 Z1970 37),(R Z5869 u120 120),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2845,(R (R Z7477 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨(R u1 Z411 1),Z3886,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1393 91),Z5085,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2254 108),Z6357,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z665,Z4260,Z665,Z665⟩,⟨Z1548,(R Z5324 u22 22),Z1548,Z1548⟩,⟨Z2392,Z7127,Z2392,Z2392⟩,Z3234⟩,⟨⟨Z936,Z4462,Z936,Z936⟩,⟨Z1786,(R Z5493 u22 22),Z1786,Z1786⟩,⟨(R Z2641 u116 116),Z7335,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3376⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3746,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1252 u72 72) u120 120),Z4664,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2028,Z6185,Z2028,Z2028⟩,⟨(R u52 Z2871 52),Z7544,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z488,(R Z4108 u120 120),Z488,Z488⟩,⟨(R u91 Z1425 91),Z5117,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2270 108),Z6552,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u57 Z3117 57)⟩,⟨⟨Z704,Z4308,Z704,Z704⟩,⟨(R u91 Z1584 91),Z5403,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2434,(R (R Z7173 u16 16) u80 80),Z2434,Z2434⟩,Z3267⟩,⟨⟨(R u52 Z1004 52),Z4512,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u108 Z1849 108),(R Z5577 u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u52 Z2659 52),(R (R Z7409 u16 16) u80 80),(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3821,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1330,Z4698,Z1330,Z1330⟩,⟨(R u121 Z2109 121),(R (R (R Z6298 u16 16) u80 80) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2935 121),Z7662,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4150,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1498 u85 85),(R Z5183 u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2322 101),Z7042,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3174⟩,⟨⟨(R Z773 u80 80),(R Z4358 u22 22),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1632 u16 16),(R Z5448 u22 22),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2475,(R (R Z7201 u16 16) u80 80),Z2475,Z2475⟩,Z3283⟩,⟨⟨Z1134,Z4546,Z1134,Z1134⟩,⟨(R u101 Z1893 101),Z5750,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2732 101),(R (R Z7428 u16 16) u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1184,Z4598,Z1184,Z1184⟩,⟨(R u37 (R u6 Z1915 6) 37),(R Z5848 u120 120),(R u37 (R u6 Z1915 6) 37),(R u37 (R u6 Z1915 6) 37)⟩,⟨Z2804,(R (R Z7455 u16 16) u80 80),Z2804,Z2804⟩⟩,⟨⟨Z346,Z3873,Z346,Z346⟩,⟨(R u91 Z1380 91),Z5065,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2193 u44 44),(R (R Z6330 u16 16) u80 80),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2973 121),Z7810,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z4220,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1535,Z5300,Z1535,Z1535⟩,⟨Z2374,(R (R Z7081 u16 16) u80 80),Z2374,Z2374⟩,Z3202⟩,⟨⟨Z920,Z4426,Z920,Z920⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5477 u22 22) u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2585,(R (R Z7295 u16 16) u80 80),Z2585,Z2585⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u8 Z1218 8),(R Z4634 u120 120),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z1974 37),(R (R Z5894 u16 16) u80 80),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2856 u120 120),(R (R Z7482 u16 16) u80 80),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4064 u22 22),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1397 27),(R Z5092 u22 22),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2258 108),Z6389,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z670,Z4280,Z670,Z670⟩,⟨Z1552,Z5338,Z1552,Z1552⟩,⟨Z2403,Z7132,Z2403,Z2403⟩,Z3246⟩,⟨⟨(R u91 Z964 91),Z4472,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1813,(R Z5498 u22 22),Z1813,Z1813⟩,⟨Z2646,Z7347,Z2646,Z2646⟩,Z3390⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4672,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2032,Z6201,Z2032,Z2032⟩,⟨(R u52 Z2877 52),(R Z7595 u85 85),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z501,Z4116,Z501,Z501⟩,⟨(R u91 Z1429 91),Z5152,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2278 37),Z6569,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R Z4324 u22 22),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R u91 Z1591 91),Z5409,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2443,Z7182,Z2443,Z2443⟩,Z3271⟩,⟨⟨(R u68 Z1021 68),Z4520,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u68 Z1857 68),(R Z5643 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u52 Z2663 52),(R (R (R Z7413 u16 16) u80 80) u85 85),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3829,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨Z1350,(R Z4710 u120 120),Z1350,Z1350⟩,⟨(R Z2138 u44 44),(R (R Z6304 u16 16) u80 80),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2939 121),Z7685,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4162,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1503,(R Z5193 u22 22),Z1503,Z1503⟩,⟨Z2335,Z7051,Z2335,Z2335⟩,Z3182⟩,⟨⟨(R u1 Z836 1),(R Z4368 u22 22),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1643,(R (R Z5460 u22 22) u120 120),Z1643,Z1643⟩,⟨(R u121 Z2523 121),Z7209,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3294⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z4556,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u101 Z1897 101),Z5769,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2753,(R (R Z7433 u16 16) u80 80),Z2753,Z2753⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1196 u85 85),(R Z4606 u120 120),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1936 101),Z5852,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2813,(R (R Z7460 u16 16) u80 80),Z2813,Z2813⟩⟩,⟨⟨(R Z350 u72 72),Z3878,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u91 Z1384 91),Z5072,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2201 108),(R (R Z6339 u16 16) u80 80),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z2977 121)⟩,⟨⟨Z634,(R Z4238 u120 120),Z634,Z634⟩,⟨Z1539,Z5312,Z1539,Z1539⟩,⟨Z2379,(R Z7099 u85 85),Z2379,Z2379⟩,Z3206⟩,⟨⟨Z927,Z4444,Z927,Z927⟩,⟨Z1735,(R Z5481 u22 22),Z1735,Z1735⟩,⟨(R Z2590 u116 116),(R (R Z7299 u16 16) u80 80),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3327⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3707,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1228,Z4642,Z1228,Z1228⟩,⟨(R u101 Z1988 101),(R (R Z6112 u16 16) u80 80),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2862,(R Z7493 u85 85),Z2862,Z2862⟩⟩,⟨⟨Z471,Z4078,Z471,Z471⟩,⟨(R u27 Z1401 27),(R (R Z5098 u22 22) u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2262 108),Z6454,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u108 Z3090 108)⟩,⟨⟨Z678,Z4290,Z678,Z678⟩,⟨(R u27 Z1559 27),Z5377,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2418,Z7142,Z2418,Z2418⟩,Z3258⟩,⟨⟨(R u91 Z973 91),Z4488,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1818,(R (R Z5503 u22 22) u120 120),Z1818,Z1818⟩,⟨(R u52 Z2651 52),(R (R Z7399 u16 16) u80 80),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3799,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4680 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2061 u72 72) u120 120),(R (R Z6236 u16 16) u80 80),(R (R Z2061 u72 72) u120 120),(R (R Z2061 u72 72) u120 120)⟩,⟨(R u57 Z2918 57),(R Z7610 u85 85),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z508,Z4128,Z508,Z508⟩,⟨Z1467,Z5163,Z1467,Z1467⟩,⟨(R u37 Z2291 37),Z6608,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3149 121)⟩,⟨⟨Z739,(R Z4342 u22 22),Z739,Z739⟩,⟨(R u91 Z1598 91),(R (R Z5427 u22 22) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u108 Z2462 108),(R (R Z7191 u16 16) u80 80),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3275⟩,⟨⟨(R u68 Z1032 68),Z4528,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u37 Z1876 37),Z5711,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u52 Z2667 52),(R (R (R Z7418 u16 16) u80 80) u85 85),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3517⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3837,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨Z1355,(R Z4718 u120 120),Z1355,Z1355⟩,⟨(R u108 Z2145 108),(R (R Z6310 u16 16) u80 80),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2943 121),Z7696,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4174 u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1510,(R Z5214 u22 22),Z1510,Z1510⟩,⟨Z2345,Z7067,Z2345,Z2345⟩,Z3187⟩,⟨⟨Z883,Z4384,Z883,Z883⟩,⟨(R Z1653 u80 80),(R Z5464 u22 22),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2541,Z7242,Z2541,Z2541⟩,Z3302⟩,⟨⟨Z1151,Z4568,Z1151,Z1151⟩,⟨(R u101 Z1902 101),(R Z5779 u120 120),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2776 u22 22),(R (R Z7439 u16 16) u80 80),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1200 u85 85),Z4614,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1959 37),Z5860,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2829,(R (R Z7466 u16 16) u80 80),Z2829,Z2829⟩⟩,⟨⟨(R u8 Z363 8),Z3882,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u91 Z1389 91),Z5081,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2250 108),(R (R Z6344 u16 16) u80 80),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z643 u5 5),Z4246,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1543,(R Z5320 u22 22),Z1543,Z1543⟩,⟨Z2383,Z7113,Z2383,Z2383⟩,Z3210⟩,⟨⟨Z932,(R Z4454 u120 120),Z932,Z932⟩,⟨Z1762,(R Z5489 u22 22),Z1762,Z1762⟩,⟨Z2594,(R (R Z7305 u16 16) u80 80),Z2594,Z2594⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1248 u72 72),Z4656,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z1998 101),(R (R Z6173 u16 16) u80 80),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u52 Z2866 52),Z7525,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z480,Z4098,Z480,Z480⟩,⟨(R u91 Z1421 91),Z5106,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2266 108),Z6497,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3105⟩,⟨⟨(R u6 Z688 6),(R Z4300 u120 120),(R u6 Z688 6),(R u6 Z688 6)⟩,⟨(R u27 Z1566 27),Z5384,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2430,Z7161,Z2430,Z2430⟩,Z3263⟩,⟨⟨(R u91 Z982 91),(R Z4498 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u52 Z1830 52),(R Z5507 u22 22),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2655 52),(R (R Z7403 u16 16) u80 80),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3816,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1321,Z4688,Z1321,Z1321⟩,⟨(R u57 Z2070 57),(R (R Z6293 u16 16) u80 80),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2931 121),Z7649,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,⟨Z1483,Z5177,Z1483,Z1483⟩,⟨(R u101 Z2311 101),Z6628,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3160⟩,⟨⟨Z768,(R Z4352 u22 22),Z768,Z768⟩,⟨Z1628,(R (R Z5439 u22 22) u120 120),Z1628,Z1628⟩,⟨(R u108 Z2467 108),(R (R Z7196 u16 16) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3279⟩,⟨⟨(R (R Z1066 u5 5) u22 22),(R Z4538 u120 120),(R (R Z1066 u5 5) u22 22),(R (R Z1066 u5 5) u22 22)⟩,⟨(R u101 Z1889 101),Z5737,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 Z2710 37),(R (R Z7423 u16 16) u80 80),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3524⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3859,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1362 27),Z4726,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2156 108),(R (R Z6316 u16 16) u80 80),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2949 57),Z7766,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4184,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1519,(R Z5219 u22 22),Z1519,Z1519⟩,⟨Z2352,(R (R Z7071 u16 16) u80 80),Z2352,Z2352⟩,Z3194⟩,⟨⟨(R Z906 u22 22),Z4400,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1657 u80 80),(R Z5468 u22 22),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2551,Z7262,Z2551,Z2551⟩,(R Z3311 u120 120)⟩,⟨⟨Z1162,Z4578,Z1162,Z1162⟩,⟨(R u37 Z1907 37),Z5796,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2786,(R (R Z7444 u16 16) u80 80),Z2786,Z2786⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1181,Z4592,Z1181,Z1181⟩,⟨(R u37 (R u6 Z1912 6) 37),Z5840,(R u37 (R u6 Z1912 6) 37),(R u37 (R u6 Z1912 6) 37)⟩,⟨(R Z2801 u120 120),(R (R Z7451 u16 16) u80 80),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u8 Z308 8),Z3864,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u27 Z1377 27),Z4980,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2168,(R (R Z6326 u16 16) u80 80),Z2168,Z2168⟩,⟨(R u57 Z2954 57),Z7774,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4200,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1531,Z5234,Z1531,Z1531⟩,⟨Z2367,(R (R Z7077 u16 16) u80 80),Z2367,Z2367⟩,Z3199⟩,⟨⟨Z913,Z4416,Z913,Z913⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5473 u22 22),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2573,Z7280,Z2573,Z2573⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3666,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u8 Z1209 8),Z4626,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u37 Z1971 37),(R Z5870 u120 120),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2850,(R (R Z7478 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z434 65),Z3951,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,Z5086,Z1394,Z1394⟩,⟨(R u108 Z2255 108),Z6362,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z666,Z4264,Z666,Z666⟩,⟨Z1549,(R Z5325 u22 22),Z1549,Z1549⟩,⟨Z2394,Z7128,Z2394,Z2394⟩,Z3239⟩,⟨⟨(R u27 Z941 27),Z4464,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1788,(R (R Z5495 u22 22) u120 120),Z1788,Z1788⟩,⟨(R Z2642 u116 116),Z7338,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3747,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1253 u72 72) u120 120),Z4666,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u8 Z2029 8),Z6194,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u52 Z2872 52),(R Z7568 u85 85),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z497,Z4110,Z497,Z497⟩,⟨(R u91 Z1426 91),(R Z5123 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2272 108),Z6558,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z707,Z4312,Z707,Z707⟩,⟨(R u91 Z1585 91),(R Z5404 u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2435,Z7177,Z2435,Z2435⟩,Z3268⟩,⟨⟨(R Z1010 u4 4),Z4514,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u68 Z1851 68),(R Z5583 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u52 Z2660 52),(R (R Z7410 u16 16) u80 80),(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3447⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3823,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1331,Z4700,Z1331,Z1331⟩,⟨Z2112,(R (R (R Z6300 u16 16) u80 80) u85 85),Z2112,Z2112⟩,⟨(R u121 Z2936 121),Z7664,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4152,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1499 u85 85),Z5184,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2329,Z7043,Z2329,Z2329⟩,Z3178⟩,⟨⟨(R Z774 u80 80),(R Z4360 u22 22),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1634,(R (R Z5450 u22 22) u120 120),Z1634,Z1634⟩,⟨(R u108 Z2478 108),Z7205,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3284⟩,⟨⟨Z1136,Z4548,Z1136,Z1136⟩,⟨(R u101 Z1894 101),Z5751,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2734 101),(R (R Z7429 u16 16) u80 80),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3635,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1193,Z4600,Z1193,Z1193⟩,⟨(R u101 Z1932 101),(R Z5849 u120 120),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R Z2805 u120 120),(R (R Z7456 u16 16) u80 80),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R Z347 u72 72),Z3874,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u91 Z1381 91),Z5066,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2194 u44 44),(R (R Z6332 u16 16) u80 80),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2974 121),Z7815,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z618,Z4230,Z618,Z618⟩,⟨Z1536,(R Z5303 u120 120),Z1536,Z1536⟩,⟨Z2376,Z7086,Z2376,Z2376⟩,Z3203⟩,⟨⟨Z922,Z4428,Z922,Z922⟩,⟨Z1712,(R Z5478 u22 22),Z1712,Z1712⟩,⟨Z2586,(R (R Z7296 u16 16) u80 80),Z2586,Z2586⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1219,(R Z4636 u120 120),Z1219,Z1219⟩,⟨(R u101 Z1985 101),Z6104,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2858,(R (R Z7486 u16 16) u80 80),Z2858,Z2858⟩⟩,⟨⟨Z455,Z4068,Z455,Z455⟩,⟨(R u27 Z1398 27),(R Z5093 u22 22),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2259 108),(R Z6405 u85 85),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z671,Z4284,Z671,Z671⟩,⟨Z1553,(R Z5348 u120 120),Z1553,Z1553⟩,⟨Z2404,Z7134,Z2404,Z2404⟩,Z3247⟩,⟨⟨(R u91 Z967 91),Z4478,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1814,(R (R Z5499 u22 22) u120 120),Z1814,Z1814⟩,⟨(R u52 Z2648 52),Z7352,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3762,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4674,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2058 u120 120),Z6221,(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨(R u52 Z2878 52),(R Z7597 u85 85),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z504,Z4118,Z504,Z504⟩,⟨(R u91 Z1430 91),(R Z5153 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2285 37),Z6572,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3142 121)⟩,⟨⟨(R (R Z721 u70 70) u80 80),(R Z4328 u22 22),(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u91 Z1592 91),(R Z5412 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2449,(R (R Z7188 u16 16) u80 80),Z2449,Z2449⟩,Z3272⟩,⟨⟨Z1026,Z4522,Z1026,Z1026⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5678,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R u52 Z2664 52),(R (R (R Z7414 u16 16) u80 80) u85 85),(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3496⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3830,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1351,(R Z4712 u120 120),Z1351,Z1351⟩,⟨(R Z2140 u44 44),(R (R Z6305 u16 16) u80 80),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2940 121),Z7688,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4164,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1504,Z5202,Z1504,Z1504⟩,⟨Z2339,Z7052,Z2339,Z2339⟩,Z3183⟩,⟨⟨(R u65 Z859 65),Z4372,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1645,(R Z5461 u22 22),Z1645,Z1645⟩,⟨(R u121 Z2525 121),(R Z7218 u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3296⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z4562,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u101 Z1898 101),Z5774,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2764,(R (R Z7434 u16 16) u80 80),Z2764,Z2764⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1197 u85 85),(R Z4608 u120 120),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1937 101),(R Z5853 u120 120),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2815,(R (R Z7462 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨Z352,Z3879,Z352,Z352⟩,⟨(R u91 Z1385 91),(R Z5073 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2203 108),(R (R Z6340 u16 16) u80 80),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z639 u5 5),(R Z4240 u120 120),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1540,(R Z5315 u22 22),Z1540,Z1540⟩,⟨Z2380,Z7108,Z2380,Z2380⟩,Z3207⟩,⟨⟨Z929,Z4446,Z929,Z929⟩,⟨Z1737,(R Z5483 u22 22),Z1737,Z1737⟩,⟨(R Z2591 u116 116),(R (R Z7301 u16 16) u80 80),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3331⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3708,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1229,Z4644,Z1229,Z1229⟩,⟨(R u101 Z1995 101),Z6122,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2863,Z7512,Z2863,Z2863⟩⟩,⟨⟨Z472,Z4080,Z472,Z472⟩,⟨(R u27 Z1402 27),(R Z5099 u22 22),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2263 108),Z6456,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u108 Z3094 108)⟩,⟨⟨(R u6 Z679 6),Z4292,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u27 Z1560 27),(R Z5378 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2424,Z7146,Z2424,Z2424⟩,Z3259⟩,⟨⟨(R u91 Z977 91),Z4490,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1819,(R (R Z5504 u22 22) u120 120),Z1819,Z1819⟩,⟨(R u52 Z2652 52),(R (R Z7400 u16 16) u80 80),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3432⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3810,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4682,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2062 u72 72) u120 120),Z6249,(R (R Z2062 u72 72) u120 120),(R (R Z2062 u72 72) u120 120)⟩,⟨(R u57 Z2925 57),Z7635,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z509,(R Z4130 u22 22),Z509,Z509⟩,⟨Z1469,Z5165,Z1469,Z1469⟩,⟨(R u101 Z2304 101),Z6609,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z761,(R Z4344 u22 22),Z761,Z761⟩,⟨Z1606,(R Z5428 u22 22),Z1606,Z1606⟩,⟨Z2463,(R (R Z7192 u16 16) u80 80),Z2463,Z2463⟩,Z3276⟩,⟨⟨(R Z1037 u116 116),Z4530,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1880 37),(R Z5734 u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u52 Z2670 52),(R (R (R Z7420 u16 16) u80 80) u85 85),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3519⟩⟩,⟨⟨⟨(R u68 Z191 68),Z3841,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨Z1356,(R Z4720 u120 120),Z1356,Z1356⟩,⟨Z2148,(R (R Z6312 u16 16) u80 80),Z2148,Z2148⟩,⟨(R u121 Z2945 121),Z7742,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z565,(R Z4176 u120 120),Z565,Z565⟩,⟨Z1512,(R Z5215 u22 22),Z1512,Z1512⟩,⟨Z2348,(R (R Z7068 u16 16) u80 80),Z2348,Z2348⟩,Z3188⟩,⟨⟨Z898,Z4386,Z898,Z898⟩,⟨Z1654,(R Z5465 u22 22),Z1654,Z1654⟩,⟨(R u52 Z2542 52),Z7251,(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3303⟩,⟨⟨Z1152,Z4572,Z1152,Z1152⟩,⟨(R u101 Z1903 101),Z5780,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2777 u22 22),(R (R Z7441 u16 16) u80 80),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1201,Z4616,Z1201,Z1201⟩,⟨(R u37 Z1960 37),(R Z5863 u120 120),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2830,(R (R Z7467 u16 16) u80 80),Z2830,Z2830⟩⟩,⟨⟨(R u8 (R u6 Z369 6) 8),Z3883,(R u8 (R u6 Z369 6) 8),(R u8 (R u6 Z369 6) 8)⟩,⟨(R u91 Z1390 91),Z5082,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2251 108),(R (R Z6345 u16 16) u80 80),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z2982 121)⟩,⟨⟨Z645,Z4248,Z645,Z645⟩,⟨Z1544,(R Z5321 u22 22),Z1544,Z1544⟩,⟨Z2385,Z7115,Z2385,Z2385⟩,Z3211⟩,⟨⟨Z933,(R Z4456 u120 120),Z933,Z933⟩,⟨Z1763,(R (R Z5490 u22 22) u120 120),Z1763,Z1763⟩,⟨(R u52 Z2600 52),(R (R Z7306 u16 16) u80 80),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1249 u120 120),(R Z4658 u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z1999 101),(R (R Z6174 u16 16) u80 80),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2867,Z7528,Z2867,Z2867⟩⟩,⟨⟨Z481,Z4100,Z481,Z481⟩,⟨(R u91 Z1422 91),Z5109,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2267 108),Z6509,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u6 Z689 6),Z4302,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R u27 Z1571 27),Z5388,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2431,Z7162,Z2431,Z2431⟩,Z3264⟩,⟨⟨Z985,(R Z4500 u120 120),Z985,Z985⟩,⟨Z1845,(R Z5508 u22 22),Z1845,Z1845⟩,⟨(R u52 Z2656 52),(R (R Z7405 u16 16) u80 80),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1324,Z4690,Z1324,Z1324⟩,⟨(R u121 Z2093 121),(R (R Z6294 u16 16) u80 80),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2932 121),Z7650,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4144,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1494 u85 85),(R Z5179 u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2316 101),(R (R Z7038 u16 16) u80 80),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3161⟩,⟨⟨Z770,(R (R Z4354 u22 22) u120 120),Z770,Z770⟩,⟨(R Z1629 u16 16),(R Z5441 u22 22),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2469,(R (R Z7197 u16 16) u80 80),Z2469,Z2469⟩,Z3280⟩,⟨⟨(R (R Z1067 u5 5) u22 22),(R Z4540 u120 120),(R (R Z1067 u5 5) u22 22),(R (R Z1067 u5 5) u22 22)⟩,⟨(R u101 Z1890 101),(R Z5747 u120 120),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2714 37),(R (R Z7424 u16 16) u80 80),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3525⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3860,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1363 27),Z4728,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2157 108),(R (R Z6317 u16 16) u80 80),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2950 57),Z7767,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4186,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R Z1522 u22 22),(R Z5221 u22 22),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2353,(R (R Z7072 u16 16) u80 80),Z2353,Z2353⟩,Z3195⟩,⟨⟨(R Z908 u22 22),Z4404,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1658 u80 80),(R (R Z5469 u22 22) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u52 Z2553 52),Z7263,(R u52 Z2553 52),(R u52 Z2553 52)⟩,(R Z3312 u120 120)⟩,⟨⟨Z1163,Z4580,Z1163,Z1163⟩,⟨(R u37 Z1908 37),Z5805,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2788,(R (R Z7445 u16 16) u80 80),Z2788,Z2788⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1182,Z4594,Z1182,Z1182⟩,⟨(R u37 Z1913 37),Z5841,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z2802 u120 120),(R (R Z7452 u16 16) u80 80),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u8 Z310 8),Z3866,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u91 Z1378 91),Z5003,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2170,(R (R Z6328 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u57 Z2955 57),Z7789,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z605 68),Z4204,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1533,(R Z5273 u120 120),Z1533,Z1533⟩,⟨Z2368,(R (R Z7079 u16 16) u80 80),Z2368,Z2368⟩,Z3200⟩,⟨⟨Z914,Z4420,Z914,Z914⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5474 u22 22),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2574,(R (R Z7293 u16 16) u80 80),Z2574,Z2574⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3668,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1210,Z4628,Z1210,Z1210⟩,⟨(R u37 Z1972 37),(R Z5871 u120 120),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2853 u120 120),(R (R Z7480 u16 16) u80 80),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3963,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1395 27),(R Z5088 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2256 108),Z6363,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z668,Z4270,Z668,Z668⟩,⟨Z1550,(R Z5326 u22 22),Z1550,Z1550⟩,⟨Z2398,Z7129,Z2398,Z2398⟩,Z3241⟩,⟨⟨(R u27 Z945 27),Z4466,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1799,(R Z5496 u22 22),Z1799,Z1799⟩,⟨(R Z2644 u116 116),Z7341,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3749,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1254,Z4668,Z1254,Z1254⟩,⟨(R u8 Z2030 8),Z6196,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2874,(R Z7570 u85 85),Z2874,Z2874⟩⟩,⟨⟨Z498,Z4112,Z498,Z498⟩,⟨(R u91 Z1427 91),Z5139,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2275 108),Z6562,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z716,(R Z4316 u22 22),Z716,Z716⟩,⟨(R u91 Z1586 91),Z5405,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2437,Z7178,Z2437,Z2437⟩,Z3269⟩,⟨⟨Z1016,Z4516,Z1016,Z1016⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5584,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u52 Z2661 52),(R (R (R Z7411 u16 16) u80 80) u85 85),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3824,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1344,Z4704,Z1344,Z1344⟩,⟨Z2117,(R (R Z6301 u16 16) u80 80),Z2117,Z2117⟩,⟨(R u121 Z2937 121),Z7665,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4156,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1500,(R Z5187 u120 120),Z1500,Z1500⟩,⟨Z2332,Z7044,Z2332,Z2332⟩,Z3180⟩,⟨⟨(R Z775 u80 80),(R Z4364 u22 22),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1636,(R Z5451 u22 22),Z1636,Z1636⟩,⟨(R Z2485 u80 80),Z7206,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3291⟩,⟨⟨Z1139,Z4550,Z1139,Z1139⟩,⟨(R u101 Z1895 101),Z5752,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2738 101),(R (R Z7431 u16 16) u80 80),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3637,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1194,Z4602,Z1194,Z1194⟩,⟨(R u101 Z1933 101),Z5850,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2806,(R (R Z7458 u16 16) u80 80),Z2806,Z2806⟩⟩,⟨⟨(R Z348 u72 72),Z3875,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u91 Z1382 91),Z5067,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2197 108),(R (R Z6337 u16 16) u80 80),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2975 121),Z7816,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z621,Z4234,Z621,Z621⟩,⟨Z1537,Z5305,Z1537,Z1537⟩,⟨Z2377,(R Z7095 u85 85),Z2377,Z2377⟩,Z3204⟩,⟨⟨Z924,Z4436,Z924,Z924⟩,⟨Z1726,(R Z5479 u22 22),Z1726,Z1726⟩,⟨(R Z2588 u116 116),(R (R Z7297 u16 16) u80 80),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u8 Z1220 8),Z4638,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u101 Z1986 101),(R (R Z6109 u16 16) u80 80),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u52 Z2860 52),(R (R Z7487 u16 16) u80 80),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z459,Z4072,Z459,Z459⟩,⟨(R u27 Z1399 27),(R Z5095 u22 22),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2260 108),(R Z6420 u85 85),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3052⟩,⟨⟨(R u6 Z676 6),Z4286,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u27 Z1554 27),Z5361,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2406,Z7135,Z2406,Z2406⟩,Z3252⟩,⟨⟨(R u91 Z970 91),Z4480,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1815,(R Z5500 u22 22),Z1815,Z1815⟩,⟨(R u52 Z2649 52),Z7396,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4676,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2059 u72 72),(R (R Z6233 u16 16) u80 80),(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨Z2883,(R Z7606 u85 85),Z2883,Z2883⟩⟩,⟨⟨Z506,Z4124,Z506,Z506⟩,⟨Z1447,Z5154,Z1447,Z1447⟩,⟨(R u37 Z2287 37),Z6577,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 Z3143 121)⟩,⟨⟨(R (R Z723 u70 70) u80 80),(R Z4332 u22 22),(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨(R u91 Z1596 91),(R Z5414 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R (R Z7189 u16 16) u80 80) u85 85),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3273⟩,⟨⟨(R u68 Z1027 68),Z4524,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u108 (R u68 Z1862 68) 108),Z5695,(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨(R u52 Z2665 52),(R (R (R Z7415 u16 16) u80 80) u85 85),(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3508⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3833,(R (R u68 Z188 68) u72 72),(R (R u68 Z188 68) u72 72)⟩,⟨Z1353,(R Z4714 u120 120),Z1353,Z1353⟩,⟨(R Z2141 u44 44),(R (R Z6306 u16 16) u80 80),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2941 121),Z7691,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4166,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1506,(R Z5212 u22 22),Z1506,Z1506⟩,⟨Z2341,(R (R Z7053 u16 16) u80 80),Z2341,Z2341⟩,Z3184⟩,⟨⟨(R u65 Z866 65),Z4376,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1647,(R Z5462 u22 22),Z1647,Z1647⟩,⟨(R u121 Z2529 121),Z7233,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3297⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z4564,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u101 Z1899 101),(R Z5775 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2774,(R (R Z7436 u16 16) u80 80),Z2774,Z2774⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1198 u85 85),Z4610,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1939 101),Z5854,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2824,(R (R Z7463 u16 16) u80 80),Z2824,Z2824⟩⟩,⟨⟨(R u8 (R u6 Z356 6) 8),Z3880,(R u8 (R u6 Z356 6) 8),(R u8 (R u6 Z356 6) 8)⟩,⟨(R u91 Z1387 91),Z5078,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2205 108),(R (R Z6341 u16 16) u80 80),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z640 u5 5),Z4242,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1541,(R Z5317 u22 22),Z1541,Z1541⟩,⟨Z2381,Z7109,Z2381,Z2381⟩,Z3208⟩,⟨⟨Z930,Z4448,Z930,Z930⟩,⟨Z1760,(R Z5487 u22 22),Z1760,Z1760⟩,⟨Z2592,(R (R Z7302 u16 16) u80 80),Z2592,Z2592⟩,Z3337⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3713,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1232,Z4650,Z1232,Z1232⟩,⟨(R u101 Z1996 101),Z6132,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u52 Z2864 52),Z7521,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z475,Z4094,Z475,Z475⟩,⟨(R u27 Z1403 27),(R Z5100 u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2264 108),Z6462,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u108 Z3097 108)⟩,⟨⟨(R u6 Z680 6),Z4296,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u27 Z1564 27),Z5379,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2427,Z7149,Z2427,Z2427⟩,Z3260⟩,⟨⟨(R u91 Z979 91),Z4492,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u52 Z1821 52),(R (R Z5505 u22 22) u120 120),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2653 52),(R (R Z7401 u16 16) u80 80),(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3433⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3811,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4684,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2063 u72 72) u120 120),Z6254,(R (R Z2063 u72 72) u120 120),(R (R Z2063 u72 72) u120 120)⟩,⟨(R u57 Z2929 57),Z7643,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z510,(R Z4132 u22 22),Z510,Z510⟩,⟨Z1470,Z5171,Z1470,Z1470⟩,⟨(R u101 Z2307 101),Z6624,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3155⟩,⟨⟨Z764,(R Z4346 u22 22),Z764,Z764⟩,⟨Z1621,(R Z5429 u22 22),Z1621,Z1621⟩,⟨Z2464,(R (R Z7193 u16 16) u80 80),Z2464,Z2464⟩,Z3277⟩,⟨⟨(R (R Z1063 u5 5) u22 22),Z4532,(R (R Z1063 u5 5) u22 22),(R (R Z1063 u5 5) u22 22)⟩,⟨(R u37 Z1885 37),Z5735,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2700,(R (R (R Z7421 u16 16) u80 80) u85 85),Z2700,Z2700⟩,Z3521⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u72 72),Z3854,(R (R u68 Z192 68) u72 72),(R (R u68 Z192 68) u72 72)⟩,⟨Z1357,Z4722,Z1357,Z1357⟩,⟨(R u108 Z2154 108),(R (R Z6313 u16 16) u80 80),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2946,Z7745,Z2946,Z2946⟩⟩,⟨⟨(R (R Z586 u4 4) u16 16),Z4178,(R (R Z586 u4 4) u16 16),(R (R Z586 u4 4) u16 16)⟩,⟨Z1513,(R Z5216 u22 22),Z1513,Z1513⟩,⟨Z2350,(R (R (R Z7069 u16 16) u80 80) u85 85),Z2350,Z2350⟩,Z3192⟩,⟨⟨(R Z904 u22 22),Z4396,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1655 u80 80),(R Z5466 u22 22),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u52 Z2544 52),Z7254,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3306⟩,⟨⟨Z1158,(R Z4574 u120 120),Z1158,Z1158⟩,⟨(R u101 Z1904 101),(R Z5783 u120 120),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2778 u22 22),(R (R Z7442 u16 16) u80 80),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1206,Z4618,Z1206,Z1206⟩,⟨(R u37 Z1961 37),(R Z5865 u120 120),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2831,(R (R Z7474 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨(R (R u8 (R Z378 u4 4) 8) u16 16),Z3884,(R (R u8 (R Z378 u4 4) 8) u16 16),(R (R u8 (R Z378 u4 4) 8) u16 16)⟩,⟨(R u91 Z1391 91),Z5083,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2252 108),(R (R Z6346 u16 16) u80 80),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z647,Z4250,Z647,Z647⟩,⟨Z1545,(R Z5322 u22 22),Z1545,Z1545⟩,⟨Z2388,Z7116,Z2388,Z2388⟩,Z3219⟩,⟨⟨Z934,Z4458,Z934,Z934⟩,⟨Z1765,(R Z5491 u22 22),Z1765,Z1765⟩,⟨Z2632,Z7319,Z2632,Z2632⟩,Z3373⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3724,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z4660 u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u101 Z2000 101),(R (R Z6176 u16 16) u80 80),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2868,Z7531,Z2868,Z2868⟩⟩,⟨⟨Z483,Z4104,Z483,Z483⟩,⟨(R u91 Z1423 91),Z5113,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2268 108),Z6536,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u6 Z691 6),Z4304,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R u27 Z1572 27),Z5397,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2432,Z7170,Z2432,Z2432⟩,Z3265⟩,⟨⟨Z989,Z4502,Z989,Z989⟩,⟨(R u108 Z1846 108),(R Z5538 u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u52 Z2657 52),(R (R Z7406 u16 16) u80 80),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3818,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1327,Z4692,Z1327,Z1327⟩,⟨(R u121 Z2100 121),(R (R Z6296 u16 16) u80 80),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2933 121),Z7651,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4146,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1495 u85 85),Z5180,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2317 101),Z7039,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3172⟩,⟨⟨(R Z771 u80 80),(R (R Z4355 u22 22) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1630 u16 16),(R Z5444 u22 22),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u108 Z2472 108),(R (R Z7199 u16 16) u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3281⟩,⟨⟨(R Z1068 u5 5),Z4542,(R Z1068 u5 5),(R Z1068 u5 5)⟩,⟨(R u101 Z1891 101),(R Z5748 u120 120),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2716 37),(R (R Z7425 u16 16) u80 80),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3540⟩⟩,⟨⟨⟨(R (R u6 (R Z272 u5 5) 6) u22 22),Z3861,(R (R u6 (R Z272 u5 5) 6) u22 22),(R (R u6 (R Z272 u5 5) 6) u22 22)⟩,⟨(R u27 Z1365 27),Z4732,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2158 108),(R (R Z6318 u16 16) u80 80),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2951 57),Z7770,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R (R Z590 u4 4) u16 16) u44 44),Z4188,(R (R (R Z590 u4 4) u16 16) u44 44),(R (R (R Z590 u4 4) u16 16) u44 44)⟩,⟨Z1527,Z5230,Z1527,Z1527⟩,⟨Z2354,(R (R Z7073 u16 16) u80 80),Z2354,Z2354⟩,Z3196⟩,⟨⟨(R Z909 u22 22),(R Z4408 u120 120),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1659,(R Z5470 u22 22),Z1659,Z1659⟩,⟨(R u52 Z2554 52),Z7266,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3313⟩,⟨⟨Z1164,Z4582,Z1164,Z1164⟩,⟨(R u37 (R u6 Z1909 6) 37),Z5814,(R u37 (R u6 Z1909 6) 37),(R u37 (R u6 Z1909 6) 37)⟩,⟨Z2796,(R (R Z7447 u16 16) u80 80),Z2796,Z2796⟩,Z3615⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29294 ok29294)
