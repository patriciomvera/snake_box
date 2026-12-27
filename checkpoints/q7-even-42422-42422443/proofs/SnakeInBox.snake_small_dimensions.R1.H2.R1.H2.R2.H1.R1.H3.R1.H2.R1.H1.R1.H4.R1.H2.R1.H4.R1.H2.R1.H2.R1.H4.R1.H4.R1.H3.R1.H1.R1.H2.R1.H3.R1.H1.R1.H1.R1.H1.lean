import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s15846 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8191345237617185357836) (lf 57349) (lf 57349)) (lf 35737416605737) (lf 1603340847750594596) (lf 98965710602268)) (node (node (lf 148437157003279) (lf 1153006175592775706) (lf 148437157003279) (lf 148437157003279)) (lf 35738222026797) (lf 2023651) (lf 8855446048566051340318)) (node (node (lf 18143888236565) (lf 1062958370958999622) (lf 18143888236565) (lf 18143888236565)) (lf 48933703852103) (lf 9408965512754617893054) (lf 1112519959240359948)) (node (lf 810740302977712260) (lf 14967070931) (lf 3350935) (lf 5903651734897633214476))) (node (node (node (lf 872488965) (lf 90165322481678) (lf 872488965) (lf 872488965)) (lf 33538661720085) (lf 15906726115) (lf 123154966773804)) (node (node (lf 7748434236364146507923) (lf 1153009474127659040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1135012671898730676) (lf 16443547829) (lf 1117024657037197356)) (node (node (lf 33537050976269) (lf 1062971565098647632) (lf 33537050976269) (lf 33537050976269)) (lf 893021) (lf 70926889525313) (lf 12013207632)) (node (lf 92919941079177) (lf 1576329145255452758) (lf 3285391) (lf 8707583855704349605900))) (node (node (node (lf 1006706695) (lf 9445426601454356086804) (lf 1006706695) (lf 1006706695)) (lf 1466535) (lf 1648386740367253550) (lf 1117010364996714582)) (node (node (lf 10671562903) (lf 8781641061171104284708) (lf 10671562903) (lf 10671562903)) (lf 70922862567473) (lf 16980599019) (lf 9298167925027583557696)) (node (node (lf 999903581619609750) (lf 130857722298476) (lf 999903581619609750) (lf 999903581619609750)) (lf 14832804051) (lf 3227907) (lf 765686708812726280)) (node (lf 1053944579064422538) (lf 53332690051105) (lf 139647641542782) (lf 93467883945996))) (node (node (node (lf 6198790635083801870468) (lf 6936696432321592819738) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12953526441) (lf 62129722499121) (lf 8855446045267516456984)) (node (node (lf 101715094446217) (lf 120958090969136) (lf 101715094446217) (lf 101715094446217)) (lf 15302459524) (lf 141304224522429) (lf 9372026976508780085344)) (node (lf 1008911880453079184) (lf 48934106603545) (lf 3195157) (lf 76971719639052)) (node (lf 61026184060943) (lf 123710025212065) (lf 1144019867797536832) (lf 8191246158425383026700)))) (node (node (node (node (lf 1161947396767268868) (lf 9445723834631716569100) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 132503030849705) (lf 16443613413) (lf 123154966773788)) (node (node (lf 97317584773257) (lf 6936741471616401489952) (lf 97317584773257) (lf 97317584773257)) (lf 33539064504349) (lf 1859795) (lf 9371954888128416448552)) (node (node (lf 15944730714125) (lf 129755660517446) (lf 15944730714125) (lf 15944730714125)) (lf 13490512009) (lf 70927023841377) (lf 135800021450778)) (node (lf 1026919682161262724) (lf 16846119067) (lf 3260743) (lf 8117261023746805940236))) (node (node (node (lf 2483134469) (lf 11811553294) (lf 2483134469) (lf 2483134469)) (lf 103915996881045) (lf 16846282987) (lf 1026916382216585262)) (node (node (lf 83418980732527781374738436) (lf 130852622024736) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12953575611) (lf 2040055) (lf 8855446057362144362542)) (node (node (lf 1302559) (lf 17180917840) (lf 1302559) (lf 1302559)) (lf 16040714439) (lf 70926620958785) (lf 1466448)) (node (lf 101716168319113) (lf 140202833862815) (lf 3187075) (lf 738667310071709708))) (node (node (node (lf 11208302727) (lf 738671708118220820) (lf 11208302727) (lf 11208302727)) (lf 1368215) (lf 9372026984762366017742) (lf 1117024658647875696)) (node (node (lf 14429708439) (lf 999892582073499690) (lf 14429708439) (lf 14429708439)) (lf 106115557105825) (lf 17114816731) (lf 9372026958916594040896)) (node (lf 10625756950164884652056) (lf 14832803989) (lf 3227913) (lf 990866690986868744)) (node (lf 33538393350187) (lf 70925010329681) (lf 783718703467708456) (lf 7305703363693911605260))) (node (node (node (lf 7379454317793767399558) (lf 738675006653104154) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 16711622809) (lf 141303419347121) (lf 102258474057756)) (node (node (lf 828746454143238280) (lf 140749300564016) (lf 828746454143238280) (lf 828746454143238280)) (lf 1468220762355195910) (lf 9445872513900345131196) (lf 9298276037806919712880)) (node (lf 11476967587) (lf 48934106505241) (lf 3195163) (lf 1062926485121253388)) (node (lf 131403384971431) (lf 123709958095008) (lf 1135039056821846128) (lf 9445624755439914237964)))) (node (node (node (node (lf 1335429) (lf 9445732841830971326476) (lf 1335429) (lf 1335429)) (lf 132503030800529) (lf 1099008066820260004) (lf 92368640770088)) (node (node (lf 96767761850504) (lf 96767761055776) (lf 96767761850504) (lf 96767761850504)) (lf 35738221977629) (lf 16980582645) (lf 1008911876090232876)) (node (node (lf 51129237069837) (lf 720976) (lf 51129237069837) (lf 51129237069837)) (lf 1695883) (lf 70927023808577) (lf 806241101328810020)) (node (lf 11745435815) (lf 139103322218709) (lf 3342673) (lf 9445426597056309575692))) (node (node (node (lf 11074084997) (lf 122052099571726) (lf 11074084997) (lf 11074084997)) (lf 9002857885867424759956) (lf 139104127639781) (lf 1008905282241953844)) (node (node (lf 810731505810817156) (lf 792723699739787300) (lf 810731505810817156) (lf 810731505810817156)) (lf 12819325103) (lf 13872528070710259515448) (lf 8265006135112823734324)) (node (node (lf 52228882915343) (lf 1153042459476590680) (lf 52228882915343) (lf 52228882915343)) (lf 14430150867) (lf 141304224751809) (lf 630578719991365640)) (node (lf 828759099802173576) (lf 9371954918371161194654) (lf 83572548526104) (lf 90169349013516))) (node (node (node (lf 1122313) (lf 8117414150532183326740) (lf 1122313) (lf 1122313)) (lf 8120639541) (lf 9372026984762097385646) (lf 1144050654458658936)) (node (node (lf 48930482233365) (lf 103365904662576) (lf 48930482233365) (lf 48930482233365)) (lf 141300197630113) (lf 9372081034554964132026) (lf 8265105231896812109908)) (node (lf 123705863954577) (lf 1761367) (lf 3244301) (lf 1152996279988125704)) (node (lf 33538124898317) (lf 70925010313305) (lf 102263909990444) (lf 96766418878476))) (node (node (node (lf 1400971) (lf 8117414153830718210074) (lf 1400971) (lf 1400971)) (lf 138001394393243) (lf 140753663525040) (lf 864790088797028380)) (node (node (lf 1270046982769180699) (lf 120958896275516) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 127008023060679) (lf 141304358887647) (lf 135798813491208)) (node (lf 8338730055520019054755) (lf 53332287332377) (lf 3326241) (lf 6936642381429482881036)) (node (lf 1071961176731410602) (lf 6913040483) (lf 783709907710230552) (lf 9395896332)))) (node (node (node (node (lf 1204363) (lf 8781713105571002810380) (lf 1204363) (lf 1204363)) (lf 1482931) (lf 131407143297191) (lf 1080956279210246184)) (node (node (lf 10403094675) (lf 8781496943784004911136) (lf 10403094675) (lf 10403094675)) (lf 106115557187765) (lf 16980549861) (lf 1080981565829988396)) (node (node (lf 51129505521685) (lf 1062970465587003472) (lf 51129505521685) (lf 51129505521685)) (lf 128657491869834) (lf 70926889590897) (lf 135801095192618)) (node (lf 15503581351) (lf 138553297944788) (lf 3342687) (lf 720652912099065868))) (node (node (node (lf 1155205) (lf 6936669407425293664276) (lf 1155205) (lf 1155205)) (lf 1564857) (lf 138554371817700) (lf 1116998270368809024)) (node (node (lf 954862087049461892) (lf 999889283538616356) (lf 954862087049461892) (lf 954862087049461892)) (lf 17114325167) (lf 1153058410315284664) (lf 8855446063959214129210)) (node (node (lf 122606352326807) (lf 9445732885811436437596) (lf 122606352326807) (lf 122606352326807)) (lf 981902380739747986) (lf 9482770506747171569856) (lf 666607517010395144)) (node (lf 1342104577880981547) (lf 1843297) (lf 95667176431662) (lf 765688907835981836))) (node (node (node (lf 9740205152083657170950) (lf 9932767252) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12953526453) (lf 62129856946225) (lf 8265096191712208519192)) (node (node (lf 88520954929301) (lf 990888681219424304) (lf 88520954929301) (lf 88520954929301)) (lf 9445602263833815416992) (lf 139105067180221) (lf 8855446079352376918102)) (node (lf 123708011454609) (lf 1108007568553951382) (lf 3244303) (lf 130851011411976)) (node (lf 33538124849165) (lf 70925010280529) (lf 1008911878976176192) (lf 8781496932788888633356))) (node (node (node (lf 79174300680324) (lf 990876586591518746) (lf 79174300680324) (lf 79174300680324)) (lf 9224227824150620029082) (lf 2056437) (lf 1144037459110920220)) (node (node (lf 981871590588432522) (lf 140750105870396) (lf 981871590588432522) (lf 981871590588432522)) (lf 1035941177416278150) (lf 9445881521099734106334) (lf 1112510063635562508)) (node (lf 125905424130211) (lf 14967087323) (lf 3309867) (lf 81373255860236)) (node (lf 26941189365801) (lf 15772475619) (lf 86871082516508) (lf 999876089399148556))))) (node (node (node (node (node (lf 155653) (lf 120955675049996) (lf 155653) (lf 155653)) (lf 62125695672361) (lf 1603345246266892324) (lf 102264245534748)) (node (node (lf 88520417976457) (lf 120956614574106) (lf 88520417976457) (lf 88520417976457)) (lf 35738222026781) (lf 2023635) (lf 9372026940224896368670)) (node (node (lf 18143888236557) (lf 1071965570347958342) (lf 18143888236557) (lf 18143888236557)) (lf 44535120453641) (lf 2105473) (lf 1153057303689166860)) (node (lf 1026919682362613922) (lf 16846151899) (lf 3162439) (lf 6936669403027247153164))) (node (node (node (lf 1409359877) (lf 93463857414158) (lf 1409359877) (lf 1409359877)) (lf 93091568025198314593337380) (lf 16846266603) (lf 131951059927084)) (node (node (lf 29139004497941) (lf 8191345248612301635616) (lf 29139004497941) (lf 29139004497941)) (lf 138551351550138) (lf 16443416757) (lf 1135039055815114796)) (node (node (lf 51129237020685) (lf 1153043558988234832) (lf 51129237020685) (lf 51129237020685)) (lf 761869) (lf 70926889394241) (lf 16576610384)) (node (lf 97318121824393) (lf 1576312652513853470) (lf 3309935) (lf 8781370831999322030092))) (node (node (node (lf 4764803079) (lf 6936696429023057936404) (lf 4764803079) (lf 4764803079)) (lf 1564839) (lf 132507192090855) (lf 1080987065535823968)) (node (node (lf 10268893319) (lf 792726998274670634) (lf 10268893319) (lf 10268893319)) (lf 70922862567457) (lf 16980599003) (lf 9371954901322555981888)) (node (lf 999903581552459926) (lf 121510330785941) (lf 3318163) (lf 792708306576998408)) (node (lf 1053944578863022218) (lf 53332690018385) (lf 9328492572) (lf 8707628891700623392780))) (node (node (node (lf 7379382255801213173892) (lf 720660608143589402) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16711688377) (lf 70926083956785) (lf 9150593950447406153752)) (node (node (lf 101715631349897) (lf 122057602613296) (lf 101715631349897) (lf 101715631349897)) (lf 125358554284164) (lf 139104664527069) (lf 9298276029010826690656)) (node (lf 1008911880453030032) (lf 53332287348809) (lf 3227925) (lf 990868890009583628)) (node (lf 61026049810447) (lf 141302345490593) (lf 1117015862219309152) (lf 108861046964236)))) (node (node (node (node (lf 1106053) (lf 122055186694156) (lf 1106053) (lf 1106053)) (lf 106114751783057) (lf 134706081079461) (lf 131951059927068)) (node (node (lf 87970662154376) (lf 765699902952259616) (lf 87970662154376) (lf 87970662154376)) (lf 68723570860085) (lf 9224480056518695862450) (lf 837768490630152236)) (node (node (lf 33537051025429) (lf 130855172161606) (lf 33537051025429) (lf 33537051025429)) (lf 13490503816) (lf 70927023841345) (lf 98417028759584)) (node (lf 1026919682362613892) (lf 9224371956933029675162) (lf 3342663) (lf 84671790792716))) (node (node (node (lf 2483200005) (lf 108857020432398) (lf 2483200005) (lf 2483200005)) (lf 134702859460757) (lf 16040943787) (lf 1035923581471342638)) (node (node (lf 99516071190675) (lf 140748226822176) (lf 99516071190675) (lf 99516071190675)) (lf 12953575599) (lf 2089207) (lf 9298239972726016966702)) (node (node (lf 18144022454287) (lf 1153051255569743952) (lf 18144022454287) (lf 18144022454287)) (lf 16040845519) (lf 70926084087873) (lf 2023504)) (node (lf 101716705222793) (lf 140202699579551) (lf 3219847) (lf 738667310608580620))) (node (node (node (lf 13355786375) (lf 765693305882492948) (lf 13355786375) (lf 13355786375)) (lf 2023591) (lf 9372026984762366017710) (lf 1135039057157390448)) (node (node (lf 14429642887) (lf 11409162282) (lf 14429642887) (lf 14429642887)) (lf 141300197728433) (lf 17114816699) (lf 9298276011418640646208)) (node (lf 10625756967207516209176) (lf 134705007206549) (lf 3326217) (lf 999873890375827464)) (node (lf 26941055131661) (lf 53332689952801) (lf 900812293779554344) (lf 792710505600253964))) (node (node (node (lf 7379454317793767399556) (lf 765696604417376282) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 33539064422427) (lf 140753663541484) (lf 105557411594268)) (node (node (lf 828750302635278472) (lf 8781541995173441486908) (lf 828750302635278472) (lf 828750302635278472)) (lf 1468229558448218118) (lf 9445872513900345000124) (lf 9372063014101892137072)) (node (lf 15235063971) (lf 66526426882073) (lf 3277083) (lf 1152998479010840588)) (node (lf 131404458746027) (lf 1153045214564941984) (lf 1135043454868357240) (lf 76971720179724)))) (node (node (node (node (lf 1138823) (lf 129751768203276) (lf 1138823) (lf 1138823)) (lf 864788446912512144) (lf 1892455) (lf 783718703803252776)) (node (node (lf 792721505079361672) (lf 8781442900588476366880) (lf 792721505079361672) (lf 792721505079361672)) (lf 68723839311925) (lf 16712114405) (lf 1080969471201902636)) (node (node (lf 51131384569883) (lf 140746079010896) (lf 51131384569883) (lf 51131384569883)) (lf 1925339) (lf 70927023743073) (lf 98417297195044)) (node (lf 11342766215) (lf 1135030266232520916) (lf 3391829) (lf 6272613637970259607564))) (node (node (node (lf 1122437) (lf 655374) (lf 1122437) (lf 1122437)) (lf 9002839869819446395028) (lf 1135039063399416036) (lf 864793392700719162)) (node (node (lf 954846693886673028) (lf 891802891542118436) (lf 954846693886673028) (lf 954846693886673028)) (lf 12819325087) (lf 13872496543863466033208) (lf 8855446060660679245876)) (node (node (lf 88521357615255) (lf 1153043558988234840) (lf 88521357615255) (lf 88521357615255)) (lf 14698586323) (lf 141304224555201) (lf 76974940848136)) (node (lf 828759099802157192) (lf 9371954918371161129118) (lf 9664815132) (lf 8707601870102859120652))) (node (node (node (lf 9740061028098481635332) (lf 81369766690836) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 4362543129) (lf 9372022478413690945710) (lf 1144052853481914492)) (node (node (lf 48929945329673) (lf 891809488611885104) (lf 48929945329673) (lf 48929945329673)) (lf 9445602264933595545776) (lf 2072701) (lf 9150548947436481200212)) (node (lf 123708011454623) (lf 52232775721031) (lf 3260685) (lf 9127526408)) (node (lf 33538393350181) (lf 70925010313297) (lf 105562444922924) (lf 7305757406889440149516))) (node (node (node (lf 1155085) (lf 103364428267546) (lf 1155085) (lf 1155085)) (lf 138001260044443) (lf 958563) (lf 864793387331960860)) (node (node (lf 1270046982634954770) (lf 8781641074365243818044) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 127007083520135) (lf 140204578824415) (lf 135799081385996)) (node (lf 1351717) (lf 66526426865689) (lf 3162411) (lf 666609716033650700)) (node (lf 1071961176731410598) (lf 15504023779) (lf 900803498022076440) (lf 1062926485121794060)))) (node (node (node (node (lf 1335435) (lf 81369229328398) (lf 1335435) (lf 1335435)) (lf 1532083) (lf 1108016365720846502) (lf 95667175669804)) (node (node (lf 14161191059) (lf 990879885126402080) (lf 14161191059) (lf 14161191059)) (lf 139101174472891) (lf 16980549845) (lf 1080987063388209196)) (node (node (lf 33537319477261) (lf 1071977664975962192) (lf 33537319477261) (lf 33537319477261)) (lf 761937) (lf 70926889590881) (lf 135801497845808)) (node (lf 1384489) (lf 138553499295956) (lf 3375461) (lf 8117288045344570212364))) (node (node (node (lf 11074183301) (lf 693635711844433940) (lf 11074183301) (lf 11074183301)) (lf 1515687) (lf 138554573168868) (lf 1135012668878323776)) (node (node (lf 954862087250813060) (lf 11006509092) (lf 954862087250813060) (lf 954862087250813060)) (lf 17114325151) (lf 136905708437688) (lf 9298167921729048674362)) (node (node (lf 122608365609119) (lf 129757136912476) (lf 122608365609119) (lf 122608365609119)) (lf 1744981) (lf 9482770506746634698944) (lf 693629114774667272)) (node (lf 1342104577746755618) (lf 53332690051161) (lf 105562781081664) (lf 765688908372852748))) (node (node (node (lf 9740205152083657170948) (lf 1153002877057892372) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 12416622761) (lf 70926084202577) (lf 9150539907251877609496)) (node (node (lf 88520954929289) (lf 999895880608383024) (lf 88520954929289) (lf 88520954929289)) (lf 15369674953) (lf 141304224719085) (lf 9150593984532266614870)) (node (lf 864779649745617040) (lf 1108003719927611542) (lf 3260687) (lf 720652908340822028)) (node (lf 1433647) (lf 53332287299617) (lf 1080969473014235200) (lf 891789697402585100))) (node (node (node (lf 9463480452) (lf 999883785980477466) (lf 9463480452) (lf 9463480452)) (lf 9224218816401005428890) (lf 2007267) (lf 1117024657037197340)) (node (node (lf 981886983952621706) (lf 990900775847329862) (lf 981886983952621706) (lf 981886983952621706)) (lf 1035945575462789254) (lf 9445881521099734106302) (lf 1112511163147206668)) (node (lf 125906229436579) (lf 14832853203) (lf 3178801) (lf 8707529812508821061644)) (node (lf 62125695688749) (lf 15504007331) (lf 92368640737308) (lf 9395961868))))) (node (node (node (node (node (lf 286725) (lf 8707854071681992327180) (lf 286725) (lf 286725)) (lf 62126769446953) (lf 15906676963) (lf 105562780467228)) (node (node (lf 97316510998665) (lf 738678305187987488) (lf 97316510998665) (lf 97316510998665)) (lf 68723839311931) (lf 2056419) (lf 8265006128515753967656)) (node (node (lf 33537319477275) (lf 1153030364848586822) (lf 33537319477275) (lf 33537319477275)) (lf 48933166964745) (lf 70927023841401) (lf 16576544782)) (node (lf 1026913085091496068) (lf 14967070875) (lf 3211591) (lf 7305604284502109274124))) (node (node (node (lf 2483101701) (lf 11408850958) (lf 2483101701) (lf 2483101701)) (lf 103916265447589) (lf 15906726059) (lf 810743600102408238)) (node (node (lf 46731190542357) (lf 9445723845626832846880) (lf 46731190542357) (lf 46731190542357)) (lf 138551150198964) (lf 991351) (lf 1144046255204073516)) (node (node (lf 51131384569877) (lf 15838576720) (lf 51131384569877) (lf 51131384569877)) (lf 892941) (lf 70926621089889) (lf 135804450734160)) (node (lf 101716705222821) (lf 1576329145255452702) (lf 3252619) (lf 9445453618654073847820))) (node (node (node (lf 4764852231) (lf 720657309608706068) (lf 4764852231) (lf 4764852231)) (lf 1564823) (lf 140203907735783) (lf 1117015862554853472)) (node (node (lf 14429659287) (lf 93464394596394) (lf 14429659287) (lf 14429659287)) (lf 70922862469153) (lf 16980598971) (lf 9150666030031676768320)) (node (lf 1318945) (lf 14295916693) (lf 3178761) (lf 96766150443016)) (node (lf 8633913991695749628042) (lf 70925010329689) (lf 98965375057948) (lf 8781415867995595816972))) (node (node (node (lf 7379454313395251101828) (lf 8117288053041151606810) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12416524441) (lf 141303419363565) (lf 9372026936926361485336)) (node (node (lf 720660063086346376) (lf 129754184122416) (lf 720660063086346376) (lf 720660063086346376)) (lf 15302557828) (lf 139104664527037) (lf 9372063005305799114848)) (node (lf 2885984291) (lf 66526963769431) (lf 3408153) (lf 999876089398542348)) (node (lf 131403519221931) (lf 141302345474209) (lf 1144037459983581280) (lf 8707754992490189996044)))) (node (node (node (node (lf 1138821) (lf 8707863078881247084556) (lf 1138821) (lf 1138821)) (lf 106114751733905) (lf 15906676901) (lf 136349106503708)) (node (node (lf 96766755176584) (lf 93469226123296) (lf 96766755176584) (lf 96766755176584)) (lf 33539064438813) (lf 8121131109) (lf 864790088797028396)) (node (node (lf 51129237069845) (lf 120952453791824) (lf 51129237069845) (lf 51129237069845)) (lf 1794255) (lf 70927023808625) (lf 135800424103968)) (node (lf 6912548903) (lf 1810525) (lf 3178833) (lf 8707556834106585333772))) (node (node (node (lf 9463472261) (lf 5906235406) (lf 9463472261) (lf 9463472261)) (lf 134702322458773) (lf 15772442795) (lf 1080959577745129518)) (node (node (lf 117108257235091) (lf 765702101975515172) (lf 117108257235091) (lf 117108257235091)) (lf 12953575583) (lf 2023655) (lf 7084387492795500675124)) (node (node (lf 52229017165851) (lf 999920069864292440) (lf 52229017165851) (lf 52229017165851)) (lf 130856783569094) (lf 141304359002337) (lf 140754065293392)) (node (lf 828759099802173604) (lf 9371954918371161194702) (lf 3416479) (lf 8117306059743079727116))) (node (node (node (lf 13355901063) (lf 792714903646765076) (lf 13355901063) (lf 13355901063)) (lf 2023575) (lf 8855513644349823500462) (lf 1144046256412147824)) (node (node (lf 1253401) (lf 1153014971685797930) (lf 1253401) (lf 1253401)) (lf 141300197728417) (lf 16846250171) (lf 9372062987713613070400)) (node (lf 123705863954585) (lf 16443416725) (lf 3178765) (lf 9127460872)) (node (lf 33538124898341) (lf 70925010329633) (lf 1080956278874701864) (lf 8117360102938608271372))) (node (node (node (lf 1155211) (lf 792718202181648410) (lf 1155211) (lf 1155211)) (lf 105016045559963) (lf 132507124990128) (lf 123151745122332)) (node (node (lf 828750302635262088) (lf 12617121852) (lf 828750302635262088) (lf 828750302635262088)) (lf 1468229559387742214) (lf 2089087) (lf 9372081028500401651824)) (node (lf 11476983971) (lf 53332287332425) (lf 3178785) (lf 5682263784414951669772)) (node (lf 855780697969082534) (lf 140752589668512) (lf 1144050654123114616) (lf 990868890010124300)))) (node (node (node (node (lf 1204359) (lf 130851279847436) (lf 1204359) (lf 1204359)) (lf 1080969475564880040) (lf 13208400238163494748198) (lf 900812294115098664)) (node (node (lf 1204243) (lf 8117414157129253093408) (lf 1204243) (lf 1204243)) (lf 35738221912093) (lf 16712114389) (lf 1080973869248479276)) (node (node (lf 18143888187405) (lf 999920069864292432) (lf 18143888187405) (lf 18143888187405)) (lf 1794187) (lf 70927023743041) (lf 135800692539428)) (node (lf 15503532199) (lf 123160135155924) (lf 3277151) (lf 6936696424625011425292))) (node (node (node (lf 10000375941) (lf 14764703758) (lf 10000375941) (lf 10000375941)) (lf 9002857884217955877012) (lf 131957302051044) (lf 1008911879311720512)) (node (node (lf 954862087250813074) (lf 90165859713060) (lf 954862087250813074) (lf 954862087250813074)) (lf 17114325179) (lf 140754200477940) (lf 9298167918430513791028)) (node (node (lf 105014166282395) (lf 15838576728) (lf 105014166282395) (lf 105014166282395)) (lf 14295916691) (lf 9482770506747171700960) (lf 74772159512584)) (node (lf 32438747504683) (lf 9371954918370892693662) (lf 92368641548328) (lf 8781388846397831544844))) (node (node (node (lf 9740205143286557491204) (lf 990873288056635412) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 8120639529) (lf 1974385) (lf 1080947480969183256)) (node (node (lf 48930482233353) (lf 8781541988576371720240) (lf 48930482233353) (lf 48930482233353)) (lf 9445602264933595480224) (lf 141304224768221) (lf 9150593983432754987092)) (node (lf 106113677861009) (lf 122609976631495) (lf 3162383) (lf 120955406614536)) (node (lf 26941055082509) (lf 53332555735073) (lf 131950724382764) (lf 8117414146134136815628))) (node (node (node (lf 1206988891270258692) (lf 891797393983979546) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 7010609527555859234970) (lf 958547) (lf 1080987063388209180)) (node (node (lf 1270046982769172498) (lf 122058407919676) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 1035945575865450695) (lf 140204578824383) (lf 1112473779751305228)) (node (lf 29140078370853) (lf 53332287234073) (lf 3195179) (lf 666609716570521612)) (node (lf 1071961176664260774) (lf 15772459235) (lf 1008889889079164952) (lf 1152998479011381260)))) (node (node (node (node (lf 1335443) (lf 84667764260878) (lf 1335443) (lf 1335443)) (lf 1466531) (lf 1108012517094375590) (lf 102264245534764)) (node (node (lf 10403111059) (lf 999887084515360800) (lf 10403111059) (lf 10403111059)) (lf 139100906021045) (lf 16980549813) (lf 1117015860944044076)) (node (node (lf 51129505521677) (lf 1153042459476590672) (lf 51129505521677) (lf 51129505521677)) (lf 893009) (lf 70926889590849) (lf 12013928496)) (node (lf 26940786647049) (lf 1826911) (lf 3391845) (lf 8191075021639542636556))) (node (node (node (lf 1220741) (lf 8117261028144852451348) (lf 1220741) (lf 1220741)) (lf 1515671) (lf 1957999) (lf 1144019868133081152)) (node (node (lf 2080579607) (lf 1062939679261327396) (lf 2080579607) (lf 2080579607)) (lf 1581121) (lf 140754200477880) (lf 8855446067257749012544)) (node (node (lf 122606218076311) (lf 130856648556636) (lf 122606218076311) (lf 122606218076311)) (lf 12544200349672429731860) (lf 9482761497348356702400) (lf 720650712538939400)) (node (lf 837765199679471754) (lf 53332690051153) (lf 123154967126112) (lf 8117333081340843999244))) (node (node (node (lf 110512261177481) (lf 120956211920916) (lf 110512261177481) (lf 110512261177481)) (lf 12416622745) (lf 70926084202545) (lf 8265105198911463276568)) (node (node (lf 88520954912905) (lf 11811815472) (lf 88520954912905) (lf 88520954912905)) (lf 15302557896) (lf 141304224653533) (lf 9150666047623862812768)) (node (lf 1008894837821472912) (lf 53332287348821) (lf 3293455) (lf 891789696731037708)) (node (lf 26941189349391) (lf 70925010214945) (lf 1116998270033264704) (lf 891789697939456012))) (node (node (node (lf 148436083138566) (lf 10335420442) (lf 148436083138566) (lf 148436083138566)) (lf 9224227823600260169882) (lf 2007251) (lf 1144046255204073500)) (node (node (lf 981886983751221386) (lf 999907975236288582) (lf 981886983751221386) (lf 981886983751221386)) (lf 1035945575865442438) (lf 9445881521099733975230) (lf 12013633548)) (node (lf 125906229469349) (lf 16846135515) (lf 3211569) (lf 8781316788803793485836)) (node (lf 35737416622121) (lf 1053968771944571042) (lf 9664036892) (lf 1062926485121859596))))) (node (node (node (node (node (lf 155655) (lf 8781641047976964751372) (lf 155655) (lf 155655)) (lf 11216124835161333678124) (lf 130307497681061) (lf 117657408552988)) (node (node (lf 97317584773261) (lf 8781388857392947822624) (lf 97317584773261) (lf 97317584773261)) (lf 33539064504365) (lf 2056403) (lf 8855446054063609479208)) (node (node (lf 51129505521691) (lf 120959567364166) (lf 51129505521691) (lf 51129505521691)) (lf 48933703852041) (lf 70927023841393) (lf 135799618797588)) (node (lf 8412526037914533249156) (lf 14698569883) (lf 3227975) (lf 693631313797922828))) (node (node (node (lf 1409392645) (lf 96762392346638) (lf 1409392645) (lf 1409392645)) (lf 101716973625493) (lf 16040943843) (lf 1008901983707070510)) (node (node (lf 83417800140907063963435012) (lf 9445732852826087604256) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 138551351550132) (lf 974951) (lf 1144050653250650156)) (node (node (lf 51131384569869) (lf 15972810832) (lf 51131384569869) (lf 51131384569869)) (lf 14966972615) (lf 70926621089857) (lf 135804584968272)) (node (lf 97318121808009) (lf 123710025162911) (lf 3408249) (lf 7305649320498383061004))) (node (node (node (lf 10134560903) (lf 8117288049742616723476) (lf 10134560903) (lf 10134560903)) (lf 2023615) (lf 132507191861423) (lf 1144037460319125600)) (node (node (lf 14429642899) (lf 990885382684540970) (lf 14429642899) (lf 14429642899)) (lf 106115557171377) (lf 17114816747) (lf 9298239982621621616704)) (node (lf 35736342749209) (lf 16443482325) (lf 3211529) (lf 74772696924168)) (node (lf 26941055131685) (lf 53332690018337) (lf 92368305225768) (lf 9445498654650347634700))) (node (node (node (lf 7379454317793297612932) (lf 87971265249306) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 16711622825) (lf 132507192107185) (lf 98959536521244)) (node (node (lf 828750302635278484) (lf 130853695766576) (lf 828750302635278484) (lf 828750302635278484)) (lf 1630279) (lf 139104127525053) (lf 9372081019704308629600)) (node (lf 11208532131) (lf 53332287348761) (lf 3162395) (lf 9395355660)) (node (lf 131404458762415) (lf 140752589668572) (lf 1117024658312331376) (lf 8781541968785162420236)))) (node (node (node (node (lf 1204357) (lf 8781650055176219508748) (lf 1204357) (lf 1204357)) (lf 132504104607913) (lf 16443547813) (lf 139647641436188)) (node (node (lf 96767761850508) (lf 792721500716531744) (lf 96767761850508) (lf 96767761850508)) (lf 35738221977645) (lf 8121131061) (lf 864793387331960876)) (node (node (lf 33537051025421) (lf 122052099637328) (lf 33537051025421) (lf 33537051025421)) (lf 1925327) (lf 70927023808609) (lf 806237802793877540)) (node (lf 11342766243) (lf 139103322218715) (lf 3244369) (lf 8781343810401557757964))) (node (node (node (lf 10000343173) (lf 120952453726222) (lf 10000343173) (lf 10000343173)) (lf 9002857885867424759972) (lf 1941613) (lf 1116988374764159022)) (node (node (lf 117110136316053) (lf 8781415881189735350308) (lf 117110136316053) (lf 117110136316053)) (lf 17114341567) (lf 2023639) (lf 8264979113515059462196)) (node (node (lf 52229017165839) (lf 14764703832) (lf 52229017165839) (lf 52229017165839)) (lf 1513271053890756680) (lf 141304359002305) (lf 16577691740)) (node (lf 792726454291169416) (lf 8265145767599913156766) (lf 3383707) (lf 8191093036038052151308))) (node (node (node (lf 13356032135) (lf 96766955749396) (lf 13356032135) (lf 13356032135)) (lf 9076653869361316282518) (lf 9372026984762365821102) (lf 1135043455203901560)) (node (node (lf 18143619751945) (lf 130853293113386) (lf 18143619751945) (lf 18143619751945)) (lf 141300197695649) (lf 16846119099) (lf 9372081002112122585152)) (node (lf 106113677910161) (lf 1098999269653364884) (lf 3195149) (lf 1062924286098538504)) (node (lf 24741897609229) (lf 53332555800657) (lf 95666840125484) (lf 8191147079233580695564))) (node (node (node (lf 1269899) (lf 96767358402586) (lf 1269899) (lf 1269899)) (lf 103916399583387) (lf 140753663541424) (lf 837768490630152220)) (node (node (lf 1270031589472165906) (lf 12617187388) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 127007486189767) (lf 70927023726687) (lf 9372081032898448162936)) (node (lf 15235113123) (lf 66526963769429) (lf 3277089) (lf 5903624713299868942348)) (node (lf 1071953480082866342) (lf 140752589652128) (lf 83572547616792) (lf 999876089399083020)))) (node (node (node (node (lf 1335431) (lf 140746884644876) (lf 1335431) (lf 1335431)) (lf 434227) (lf 131407143526599) (lf 1008898685172187176)) (node (node (lf 1812111379) (lf 103364830920736) (lf 1812111379) (lf 1812111379)) (lf 33538661785629) (lf 16712114357) (lf 1080980466318344236)) (node (node (lf 33537319477269) (lf 14764703824) (lf 33537319477269) (lf 33537319477269)) (lf 1925259) (lf 70927023611969) (lf 806241101731463210)) (node (lf 15503515811) (lf 138553499295962) (lf 3318163) (lf 720652911562194956))) (node (node (node (lf 11074117765) (lf 15972810766) (lf 11074117765) (lf 11074117765)) (lf 1515699) (lf 138554573168874) (lf 1080969473349779520)) (node (node (lf 7822230218758660702340) (lf 990882084149657636) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12819226783) (lf 1153058410315284664) (lf 8265006138411358617658)) (node (node (lf 122606352326811) (lf 122060555403356) (lf 122606352326811) (lf 122606352326811)) (lf 14430134419) (lf 9482770506747171700928) (lf 6936642379230459625480)) (node (lf 1342097980676988962) (lf 9371950412022486253726) (lf 9664815148) (lf 7305676342096147333132))) (node (node (node (lf 9740205152082650513412) (lf 999880487445594132) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 8120639513) (lf 62129856946257) (lf 7896161310237346398232)) (node (node (lf 84628054252200188107210772) (lf 96762929479728) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9445602264933327044768) (lf 139105067180253) (lf 9372026969911710318676)) (node (lf 123705863905425) (lf 1108007568553951430) (lf 3211535) (lf 129751499767816)) (node (lf 33538393350157) (lf 70925010313249) (lf 1080959577409585198) (lf 103363488743436))) (node (node (node (lf 79174300680324) (lf 84668301574170) (lf 79174300680324) (lf 79174300680324)) (lf 9224227824150620029098) (lf 2023669) (lf 1117015860944044060)) (node (node (lf 837756402512576650) (lf 130854501072956) (lf 837756402512576650) (lf 837756402512576650)) (lf 963883583378350214) (lf 140203773386943) (lf 1112497969007476748)) (node (lf 99517145063587) (lf 66526963769369) (lf 3244331) (lf 8117234002149041668108)) (node (lf 1450033) (lf 15369789603) (lf 1080947483117223960) (lf 990868890010189836)))) (node (node (node (node (lf 729663413244969092) (lf 87966299193358) (lf 729663413244969092) (lf 729663413244969092)) (lf 1466515) (lf 16040960235) (lf 105562780467244)) (node (node (lf 14161240211) (lf 10738073632) (lf 14161240211) (lf 14161240211)) (lf 139101174472885) (lf 16443547861) (lf 1144037459110920236)) (node (node (lf 51131384602653) (lf 14898937936) (lf 51131384602653) (lf 51131384602653)) (lf 663565) (lf 70926889525345) (lf 135802974240838)) (node (lf 97318121824421) (lf 69825364418591) (lf 3359079) (lf 87970325725196))) (node (node (node (lf 1351813) (lf 8781343814799604269076) (lf 1351813) (lf 1351813)) (lf 2023609) (lf 62129856897071) (lf 1008923973939626070)) (node (node (lf 10268893331) (lf 1153011673150914596) (lf 10268893331) (lf 10268893331)) (lf 35738221944865) (lf 17114833147) (lf 9150593972437638709312)) (node (node (lf 855771900802187414) (lf 140752253354076) (lf 855771900802187414) (lf 855771900802187414)) (lf 12544308438262711230484) (lf 3195139) (lf 738665111048454152)) (node (lf 1053937981793255562) (lf 70925010329693) (lf 136349106659448) (lf 8191120057635816423436))) (node (node (node (lf 110512261243017) (lf 9445723839029763080212) (lf 110512261243017) (lf 110512261243017)) (lf 16711622837) (lf 62129856716849) (lf 9150548914451132366872)) (node (node (lf 101715631349909) (lf 1062946276331094064) (lf 101715631349909) (lf 101715631349909)) (lf 14228717700) (lf 141304224653501) (lf 9298240000213807661152)) (node (lf 1008911880453079192) (lf 66526426882133) (lf 3326223) (lf 76971182768140)) (node (lf 61026184060971) (lf 141302345490653) (lf 1135012668542779456) (lf 8117459182130410602508))) (node (node (node (lf 148437156880390) (lf 1062934181703188506) (lf 148437156880390) (lf 148437156880390)) (lf 35738222026805) (lf 2056439) (lf 1144050653250650140)) (node (node (lf 8043618172539877081226) (lf 13288210502) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1646665) (lf 9445881518900173848766) (lf 16577036300)) (node (lf 125906229436549) (lf 14832853147) (lf 3391797) (lf 9445399575458545303564)) (node (lf 62125695688745) (lf 1603345246266892386) (lf 95667175669788) (lf 1071933684510818316))))))
set_option maxRecDepth 524288 in
private def p15846 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x140db4a0192aa01f24ffc56b0ab601f24fec09701dd27ee0b281b692c30cac4b049f985be27de24f841093eb012c00f49f38a8a160c17449f1808225924f7c1e3036d27b6209835105d927ae0b3801e93d300f417249e781b616aa4edc03b13cd275e019804b061201924e7c09901f126f601e834905c92686020807c81b3036406f824e92f30ca417b4947813202ca215c42b0381001e09889a9000e01f22d6c3e106f20cac1d945ab834606ac12745a5818225e2259c331128d12c603889bc894f0cac4ed436586ee0d9220ac4a70829129625284b0844712942594217842e088a2cec21b13ad10b6038842c8b030cac4e7455f8b02157a004c5ab0011161e2d6859c8a8316942a0453f8b4a161a004c53f001115062a08008932308444d045eb866e17aa0f8c4ab03e12626256899092ef01bc4c4436f89520dba4bac4a912e92516256897681f701bc07d40f780de03da07ec06f01f903fe03780fe838701c40e141bd80e206f227cc4ab09f109f610d827c84f7086c13d45018956140227dc4ab09f509de10d8276838301c40e041bf80e206fa07cc06f01f101ee036807a896b12a425a44ff895613fa050c21f014108c610c8230883b12b420e4943895a251220dc4ad083505c610e81708b4312bc4a14357895e0d5a1acc4af06b116562d0859493cf093c06f82270161103e01f8347081e0b92430c3290631168e1be88608b2f165c2d1454b86160b820e2c0dd0389020e01d818480ef020c03b41c58a9602ca043c071038901e6036808700f12796195837907c20eba4f1c02301a601522a5c01500c101de036802d00ed01ae2c0854a80d301a4005806a90c701c421581e5037d062e02189e28307062c008818290c30dec245405b90c2046c02d48618f2e043c43145698b5615a2083c8610f2a1e0c08387d490c32184081811d10e1218644a811110c1153e2d5854e93c70354182805493c300fc170494984362522432c4c909f91e2606a80548f031e0408d8105023e1e223c0c865024e044c3c048658f36043c43249df8c7a18d42878638934b12bc4d24279843609e21adc4af06b52776198848a935f10ac22745a9910209ac466456d802e06122b0c0170301016e082878680b316ac2b0400180b6000402c45638b4a158a216c42d0631159e2b385a90ad9164e1bc89ae8ae316042b84427863210a4213848a8acb15942c949db89ee0eca4ecc06d006e01ea4ebc4c504ed27560b4818093a70d2405949d181ba018a2b7c5a10add273e1bc84f107be0eca4e6c06f013226220e2c42b0389272e25784ab076d272625784ab075915ae2d0856a938f00cc03349c580960c2417c43d182d206121e7c801079e1fe21ddc3d107760f0c1e7893887770f4448e83bb12450f461e283d907a224524e1c019001e01ea4e0c94b049e0be417d818f06220c9c00f833706b126fe01e834905bd26f6212831893770194031826501cd26e601982e0876b099407543b1876a0c341d845eb818e0d622d7c4ab056a16ba27ec4ab09f9179e04c801e8bbf01bc0388275843609d22eec5df0bba17ac29085e6936f0d1424544bb895212ea4dac07d136701542aac5550b5215124d8c23d0472050a4d7c3e1072d09d615982748a9316942a4465d895219724d6c1ed033211224d5c40d087112f625484bc8caf12a432b44b78952099c25b49a9826203ba4d3c9510a992696198835a9347161c2d28558934301b402e808c8b830adc0f645bf8b7616fc28885c092bf12a425b44b9895212e22f0c4a912bd176624384ea836706cc2ec85e0933f04943c445e9895612fc27c45e584320a7c12c849d0461177e2ef851d0a32176a2efc5e90a4e177a2f0c5e10a52179211ac2190469176628785110bb1265e038806f0436265a4cec21904b208c241cc103107115fe2bf85a6933720e40888850933312742754997855209d24cac4a9092e097c25b45658b5a15924c9c315072926461f9841c8aff16b42bf45af899613f22cfc5af0b3d263e25f848a931b1284119422f843208ba119c219046507c625f84fa83df07bc12181f0931710940388169037d26261bf80f8930f086c262827a930b12bc062833106b1196625484930cb1260e10d8274930312a44c042d9895a065c1fd841a81db11e4243834e81cb03b411e80e485ab0b6411c82d49303099c24a84ba92ff1b0c37085270dc91ba636286e90a161baa4bec349072925ee13281b092f303ac09d824e8cc709840d8865f84860b4a32ec2630979196e01c82e08bc712a42f145ed80da01e601c80788bc7099c25e41b38bda178c28b85dc835f06bc11d81b28cb3099c25d435f862a007a1aec35f0cb6197c1ae86628caf125425a436f84d212f21afc3650cba0d7c32c436586ca0dbc32b497783320fcc20d4975892612d22bec54f0b5615f24b9c06d00f115ce2d4857292e304ac4b7c04500f915e6199848a8a87150c2bc496d81ba02c24b5c381091515d62d5857492d3010403f4967808a25960f0807e92c701fc4a6c94d0ae925861c2831892bf099c25cc4910971257613281ac8b0716a42c1495b834e01924acc04500fd255e2a689558b5215524a9c0db049d25462d48566929f15a44a6c5ab0aad252e2568195049d252615a84cb04f1251e13280c506b6250c07483270096017c17c4945832a106a4a1c0c506b1) (q (ReplayFast.packedGroup 6 0xe1409b49eb954613aa4d6c425037d0b7e019830905bd15fe0ce8041004a015c2a2895514851146198835688971144187844a842f085c2bf86d481ef026407b44bb809e27aa252c0c501cd041e3c08106815f128c0578a6684ab123412a84a4862f0c5c1888071135a07ba247c06f00e2260c13d823908f212ea10bc48f042d2b9612c849d045d14c6298826309712b8e24884b495b301bc0388ad885730ae427f4573881a06220dcc573037126ae27389aa89c313841cb4ae1801a00644e94adf88ce2a6a24bc40d0869097e24b825f09752b7612f8497045d2b6e23484df086d2b66158898295af139c21b40058396001256ac3db08be0cba2bec2070afa01d24e7c24506b116662af859887ff0ffc4e784a48b2f0dfc13780fa837705940dd444189de110403f456d801615b2220c55d0b2e1102569c01705b20be20dec1bd003a03f2568c0ff003a06f2099c2c902c5027604e813301f12b3e2128ac6959b102c203848a9597078c0f54ac9859a0b2423742e380660b8a20ac25d015e03a20c6c18d07e2105255bc26f038128be02289550b0628bc03f4a7195620114538858a80fb160c4aa8045155e01f41a88ab6958f05a413781c2958b10142048ac38b460e4a4ddc0c513752a061ed830701aa00041974a5789be10ea23ac37907be2a0219fc37909610cf619f8475067901360268a5695830c7c3fe4abf87b20cba01cc03905c902de00e8011016d2af6231832e957701044f14001950a000253bc2f7064e0fb252dc0431451273e2c385a68f93002c52d46ad80660b92347c13113411a36090866b83b201d21adc35b14ee0d6214bc295052e0a34356429185220a24333827f0cd50a26148828305121a32345c041139e015a148c6690d160a4434740c3815e1f2205fc0c3017e007a4d9c349007a02e20f5c041136601fa0f4c1e903d6093a4e0c4e10735254609889c0800f25444aa80068967119454d436589660d942ab80030a9e01d24e0c02713812ae6063801e9383270408489ff8ad6154c03a49a9895a12ac22947c9894608ca3a9c31f0f911b6e23284328dab123c4ff46d3895a12ac22446d18082015a1b8c03b01610d9e18083030ea50d962598361929e26a21aec35d06ca0dc41b383610da90dc636983710db50d961b9836506d61b4255bc129075d2ad602282ea92e700b44b94ab381fa167407c43a589de0e92558c353155f01141744aad80720b7a555c42503852aa607e801d03852a9e02182e8954b13fc27c823908f2257a551c4c109860c62550c00b002e062254fc65913020b8a54ec49d098a09e44c382390562262c1174a9b883e10da54cc4bf09f92a5e1bc8a9586560c62549c4c503851676159859c95230dfc1ca4035806a01ea525c023149526de1a689b694030dfc07e49cf9402151209bc137139d28ee21d8435098228ea547c5e503052a3609b816095170e4c544c42308420d1c1a0848a950f157c2c84a8580d61642541c33914d92a0626e839294ff10340c14a7d8a7e163a1fbc3f707e6007c17d82f9064e17aa53dc3df072d29e6193898494ef0c9c17c4a75883e113a4f9c30513e529ce1c1838114d929c62af8a5494b3035452c44278652109a040c1e1010127fe12884a489f7078c4ac44cb8256011404b89fe81df025c07742b589960ad427d49ef83c6258e4b189ee92e702144b94a6f86320e241c38a6d880a10242454a5980822962535c309137d03860178349137a02cc05c84a101c208ba534c4990821299e12e823094cb0cdc1ad4a63813203f24f9c18b00860d4c4f94a6181360d5419c417b82f6007a077c12d01dd297e51e831894bb0ad4265827693ff27fc0774a5b802e061a52cc12f078e29540a4856f0ab5295e027824e8153025c0544a55825e01f21a5c4e306960e62529c41f12c301bc4b04a5180de0c9c18c4a4f93c2122a526c40d142503ae20689bc81830c2401e8349016602e4060825d01d5015606a804100a9292e0678054949306fc0e18191148f0ac40f94a45807201ea521c1dd00fd290620f8860896704c404040db81b612ca51fc3e5072d28f62118a3b8842122a51cc4a3045d28de2508234946b025c08489a8946706040c2840b046128c623484dd086d28be17581db08261132516c1cf13dd28ae0448033081a069c1728183030a128c00b806101ba038c1184a2986a60ba24f7c16513dd289e2d1848b08460c62512c4350872137423749f1871209cc07e405393e2155402949e181360ce24d1c40d13c1020e041823081770bac4d18958816b02ec00780b49447101420482db0b460e642188318942f0e1c24549fd89c6285a4e0c10913f915d6098807c8a9700fc206854a836f00cc0db44f789ba10ca0f3c309081a26e206dc4670652107c044804b00660c240db82df00ca0bdc07180db130a270427b81e7089d12ce044804b00660c240db89b905be019406e84050346106c259400583ba286c2ab854f0aea001403a4a218a9a01d250fc03f081a0b924abc95700e9140615a84cb0a0128761f9841a943707744ac496983c625a250cc30f0869285e2d18318942b0cc41ac4a13883e119c21a495381c6254a508c169038512ce25982fa941f0ac413c4a0d874616542c44a0b881210e424d82e4941310e4503c49b09d528161bc83270961280e2c18544836f0c240258062800b) (ReplayFast.packedGroup 6 0xef628a86e687770e741dd83bc8b93173c2ea85c903f617322eac20303f2175a2e7c5d50b8e07fc2e746e988c21ba437686c880cb012c1848033036e01944c289e716410d2e019834a928300cc184804b00cd21460ce867a8d8f047408a885088c313b4363445988c21162453c4611281115e230845687ab0f54453497d880e2c0a253c38114c10e9e09d84a6819303241d340c7818e2992385c21d0e15251e1828a5a89e304c41e18290829b0dfc01e8349139a25f40a6894681770114278832b089e11240ed84130175015e012819d00ad2c0e0b58a51882e0ff251fc46909ba211c49842c5858a23e250ac30f08652836244847b069d0e9e1d38a1493ef03740ad46ef8dda1ba4365c6ed0ddd1b1e36586e90dda1b1a365c50d0a2a141c36546ef8a421bba376c5270a221bb2363c50d0a0a1b1a376c51d0dd9159e09789b4883b0c140218a5b1406278a1a5c3c70612012c144841c825b102420285a3069503be09681010ace03ba060c09901810386019809906920384337c66f00c524c626e8a3e92270c0453848bb908e0e5a211c423061e012c16f8b5b06620bda3d8c38514a119ee45d8a450f6119ce193804b05f2279c032467186920e52259c4df096510761e389f705bd0fee0108074832f065c1fd841c8cdf02645928b02838b0d240e2429186a6283455742878cfa19ec287867484a30a4412882870cde0a043384287851e0a1c339452b922614ac35f85150dc914ae289852b0d99244e29385250a1a1b0a486c03b045206223c1c7d50ee204343c143bd921a24c41de891296bb141431d493393be191a486c3bf07922432496c3bb1266243c1e9892c87fb10841fe40e9849208ec0744b5b94da0f1a58fc45f12ca2a1e543832e9557103401f818492db13742594337821e075c03a40a1866e031c0504495892a257a10fc309163d00be0178219043e25b24fdc94d13f51c5e273839a8e23107c54b470f860e008c06981ea839f086c3878711039e1c5a387c1d503961c3a37ec1030009087618f8a450df9052601f821c820304040a44a9580da00b44fa4573883e2a5210ec21d043215ca10dc21d04362aaa55ac1a7156927d610e821f13e92d66301860104fe181250bc37f142d2d5e059825d01712d5651d84e308751e261838788923b0c1c3fd4321864a0c821fcc3f908350f0648e83c112452d4e18d87ac96a30c744094b4f86360c7440242a589ce0a94511c4e7137e0d244de8a23169b0c341cc4b4b85fe26fa5a4c30b137d06ee0b281ba968b11a45a24b4789ba1034234843a80d30dec0344b4589ba10ea190c3210fd924661928577864624622a0c3dd08b60cba0ddc09704d615042bb81ba837b0dfc0de4b43947a1a225a0c31f11f52cfe18f8b3d8646245a45dc31f11752cee2348ae896730c6c4014b3786361f7a47dc32311f528c61878a30966b0c943f84b33885e0c74598cb290fe12ad60188ab4965f0f541de879c965b1f5c082879e90e3042443845d988fa17624cdc2d107ca058a41ec99b021e049c41e42a1931a0a82595c4e715dd2ca6192892492730f5449c43d787ae2452593c43107252bfe57f88ec936326c40ad43438686026c05948f791ee116c47c4a93849208ec07341bd84de06f2527ca93037d0d2e1a5839909ae293a2b2c3130731071601780890389035e2b280d6964b0a7405c468989ce10e21d2c13107491a1634386890a2a1a120bfc17f11d92ad610c821d03011cde08a811b0e6d10fe4ac843f156916764e68b030b3a018a4d7c1e5135d277e27689df0a22145c3224b23824e043c43c42138592084a590c04b05f5256e044895a936b01044da49db8132276a58fc04b12b52c7650780fe9563156429f8ab0961308a458441b984d606e222cc459124d269e112824e894f0f841bc84a683e314bc0f840e38062038c4d34b1b85560b4a58cc2c111412c5e06a80cf10a52c2e0688b0a962b0abc27f4b1388320bf257ac10504d62bd2588c16b07f929ee1bc8a7a961f13cc2684b0d879620320d4c1a90342093a22bc45711cd250622f89408ff31e741ed87f89617045c0a54b0981320dc2583c37f01f52c1613782a296070dfc531417f82360484422417b82fe05ea41cc11b022a20e2580c11b024e226a57fc1d103b222b257ec2c9054d211e18984369087211c09381231085211e44a8121108d2bee273843a914f0ef41e988a695f312b417e4af788660c4c1c9473b8e721cec077874a95eb04b407842a58432086c1524a17843e086c07e493987960f7449c49a783520182079c9a701e5283e1c48a16837f070c50781be95e7062454e843895e30c4c21c4481844a060a1fbc30f087108be250822e852f139c2c940478112011a144c48107ed030606089be84a30a5c144421784a2085a4e0c3e513812a7614e8a9c95cb0a7c5724a11884a2842061c25d018517ae25785ea8927124c25b40f5929e03d2329c6510c7a147432940838106060a577c37f072d2bb615581f295d7139c03140d981b202c24f3c3f312850e561bc83e10729254e016807a8b570c1c4f143c7861226e2034c37d14d9018e1bf8398808f011c03189e700c9011e024804712a616ac03443a3878e0d4c1d149d1805e27424adc03112b505261ed80d102910e3e1c7831895d3109421a4ae780822952077c10101dd02a608080a8826f))) (q (q (ReplayFast.packedGroup 6 0x2d7a224c2e716910416173830a81e304ac135810501e110a601181ba8317266405a411f865610a2080cb770316291408f872f063a0402162c24d048e04fc4e5410186020f6c10e88130dfe107c3b380451226202c1bc832b0e22294c00c878b025625c42ac855b12aa14fc2b7858d05d20bac080832f06a2104c3bc845508920d244de84f3150503be0778778823f0c74522818b16ee15cc397881312260c041ed8045043a205458f867b058a1ccc37f880b0fa2047c40b847509ba11a40e0ca89086d047e489880b06f20f6c18085410b1a16444aa857112e225bc4ac84fb0f1604a40ed87c101c207043bc811f0fad0b1601282c48e5f29143fd4573948a1d9a092c37f024913de1ee83cb1021133e2128688887f107c27b436787b62c7a162c30300aa2a1416242bf857e23a416188d0856b00ac0dd41c184de2b4207fc2b50381021e4b789590252076c07f801d010d062e0c58366838f01140e3436786360c7449d42c58606220a0c5c31b058a062c4b9880283170b144018b77043a01b40c58a130cf61cbc4978755004a27cc2b9893683172ddc33d893d125e1d541b3802507b6133c0c5843f1069220e1ed818b087f10fc197485d86562a8c4b544cf8eaa010c2c78549149600d442e443f887e1512162c31b058a2ddc49783db0602238441a8a71126e294c2678883127e25c42318a86858b2ddc18d892f060224f44708b7f15a90afe15f82c492d70cac369896b06312dfe2c6895512ce20d22e2c2210b892dee2338b7a96fb00cc0d3816b943e10341a08a890872135c0b54b7b89b22a6a4fac9f5087122961ea88a48f2b0c7c3ca4b2f820e17f21b0c3610ae9173e18083c30b9e28a2267c41f08ca02ea13dc4cf04f51e6e597879a93df07344f74b7983c61c3a5bbc31f148a1e7a4fcc40d087505ae0c2818302d6128c24549dd93f226e24cec4a31339127e24f89dc96eb142c288864e8b3b2bac2ce4b63856a1c442d7417d84b605f41174b0b80e207ba490c191089923961928920914f0c6c4604713847e091c1694459843a1c4a154c4c505520a6c13b445788ae237422c892488af229c22b88e49573097c0c34537895212ac29b48c3918607840ef88229187209c0f188c2955308f455c4125884a0492111c257044529f61ef8b62834708ec0d146cb809629f2274c29d09d10be628a86ca855f0ca417c41f1855e07c20ddc1cd03751b2e22a86ca853304c443342598552096414c82d28cbf08ec32f443f92aa160c21f41eb804207aa421c31f0fd11dde2568247049612ac0f684528d4f135c21b4429870610a234ec06f06fe2902092c26f1551047e1618b0a82330c8c3aa4117824a046408d811f022e1dda311c1991312112230dc61b0c461a7c286869c8d4b23e40eb88e88c47144c29286a68c371a84352850f0d3507fe311861103fe186a3b8c57305c11b1e16c8a1d030d049642181190ede04943cd41198ee21b1c08c87d48ee3210c3ca4495892610ea239c379072d100e00c800d01610dde131849484470ddc11141998892066422741198232047c3b84401880211cc2014b7386fa2a8c1cc4b038692217c51149f589b2139450f840d068a2c0c48644e18dba1b7c28e86bc862b0f942704109863e042443e428985be0d041a383c700960c24019830d062a0df417a89f50512122a5b8c9750cae0b925b7caf1072d29ce2128ad685eb12bc25682f480d301a4578478389ce1e0a337c03d069219ba2b9ca730ae52db612c8261030d2dae24e823096d30674012855496cf090c11c81b096cb0b040e9820696c70de42704385870a03e244ac3dd07a622525b0ca3109610196019806481eb04c407a868e8833064420c81b096bf155c2b480f095e72b3c4b2c425142205a4206803f15e5106611c81f285f3013c20c82f88aab0104368855512c902fe05f80e6965b107c2338ad6840b17ec30582050c09257e131895e90cb0abc4324ab9849206c2065c0cb15712c9e198835a964b131c2f484369177139c45d46ef92aa1a3a367c4610dde1b3a4a6ca2d129a25a2589c21d0e5128d62048a3485af17fc58985fc8347090c0d182d68f07159456b44fd855e13f2241c483069d1056018878280bf017c20a485f862a0e623c1c1a10f051dfe20f8438821b217c088810d0efd217e404810910bd2c4e0fc85fa960705ac245492d91f223d41e488ec90e318241ddc3bb125920f6027832916251e0e0b3818482471f5c3c581131005042e0858783107a048c438478382161e0a093c10f024e220a54ec05b11d929f659082f706520b624cfc99f165a1e2a4cfc99f10e6046c433499f821e040c44b4535895212ac29a488d863e2002334c867111a1e7c44b826b03a219a23b6c0af143d042e53e810b0eda044c3bb410b8216267a53ec121107919ce339886386460c6c3f84673922e064e18f8802831f064c0c740658ce60192214c429063100e65448b27007101ee25a8975092210ca008c41f06fe119c03d89c3086e00444318ab294cb16bc225442b83ca10aa274c4c5153a13a20c7c18f003d07a60f4898a898f131c27c4a61832207ca52fc4250381296e135888c8d6b1ad413f86c093f71224242838a838f077452181c713f528d65398a5e929f04e409d81a88ddb29b417042ad855a0b4a2eaca35129e1a3a2e7ca7d065d173610c825b049d) (ReplayFast.packedGroup 6 0x4bc522807d0f521cc43f58787060a16542bf87ef08a21ee2097c005013f254c2d5402f825e0a62002c07d0c7e1e0c169802f000a20cc037841f06fe0c6403e841f081a268c0758689013e0bfc47681c70686215c42e88c88687011403e8a290b16157c50d88ca838f231442e8852800b01f4419802f0f0618fc03e841f000a075c4d588ec800b18fc3c182d3005e01f420f8965081a03ac344808711da0014082c109021e20ea04fc41f1316111c21a4087919221ac4a8884a805f01f44198783005e01f433d81c7119500be082863f0f060d0c169802f03aa19ea017c02f029a01f4017812511da244404f808706a6247a04fc54d10b2009c0908074810f285c03e89550b0625bc0438aaf02520bfc4bb872b001e027c376402f80fa0b9c1d1802f074e15d45a585950e4e04b22cac045101115d6017870902590e9e017872302590e8e03e891f00fa0e8c2a68859004e042403a43a3808a01f44aa857510f90d5e434857511710b4e1a187830c7e01f4173829711da075c195833f074e107c4b08297130623b454b83e112da16dc2e885a90582174c0a782d313ca264c11e89a4868718fc1a18073011e01f420f840d01d610fc344859105aa05fc302434380fa227c33d83430f0618fc03e802903aa040c0378833008a0d5c0978a550f9e155c2ad854f0b2a01d408d83a3142e23b43918a2310a50d5e03e891e820701f441987550aae153c03a810310f90d0e3c1863f00fa107c1958961067e20cc43e86fd119504b601980dd06860d244de83570259041603e810511b911460388a96820b01f43a6810502e601cc03e82e7033a06bc185845108930c14488410580fa1124082873e889318fc03e82e7083e1124185854b035e22d44248573060a10742e58a9711711c86391872109151126224863e9107220c4f4436786ce00744864883954626da42ec12100091fd61df87f4902301f43af4809956215d23e7c027022a255c52a478380fa23723aac04500fa29544b8887a8e5f107c5058435087211944f5463f80fa18fc48b4641883e103450f8af3142210d421c84c508ca281a31fc323148a16aa0e5c1d5039622b2318ca07143d179e4fd83188b9f12fc29684ea8b7b01bc2f345bb80de29ba2d5c07d0fe116462c888ec8ae715cc3a64591857e2c64447458980ba060a0e9c1c903a622b22b9c85111b9151642887d087b301f44194371881a2bea1b3c22906e101f618f807c8603287c1a68345147a10344fa419781ba2c2203ec31d032e01f452282e70601065e18e8197148a1d5403e821d10261bfc5be4197948a16242b98045032e0f643fd83670fa10f66468831d07b22914409442f8a060fb21ecc755071a065c0a2807d148a107c2068a13087e1a2404782bf05aa16ec388842f08aa10cc1ec83cb0c6a15061c88a1e87b31f3c23183d8885f1d540cb81450ae6291403e840d1426023c20f8689087e0afc16a85bb0e220114217880b0a8a1642278c41f1355065e18e8a4500fa13c40cb8a4d102510fe232843e8603152c4094197863a291410e872f102615cc3aa8a450fa201f44d1830109e22ddc52286ff1106065c2d588170b1a15020cbc465032d16ae2788b7700fa29144aa858312b225bc50d8aaf03b604a41a8898b13ca1efa2c4c3010ff5151617f89a3102513c62788a4516a113c627888d08a6f0d0450f453596fa152a278c2e716ee01f43aa84f100a2152a278c21d00fa291439986ff16fa29143fd83010ece011447087d089330de4498442188422c42228c08d0c290f664088711101107962128ab6832f137421f83e50812101416d8ac281ff107c23381e515d226b456f896d0932065c0b780fe8597139c23482cb15b61e0c29b8a88876313741f288470a6a2a2c21b430f87ca2caa080c46514ad03fe03881e50856217453240bb80d20e6203eca45063e2ce41ec867b0176010c181831f020218fc522837907c21fec07f881506561d9c03e854513c60c3a07fc025148a03fc187c6710ef103fe21e83e106f2010c1818a450b560c7406985451026160c55383510ece1c3c4da8acb00fa076c09487c1061e0ec45b080fe87b30c7c522880b063e291459c831f0176014452282e70ff60c2c20e89bf0ef10e8618d8806818f0c6c3b140bb8cf60c7418f81010c7e291439988130ece00cc0448b39148a0c7c3fd8301008a040431f80c707c20de414b86710fae1de411083a10f8227bc40a8467083e02ec388881707b216f21d0c42516c2282c40b823507b218c2063ca450ff60c0402282e7101613c451485cf06a60f0c3c5858908a20a442ca881716e204a44bb83a1018e1434320493786922702497c37f0629244e01e89d28c7f291431f8835863e1f4231fc31f0eaa040441a8a450e5e234418e881312261d9a228c3e509ba18fc228835706f60e4a489c301148a0114470c883163e202c1ec83791262205a468ca45102920d618f8573063e19ec41a8a4502021f443fd831d1026220c405832b067e071c3e048838602011452285cf09e2118c3c5881706fe24c203fc32b008a25542c1807f12de076c094844d13da2792043c389010d20d618f87548f9b0c6c3e64755948a2ce22c8ca5507962a1a139c1dd0e1d021e13980868ae30c6c49e454188c62afa015c02b008a06ea214c0430851041608289a286c301141b0453f84d6)) (q (ReplayFast.packedGroup 6 0x3d40668095012e244c3bc4001843a1f44536843f137a205c3bc87fb0792034c0008abc80870c7c0978011008606bc04685450b6a1c444054043865208745968043165a119c34e821d10161e2c3eb87c10e2205f40e6826b15b217420bec14b0e220064194841f0da629d422684f3082e1024096414b8e22006c00c8329083e1b4c21984e309ae2944096c37909160d541a0833882170eac17e40f187861fda077c09307d6185a06dc76715ce1e7a021c41f08ce1b4c4d7842b15d216ec4a4402d86462362008c10b005a05f4008402b92da036a008c011021600b434e80ef008603c454e4011825a00b4077818b002211640a587a88023042c016804301e2042c016818b0096010c1848a6b002225e411b84a50055004607788ed005a1c44096810b14d6052c00885c50ee5062e085802d0086062c078cb2d011e03c20c5c10b005a012c16f8309068225e42d0802a825b042c016812d02fb01b41448a40825b010c077810b0e1600b434e817d025a2a720bec04301de2214385810b005a29ac144812d108a004452085c511d900b6085817d152a00b20bec0ef01ff245c19187f0805703bc476810b06520c2417a804b12f20f1c20282df0066010c0db8941011e00ac1068b1315be0944262849e81df03bc10e810b005b01b401680ff06520c2417a877081ff107c036886112e6012c16f8309066603fc4bc40ef863e03ba0a5c10b06521a740218379058a1c4416f83c714d604b41a38341080a20e4245814b0b6503be085812f0d3a087402180ef0e2219ec535812d00221de44cf85c50fad052e04784d715bd03be0a5810b025e1a74405878b0ff629ac077414b863e010c3cf412f8636064a096c10b0652012c02182df078e0c242028979055e0bd424f8b7b011e06dc4ae89d682270c7c4a987e28217000c47f89530207000c03f404380ee010a06dc467085616bc4d740438086040c184804b06520b7c4e2828912f20abc17a869d0682290425880db01e60a5c0858b1316b5042e26b841f1536111426885df130616b44e740db9626036a081c00301db23fc03fc31f0fc5010e03f80430612012c16f83c712f20abc2048331069e03b406e8237035a250207fc2af01e726144a081ad047a0d62076c3c705be0c240258979080a0ca417a849f06620abc01980ed01ba25040d6823d04b60d6420187708087000c02188fb0fb5010e001804281e30c240db89d7055e257203fc003162601fc07887db00062c4c47d80f186120ca417a80da80ff2c4c2338003083e01fc36980db0085021e08585b280ff0ca4021c31b063e1f7a017c0dd137a0d240e2817d016900ae0d5817d14720b92008c2350946102435640058ce204b2001c00313b200140018b1312e601b4233807d05ce107c31f80ff00f22b5c01a8a97002223b401588210e6a208c40d8429103900ae03e8045005600bc2ab85590ad2152439d80430892292a021c85710762bd4425402f90ce1cf4445889d108a09ac04b80f4800700145268005083e119c0018ad70c7d00ae4b7802f00fa1d5444e40038c7e16ac001806f083e2a5c03e800516260b9c01580ff15fe01fc021883280ff05fc02dc3490b39010e03e80430a9a01d41fd8029010e038439f4043808a01f44aa889f14aa247a007c37f05c2003c559402b800601f4476800516260b9c07f8aff07b201f40158121029a2162015c07d0056153403a814d010d00ae022837f126201bc0028b1308ce01f417389550b0625bc4ac812903b62c1c4bb8b63001e112c20984ad05d60bfc17084491312090c023874c800701f4001878700560c8c43c402b80fa23b4001878710d20764014800508ce107c015805b10ce01d42a685530ade20742c1895500fa01143aa896f12b20cac1bc812903b628bc2c0844d1102104c16182ed06a20ebc1dc814b06d221da015c07d11da000c3c3886903b200a40028467083e010c40e807f0a9a01d408486711075000e31f8003005616ac20f8379065612c400284670da601f44768b1305ce043c57f8671137e26f41a482ff080a102431184f3091620cc4f08045145e0d442a682e900ea16140148569115a03c4442402b883e000c54b8379065612c403e88ed0056043c57f85c280571ea43b987b900561d7a043c029004e2122001c07d11da001458982e70086016c07f80030fde1ee43cb8af50ad6156c4b8875e80070b9c0028b1301fe01f44768aff0006207c4108831104600a44ff8af4800701f400188b9113a00a4081404380fa00141738b1301fe21f4589807d05ce010c0438705025a2d22043c07d0fe201f4476810f15fe000c48f404380fa23b4021875f1042206c411810f15fe00a404b826b01e601d2021c07d11da0114021804500fa23b40878aff0006021c45c8857005206ea001c361000e000c51040438f521dcc15a87b8800b010c4ec8004813f05a4527843a80d7044c3c34005800a16aa021c0430c7d015e503818a8087027c03e8827013e01f4410841f000a027c097881100da2a5c03e8735106220b40218947060a162c0358056825f027c00289531021027e002807d083e027c3e5806d152e236c4a9874311ae107401a884c813f001403e812f14a6027c0e3874b1172243c3f78025033a0c143458129138625da0e3c07d148a1ea439887eb004a0674182894714061b42097c41f000a) (ReplayFast.packedGroup 6 0xca420f8465024600040b1815b0a5a066409f844e82bb045c09d8123007600040ae8a8f02c5057608b813b08ca048c1948001083e14b42998199089e056c09fc6410056170208bc4650a06048c01d802b065200040b9841f022e05242f7813f16ce06ec133825b04c218343008605042e0a3c2fe413f88ca182c2fd813f040617f209fc7451122033c427413b883e1b6a09cc3230f9504de006801b03090286050801e815724fc18d89288137138404d86e30a4e1b0204dc5210a3e146435f40838a0e147c361403b800202ac3b6809b08ca02ac4ca8001044e08b401583290076266425f8aa30036020c09b81e701fb01c433185b70b7e03f209bc32908ca266455180011322268a026c65316ea2d7431c403b8002079c015809b08ca013400080ab044e048c09b803b027d04de0ae82ad02c500ee113822d162600ec4be841f026e04e400a8013009e02cc0d883d101de290408f857882731194589897d0652107c07c8167027207a409d4167865203e4589815b028e09640a0848a827f026c23283e6827709d409d81390282093c24583551079048e091813e828f0ca41aa838105fa11141db40ab8002079c05540fd91d223e435280fc82830e0c587413f80560232085c3c907a6223206cc329088a042a055c02b000204fc20f802b000200ec05580ef009a2c4c0c4803b003a059c06c413f96ce060a09ec03b00de026425d89da81fb07243e340f9895e2be2026c00103ce0132077c3290eed013604d84651626000401d802b12fa0ca420f8093028208b411380ef0026013c0d883d10eee01345208a0f04f603f415b80f881df026c2328141000208b40158093162625f40778247027a03e616a80f9020e181415f8891112e0b04455413d805603bc5b38247013611940a08001045a024c589897d05660adc07ec2d501fa041c30285fb0bfe0afc0fe889081fb026450780fc81df00040a082270056024c04d846505aa2c4c01d897d01de2aa40bb81b10b7a2cbc1258191027e041c4c585ff030e181430181b5057e0a0444440ef813611940a0800100562c4c01d897d0652107c1e880ef0eee024c16a818701ee041c3028603057e16444338a5b02f903be23289950056024c000846505aa2c4c4be8329083e1ddc0a380ef1306041c302860305022cba077c227045a024c16a803b00de026450784bb156603f40f6824f14ba04f41f581c711d20b5c077801116020602077c3eb012603bc31a82010c41051e58988ed11f222540a3810707de18220a3c8ed11f22254113822d05aa00ec0378099141e12ec07e824f14ba04f41f58932828300ac0a38b67000200ec055809b08ca2c4c4be8329083e05043bb81b8838f277c32941b981260b540c380f7020e181430086030b2209fc0be418784ee260c23c80f9813203e20bec2d501ee041c30282bf0f290506015814715522d9c20f814112c204fa0a3c001007602ac04d818700362904015809308ca2c4c000897d0652107c3bb83ef143e0d344db8a0f023e041c438412785821af2091c1e70001044608886b50d750446088829305161ada088c6af050a1ac2057c6370c72143431e40ab82d2062204fc123024e21cc08888f0813700040f3817d083e0ca40e68001038e089c116802b0136023420f8a1f086602bc0ae815b0a66173c0e7409b805605f45b3841f0652073400081c7045a0864369897d0126027c04c809b0156041c24585ef0bf213d422782ab0c0a08140a38890813f024c10c80f9020e027c2fd85f9020e182c21d8b2f130e080c334886f025620a20bec001038e0864015817c80d701ac476417d8652107c369897d143e05f4219834503720c5c22741bb955206ec0d841c7805600040a481c6839f2c6c22741cd85760adc22741c78652107c369803b12fa287c1e3817d08660d1400d84030372061c0cc897a8377252c49041b98936263a035cb2300d61fb20d5c40d000106063f687f50fdd03e650780f88297006c0c0410f8a5625fc36e85110d79040e33b850d0cf103d623086cf0dd20be428c86cc80572934000401192722292003c4e508710006522801100060004003845911661c543d4873f065200840a5869d005622c4410804101ea139c081810f02122c0c424418b8692217a087c8b10e2a01d40e580430961040e2a6895506ae0cfc52188ac81eb004400080070e7e2084020802b011a1ea445880031166052c34e8869004223b419b81d70a9a25541ab85b70e2100ae0038001000622cc0a5869d10d21ea4008873f00420ca422c8467165a00ac41088ed115a2bfc020810f00ea15344aa81b902060d5a003c001000623fc00087f1029600040088007165a139c2b981af011a16d4520861103aa1c6c021c1cf00d1001e014814b0002004447681d9008615cc0d780f50316043c03a854d1066001c48f418b8d3a21f2021c01102960ca420f84670da62c4c021802b000223b434e874d106621f448f88cb021e04c429f868e82fb220c219414b800203fa015c33f00550006000867a8207076c0be4001863e0004008873281eb171c3884043965a119c20f871106f2052c0be80190812101456c812d09ae2c3a000c103063e2474021812f063e004407a81af011a15142da8a4106fa0dec37f800081eb010c097831f06520e740158b2d0d3a00943c587670fae1f04098826b136a)))) (q (q (ReplayFast.packedGroup 6 0xfb4055410f80c204042818001164a0f2408783ed0275043e03081010a06000459283eb0792190c34d8503021e0b1c105820d0d521a1c0bc802b053e0a6c3598a7f0d72297c0ba81b5115d05e64af84b9081210ea087c3c90a06048c087815d0bc2265434381538d6605d445340618202140c00083c900c2054c27783e7015504fe18f83a08203140c0bc8101148a000422d813f102905ee18f881482f3116c0a9c00100c2054a0bbc50307cd054e0008570827f0c8c49e413b89ce211c281839300560ddc09140ab8a0602ac37082bd0bd20ae404d84950429049e26384f909920c62085c127113104061f688ba81c70b5415f86bc81571b8458a86bc80d701044f740618a06139c56b82c915fa131c4ca80f480af1a3c2cc83a48093000409d80f50bba023427f84c709f2090c11c8433090e132450e81ad06320cb418489410b422c8201dc17702a62372018c9d9006100de50f84970982281a018c9f9000202ac01d8031006e01c4508898b056229840f989d507a208ec02484a1053a05ec0808099046100de02b803b03ce00da02ec6e10d020e7c36c405793f2018401d805700ba00042f48541019501864fc803b00ae017400085e907ce032a02ec05d0bc2018202ec031092612e44ca80e280af015c075803b00ba01aa07ec0f70bb60e3a035c05713f2138c27384d7007600c4055800100d6197c38985e50d8e03f429b848a80d700044fc85e900ae01ac2a080f78a56043c07b85290a2e1baa07bc10f0a561b2428786c480d727e427184b480af02ac4fc8001027e0aa40ac814f02aa05e407b8ae302fa015c15485e9098601ac0bb810b013e19d20bec155081a0d9a0bcc03b02f2017602e89a282f327e409f85e514fd04e609c88d882a71174493413f93f200042f4815d02f100ee01d840d15d100ee4fc813f015600040f7808d0bd2103450f815d06820e44065803b11d103a6074897a80772d5406c803a827f02ac00081ef011a27e42f4815d07ce032c47483bb027e190a055c9f90156040e273840d143e0d044de8a2b14322d542a5823f01f22dac55040ab800227e42f48a1f02ba125c2608a07059205e4055406b8206054c0ac80fb00d61834305850d0c1d040e065814f01f601ac14381030a4a144c33f417987760f9c08740e38ac2038a01bc03700fa24a20bbc46308b6239a0b3c35f003e265c268415d8cae287a065c15d01961924287864c82bb191c322850d0c85052655a8b7c828f21443ac414192ea0572041c521010504de1818448825b0524180410d895e127a082c31f169d040624e84e881fb101c2104039862600e2076c0011449019616d8064800f0c2421140038f022d62000c00113b2000c00380ec81df11ec24284ea81b308fc12581b080c300c44ca84b90f9209a40304087863e041201bc8431209001e00081e7000d00360ac8396800f001c000840f01b200dc003800d0e2200040a480870652004c07c801b00320cfc34e897d083e04b40a0898316ce2aaa043c329000e0034388801301f20064000897d09c6021a06cc329000e0034388801301f20064000897d14262b7c589840b010f135c0964037800e13c4000400d83560004003869d083e1a2401b8a13087e25f4194843902ba2c4c4fe800d003601b4046818516ce2a6407e4037848e0ca420f824b08fe1b4c4d4827908ce28440f640078002079c0034011802205dc0bc83d7113900ae36e80870dbd001e000803712fa107c003802b01b206ac080815d08722c4c27284d901de05f408640ef865203bc1aa8381107a21840d88136821b107c000843909b2139421a8b1314a625f4194823f090208942458aa106aa0e040a382f710c204341d489910b7d04ee09d81670a42149c32741678c72146431d40d98056001c000803712fa0ca420f81ab086a10e458984e509b2059c06c80ef8916092c07780f90362002c1e840d986520d541c083af10c20eb400980d882cf2c4c194823f044a122c55083550702059c0a3417d84c212020b3c0d9075905764ca85e3030504fe31081fb0c4d001e0158007000200dc2598329083e05240d5843909b20a7c27e818304c20572003c03709660f9c0158007000200dc20f8167035610e426c813f021b107c00084b310c2006c036808d121a04342d9401180220f044504007800200dc4be841f00de2b1c52080ef070e0e240a48a0f159a001a0b3c02b000200dc259841f035610e427284d902ce05f409f8a4082fb003400d81b3030a2d9c54c4179879a0efc44d417787ba0f541e488a282cf265425b8182821b04343c88109108105765b38aa90362252c0c88452807707fc01d861903f218b20adc6490c9a141432541238dc21b7c28586bc8197149428986508077080c0fd8612806f0004206803b00da000401b83290e5d019e194804b01f200c4033897902f2032c0d4403b8002103401d4117822e048c14a828d0c65048e30e82830c3d045e30185fd05021812043c5050dc100ee01d8123022e1dfc0438329154618c400040af815e056c29385150ca1056e32485110c9904ee32586490a3a18da043c06f010d045e00081e7022e11940158329083e04ec4bd826516ce09040dd413b800200ec08b813b09b6299c0c1413f87160ccc50f41178002079c09d8329083e1194015811702ba04fc29782cf033206c209fc1170276) (q (ReplayFast.packedGroup 6 0xa240be8039064e0a5c1f0833f11da074c0ae869a80730d042028409000200ec00684e709ae0e444768721007204ec0eb87ee801b140c006804881070f1c202800101060c9c0ab89c501ba250c4a0402b80ee03fc015875300fa03fe46e802b8056018603e807700fd00ae419817b0002056c01d809300ee00ac1b8806101d623b40f0885905821fc40eb8027024215f2015c17b012600cc0ad850316e201dc000892703c200ac07f88ec80570004281803b14e60a5c27381ef065a1aac024862d0bae049c0c08159005503fe0ad817b000200ec49381e100ee060c2bd895512ce23fa049c07701fd020e041809283070b045b2820703ae1ea20bdc17b00ee048c0c1417d861205f2082c0770209060e0bd89248303134c28183b90a36148c28483970d8a2194375417d86de05d44a0417b80ee2cca0bac033153d057635083b90a52146c30d869303e21a8a0adc07702ea056c18f881682b7056c0bd800102fa05741e3417d82ea01f40be87e282bb0c9c4e2815d13ce055c06e894082f705d40bd812282fb0c7c0ba417b863a05d2050c2f715a602820bac0770fe22cc40ad8b3d093224a20adc077026a00040ad817502aa055c0ae881682eb05d40ad817980fa1f8a0bbc07d166d05d60ad87f082ab03740aa415b863e056a0aec2891261056e59e81350e520ec4494415780660c2416f83c7009610241a7833101c60c4417b415586120b7c1e3894103ce012c1a2840512860bec1ad80f3849203ca0a9c827026221b20a8c8c312c5029602583090066051c11481a1014a25e417d8a1d1371053e25682fa828f0f1c18480330696277418883f3138904fe03e875c82771a6c34a837506c60db432a8699130a1a5a06dc0db0e6504de03e8908826b2914085411d823a24d2091c31f1025047618387568217042c40980cb863e032a087c9e71389042e18e80ca820711dc2414101847607ca07ec76b07ca1d8a07dc3c307961e62077c3cb0f35030606089cc81c7012c19a83310d96007a06bc5770fe5032e0658924814b17ac05280b88197291459a40bd80662772058c13504da03ea055c74d026e23fa052c9850161028e0688b170e8d00460088642806f0c2404780371371026e019804b061206dc53589bb12f1024e48a83230fdd01e6589840f00f1020e0bb80398016000401c803b010613bc05240838002002c4934039948a002c01c809b00c213bc05184e711da138c00085030bd22c4c3f8872b0106227c161810100f2186c0ec867a8107139c4768b13020619ec0ec869e80f3103429b8a3a80c3000449340399626002c281800100c201e421b8083079a00443868038810710ec2048503164a020c087895f0055020e21d84090a062c94049808312be04ea052c0d701470f14488406181362c4c005872b00c1026e00580fe8127140c592843b01061b9c204851912be1b92030c1c1158a2bda02ec3c7006f019416f400b948a017428183ed00ba0004281800b0bd2018401b84ef0c9a05640ab81510d9219f4332868304a602f41f38145014900de02e807d0002002c01b812307220b7c485403781260174000800b00c200dc0918391143e06bc47381470c31024e049805d00fa0004281800b0bd2018401b81590136048c2718391096a1ab416f843111aa23ac19682c101f9026e01b808c81270174281800b09ce0f9a02eca4500020f2403080d709de190c281800b0bd200dc02e80930136038c16a810b1125026e28184e709ca12d407b829f0cea1acc34d809b014605d43438261034606b2051c887118204743da409b881a16244d1405d80020f2403080d709de190c281800b0bd2087404d84e3006212d407b8837029e0554572867500ba1a0433086b30bd604c40518977136620fa04dc0010792018406b84ef027d002e03083c90a06000404d83ed148a00041e4803700c2026c281800b0156131c58a8433081a0122055c0f502b2056a04dc5030dbe035c08785050cba1b72030c037000200ea01bc0ab0792140c000809b006e13bc1f680d6806f026c05580610a06000406585e907da0f24321803701de03dc106869b0d0e054c57286b302ea19ea0a9c40d143e03ac4ce818281df138c28184b4806f0f24321821d0a0603bc07b820d0d3600dc3438ae502a503be07785d909522654248853109161acc35e84c50d7209fc18d88f281970004055809b0792140c1f6850301ae043c276802b04c605e204dc0ab00c20f24281800108b623dc45482c3085e026c2f4810101ee186c5228815019607640e8820b0cf6262c46741018a0605744ca85e10a6219ec34286b102ea1a4204dc3c90a06040458a809a8203116c1e4850301060c6c49e810102761b9c28c86e48277141c28686e282030ddc4af840915ed02ae08084ef079202aa03dc40d045d002e28180010cae25d403d84bd096a2dc43568a1505ba08f411d847d00160c2c1ac83f905f9035e28186e1162a17a404d40ab88b605142818001015604ec2f4864d02ae05440ac867d0cca1a0c3648253017a05dc052c38d09c60e4425a86d70dd602941b980d7067904ee000845b0156140c0bd817d164a04ea0bec6570aca01ea0bdc00102ee02aa09dc64d02b203d2087c503021d048e000813e821f048c04dcaa50135020e04183bd0d810406000807902f501861e4850300020404030810f09de) (ReplayFast.packedGroup 6 0xcb43ee83c300ee139c0828069001612c4018407780fa1f843f380410fa601ec4f787e90f6e116c02b80770f09006e18f801a801f0c6c589831d001d01ee26e846913f201ea030c4af029d003e0078193063e0184409407b85a20f9429d853d0a022b74088406188aa002c26e843b146210dc423839902722a22005c4551016002c40b402d829a0182007c00f005a048c0c980a509ce0b2c1f6807a814b28fc18f803080f704ec5b7406b829a2bac1388347068208cc11f8a6d168500c62738031077202dc03483968063139c06f809903160422007c02d001e0c7c3b488190f8625a44aa858d023a02e2007c02d063e003a00ec43907ee03e451e400f80f6003c00e80db02062d1c035401d803a01ac01f8a1f081a0414018892d016e2a240b584390422083c4c3811680d703fc47a880f0eca1efc03587ae813b0e645a680f90b4501be1f284dd02b1003e007801d01f61fe200ec91d065e16344aa80d6801f01ec1bf8931013a037c1dc8a9115de0d0426b8ab306b2005400e80a5001e01bc05bc6fb07921c0a037c341068e0dfc0378a8909160c6417783fc814b29b416d814e80f702dc07889551346163417f80a5065d00b603d80ef005a048a05cc0b9065d00b618f802c82770e5c1cd830d00d204e616d82f4805b109456d8803005a040c06d402d89ce00ec03882c902120ee40ac802d072d042648e8099065e288c2c686f30dea1bbc37d40ef863e03bc40287690cde06f43bd81db0e1e1ff2077c1251005036e48e832f0b1a255406d880a80f701ec18f80ee820b11a41d840ef81de202c07fc3c30ff503be077878d0ed2203434789550b1a0cbc18387fc81df200c04c8061884a01c41a48061003a06fc5278b4d16e501ee03d831f01fe03bc1bf810316c22c343d0410389ee1e741e487a481df03bc40040ff9026200c1bf8b6101320fb41a48a9081e31f543b188070f5a01ac3de40df923a0cbc2c68955016e053404c40d78f8220544b48766816f1d8c40389690f7901ee03d80b7063e02e63fe83c3101902de18f80a5147e205c1e4880a814b03c41e7407b80ee01ec052407780ee0c7c04cc91d065e163c2a487790ece2aec3fd4077813205344f88061068a01dc536831f0df102965608307065e163c2a4831f0ed22aec3bd407b829a0c7c4024077884a2cec5044045807e262c20681690832061200fc0df047608f400f804480c300f44f48b5700f602e2015c02b0f41007e01e85eb06b2007c244834502e2089c05b404585fa106c1fc85e680870d14253403b884a00fc206898b092e08241e8402b81aa1ff200cc21b084a079413781c3003a05b40b781f315da091c11c82b7163a13941508438802300e41f58010801b006403b800d007200ac022803b008605e201dc03b008a00ac03b817702ae018201dc00d0072006449b801901ba003401c82cd162600ec1f1815f01ae012c184832712820bdc07c8175129e0eac29c84df028d00ee00c80dd01ae250405280010075035e0158077008a05da030c1050055011618f802a805b133c03482a7047e2632015c0770fe201140068039003200ac469802d00870a2418a402b808a003401c8019005611b402181e701fe23ea021c00d00720064015846d09be01140308297061e0c541f2815905122164481871f105623f443e8109008607841b24061801a00ac236804511f600ec0ab402b808a003401c8019000204ec18a82890055011603b87f1008a0064006806108da2cfc14b891e80c3011400680390032000409d8a7d11c90116022800d0072006459e89c110fa0d2442c8109012e0d844194045801a00e400c8b13125e0114030813b08d901860cb892f059a137c50f840d0206105457882a7016202744d340458032003401c892f005a00640068039125e0b3409d846d09be2c140e58323105e246c46388b7008a054200dc07d0fbd0066030801900ee006c06b8138807700ec1e3413980ee04e206bc31f0f99018603b801b11ba1d4c3c1801b80c2012c18480190036035c236800c81270c240258b21164e0b7a00dc01b0002041200dc061012600660068289003200e4498846c80330b7c1a083470512012c019800d16260ca401c89c501f20f942218417088a109c2458019003613542688167091e14e2049c0610612012c049800101af055c1e380dd02aa10144e3832712862712049c07701ae01dc190406180c2024a07bc07d00fd024e00680f708da00e4476809300ee13741f28aef02b2216441987f111fe075c013810900ea15344aa8967124d05661a4839a81ef00040ac815b00ee03da0adc15900ee1fc20acc31f00022ca209dc0011231043e41281df106d03fe26e83e516260a5c5648315054614041be837b15e214e42548acc814f088409080a681ef01f4041c31d0fc901260ee81e10f8900e6238800108dd00ae1928900801b056c0bd802b0096003438e82df078e102420280490682237401c832701f2001c353848a8073002c471400d8056012c0bd800105be0f1c2028039043a01241a0800d064e03e44e28a35128a250c2e4400d82b6140c015817b009205f416f8341051200e410e81e70002017403b800d09ce135c1c885e916b61c4c07b4049805605ec1e3800102ae00ee06e815512820c9c0874039805605ec1e3800102b6140c01d830905be079c02e80770106))) (q (q (ReplayFast.packedGroup 6 0x248a062c0030e95030e001884a817f000c42b40bd8006215205dc0030e7102e6001885a816f000c38340ad8006236a052c003111d0286001887c813b000c38c409b800621aa04cc00310fd024e0018868811b000c43d4085800621d2041c00310d901fe00188dc80fb000c3a6407b8006244203bc003123d01b6001889e80d7000c395406780061d02032c003118d018e00188c880bf000c465405b80062332027c00311fd0136001871e8093000c482404780061d22021c0030ea100fe00188b8806f000c458402b800622fa011c0031065007e1e28056803b291400ac0030fe1004e001891680130f84546400380060074004821d002a007c18f8012803f0ca44e2841700960c244bc803300da196c556810d01c6047c4c289cf00cd004e18d801d063a000c009800d00120004047809b1009007618e8009000204da00ac00900060ca44e284170612000405e4013863e004c4b98002802704bc0018b13001200cc00a840f034e004c184804b14d60a2416f8329128225e417a895b06821294213825d0295005600480010006051c009c00300fa25cc00480010105002603e8008800b139c14b82c905460a9c0358005049a08fc1238477028627dc119400589ce0b2415182a700d6001400583470029004651b8235068e1ab2004c1350012044c0014009843a000c00480330612012c535828905be0f1c02e81e700c22a241a0840516b6135c00b800d011e004c008894113ce2c840798092802f0f1c202805d05be02240088941042210da008c3090066004400b84a5018a08ec20d8092802f012c59082f7143a0c4400b401380da0c9c55180a106321334009401585922bf42c980c3136208ca008cad314f21b2a004c31b002a000c0088a45006e0c6c18f80030012200a00bc23b017d0046001830900960184019800d1626022402389d113ae09141218093143a250c50682e280130c24042865b00ca2ab2001c31d148a01f403f8a45003a29140918a450006005c004801101d6007c18f87c10ff609cc3bc401f863e1d9a008c00903ee023400b800103de21440d780110c25000e52280028023043c0f081dd119d000e00481f7011a005c00082e70006010c0b9803f081a287c4d1802b00b6007c00883e90a06017a00fc0430012005c0fb808d00060b9c000803f081a00ac02d804f0046287c4c0840d007e005c00481f7000207bc316846f0a06007c506804d01d2026200fc017001207dc00081ef0b722d9c55480d91346287c206803f043a04f400f809912f602b40c7401f85de0bcc00f894a8057117c2b84003801207dc0468017000207bc173821d00ee01ec01f840d143e00ac02d804f15520ed44c0800300c611bc28180990047012401140998c5218bc31585f1091a095c1f883fe80c707dc0314003943e260400481f715520ed45b380d91346103401f800105b20bc40ca894312960fe42e68485141a2db43d8812d04fa041c00186070c1a17bc1b588ee809f07dc000804e80f7002400081f7011a21440d7804f83de013c3094077801207dc0468001002e0b9c0218173007e103450f89a30056016c03b846f0a060f8c02fc00903ee02340f7804f0c52184c3138401155226042c3862f0b4e123436a82230c4a017c2f84077801207dc046800100c707bc027862c80b705cc0fb81ef0336013c314862d080211bc2cd85870a06167c2d3818d04aa18ac31782d91571013e0878049863e0122021c00900020c7c02180c6809b0b644a1818480570c7c0154017948a005a018c1011465005e091821d006200240fb8001008a06bc428808d063e00ac30c846f009a1374212891d0c2a005c0768409080a0b6c04e404d8002010e48e83a116d22d4a018c001001207dc18f802b011a011442881af0c3211bc281876115021d6c18d876301fa281430b80ff0ec900ae22f881480470c7c0634017884a005c02781c3148e26b2004ca45106a2914004801d863e1cca00dc00b0059005603e8906801329140044013955a2c1c2398a7b1402032400a8a7680130c7c004831d0002204a005c4e70175002607b831b00160c7c589831d0ece0c9c40183790012004c40c87010ffe287c075800f15121df4072808b0632034c2d840138026022c409891d06f20c9c19f840d01d62d14072814100361dd43cc87bb0046033c565401b881a2d1429b80eb143e103c00d83db01aa17d42d88391063227e400e8a890ada12ac381820f0099004e1bc832707c22724409800f87c200fc0b580790422083c0cf81a502c216940b1400980820c9c00788190ffe1ed419f8307004a1f140b280130f46035402a89b50a8e04a409580090f1e02541c240138f6a0c9c19f87c5004a0c1c1bc80410ce20f8414b877d0fb2034c4da81290766297458382b50f1d003e007808b064e247400980e500561ff43d587750f320cfc01280cf15961eea015c813067e006c1ed80d5013217d422d83df102d006e3c98b790edd004e48e8349137a006c00987c30f6600ac0128aca802726f41a4804306f20c9c02d8409080a0b14513848b0026135c04e401b86f20c9c502842d0f661e840158a69004a26d4031812b0f19003e33883270ff6204c3bc833f0e1e078c3e0400b86362c4c007831f063a04fc00d804100fa1f843f2854b0f4e00940058b7715ce15642a487890fb9002e03e87e10dee) (ReplayFast.packedGroup 5 0xa9407080ed133e02840ec895712e1004607481150056028409280ed00220764029402b822a132a00fc3230039001e58982df0612012c1e3834100c229b426b8006803703b407d866a80330c9400e400f800601b2006c4251422262c0b48a49056200c2001ca45028a000a005cacf003100160a680c08007005400180050646003421e800b0196268c02282ff01fa07ac06980e9001303ac009400580122c4c00a80030216006c1918a1f0076103400780eb000a0d14077804700ca28ec51e812d12d211a421c80ed0aae281c0e8854f098a130c1fd8a63013d003e4d182ff0076007c020800f0056034c0f581e300bd00ae01d840d017e02f406180b700f22d140f18455088202e2007c01f13460bfc01d802b01a607ac0f18065013a003a015c0bd016e003a00fca1f007610340798067008e02ec544800f168a1a2421c80c5008603b41c883c503a20484336401b8112087c0268535168100261738b13002a000c21e810b081a00ec4d1830b0112069c5158415042607d41238535167d0016204834d13d1000e3398009000a26fc17f8349003a006c028802101fe025434580a5072a053400180ac80370024002806d0017003403e400596260074002806d00420d240a6802b129a0c9406d806f0036007c016800b0e2e038c07883b900ad007e02d801f0135006e1a4839501be006c031402b829a0d241ca89bf05fe00f401f8093026226d406680b3016a17ac12f835d07720f9402b802a800b2c4c00e806d087a012403e8005005d012621e808706920e544df82ff137a29ac0e280dd011200bc196865915c204cc05a899b0592049c1dc846b045627dc208812907ea0e3c07a80490522031a04ac8510aa900260748135001219ec00e806d00fa2534069805f012a03b414b812500ee17540504095814615342a889550ac6268404b81290129028e014868c812f00a40534095812a025c4bb80a0810f0c9406c4009801200340364009810e03e4589843d01460074036803306fe10f4044831516e211ac1648009087a0dfc05884ff064a02bc06740f98cf6007400880ed03b203a40908052810f00740438b13087a032c051c06d000b022402e8004810f19ec00e80ed03b2021c00880e900a708843334025804a01040ce8052810b03e405180ba802f04ac0424007800e29ac00b40038006054a055c0030155028e00180a281ff000c2b940fd8006230a07dc00302fd03e60018b1681ef000c49340f380061bc2078c0030e1103be001872481db000c47640e980062162071c0030e59037e001872681b7000c49240d980061d3a06bc0031179033e001892a8193000c46f40c78006)) (q (ReplayFast.packedGroup 4 0xc04780210022218c00a807d00ba00940768009003d00960098b1300d6288a010cb0b0b71007e08d801d83ae013c33d89670052255a00dc0350215006621e8456802f259c00b8080802300440288005000602442f680148023000c0368b3f0042001400180d5002201540f589b50a8e076c0f080fd025204ac2a78083139a165c00d8325006e262c064401185fe035406589a3000e009433d400780fe00160028011081e2c4c003801f003a003c039800301e6022c09a840d0a6e03ac5a180e5010a1cdc2f74011800e007c08c801c800f001400e800f01aa001c0f1832503d60bfc4d180da800f017c002803b0269001600e80070022001402f4011929a19ea002c019001e001c06a801d0042007c03980030116004400280e5005a00bc0158567136a17cc095830b01322814046402b805602842ea80e8805f049406d402d81ca01cc04580d5004203ec52c802b00aa17cc2a3830b0a9e006c01f8a0501ad00ae05580db140a01da002c9bf00560bfc1858567136a2814002812b011900ae4df82ff136a04a409589cd0131007e0288007003e0074009806b0292032a003c00700232cfc00e40078022007421e807d0cf6017c51683250a86036c003855d09f6013a008c071003a003c0398003087a19ec014813500fa01ac003804f0022) (ReplayFast.packedGroup 3 0x11807b0002000c07b4001800204d2001c00f001229140088005000610f4047800703c2006403e803300ba218c00a801301d2045400d801d01d204540688027000a10f40068a7315e6002c01c801708ea155c19d854f00b202a403a81d50125006e4318015000a000c003801103c20064047843d00fa01740748115002600cc196801b003b07bc2ff401b8962003410d84e700d601a2006c005000610f400680ed01f6007200cc00703c20014001808f087a11b400c862d00362a4c0f982450472039a00dc5f701a203a2004c0350036001c21e800503c2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15846 : (runProg 6 (evenMask 217) (s15846,get4 s15846 0) p15846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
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
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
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
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h38 h52 h71 h78 h86 h98 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s15846 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z7022,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1212,(R (R Z2564 u34 34) u52 52),(R (R Z4755 u8 8) u78 78)⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R Z7376 u104 104),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,Z1502,(R u121 Z2936 121),Z5294⟩,⟨⟨Z672,(R Z7773 u104 104),Z672,Z672⟩,Z1823,Z3263,Z6096⟩,⟨(R Z930 u86 86),(R u101 Z2313 101),Z3613,Z6917⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z7087 u71 71) u104 104),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1324,(R u101 Z2732 101),(R (R Z4806 u8 8) u86 86)⟩,⟨⟨Z455,(R Z7467 u104 104),Z455,Z455⟩,(R Z1548 u86 86),(R u121 Z2981 121),(R Z5503 u86 86)⟩,⟨⟨Z688,(R Z7809 u104 104),Z688,Z688⟩,(R u38 (R u37 Z1913 37) 38),Z3279,(R (R Z6602 u104 104) u108 108)⟩,⟨Z1018,(R (R Z2403 u39 39) u45 45),Z3823,Z6943⟩⟩,⟨⟨⟨(R u1 Z89 1),Z7187,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z1384 91),(R (R Z2830 u39 39) u53 53),(R Z4880 u8 8)⟩,⟨⟨(R u91 Z544 91),Z7555,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1621,(R u121 Z3136 121),Z5736⟩,⟨⟨(R Z775 u71 71),(R (R Z7849 u52 52) u116 116),(R Z775 u71 71),(R Z775 u71 71)⟩,(R u98 Z2148 98),Z3321,(R Z6810 u104 104)⟩,⟨(R Z1092 u86 86),Z2439,(R Z4046 u8 8),(R (R Z6967 u52 52) u116 116)⟩⟩,⟨⟨⟨Z188,Z7296,Z188,Z188⟩,(R u91 Z1425 91),Z2875,Z5038⟩,⟨⟨Z605,(R (R Z7674 u52 52) u116 116),Z605,Z605⟩,(R (R u98 (R Z1761 u97 97) 98) u102 102),Z3200,Z5849⟩,⟨(R Z827 u78 78),Z2227,Z3413,(R (R Z6894 u71 71) u108 108)⟩,⟨Z1158,Z2465,Z4550,Z7004⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z7026,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1234,(R u98 Z2584 98),(R (R Z4761 u8 8) u78 78)⟩,⟨⟨Z396,Z7412,Z396,Z396⟩,Z1506,(R u121 Z2942 121),Z5402⟩,⟨⟨Z676,(R (R Z7791 u52 52) u116 116),Z676,Z676⟩,(R u98 Z1848 98),Z3267,(R Z6264 u104 104)⟩,⟨(R Z934 u86 86),(R u101 Z2322 101),Z3647,Z6926⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z7114 u52 52) u71 71) u116 116),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1350,(R u101 Z2740 101),(R Z4820 u8 8)⟩,⟨⟨Z481,(R (R Z7484 u52 52) u116 116),Z481,Z481⟩,(R u91 Z1580 91),(R u121 (R u91 Z3029 91) 121),Z5568⟩,⟨⟨Z724,(R (R (R Z7814 u52 52) u104 104) u116 116),Z724,Z724⟩,(R u101 Z1996 101),Z3283,(R (R (R Z6614 u52 52) u104 104) u116 116)⟩,⟨Z1029,Z2418,Z3866,(R Z6951 u104 104)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7207 u104 104),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u91 Z1390 91),Z2853,(R Z4898 u8 8)⟩,⟨⟨(R u91 Z557 91),(R Z7607 u104 104),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1646,(R u121 Z3143 121),Z5749⟩,⟨(R Z799 u8 8),(R u98 Z2161 98),Z3353,(R Z6857 u104 104)⟩,⟨Z1097,Z2443,Z4258,Z6973⟩⟩,⟨⟨⟨Z192,(R Z7312 u104 104),Z192,Z192⟩,(R u91 Z1430 91),Z2900,(R (R Z5090 u78 78) u86 86)⟩,⟨⟨(R Z615 u108 108),(R (R Z7684 u52 52) u116 116),(R Z615 u108 108),(R Z615 u108 108)⟩,(R (R Z1787 u33 33) u39 39),Z3206,Z5869⟩,⟨(R u65 Z862 65),Z2232,Z3443,(R Z6898 u71 71)⟩,⟨Z1187,(R (R Z2483 u104 104) u108 108),Z4714,Z7008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7030,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1246,(R Z2589 u116 116),(R (R Z4784 u8 8) u86 86)⟩,⟨⟨(R (R Z404 u71 71) u104 104),(R (R Z7430 u52 52) u116 116),(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,Z1512,(R u121 Z2973 121),(R Z5457 u86 86)⟩,⟨⟨Z680,(R (R (R (R Z7799 u52 52) u104 104) u108 108) u116 116),Z680,Z680⟩,(R u101 Z1897 101),Z3271,Z6354⟩,⟨(R u91 Z967 91),Z2367,Z3696,Z6931⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7147 u71 71) u104 104),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1356,Z2784,(R Z4831 u8 8)⟩,⟨⟨(R Z506 u78 78),(R Z7504 u104 104),(R Z506 u78 78),(R Z506 u78 78)⟩,(R u91 Z1590 91),(R Z3074 u52 52),Z5601⟩,⟨⟨Z739,(R Z7822 u108 108),Z739,Z739⟩,(R u121 Z2093 121),Z3303,(R Z6723 u104 104)⟩,⟨(R Z1040 u116 116),Z2431,(R Z3974 u8 8),(R (R Z6955 u52 52) u116 116)⟩⟩,⟨⟨⟨Z141,Z7242,Z141,Z141⟩,(R u27 Z1398 27),Z2857,(R Z4902 u8 8)⟩,⟨⟨Z578,(R (R Z7639 u52 52) u116 116),Z578,Z578⟩,Z1652,Z3155,Z5789⟩,⟨Z812,Z2170,Z3375,(R Z6862 u104 104)⟩,⟨Z1103,Z2447,(R Z4322 u86 86),(R (R Z6978 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u101 (R u65 Z239 65) 101),Z7347,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,Z1483,(R (R Z2911 u104 104) u116 116),(R Z5116 u78 78)⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R (R Z7719 u52 52) u116 116),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,Z1799,Z3245,(R Z6000 u104 104)⟩,⟨Z878,Z2236,Z3475,Z6906⟩,⟨(R Z1198 u71 71),(R u57 Z2490 57),(R Z4737 u8 8),(R (R (R Z7012 u52 52) u104 104) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7034,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u121 (R u91 Z1284 91) 121),Z2639,(R Z4795 u8 8)⟩,⟨⟨(R u65 Z437 65),Z7442,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1527,(R u121 Z2977 121),(R Z5484 u86 86)⟩,⟨⟨Z684,(R Z7805 u104 104),Z684,Z684⟩,(R (R u101 (R Z1904 u97 97) 101) u102 102),Z3275,(R Z6420 u104 104)⟩,⟨(R u91 Z980 91),(R (R Z2380 u78 78) u102 102),Z3757,(R Z6939 u108 108)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z7177,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,(R u91 Z1379 91),(R (R Z2804 u86 86) u102 102),(R Z4856 u8 8)⟩,⟨⟨(R Z510 u78 78),(R Z7541 u104 104),(R Z510 u78 78),(R Z510 u78 78)⟩,(R u91 Z1597 91),(R Z3101 u108 108),Z5689⟩,⟨⟨Z757,Z7836,Z757,Z757⟩,(R Z2112 u97 97),Z3313,(R Z6756 u104 104)⟩,⟨(R (R Z1066 u5 5) u53 53),Z2435,(R Z3994 u8 8),(R Z6963 u104 104)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R (R Z7268 u52 52) u104 104) u116 116),(R Z166 u8 8),(R Z166 u8 8)⟩,(R u91 Z1421 91),Z2863,Z5022⟩,⟨⟨Z592,(R Z7661 u104 104),Z592,Z592⟩,Z1658,Z3193,Z5819⟩,⟨Z823,(R Z2219 u108 108),Z3385,(R (R Z6879 u52 52) u116 116)⟩,⟨Z1112,Z2452,Z4526,Z6990⟩⟩,⟨⟨⟨(R (R Z296 u86 86) u102 102),(R Z7371 u104 104),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,Z1496,(R u121 Z2931 121),(R Z5177 u78 78)⟩,⟨⟨(R Z666 u78 78),(R (R Z7729 u52 52) u116 116),(R Z666 u78 78),(R Z666 u78 78)⟩,(R Z1814 u97 97),Z3258,Z6080⟩,⟨Z913,(R u101 Z2304 101),Z3524,(R (R Z6913 u52 52) u116 116)⟩,⟨Z1202,(R u121 Z2525 121),(R (R Z4751 u8 8) u78 78),(R Z7017 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7023 u52 52) u116 116),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1214,(R (R Z2567 u34 34) u52 52),(R (R Z4756 u8 8) u78 78)⟩,⟨⟨Z390,(R (R Z7384 u52 52) u116 116),Z390,Z390⟩,Z1503,(R u121 Z2937 121),Z5309⟩,⟨⟨Z673,(R Z7774 u104 104),Z673,Z673⟩,Z1825,Z3264,Z6100⟩,⟨(R Z931 u86 86),(R u101 Z2316 101),Z3642,Z6921⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z7099 u71 71) u104 104),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1329,(R u101 Z2734 101),(R (R Z4809 u8 8) u86 86)⟩,⟨⟨Z471,Z7474,Z471,Z471⟩,(R (R Z1550 u78 78) u86 86),(R u121 Z2982 121),(R Z5504 u86 86)⟩,⟨⟨Z689,(R Z7811 u104 104),Z689,Z689⟩,(R u38 (R u37 Z1914 37) 38),Z3280,(R (R Z6604 u104 104) u108 108)⟩,⟨Z1021,(R (R Z2404 u39 39) u45 45),Z3824,Z6944⟩⟩,⟨⟨⟨(R u1 Z92 1),Z7191,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z1387 91),Z2833,(R Z4885 u8 8)⟩,⟨⟨(R u91 Z546 91),(R Z7570 u104 104),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1622,(R u121 Z3137 121),Z5737⟩,⟨(R Z776 u71 71),Z2150,Z3326,(R Z6821 u104 104)⟩,⟨(R Z1093 u86 86),Z2440,(R (R Z4130 u78 78) u86 86),Z6968⟩⟩,⟨⟨⟨Z189,(R Z7299 u104 104),Z189,Z189⟩,(R u91 Z1427 91),Z2879,Z5039⟩,⟨⟨Z608,(R (R Z7678 u52 52) u116 116),Z608,Z608⟩,(R u98 (R Z1762 u97 97) 98),Z3201,Z5850⟩,⟨(R Z829 u78 78),Z2228,Z3415,(R Z6895 u71 71)⟩,⟨Z1164,Z2471,Z4662,(R (R Z7005 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7027 u52 52) u116 116),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1235,Z2585,(R (R Z4764 u8 8) u78 78)⟩,⟨⟨(R (R Z401 u71 71) u104 104),(R Z7415 u104 104),(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,Z1507,(R u121 Z2945 121),(R Z5431 u86 86)⟩,⟨⟨Z677,(R (R Z7792 u52 52) u116 116),Z677,Z677⟩,(R (R (R Z1869 u104 104) u108 108) u116 116),Z3268,(R Z6318 u104 104)⟩,⟨(R Z935 u86 86),Z2325,Z3651,(R (R Z6928 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z7137 u71 71) u104 104),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1352,(R u101 Z2742 101),(R Z4821 u8 8)⟩,⟨⟨Z488,(R (R Z7485 u52 52) u116 116),Z488,Z488⟩,(R u91 Z1584 91),(R u121 (R u91 Z3038 91) 121),Z5582⟩,⟨⟨Z726,(R Z7816 u104 104),Z726,Z726⟩,(R u101 Z1998 101),Z3284,(R (R (R Z6616 u52 52) u104 104) u116 116)⟩,⟨Z1032,Z2427,Z3868,(R Z6952 u108 108)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7219 u104 104),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z1391 91),Z2854,(R Z4899 u8 8)⟩,⟨⟨(R u91 Z558 91),(R (R (R Z7608 u52 52) u104 104) u116 116),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1647,(R u121 Z3144 121),Z5750⟩,⟨(R Z803 u8 8),Z2162,Z3359,(R Z6858 u104 104)⟩,⟨Z1098,Z2444,Z4274,(R Z6974 u104 104)⟩⟩,⟨⟨⟨Z193,(R Z7324 u104 104),Z193,Z193⟩,Z1455,(R (R Z2906 u104 104) u116 116),(R (R Z5091 u78 78) u86 86)⟩,⟨⟨(R Z616 u108 108),Z7703,(R Z616 u108 108),(R Z616 u108 108)⟩,(R (R Z1788 u33 33) u39 39),Z3207,Z5870⟩,⟨(R u65 Z866 65),Z2233,Z3446,(R Z6900 u71 71)⟩,⟨Z1189,(R Z2485 u104 104),Z4722,(R (R Z7009 u104 104) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7031 u52 52) u116 116),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1248 u86 86),Z2594,(R Z4785 u8 8)⟩,⟨⟨(R Z405 u104 104),Z7432,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1513,(R u121 Z2974 121),(R Z5460 u86 86)⟩,⟨⟨Z681,(R (R Z7802 u104 104) u108 108),Z681,Z681⟩,(R u101 Z1901 101),Z3272,(R Z6370 u104 104)⟩,⟨(R u91 Z970 91),(R Z2376 u102 102),Z3708,Z6933⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R (R (R Z7148 u52 52) u71 71) u104 104) u116 116),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,Z1357,(R Z2800 u102 102),(R Z4838 u8 8)⟩,⟨⟨(R Z507 u78 78),(R Z7531 u104 104),(R Z507 u78 78),(R Z507 u78 78)⟩,(R u91 Z1591 91),(R Z3076 u52 52),Z5634⟩,⟨⟨Z751,(R Z7826 u108 108),Z751,Z751⟩,(R u121 Z2096 121),Z3306,(R (R Z6727 u52 52) u116 116)⟩,⟨(R Z1041 u116 116),Z2432,(R (R Z3978 u8 8) u78 78),Z6956⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z7265 u104 104) u108 108),(R Z162 u8 8),(R Z162 u8 8)⟩,(R u27 Z1400 27),Z2858,(R Z4903 u8 8)⟩,⟨⟨Z580,(R Z7652 u104 104),Z580,Z580⟩,Z1654,Z3158,Z5793⟩,⟨Z813,Z2175,Z3376,(R (R (R Z6865 u52 52) u108 108) u116 116)⟩,⟨Z1106,Z2449,(R Z4326 u86 86),Z6983⟩⟩,⟨⟨⟨Z247,(R (R Z7349 u52 52) u116 116),Z247,Z247⟩,Z1493,(R u57 Z2916 57),(R Z5127 u78 78)⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z7721,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,Z1801,Z3251,(R Z6032 u71 71)⟩,⟨Z883,Z2239,Z3517,(R Z6909 u104 104)⟩,⟨(R Z1199 u71 71),(R u121 Z2516 121),(R Z4741 u8 8),(R Z7013 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z7045 u71 71) u104 104),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u121 (R u91 Z1293 91) 121),(R Z2642 u116 116),(R (R Z4799 u8 8) u86 86)⟩,⟨⟨(R u65 Z441 65),(R Z7462 u104 104),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1530,(R u121 Z2978 121),(R Z5490 u86 86)⟩,⟨⟨Z685,(R Z7806 u104 104),Z685,Z685⟩,(R u38 (R u37 Z1907 37) 38),Z3276,(R Z6464 u104 104)⟩,⟨Z989,(R (R Z2381 u78 78) u102 102),Z3775,Z6940⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7180 u104 104),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z1380 91),(R (R Z2805 u86 86) u102 102),(R Z4857 u8 8)⟩,⟨⟨(R Z511 u78 78),(R (R (R Z7542 u52 52) u104 104) u116 116),(R Z511 u78 78),(R Z511 u78 78)⟩,(R u91 Z1598 91),(R (R Z3102 u108 108) u116 116),Z5691⟩,⟨⟨Z760,(R (R Z7837 u52 52) u116 116),Z760,Z760⟩,Z2117,Z3314,(R Z6771 u104 104)⟩,⟨(R (R Z1067 u5 5) u53 53),Z2436,(R Z4006 u8 8),(R Z6964 u108 108)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z7271 u104 104),(R Z167 u8 8),(R Z167 u8 8)⟩,(R u91 Z1422 91),Z2867,Z5026⟩,⟨⟨Z596,(R Z7662 u104 104),Z596,Z596⟩,(R u98 Z1752 98),Z3195,Z5820⟩,⟨(R Z824 u78 78),(R Z2220 u108 108),Z3386,(R Z6886 u71 71)⟩,⟨Z1148,Z2453,Z4538,(R Z7001 u104 104)⟩⟩,⟨⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R Z7372 u104 104),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,Z1498,(R u121 Z2932 121),(R Z5187 u78 78)⟩,⟨⟨(R Z668 u78 78),(R Z7770 u104 104),(R Z668 u78 78),(R Z668 u78 78)⟩,(R Z1815 u97 97),Z3259,Z6084⟩,⟨Z918,(R u101 Z2307 101),Z3545,Z6914⟩,⟨Z1205,(R u121 Z2529 121),(R (R Z4752 u8 8) u78 78),(R (R (R Z7018 u52 52) u108 108) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z7024,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1219,(R u98 Z2573 98),(R (R Z4757 u8 8) u78 78)⟩,⟨⟨Z391,(R Z7403 u104 104),Z391,Z391⟩,Z1504,(R u121 Z2939 121),Z5366⟩,⟨⟨Z674,(R Z7775 u104 104),Z674,Z674⟩,Z1827,Z3265,(R (R Z6140 u71 71) u104 104)⟩,⟨(R Z932 u86 86),(R u101 Z2317 101),Z3644,Z6923⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z7103 u52 52) u71 71) u116 116),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1344,(R u101 Z2736 101),(R Z4813 u8 8)⟩,⟨⟨Z472,Z7478,Z472,Z472⟩,(R (R Z1551 u78 78) u86 86),(R u57 (R u27 Z3003 27) 57),(R Z5505 u86 86)⟩,⟨⟨Z690,(R (R (R Z7812 u52 52) u104 104) u116 116),Z690,Z690⟩,(R u38 (R u37 Z1915 37) 38),Z3281,(R Z6608 u104 104)⟩,⟨Z1026,(R (R Z2406 u39 39) u45 45),Z3854,Z6945⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z7194 u104 104),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1388 91),Z2837,(R Z4886 u8 8)⟩,⟨⟨(R u91 Z548 91),(R (R Z7605 u104 104) u108 108),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1626,(R u121 Z3138 121),Z5747⟩,⟨Z777,(R u98 Z2152 98),Z3351,(R (R Z6825 u52 52) u116 116)⟩,⟨Z1094,Z2441,(R Z4138 u78 78),Z6969⟩⟩,⟨⟨⟨Z190,Z7301,Z190,Z190⟩,(R u91 Z1428 91),Z2887,Z5053⟩,⟨⟨(R Z613 u108 108),(R (R Z7682 u52 52) u116 116),(R Z613 u108 108),(R Z613 u108 108)⟩,(R (R u98 (R Z1763 u97 97) 98) u102 102),Z3202,Z5851⟩,⟨(R u1 Z836 1),Z2229,Z3433,(R Z6896 u71 71)⟩,⟨Z1178,Z2477,Z4670,Z7006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z7028,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1244,(R u98 Z2586 98),(R (R Z4765 u8 8) u78 78)⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R (R Z7419 u52 52) u116 116),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,Z1508,(R u57 Z2948 57),(R Z5432 u86 86)⟩,⟨⟨Z678,(R (R Z7797 u104 104) u108 108),Z678,Z678⟩,(R u101 Z1895 101),Z3269,(R Z6320 u104 104)⟩,⟨(R u27 Z945 27),Z2329,Z3689,Z6929⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z7145 u71 71) u104 104) u108 108),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1353,(R u101 Z2745 101),(R Z4822 u8 8)⟩,⟨⟨Z489,(R Z7493 u104 104),Z489,Z489⟩,(R u91 Z1585 91),(R u121 (R u91 Z3040 91) 121),Z5587⟩,⟨⟨Z728,(R Z7818 u108 108),Z728,Z728⟩,(R (R Z2009 u71 71) u104 104),Z3293,(R Z6628 u104 104)⟩,⟨(R Z1037 u116 116),Z2429,Z3875,Z6953⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7230 u104 104),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u91 Z1392 91),Z2855,(R Z4900 u8 8)⟩,⟨⟨Z565,(R Z7611 u104 104),Z565,Z565⟩,Z1648,(R u121 Z3149 121),Z5751⟩,⟨Z810,(R u98 Z2163 98),Z3372,(R (R (R Z6859 u52 52) u104 104) u116 116)⟩,⟨Z1100,Z2445,Z4298,Z6976⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z7335 u104 104),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,Z1476,(R (R Z2908 u104 104) u116 116),(R (R Z5095 u78 78) u86 86)⟩,⟨⟨(R Z617 u108 108),(R (R (R Z7708 u52 52) u104 104) u116 116),(R Z617 u108 108),(R Z617 u108 108)⟩,(R (R Z1791 u33 33) u39 39),Z3211,Z5871⟩,⟨(R u65 Z868 65),Z2234,Z3469,Z6901⟩,⟨(R Z1195 u71 71),(R (R Z2486 u104 104) u108 108),Z4726,(R Z7010 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7032 u52 52) u116 116),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1249 u86 86),(R Z2618 u52 52),(R Z4789 u8 8)⟩,⟨⟨Z406,Z7438,Z406,Z406⟩,Z1514,(R u121 Z2975 121),(R Z5469 u86 86)⟩,⟨⟨Z682,(R Z7803 u104 104),Z682,Z682⟩,(R u101 Z1902 101),Z3273,(R Z6372 u104 104)⟩,⟨(R u91 Z971 91),(R (R Z2377 u78 78) u102 102),Z3754,Z6935⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z7159 u52 52) u71 71) u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1358,(R (R Z2802 u86 86) u102 102),(R Z4852 u8 8)⟩,⟨⟨(R Z508 u78 78),(R (R Z7539 u104 104) u108 108),(R Z508 u78 78),(R Z508 u78 78)⟩,(R u91 Z1592 91),(R (R Z3099 u108 108) u116 116),Z5636⟩,⟨⟨Z753,(R (R (R Z7827 u52 52) u108 108) u116 116),Z753,Z753⟩,(R u121 Z2100 121),Z3311,(R (R Z6740 u71 71) u104 104)⟩,⟨Z1044,Z2433,(R Z3986 u8 8),Z6957⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z7266 u104 104),(R Z163 u8 8),(R Z163 u8 8)⟩,(R u27 Z1403 27),Z2859,(R Z4962 u86 86)⟩,⟨⟨Z583,Z7658,Z583,Z583⟩,Z1656,Z3187,Z5799⟩,⟨Z820,Z2207,Z3382,(R (R Z6870 u52 52) u116 116)⟩,⟨Z1107,Z2450,(R Z4354 u86 86),Z6986⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z7362 u104 104),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,Z1494,(R u57 Z2917 57),(R Z5174 u78 78)⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R (R Z7723 u52 52) u116 116),(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,(R Z1812 u97 97),Z3252,Z6040⟩,⟨Z894,Z2241,Z3519,(R Z6910 u108 108)⟩,⟨(R Z1200 u71 71),(R u121 Z2519 121),(R Z4744 u8 8),(R Z7015 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7060 u71 71) u104 104),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 (R u91 Z1295 91) 121),(R Z2644 u116 116),(R (R Z4801 u8 8) u86 86)⟩,⟨⟨(R u65 Z443 65),(R Z7463 u104 104),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1533,(R u121 Z2979 121),(R Z5491 u86 86)⟩,⟨⟨Z686,(R Z7807 u104 104),Z686,Z686⟩,(R u38 (R u37 Z1908 37) 38),Z3277,(R (R Z6478 u52 52) u116 116)⟩,⟨Z1001,Z2382,Z3776,Z6941⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z7182,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,(R u91 Z1381 91),Z2806,(R Z4858 u8 8)⟩,⟨⟨(R u27 Z518 27),(R Z7543 u104 104),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1606,(R (R Z3103 u108 108) u116 116),Z5734⟩,⟨⟨Z763,(R (R Z7838 u52 52) u116 116),Z763,Z763⟩,(R Z2139 u34 34),Z3316,(R Z6785 u104 104)⟩,⟨(R Z1089 u86 86),Z2437,(R Z4022 u8 8),Z6965⟩⟩,⟨⟨⟨Z186,(R (R Z7279 u52 52) u116 116),Z186,Z186⟩,(R u91 Z1423 91),Z2868,Z5029⟩,⟨⟨Z602,(R (R (R Z7663 u52 52) u104 104) u116 116),Z602,Z602⟩,(R (R u98 (R Z1759 u97 97) 98) u102 102),Z3198,Z5847⟩,⟨(R Z825 u78 78),Z2224,Z3388,(R Z6892 u71 71)⟩,⟨Z1151,Z2455,Z4542,(R Z7002 u108 108)⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z7373 u52 52) u104 104) u116 116),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,Z1499,(R u121 Z2933 121),(R Z5189 u78 78)⟩,⟨⟨(R Z669 u78 78),(R Z7771 u104 104),(R Z669 u78 78),(R Z669 u78 78)⟩,(R Z1817 u97 97),Z3260,(R (R Z6086 u52 52) u116 116)⟩,⟨Z924,(R u101 Z2310 101),Z3546,Z6915⟩,⟨Z1206,(R Z2537 u97 97),(R (R (R Z4753 u8 8) u78 78) u86 86),(R Z7019 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z7025,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1225 u8 8),Z2574,(R (R Z4760 u8 8) u78 78)⟩,⟨⟨Z393,Z7409,Z393,Z393⟩,Z1505,(R u121 Z2940 121),Z5399⟩,⟨⟨Z675,(R (R Z7783 u52 52) u116 116),Z675,Z675⟩,Z1836,Z3266,(R Z6204 u104 104)⟩,⟨Z933,(R u101 Z2320 101),Z3645,(R Z6924 u104 104)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7110 u71 71) u104 104),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1347,(R u101 Z2738 101),(R Z4819 u8 8)⟩,⟨⟨Z480,Z7482,Z480,Z480⟩,(R (R Z1552 u78 78) u86 86),(R u57 (R u27 Z3014 27) 57),(R Z5507 u86 86)⟩,⟨⟨Z691,(R (R (R Z7813 u52 52) u104 104) u116 116),Z691,Z691⟩,(R u101 Z1995 101),Z3282,(R Z6612 u104 104)⟩,⟨Z1027,Z2415,Z3859,Z6950⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7196,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u91 Z1389 91),Z2842,(R Z4888 u8 8)⟩,⟨⟨(R u91 Z554 91),(R Z7606 u104 104),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1643,(R u121 Z3142 121),Z5748⟩,⟨Z783,(R u98 Z2160 98),Z3352,(R (R Z6856 u104 104) u108 108)⟩,⟨Z1096,Z2442,(R Z4254 u86 86),Z6970⟩⟩,⟨⟨⟨Z191,(R (R Z7303 u52 52) u116 116),Z191,Z191⟩,(R u91 Z1429 91),Z2889,(R (R Z5089 u78 78) u86 86)⟩,⟨⟨(R Z614 u108 108),(R (R Z7683 u52 52) u116 116),(R Z614 u108 108),(R Z614 u108 108)⟩,Z1765,Z3204,Z5852⟩,⟨(R u65 Z859 65),Z2230,Z3441,(R (R (R Z6897 u52 52) u71 71) u116 116)⟩,⟨Z1183,(R (R Z2482 u104 104) u108 108),Z4710,Z7007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7029,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1245,(R u98 Z2587 98),(R (R Z4767 u8 8) u78 78)⟩,⟨⟨(R (R Z403 u71 71) u104 104),(R Z7426 u104 104),(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,Z1511,(R u57 Z2950 57),(R Z5443 u86 86)⟩,⟨⟨Z679,(R (R Z7798 u104 104) u108 108),Z679,Z679⟩,(R u101 Z1896 101),Z3270,Z6350⟩,⟨(R u91 Z964 91),Z2358,Z3691,Z6930⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7146 u71 71) u104 104),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1355,Z2753,(R Z4823 u8 8)⟩,⟨⟨Z501,Z7499,Z501,Z501⟩,(R u91 Z1586 91),(R u121 (R u91 Z3041 91) 121),Z5591⟩,⟨⟨Z733,(R (R (R Z7819 u52 52) u108 108) u116 116),Z733,Z733⟩,(R (R Z2036 u8 8) u39 39),Z3294,(R (R Z6660 u52 52) u116 116)⟩,⟨(R Z1038 u116 116),Z2430,Z3881,Z6954⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7234 u52 52) u116 116),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z1393 91),Z2856,(R Z4901 u8 8)⟩,⟨⟨Z576,(R (R Z7628 u52 52) u116 116),Z576,Z576⟩,Z1651,(R u121 Z3150 121),Z5752⟩,⟨Z811,(R Z2166 u108 108),Z3373,(R Z6860 u104 104)⟩,⟨Z1101,Z2446,(R Z4314 u86 86),Z6977⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z7339 u52 52) u116 116),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,Z1481,(R (R Z2910 u104 104) u116 116),(R Z5115 u78 78)⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R (R (R Z7714 u52 52) u108 108) u116 116),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,Z1797,Z3219,Z5872⟩,⟨(R u65 Z875 65),Z2235,Z3472,Z6902⟩,⟨(R Z1197 u71 71),(R (R Z2487 u104 104) u108 108),(R (R Z4733 u8 8) u78 78),(R Z7011 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7033 u52 52) u116 116),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 (R u27 Z1258 27) 57),Z2632,(R Z4792 u8 8)⟩,⟨⟨(R u1 Z411 1),(R (R Z7440 u52 52) u116 116),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1517,(R u121 Z2976 121),(R Z5477 u86 86)⟩,⟨⟨Z683,(R (R (R Z7804 u52 52) u104 104) u116 116),Z683,Z683⟩,(R u101 Z1903 101),Z3274,Z6402⟩,⟨(R u91 Z977 91),(R (R Z2379 u78 78) u102 102),Z3756,(R Z6938 u104 104)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z7168 u52 52) u71 71) u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z1378 91),(R (R Z2803 u86 86) u102 102),(R Z4855 u8 8)⟩,⟨⟨Z509,(R Z7540 u104 104),Z509,Z509⟩,(R u91 Z1596 91),(R Z3100 u116 116),Z5656⟩,⟨⟨Z754,(R (R Z7833 u52 52) u116 116),Z754,Z754⟩,(R u121 Z2106 121),Z3312,Z6753⟩,⟨(R (R Z1065 u5 5) u53 53),Z2434,(R (R Z3990 u8 8) u86 86),Z6962⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z7267 u104 104),(R Z164 u8 8),(R Z164 u8 8)⟩,(R u27 Z1404 27),Z2862,Z5021⟩,⟨⟨Z588,(R (R Z7660 u104 104) u108 108),Z588,Z588⟩,Z1657,Z3192,Z5813⟩,⟨Z821,(R Z2217 u108 108),Z3384,(R (R Z6878 u52 52) u116 116)⟩,⟨Z1109,Z2451,Z4406,(R (R Z6988 u52 52) u116 116)⟩⟩,⟨⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z7370 u104 104) u108 108),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,Z1495,(R u121 Z2930 121),(R Z5175 u78 78)⟩,⟨⟨(R Z665 u78 78),(R (R Z7728 u52 52) u116 116),(R Z665 u78 78),(R Z665 u78 78)⟩,(R Z1813 u97 97),Z3257,Z6068⟩,⟨Z911,Z2242,Z3521,Z6911⟩,⟨Z1201,(R u121 Z2523 121),(R Z4747 u8 8),(R Z7016 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z7074 u71 71) u104 104),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,(R u121 (R u91 Z1296 91) 121),(R u101 Z2729 101),(R (R Z4802 u8 8) u86 86)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z7464 u52 52) u104 104) u116 116),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1539,(R u121 Z2980 121),(R Z5493 u86 86)⟩,⟨⟨Z687,(R (R (R Z7808 u52 52) u104 104) u116 116),Z687,Z687⟩,(R u38 (R u37 Z1909 37) 38),Z3278,(R Z6572 u104 104)⟩,⟨Z1016,Z2401,Z3784,(R (R Z6942 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z7186,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,(R u91 Z1382 91),Z2813,(R Z4876 u8 8)⟩,⟨⟨(R u91 Z541 91),(R Z7545 u104 104),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1620,(R u121 Z3132 121),Z5735⟩,⟨⟨(R Z771 u71 71),(R (R Z7839 u52 52) u116 116),(R Z771 u71 71),(R Z771 u71 71)⟩,(R Z2143 u34 34),Z3319,(R Z6798 u104 104)⟩,⟨(R Z1091 u86 86),Z2438,(R Z4038 u8 8),Z6966⟩⟩,⟨⟨⟨Z187,Z7282,Z187,Z187⟩,(R u91 Z1424 91),Z2869,Z5033⟩,⟨⟨Z603,(R Z7664 u104 104),Z603,Z603⟩,(R (R u98 (R Z1760 u97 97) 98) u102 102),Z3199,Z5848⟩,⟨(R Z826 u78 78),Z2226,Z3390,(R (R Z6893 u71 71) u104 104)⟩,⟨Z1152,Z2464,Z4546,Z7003⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R Z7374 u104 104),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,Z1501,(R u121 Z2935 121),(R Z5191 u78 78)⟩,⟨⟨Z670,(R (R (R Z7772 u52 52) u104 104) u116 116),Z670,Z670⟩,Z1818,Z3262,(R (R Z6088 u52 52) u116 116)⟩,⟨Z929,(R u101 Z2311 101),Z3564,Z6916⟩,⟨Z1208,(R (R Z2562 u34 34) u52 52),(R (R Z4754 u8 8) u78 78),(R Z7020 u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15846 ok15846)
