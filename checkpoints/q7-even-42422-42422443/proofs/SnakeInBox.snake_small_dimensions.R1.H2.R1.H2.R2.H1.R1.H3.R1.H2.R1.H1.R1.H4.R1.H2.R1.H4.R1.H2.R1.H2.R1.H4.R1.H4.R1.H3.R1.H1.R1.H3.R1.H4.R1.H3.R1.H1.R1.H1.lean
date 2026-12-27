import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s38744 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445872513900345000124) (lf 9932832788) (lf 57349)) (node (lf 35736342732825) (lf 1144021518205829148) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523341871) (lf 7822320294045380313118) (lf 8523341871) (lf 8523341871)) (node (lf 12987084341976450662432) (lf 135805524607064) (lf 12987084341976450662432) (lf 12987084341976450662432))) (node (node (lf 110512261243017) (lf 3440913) (lf 13288128544) (lf 110512261243017)) (node (lf 10920724715757726105608) (lf 954870335869190202) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 57729259970569) (lf 9298059827641410191404) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757368004680) (lf 8117459179931387346952) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 117110136316053) (lf 3227973) (lf 140750105870396) (lf 117110136316053)) (node (lf 93091568025198314593337364) (lf 9150341748868272947224) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632900) (lf 8412670170690432434248) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040943791) (lf 127552744914956) (lf 16040943791) (lf 16040943791))) (node (node (lf 33537319477275) (lf 3342701) (lf 1062977062656868440) (lf 33537319477275)) (node (lf 12819341499) (lf 9297915703657241051164) (lf 12819341499) (lf 12819341499)) (node (lf 9224371956933029675162) (lf 1112518859728715788) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 991351) (lf 8191093037137563779086) (lf 991351) (lf 991351)))) (node (node (node (lf 1597587) (lf 9408965512754617893054) (lf 8117459186528457113620) (lf 1597587)) (node (lf 55528088969251) (lf 878297596123529256) (lf 55528088969251) (lf 55528088969251)) (node (lf 96718788228421268288241696) (lf 8265006128515753967656) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876069) (lf 8781289765007005958152) (lf 1876069) (lf 1876069))) (node (node (lf 11543879812) (lf 3244315) (lf 129749620391968) (lf 11543879812)) (node (lf 1044936279962452104) (lf 954873085252239432) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1794255) (lf 9371954890327439704108) (lf 1794255) (lf 1794255)) (node (lf 16712016073) (lf 5682236762817187397644) (lf 16712016073) (lf 16712016073))) (node (node (lf 10268893319) (lf 3342667) (lf 14764703832) (lf 10268893319)) (node (lf 466967) (lf 7822284261949826400280) (lf 466967) (lf 466967)) (node (lf 103367511432038939215151126) (lf 9298276015816687157320) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105577) (lf 990868890010189836) (lf 2105577) (lf 2105577))) (node (node (lf 51131384569877) (lf 3473785) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860077) (lf 7084360458003596869660) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890977949) (lf 98416626008090) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153058410315284712) (lf 891790796243107854) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 11074084997) (lf 17249067233) (lf 7305649328194964455450) (lf 11074084997)) (node (lf 125905692565667) (lf 878307491996762156) (lf 125905692565667) (lf 125905692565667)) (node (lf 1728707) (lf 8412724196293774934056) (lf 1728707) (lf 1728707)) (node (lf 134706081079461) (lf 6936669400828223897608) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 2214699017) (lf 3522857) (lf 1153042459476590624) (lf 2214699017)) (node (lf 59927477723173) (lf 1026938375871692886) (lf 59927477723173) (lf 59927477723173)) (node (lf 7449862223) (lf 9298167918430513791028) (lf 7449862223) (lf 7449862223)) (node (lf 68726792478821) (lf 8559955859918876213260) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 84628054252200188107210760) (lf 3195229) (lf 140753058660456) (lf 84628054252200188107210760)) (node (lf 1368215) (lf 9150539907251877609496) (lf 1368215) (lf 1368215)) (node (lf 53332287348761) (lf 9371954913417183887446) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023635) (lf 8117234003248553295886) (lf 2023635) (lf 2023635))) (node (node (lf 990895282651873428) (lf 878287699444989976) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 139101174472891) (lf 8486403079600620503068) (lf 139101174472891) (lf 139101174472891)) (node (lf 105784551419033653416149022) (lf 135800692441124) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16846250171) (lf 1152999578523074574) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11208351879) (lf 3326211) (lf 1044919782925172762) (lf 11208351879)) (node (lf 2751782947) (lf 1116999921649516590) (lf 2751782947) (lf 2751782947)) (node (lf 118210990497927) (lf 7822257251347178405932) (lf 118210990497927) (lf 118210990497927)) (node (lf 9076870068535266394310) (lf 8117306057544056471560) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 83417800140907063963435012) (lf 3506487) (lf 990882084149559332) (lf 83417800140907063963435012)) (node (lf 1360121175480778766) (lf 1144040762276560998) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 1843401) (lf 8412670166292385923136) (lf 1843401) (lf 1843401)) (node (lf 15906676909) (lf 999876089398689804) (lf 15906676909) (lf 15906676909))) (node (node (lf 85232590957988797898440714) (lf 3539297) (lf 120952453791812) (lf 85232590957988797898440714)) (node (lf 12416622761) (lf 7822131141761518780444) (lf 12416622761) (lf 12416622761)) (node (lf 103972048137830297584173080) (lf 74770213502984) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 8389566517) (lf 738668406630514702) (lf 8389566517) (lf 8389566517))) (node (node (lf 855771350710796430) (lf 1144021517937393688) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139100905906333) (lf 9298167905236374257692) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371954918370892693662) (lf 15973376110) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224768189) (lf 9932374036) (lf 141304224768189) (lf 141304224768189))))) (node (node (node (node (lf 155655) (lf 2089087) (lf 129752305074196) (lf 155655)) (node (lf 4362346521) (lf 878304192522305566) (lf 4362346521) (lf 4362346521)) (node (lf 12953575583) (lf 8486403080700132130846) (lf 12953575583) (lf 12953575583)) (node (lf 17248821471) (lf 5460866824533992112136) (lf 17248821471) (lf 17248821471))) (node (node (lf 7379454317793297612932) (lf 3195157) (lf 15570108448) (lf 7379454317793297612932)) (node (lf 10920940896786378440712) (lf 1116999922454822970) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 13490512009) (lf 8412670155297269645356) (lf 13490512009) (lf 13490512009)) (node (lf 15638257893) (lf 9445624753240890982408) (lf 15638257893) (lf 15638257893))) (node (node (lf 6641530511650192507012) (lf 3162439) (lf 14898937924) (lf 6641530511650192507012)) (node (lf 101716973625493) (lf 8264916047727113371672) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400518164) (lf 8265105225299742343240) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114718383) (lf 846753700323491852) (lf 17114718383) (lf 17114718383))) (node (node (lf 51129237069845) (lf 3260783) (lf 51129237069845) (lf 51129237069845)) (node (lf 138001394393243) (lf 7379472334386467536924) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057749) (lf 135799215751182) (lf 68725987057749) (lf 68725987057749)) (node (lf 2040055) (lf 9445471634152094990350) (lf 2040055) (lf 2040055)))) (node (node (node (lf 872488965) (lf 70927023841345) (lf 1062930883168370708) (lf 872488965)) (node (lf 55528357437477) (lf 900827139132686376) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197744829) (lf 8412616109902717845544) (lf 141300197744829) (lf 141300197744829)) (node (lf 59930430971973) (lf 81372987424776) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 3154370575) (lf 3490077) (lf 1062958370958917664) (lf 3154370575)) (node (lf 12550774947) (lf 1035937878545055816) (lf 12550774947) (lf 12550774947)) (node (lf 1925339) (lf 9298276000423524368428) (lf 1925339) (lf 1925339)) (node (lf 9150634525732254580904) (lf 639588118806249484) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10671546503) (lf 3473749) (lf 15972810840) (lf 10671546503)) (node (lf 93696104730989123072213014) (lf 9371810764144247308312) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 118211661586583) (lf 8412679184486756958292) (lf 118211661586583) (lf 118211661586583)) (node (lf 958547) (lf 8560280119092047478796) (lf 958547) (lf 958547))) (node (node (lf 86322065875085) (lf 3219847) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311925) (lf 8264979100320919928860) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053717661) (lf 974880) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153058410315186360) (lf 1062927584633323534) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 738671712145571973) (lf 141304224751841) (lf 10335485978) (lf 738671712145571973)) (node (lf 125906229469349) (lf 1026927928967725100) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926090784102505085681668) (lf 8486529186987256873000) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099005867797004452) (lf 846751500763136008) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1812111379) (lf 3408175) (lf 11006410788) (lf 1812111379)) (node (lf 12684992677) (lf 1144031966183538774) (lf 12684992677) (lf 12684992677)) (node (lf 1827023) (lf 9298023806540972556346) (lf 1827023) (lf 1827023)) (node (lf 68726792429613) (lf 693631312992616460) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 828746454143238280) (lf 3342685) (lf 891816085010546748) (lf 828746454143238280)) (node (lf 1515577) (lf 8412679151501408124952) (lf 1515577) (lf 1515577)) (node (lf 53332287332425) (lf 9150621011627589025888) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056371) (lf 8781316789903305113614) (lf 2056371) (lf 2056371))) (node (node (lf 18144022454287) (lf 878297595049787416) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916399599773) (lf 7896161312436369653788) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202833862875) (lf 2023492) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926889607277) (lf 8707908115977032499214) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 7305658333200028598407) (lf 3178761) (lf 8560280126788628873242) (lf 7305658333200028598407)) (node (lf 11342766243) (lf 878307492533633076) (lf 11342766243) (lf 11342766243)) (node (lf 7896134315035445444742) (lf 7822284272944942678060) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870067985174806694) (lf 9127526408) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 83418980840616371656237060) (lf 3440955) (lf 1062939679261392932) (lf 83418980840616371656237060)) (node (lf 16040452239) (lf 6198808653873847435288) (lf 16040452239) (lf 16040452239)) (node (lf 14430150867) (lf 9371909865326282195008) (lf 14430150867) (lf 14430150867)) (node (lf 1957999) (lf 1152998479010988044) (lf 1957999) (lf 1957999))) (node (node (lf 120409073885339) (lf 3359079) (lf 1044956066809086020) (lf 120409073885339)) (node (lf 12953526425) (lf 9150296715071022415900) (lf 12953526425) (lf 12953526425)) (node (lf 8255152219) (lf 1112497968739041288) (lf 8255152219) (lf 8255152219)) (node (lf 16980582645) (lf 891790796242812942) (lf 16980582645) (lf 16980582645))) (node (node (lf 999903581552427150) (lf 878297595318222876) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9298023808194401632412) (lf 9298185919634883772444) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010329693) (lf 103358656905267) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719085) (lf 81369766297620) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1106053) (lf 115457138711704186634616894) (lf 846758099712180244) (lf 1106053)) (node (lf 87046201075363972919820312) (lf 963877533244899358) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 17114325179) (lf 8412679154799943008286) (lf 17114325179) (lf 17114325179)) (node (lf 6778806307) (lf 630578719186059272) (lf 6778806307) (lf 6778806307))) (node (node (lf 122891) (lf 3375385) (lf 103358656905248) (lf 122891)) (node (lf 101716168319113) (lf 954870336271843392) (lf 101716168319113) (lf 101716168319113)) (node (lf 647245) (lf 8265105209906579554348) (lf 647245) (lf 647245)) (node (lf 15638257865) (lf 1062924286098604040) (lf 15638257865) (lf 15638257865))) (node (node (lf 7822230220957683957892) (lf 3293511) (lf 17180917828) (lf 7822230220957683957892)) (node (lf 134702322458773) (lf 7084360455804573614104) (lf 134702322458773) (lf 134702322458773)) (node (lf 120960574963860) (lf 9150593976835685220424) (lf 120960574963860) (lf 120960574963860)) (node (lf 16040960233) (lf 990868890010025996) (lf 16040960233) (lf 16040960233))) (node (node (lf 18143888187405) (lf 3359091) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738222026805) (lf 8486276978811053899804) (lf 35738222026805) (lf 35738222026805)) (node (lf 105181121531399715726983244) (lf 135799618404372) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2039929) (lf 9530179598) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1409392645) (lf 70926889590881) (lf 846761396367786010) (lf 1409392645)) (node (lf 88255274414894044227608610) (lf 1026927928699289640) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 140750441922748) (lf 9371846801737359360040) (lf 140750441922748) (lf 140750441922748)) (node (lf 107598678076773038304280612) (lf 8117233999950018412552) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 95668115988614) (lf 3326241) (lf 127550328864800) (lf 95668115988614)) (node (lf 15772115119) (lf 963886881576763476) (lf 15772115119) (lf 15772115119)) (node (lf 5167947789) (lf 9371846805035894243374) (lf 5167947789) (lf 5167947789)) (node (lf 15906726115) (lf 666609712812425228) (lf 15906726115) (lf 15906726115))) (node (node (lf 18143619751945) (lf 3408215) (lf 129757136912476) (lf 18143619751945)) (node (lf 1515671) (lf 8486403077401597247512) (lf 1515671) (lf 1515671)) (node (lf 1108007568553853078) (lf 9150593983432754987092) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 111830139851395718072385586) (lf 9445777877827245113356) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 121506572230797) (lf 3441021) (lf 121506572230797) (lf 121506572230797)) (node (lf 33538661785629) (lf 9297996768450533867548) (lf 33538661785629) (lf 33538661785629)) (node (lf 1135028616763703452) (lf 16576610336) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8523833403) (lf 8560181040999756775438) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4764852231) (lf 17249018049) (lf 129752707727386) (lf 4764852231)) (node (lf 125906229436549) (lf 1144021519279570988) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 9150620980841263448104) (lf 1630279) (lf 1630279)) (node (lf 57731273482311) (lf 990866690986475528) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 10403111059) (lf 3424565) (lf 122056797306916) (lf 10403111059)) (node (lf 15906349229) (lf 1135030264486920288) (lf 15906349229) (lf 15906349229)) (node (lf 16040714439) (lf 9298185936127558189114) (lf 16040714439) (lf 16040714439)) (node (lf 13429788191944845393964) (lf 8191048000041778364428) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 101165338640520) (lf 3277151) (lf 1153024867290349628) (lf 101165338640520)) (node (lf 8120639541) (lf 9298167903037351002136) (lf 8120639541) (lf 8120639541)) (node (lf 48933972287513) (lf 9150621013826612281444) (lf 48933972287513) (lf 48933972287513)) (node (lf 9224480056518695862450) (lf 6936669404126758780942) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 86441664369572614550765582) (lf 900827138058944536) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 106115557138589) (lf 9150539909450900865052) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202833862815) (lf 2023512) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889492541) (lf 9445804900524521013262) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 4899151881) (lf 3178765) (lf 90164517175328) (lf 4899151881)) (node (lf 11745419427) (lf 1008913530995081268) (lf 11745419427) (lf 11745419427)) (node (lf 48933166964805) (lf 9150449846254446313516) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273498665) (lf 129751499767816) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 99516339626131) (lf 3375425) (lf 12617023548) (lf 99516339626131)) (node (lf 483379) (lf 7822122132363240767512) (lf 483379) (lf 483379)) (node (lf 14430134419) (lf 9371954901322555981888) (lf 14430134419) (lf 14430134419)) (node (lf 13503584176538450182222) (lf 8560027917512914272268) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 837756402579759250) (lf 3178857) (lf 999907975236354118) (lf 837756402579759250)) (node (lf 16711622809) (lf 6420223628153316507676) (lf 16711622809) (lf 16711622809)) (node (lf 14832853203) (lf 12013633548) (lf 14832853203) (lf 14832853203)) (node (lf 16980549861) (lf 1062927584633028622) (lf 16980549861) (lf 16980549861))) (node (node (lf 35736342749213) (lf 900827138327379996) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592315) (lf 9372062967922403770396) (lf 4362592315) (lf 4362592315)) (node (lf 70925010329633) (lf 16576610372) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224653501) (lf 1062930883167911956) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1204359) (lf 9445881521099734106334) (lf 990873288056537108) (lf 1204359)) (node (lf 1368227) (lf 1116999920575774750) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 8264916056523206393896) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 9445363544462503018504) (lf 15369789603) (lf 15369789603))) (node (node (lf 3020136461) (lf 3490073) (lf 5906137120) (lf 3020136461)) (node (lf 828755251310133384) (lf 1035935129564659776) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 876623) (lf 8412724198492798189612) (lf 876623) (lf 876623)) (node (lf 15638241481) (lf 8707863076682223829000) (lf 15638241481) (lf 15638241481))) (node (node (lf 5838675991) (lf 3195211) (lf 127556637229126) (lf 5838675991)) (node (lf 9002839869819446395028) (lf 9297969744653746339864) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134155184283796) (lf 9371972920119112007752) (lf 134155184283796) (lf 134155184283796)) (node (lf 2105583) (lf 891789697939456012) (lf 2105583) (lf 2105583))) (node (node (lf 51129505521677) (lf 3375481) (lf 51129505521677) (lf 51129505521677)) (node (lf 33539064504365) (lf 7822203199355556839452) (lf 33539064504365) (lf 33539064504365)) (node (lf 105181121517887267174711324) (lf 1112510064172433428) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 113643749955258445950812216) (lf 129751902421006) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 4630683653) (lf 141304359002361) (lf 1044919782924877850) (lf 4630683653)) (node (lf 95119098552483) (lf 1144021519011135528) (lf 95119098552483) (lf 95119098552483)) (node (lf 565315) (lf 9150539916047970631720) (lf 565315) (lf 565315)) (node (lf 130307497681061) (lf 8781316786604770230280) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 927837191354310790) (lf 3375401) (lf 999920069864292384) (lf 927837191354310790)) (node (lf 128655344107682) (lf 1117009268907638868) (lf 128655344107682) (lf 128655344107682)) (node (lf 1695823) (lf 7822284277342989189172) (lf 1695823) (lf 1695823)) (node (lf 1958123) (lf 7305577262904345001996) (lf 1958123) (lf 1958123))) (node (node (lf 84626873552489231146975240) (lf 3211609) (lf 129757271130206) (lf 84626873552489231146975240)) (node (lf 1466519) (lf 7896161310237346398232) (lf 1466519) (lf 1466519)) (node (lf 66526426882133) (lf 9372081013107238862932) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007251) (lf 81373390077966) (lf 2007251) (lf 2007251))) (node (node (lf 121508719730837) (lf 3383707) (lf 121508719730837) (lf 121508719730837)) (node (lf 95509714830349899516968988) (lf 9298023790048298139676) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332690001951) (lf 135805524607008) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980598971) (lf 999877188910776334) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 10134560903) (lf 3162371) (lf 8117414153830718210074) (lf 10134560903)) (node (lf 8412526037914533249156) (lf 954870335063883822) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768226848834) (lf 9297969755648862617644) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108203214755541699262988326) (lf 90169080578056) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 29139004497941) (lf 3359031) (lf 140748495257636) (lf 29139004497941)) (node (lf 130303739076749) (lf 1135032463510175844) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714383) (lf 9298059838636526469184) (lf 16040714383) (lf 16040714383)) (node (lf 16980484331) (lf 76970377609228) (lf 16980484331) (lf 16980484331))) (node (node (lf 32437673615379) (lf 3375457) (lf 108857557303364) (lf 32437673615379)) (node (lf 3825541145) (lf 9372080980121890029592) (lf 3825541145) (lf 3825541145)) (node (lf 66526963769369) (lf 9372081032898448162936) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121131093) (lf 8559982882616152113166) (lf 8121131093) (lf 8121131093))) (node (node (lf 122606218076303) (lf 1026927927625547800) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472861) (lf 9371909845535072895004) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918371161194702) (lf 15570722920) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 114852675792889672658288700) (lf 7305604288900155785236) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 92919001325703) (lf 3293453) (lf 1044925280483049504) (lf 92919001325703)) (node (lf 15503515783) (lf 1135014320561684532) (lf 15503515783) (lf 15503515783)) (node (lf 48933166964745) (lf 8265042159511796252716) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500738633) (lf 74772696825864) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 99516339658901) (lf 3522881) (lf 122058407919676) (lf 99516339658901)) (node (lf 1466515) (lf 7822176175558769311768) (lf 1466515) (lf 1466515)) (node (lf 51133264076869) (lf 9372062987713613070400) (lf 51133264076869) (lf 51133264076869)) (node (lf 13503584176538181550126) (lf 108861046964236) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 981886983952621714) (lf 3195245) (lf 8560280150977884684358) (lf 981886983952621714)) (node (lf 11585104751533025091634) (lf 8264898035527627112476) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16846151899) (lf 135799081828364) (lf 16846151899) (lf 16846151899)) (node (lf 16443547829) (lf 6936714440123032567822) (lf 16443547829) (lf 16443547829))) (node (node (lf 4362346527) (lf 1026927927893983260) (lf 4362346527) (lf 4362346527)) (node (lf 4228341807) (lf 8264916051025648255006) (lf 4228341807) (lf 4228341807)) (node (lf 70925010280481) (lf 1112510067527876678) (lf 70925010280481) (lf 70925010280481)) (node (lf 139104664395965) (lf 738671708655091732) (lf 139104664395965) (lf 139104664395965)))))) (node (node (node (node (node (lf 155653) (lf 9445872513899808129212) (lf 120956211920916) (lf 155653)) (node (lf 4362346525) (lf 878294296917508126) (lf 4362346525) (lf 4362346525)) (node (lf 8523341855) (lf 7896107270340352737310) (lf 8523341855) (lf 8523341855)) (node (lf 12987084341976316444704) (lf 135805658841176) (lf 12987084341976316444704) (lf 12987084341976316444704))) (node (node (lf 756688309476966532) (lf 3457297) (lf 720928) (lf 756688309476966532)) (node (lf 10920940896786378440740) (lf 963877535123947578) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57730333745161) (lf 9371846803936382615596) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282128667113555558440) (lf 8191246156226359771144) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117108525670533) (lf 3260741) (lf 13288128580) (lf 117108525670533)) (node (lf 93091568007182266614972436) (lf 7084324427007554584600) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 102762089264516544363790356) (lf 9150539933640156676168) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114718439) (lf 129751768203276) (lf 17114718439) (lf 17114718439))) (node (node (lf 51129505521691) (lf 3162479) (lf 8707908158857985982556) (lf 51129505521691)) (node (lf 105016045559963) (lf 6641602571436743295004) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810525) (lf 1112519959240359948) (lf 1810525) (lf 1810525)) (node (lf 1040503) (lf 8560027918612425900046) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1597603) (lf 2105473) (lf 8560181044298291658772) (lf 1597603)) (node (lf 55528894275619) (lf 878300894658461736) (lf 55528894275619) (lf 55528894275619)) (node (lf 11806492703664705601568) (lf 8412580081105698816040) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 57731139264581) (lf 5682263782215928414216) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 11544002701) (lf 3277083) (lf 108857557303328) (lf 11544002701)) (node (lf 11745468579) (lf 963880284506996808) (lf 11745468579) (lf 11745468579)) (node (lf 1925327) (lf 9150611975841031946284) (lf 1925327) (lf 1925327)) (node (lf 16712016041) (lf 78074720927756) (lf 16712016041) (lf 16712016041))) (node (node (lf 14429659287) (lf 3162451) (lf 14898937944) (lf 14429659287)) (node (lf 516135) (lf 8265006119719660945432) (lf 516135) (lf 516135)) (node (lf 103367511405016791359471638) (lf 9372062992111659581512) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140753462198504) (lf 1044912086343942156) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 51131384569869) (lf 3506553) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860061) (lf 7822230220953321111580) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218709) (lf 135800021352474) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445854497302812360888) (lf 78071231709198) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 10000375941) (lf 17249067201) (lf 103364428267546) (lf 10000375941)) (node (lf 125906229436579) (lf 954870334929666092) (lf 125906229436579) (lf 125906229436579)) (node (lf 1859779) (lf 9150593959243499175976) (lf 1859779) (lf 1859779)) (node (lf 1099008067021611234) (lf 8117261021547782684680) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 149535728975884) (lf 3375405) (lf 1062977062656868384) (lf 149535728975884)) (node (lf 59926403915789) (lf 1035945575126450262) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989263) (lf 9298185932829023305780) (lf 6375989263) (lf 6375989263)) (node (lf 59930565189677) (lf 693631310576697356) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 84628054252200188107194376) (lf 3244381) (lf 130857722298476) (lf 84628054252200188107194376)) (node (lf 2023591) (lf 9298113859841822457880) (lf 2023591) (lf 2023591)) (node (lf 66526426882121) (lf 9150621006130030886998) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023603) (lf 8191020979543525720078) (lf 2023603) (lf 2023603))) (node (node (lf 990895282651873420) (lf 878288798956634136) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 103916399665325) (lf 9150485866255372320796) (lf 103916399665325) (lf 103916399665325)) (node (lf 105785658228184424664121374) (lf 12617932860) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16846119099) (lf 8781641049076476379150) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 990876586591584282) (lf 13355835527)) (node (lf 3154452519) (lf 1135014320159031342) (lf 3154452519) (lf 3154452519)) (node (lf 127007083520135) (lf 8412553061706957799468) (lf 127007083520135) (lf 127007083520135)) (node (lf 9076870068535266394278) (lf 103363220307976) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 83418980732527781374738436) (lf 3522871) (lf 1062939679261229092) (lf 83418980732527781374738436)) (node (lf 1360147564766552102) (lf 1135043458626453624) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 15034073288) (lf 9150539929242110165056) (lf 15034073288) (lf 15034073288)) (node (lf 16980484269) (lf 1044912086343483404) (lf 16980484269) (lf 16980484269))) (node (node (lf 87421711769747) (lf 3391845) (lf 127550328864836) (lf 87421711769747)) (node (lf 12416622745) (lf 7895918118056491204636) (lf 12416622745) (lf 12416622745)) (node (lf 103972048137830297449857048) (lf 74774776905736) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 7852564565) (lf 9529720846) (lf 7852564565) (lf 7852564565))) (node (node (lf 999886538786652302) (lf 878288799225069596) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 7084401006900703232156) (lf 9371954881531346681884) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9371950412022486253726) (lf 16577839214) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139105067180253) (lf 846758097832902676) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 286739) (lf 70927023726687) (lf 130851816718356) (lf 286739)) (node (lf 6509830169) (lf 878307491057238046) (lf 6509830169) (lf 6509830169)) (node (lf 17114341567) (lf 9150485867354883948574) (lf 17114341567) (lf 17114341567)) (node (lf 17248821469) (lf 5682227753418909384712) (lf 17248821469) (lf 17248821469))) (node (node (lf 900812294652502150) (lf 3227925) (lf 15838576672) (lf 900812294652502150)) (node (lf 10920940896786378424328) (lf 1135014320964337722) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 128106595147913) (lf 9150539918246993887276) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608659657) (lf 990866690986934280) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7822122132367603810436) (lf 3211591) (lf 15570108484) (lf 7822122132367603810436)) (node (lf 103915996881045) (lf 8412490000317058220056) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330785941) (lf 8486466154184659615816) (lf 121510330785941) (lf 121510330785941)) (node (lf 131407411994799) (lf 8117414146134136815628) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 33537051025421) (lf 3285391) (lf 33537051025421) (lf 33537051025421)) (node (lf 16845856923) (lf 7822194192156302082076) (lf 16845856923) (lf 16845856923)) (node (lf 53332555767837) (lf 12013649934) (lf 53332555767837) (lf 53332555767837)) (node (lf 2089207) (lf 103363622961166) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1409359877) (lf 70927023808609) (lf 1153002877057957908) (lf 1409359877)) (node (lf 55528894308389) (lf 954870334661230632) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197728441) (lf 8486403086197690269736) (lf 141300197728441) (lf 141300197728441)) (node (lf 59930430971941) (lf 6936642379230459625480) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 81605370723245044522893318) (lf 3473695) (lf 1153030364848504864) (lf 81605370723245044522893318)) (node (lf 15772115117) (lf 1117002671837872200) (lf 15772115117) (lf 15772115117)) (node (lf 128657491869890) (lf 9372062976718496792620) (lf 128657491869890) (lf 128657491869890)) (node (lf 1925227) (lf 8190993956846249820172) (lf 1925227) (lf 1925227))) (node (node (lf 14429708439) (lf 3490133) (lf 17180917848) (lf 14429708439)) (node (lf 1515699) (lf 7822320290746845429784) (lf 1515699) (lf 1515699)) (node (lf 1108007568553951430) (lf 9150548947436481200212) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 958515) (lf 8781641047976964751372) (lf 958515) (lf 958515))) (node (node (lf 103914386186389) (lf 3375485) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738221912093) (lf 8412553052910864777244) (lf 35738221912093) (lf 35738221912093)) (node (lf 1135030266232520916) (lf 2023456) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2056315) (lf 1071934784022282254) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1105927) (lf 17249050849) (lf 120956614574106) (lf 1105927)) (node (lf 125905424130181) (lf 1035935128222482476) (lf 125905424130181) (lf 125905424130181)) (node (lf 97926681079912863791333380) (lf 9150611973642008690728) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099008066820260004) (lf 74771354353672) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10134659219) (lf 3440943) (lf 108862657576996) (lf 10134659219)) (node (lf 11611185293) (lf 1026943873429831776) (lf 11611185293) (lf 11611185293)) (node (lf 1958095) (lf 9371846811632964010042) (lf 1958095) (lf 1958095)) (node (lf 13429788191944845590604) (lf 7305604284502109274124) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 84122707067016) (lf 3162463) (lf 103359999148092) (lf 84122707067016)) (node (lf 4362543157) (lf 9150548914451132366872) (lf 4362543157) (lf 4362543157)) (node (lf 66526963769429) (lf 9298276029010826690656) (lf 66526963769429) (lf 66526963769429)) (node (lf 1859795) (lf 9445399576558056931342) (lf 1859795) (lf 1859795))) (node (node (lf 52229017165851) (lf 878300893584719896) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100906021037) (lf 8265096193911231774748) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025195679) (lf 13289021510) (lf 123710025195679) (lf 123710025195679)) (node (lf 70926889558125) (lf 9445777878926756741134) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1122313) (lf 3211529) (lf 8707854079378573721626) (lf 1122313)) (node (lf 11745435815) (lf 900827139937992756) (lf 11745435815) (lf 11745435815)) (node (lf 8486430125394151096454) (lf 7896071249239915102252) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 120955406614536) (lf 1908841) (lf 1908841))) (node (node (lf 86321931657363) (lf 3506491) (lf 1071946878650351652) (lf 86321931657363)) (node (lf 131403384938639) (lf 6641530511643681980440) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698586323) (lf 8412724209487914467392) (lf 14698586323) (lf 14698586323)) (node (lf 61030076833839) (lf 90169349013516) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 102815008776339) (lf 3408231) (lf 1062970465587003460) (lf 102815008776339)) (node (lf 16711688377) (lf 9297870667660967264284) (lf 16711688377) (lf 16711688377)) (node (lf 6241869851) (lf 135798813556744) (lf 6241869851) (lf 6241869851)) (node (lf 16712114405) (lf 78071231414286) (lf 16712114405) (lf 16712114405))) (node (node (lf 8191210140077751713934) (lf 878300893853155356) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298010295745849426076) (lf 9150620974244193681436) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 53332690051105) (lf 103362079522876) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224719069) (lf 990873288056242196) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1204357) (lf 141304358887647) (lf 8117414150532183326740) (lf 1204357)) (node (lf 11208532131) (lf 1008913529518686238) (lf 11208532131) (lf 11208532131)) (node (lf 12819226783) (lf 9371954882630858309662) (lf 12819226783) (lf 12819226783)) (node (lf 7181492323) (lf 630578720528236552) (lf 7181492323) (lf 7181492323))) (node (node (lf 221195) (lf 3408153) (lf 990895278289027104) (lf 221195)) (node (lf 128105521160357) (lf 963877535526600768) (lf 128105521160357) (lf 128105521160357)) (node (lf 745549) (lf 8412679162496524402732) (lf 745549) (lf 745549)) (node (lf 15638257833) (lf 1071931485487562760) (lf 15638257833) (lf 15638257833))) (node (node (lf 7822230220957885309060) (lf 3342663) (lf 13288276038) (lf 7822230220957885309060)) (node (lf 6936804533563976614036) (lf 7822230218754297856024) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364884) (lf 9371954905720602493000) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1958125) (lf 1044912086343778316) (lf 1958125) (lf 1958125))) (node (node (lf 33537319477269) (lf 3391859) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738222026797) (lf 9150359765465805717532) (lf 35738222026797) (lf 35738222026797)) (node (lf 105180088500219139439820828) (lf 12013699092) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 70926621024345) (lf 120955809267726) (lf 70926621024345) (lf 70926621024345)))) (node (node (node (lf 2483134469) (lf 70926889590849) (lf 84666959003674) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 1035935127954047016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140750441922744) (lf 7896161319033439420456) (lf 140750441922744) (lf 140750441922744)) (node (lf 107598678058756990325784612) (lf 8191020976244990836744) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 113260302033030) (lf 3195173) (lf 129749620555808) (lf 113260302033030)) (node (lf 102266259734690) (lf 1008922877850550356) (lf 102266259734690) (lf 102266259734690)) (node (lf 7315628109) (lf 7084387492795500675124) (lf 7315628109) (lf 7315628109)) (node (lf 16846266603) (lf 81373255860236) (lf 16846266603) (lf 16846266603))) (node (node (lf 48930482233365) (lf 3424599) (lf 130856648556636) (lf 48930482233365)) (node (lf 2023609) (lf 9150485864056349065240) (lf 2023609) (lf 2023609)) (node (lf 9076798001593970114710) (lf 9298167936022699835476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023669) (lf 5682263785514463297550) (lf 2023669) (lf 2023669))) (node (node (lf 121508719730843) (lf 3506557) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570810925) (lf 7822284264148849655836) (lf 68723570810925) (lf 68723570810925)) (node (lf 1135030266232471708) (lf 120958292295712) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17114833147) (lf 8707754993589701623822) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4764917767) (lf 141303956119745) (lf 130852219371546) (lf 4764917767)) (node (lf 6641602578041397330052) (lf 878300895061114926) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630151028807) (lf 9372080988917983051816) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273482279) (lf 999873890375434248) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 14161240211) (lf 3473717) (lf 127554355527716) (lf 14161240211)) (node (lf 15906218125) (lf 1144037463741677664) (lf 15906218125) (lf 15906218125)) (node (lf 13893165199) (lf 7822320312737077985344) (lf 13893165199) (lf 13893165199)) (node (lf 110016824868412175078228012) (lf 8781343810401557757964) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 101165338624136) (lf 3293535) (lf 990895278289256508) (lf 101165338624136)) (node (lf 4362543145) (lf 9371954879332323426328) (lf 4362543145) (lf 4362543145)) (node (lf 66526426865689) (lf 9298276031209849946212) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007157) (lf 693632412504244238) (lf 2007157) (lf 2007157))) (node (node (lf 87421577519247) (lf 954870333587488792) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472885) (lf 9298113862040845713436) (lf 139101174472885) (lf 139101174472885)) (node (lf 122610245099679) (lf 14765416540) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889361469) (lf 693635708623208468) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 4899282953) (lf 3195149) (lf 891802890870751264) (lf 4899282953)) (node (lf 15503515811) (lf 1026927929504596020) (lf 15503515811) (lf 15503515811)) (node (lf 57729259987013) (lf 9298023798844391161900) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755017) (lf 130851011411976) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 117108525670547) (lf 3408193) (lf 108864268189756) (lf 117108525670547)) (node (lf 1482931) (lf 7895909108658213191704) (lf 1482931) (lf 1482931)) (node (lf 14698569875) (lf 9298185939426093072448) (lf 14698569875) (lf 14698569875)) (node (lf 13503584176538450182190) (lf 8707601870102859120652) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 981871590655615122) (lf 3228009) (lf 1044943972181147718) (lf 981871590655615122)) (node (lf 9150449853405299277976) (lf 6862945485923151052828) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16846135515) (lf 9396215820) (lf 16846135515) (lf 16846135515)) (node (lf 16980549845) (lf 1071934784021987342) (lf 16980549845) (lf 16980549845))) (node (node (lf 2214846489) (lf 954870333855924252) (lf 2214846489) (lf 2214846489)) (node (lf 4362592303) (lf 9372080982320913285148) (lf 4362592303) (lf 4362592303)) (node (lf 70925010313305) (lf 127555362160708) (lf 70925010313305) (lf 70925010313305)) (node (lf 141304224522429) (lf 1153002877057499156) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 1335431) (lf 9445881521099734106302) (lf 1044916484390289428) (lf 1335431)) (node (lf 15235080355) (lf 1135014319085289502) (lf 15235080355) (lf 15235080355)) (node (lf 70922862567457) (lf 8412526037910170271784) (lf 70922862567457) (lf 70922862567457)) (node (lf 15772475619) (lf 78074452492296) (lf 15772475619) (lf 15772475619))) (node (node (lf 81000834017453136196747268) (lf 3522841) (lf 120952453627936) (lf 81000834017453136196747268)) (node (lf 1044936279962468516) (lf 1116999922857476160) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 876635) (lf 8486511174787770613804) (lf 876635) (lf 876635)) (node (lf 15638241449) (lf 8781713103371979554824) (lf 15638241449) (lf 15638241449))) (node (node (lf 5838725143) (lf 3244363) (lf 129755660517446) (lf 5838725143)) (node (lf 9002857884217955877012) (lf 7822257240352062128152) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 9150620998433449492552) (lf 1761367) (lf 1761367)) (node (lf 17248919785) (lf 8117459182130410602508) (lf 17248919785) (lf 17248919785))) (node (node (lf 51131384602653) (lf 3408249) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064504349) (lf 8412499009715336232988) (lf 33539064504349) (lf 33539064504349)) (node (lf 105181121531399715324264476) (lf 98416625713178) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 113643491687329514818043960) (lf 130851414065166) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 4630814725) (lf 17249067261) (lf 1062934181702795290) (lf 4630814725)) (node (lf 99517145063587) (lf 878297596391964716) (lf 99517145063587) (lf 99517145063587)) (node (lf 581699) (lf 8265105207707556298792) (lf 581699) (lf 581699)) (node (lf 134706081112293) (lf 9445399573259522048008) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 1006739465) (lf 3408169) (lf 1044956066809085984) (lf 1006739465)) (node (lf 128655344124066) (lf 1135023667417153620) (lf 128655344124066) (lf 128655344124066)) (node (lf 6375989319) (lf 8265006135112823734324) (lf 6375989319) (lf 6375989319)) (node (lf 1925347) (lf 666609716570521612) (lf 1925347) (lf 1925347))) (node (node (lf 84628054144109948558278664) (lf 3227993) (lf 140752387571806) (lf 84628054144109948558278664)) (node (lf 1564839) (lf 8265096191712208519192) (lf 1564839) (lf 1564839)) (node (lf 48934106603545) (lf 8412724221582542372950) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007219) (lf 666610814739972110) (lf 2007219) (lf 2007219))) (node (node (lf 121508719730829) (lf 3408255) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557187765) (lf 7822320292945868685340) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825498701855) (lf 12013830180) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114816747) (lf 1044913185855569934) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 8560136011600552755226) (lf 11208302727)) (node (lf 8412526040113556504708) (lf 963877534318641198) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 9371756731943835041836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118569510) (lf 738665110243147784) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 46731190542357) (lf 3408183) (lf 846766894463025188) (lf 46731190542357)) (node (lf 130304812884109) (lf 1144039662764933220) (lf 130304812884109) (lf 130304812884109)) (node (lf 15101190345) (lf 9371846814931498893376) (lf 15101190345) (lf 15101190345)) (node (lf 139104127639781) (lf 891789696731185164) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 50031738740763) (lf 3440993) (lf 990900775847247940) (lf 50031738740763)) (node (lf 8120639529) (lf 6198817663272125448220) (lf 8120639529) (lf 8120639529)) (node (lf 66526426767385) (lf 135799081689100) (lf 66526426767385) (lf 66526426767385)) (node (lf 8121131061) (lf 8707556835206096961550) (lf 8121131061) (lf 8121131061))) (node (node (lf 122608365592731) (lf 1035935126880305176) (lf 122608365592731) (lf 122608365592731)) (node (lf 103915996946589) (lf 8412724189696705167388) (lf 103915996946589) (lf 103915996946589)) (node (lf 8265145767599913156766) (lf 16577790056) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 114852565098911132447113276) (lf 8117261028144852451348) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 110511187370119) (lf 3326221) (lf 1062939679260966944) (lf 110511187370119)) (node (lf 1384489) (lf 1144021519816441908) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 8412616112101741101100) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738601) (lf 990866690986770440) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 117108525703317) (lf 3547567) (lf 127555966140476) (lf 117108525703317)) (node (lf 1482805) (lf 7895963151853741735960) (lf 1482805) (lf 1482805)) (node (lf 51133264076821) (lf 9372081002112122585152) (lf 51133264076821) (lf 51133264076821)) (node (lf 110621361574202983892762670) (lf 9395961868) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1286173) (lf 3244397) (lf 999920069864292440) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 8412471988117571960860) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967070875) (lf 1112497969007476748) (lf 14967070875) (lf 14967070875)) (node (lf 16443416757) (lf 738668408778031118) (lf 16443416757) (lf 16443416757))) (node (node (lf 6509830175) (lf 1035935127148740636) (lf 6509830175) (lf 6509830175)) (node (lf 4228341791) (lf 9371720695450234617886) (lf 4228341791) (lf 4228341791)) (node (lf 12986944728738600517664) (lf 120952453791795) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 139104127525053) (lf 103364025614356) (lf 139104127525053) (lf 139104127525053)))))) (node (node (node (node (node (lf 286725) (lf 9335178535360133824700) (lf 122055723565076) (lf 286725)) (node (lf 6509830173) (lf 878297595452440606) (lf 6509830173) (lf 6509830173)) (node (lf 12953575611) (lf 8265042151815214858270) (lf 12953575611) (lf 12953575611)) (node (lf 15101321437) (lf 1112511168515915868) (lf 15101321437) (lf 15101321437))) (node (node (lf 900803497552822404) (lf 3522833) (lf 14764703776) (lf 900803497552822404)) (node (lf 10920940888539839889416) (lf 1008913531397734458) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12101532535098123517960) (lf 7896161321232462676012) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13282196222757367775272) (lf 8560181037701221892104) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 117110136348821) (lf 3293509) (lf 720964) (lf 117110136348821)) (node (lf 103916265447589) (lf 7822194189957278826520) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400632852) (lf 9298113886230101524552) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040911023) (lf 130851279847436) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944730714125) (lf 3211631) (lf 8781695136252470034526) (lf 15944730714125)) (node (lf 12685107355) (lf 6862963500321660567580) (lf 12685107355) (lf 12685107355)) (node (lf 68725718605909) (lf 666610813599121422) (lf 68725718605909) (lf 68725718605909)) (node (lf 974951) (lf 8707601871202370748430) (lf 974951) (lf 974951)))) (node (node (node (lf 873787397950718084) (lf 70927023841401) (lf 990873288056700948) (lf 873787397950718084)) (node (lf 29140078370853) (lf 878304193193394216) (lf 29140078370853) (lf 29140078370853)) (node (lf 11806492703664705568800) (lf 9298023796645367906344) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 59930162520101) (lf 666607513789169672) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 94568470126724) (lf 3293467) (lf 999907975236206624) (lf 94568470126724)) (node (lf 12550791341) (lf 1008916280780783688) (lf 12550791341) (lf 12550791341)) (node (lf 1794243) (lf 9298185928430976794668) (lf 1794243) (lf 1794243)) (node (lf 15638012073) (lf 639588117464072204) (lf 15638012073) (lf 15638012073))) (node (node (lf 10671546515) (lf 3375445) (lf 15570108504) (lf 10671546515)) (node (lf 516119) (lf 8412580072309605793816) (lf 516119) (lf 516119)) (node (lf 103367511432038939215052822) (lf 9372081006510169096264) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1007733) (lf 1062926485121859596) (lf 1007733) (lf 1007733))) (node (node (lf 85837127663781805736280084) (lf 3539321) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738221977645) (lf 7084387479601361141788) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709890928797) (lf 417824) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153058410315284664) (lf 999877188910612494) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 11074117765) (lf 141304358772929) (lf 10335322138) (lf 11074117765)) (node (lf 99517413531813) (lf 963877534184423468) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042054213) (lf 9298167911833444024360) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229092) (lf 738665108095631368) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 149535728975880) (lf 3457325) (lf 1153051255569743904) (lf 149535728975880)) (node (lf 59927477723149) (lf 1117010368419266646) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449731087) (lf 8265006138411358617658) (lf 7449731087) (lf 7449731087)) (node (lf 68726792478765) (lf 84671790792716) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 84122774184073) (lf 3277149) (lf 140753327095916) (lf 84122774184073)) (node (lf 2023575) (lf 9371900836136794882072) (lf 2023575) (lf 2023575)) (node (lf 48934106505241) (lf 9150612004428334268512) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056419) (lf 8559955861018387841038) (lf 2056419) (lf 2056419))) (node (node (lf 990895282651824268) (lf 878294296514854936) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 103916399665309) (lf 9298059818845317169180) (lf 103916399665309) (lf 103916399665309)) (node (lf 105785658228184424395685918) (lf 16577429564) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9372081034554964132026) (lf 8707863079980758712334) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 999883785980543002) (lf 13355901063)) (node (lf 6912548903) (lf 1144021519413788718) (lf 6912548903) (lf 6912548903)) (node (lf 127008023044231) (lf 9297996777246626889772) (lf 127008023044231) (lf 127008023044231)) (node (lf 9076843046387410583718) (lf 9127362568) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 83418980840616371656237074) (lf 3359035) (lf 891802892078989348) (lf 83418980840616371656237074)) (node (lf 11745419407) (lf 1144050657881211000) (lf 11745419407) (lf 11745419407)) (node (lf 5839167571) (lf 9298113881832055013440) (lf 5839167571) (lf 5839167571)) (node (lf 139104127590573) (lf 1062926485121400844) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 102815008792731) (lf 3457381) (lf 129749620555844) (lf 102815008792731)) (node (lf 16711622837) (lf 8264852999531353325596) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 12013600776) (lf 1794139) (lf 1794139)) (node (lf 7852564533) (lf 846754799298019342) (lf 7852564533) (lf 7852564533))) (node (node (lf 999903581552459926) (lf 878294296783290396) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9298023808194401697964) (lf 8486529180390187106332) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1843297) (lf 17181335680) (lf 1843297) (lf 1843297)) (node (lf 139105067180221) (lf 81368424120340) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 548883) (lf 115457138711704186634747998) (lf 140747421515796) (lf 548883)) (node (lf 53330676293657) (lf 900827138461597726) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325103) (lf 9371846796239801221150) (lf 12819325103) (lf 12819325103)) (node (lf 140752589668572) (lf 630578716770140168) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 900812294652502148) (lf 3277077) (lf 15972810784) (lf 900812294652502148)) (node (lf 92919941079177) (lf 1144021520219095098) (lf 92919941079177) (lf 92919941079177)) (node (lf 15638012041) (lf 9298113870836938735660) (lf 15638012041) (lf 15638012041)) (node (lf 128108608659625) (lf 999873890375893000) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7822230220957885309074) (lf 3227975) (lf 15838576708) (lf 7822230220957885309074)) (node (lf 134702859460773) (lf 9150359763266782461976) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007206549) (lf 9150548940839411433544) (lf 134705007206549) (lf 134705007206549)) (node (lf 140203773452463) (lf 891789696731480076) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 51129237069837) (lf 3309935) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227824150620029082) (lf 8264916049926136627228) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057693) (lf 16577052686) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023655) (lf 9530015758) (lf 2023655) (lf 2023655)))) (node (node (node (lf 2483101701) (lf 70927023808577) (lf 8560280123490093989908) (lf 2483101701)) (node (lf 55528894341157) (lf 963877533915988008) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115624304824) (lf 9150485872852442087464) (lf 106115624304824) (lf 106115624304824)) (node (lf 57731139018789) (lf 7305577260705321746440) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 96217938911367) (lf 3490079) (lf 120952453791776) (lf 96217938911367)) (node (lf 12550791331) (lf 1135017070347386952) (lf 12550791331) (lf 12550791331)) (node (lf 6241755205) (lf 9372080991117006307372) (lf 6241755205) (lf 6241755205)) (node (lf 7449976939) (lf 8707502790911056789516) (lf 7449976939) (lf 7449976939))) (node (node (lf 14429642887) (lf 3539285) (lf 122060555403356) (lf 14429642887)) (node (lf 1564857) (lf 7896107267041817853976) (lf 1564857) (lf 1564857)) (node (lf 1108007568553951382) (lf 8412724220483030745172) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007699) (lf 8560289126291302236172) (lf 1007699) (lf 1007699))) (node (node (lf 121506572230805) (lf 3391869) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311917) (lf 8486340029205837201436) (lf 68723839311917) (lf 68723839311917)) (node (lf 1008927827197329564) (lf 135802302988320) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8523849851) (lf 1152999578522910734) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1006706695) (lf 17249050817) (lf 122056126218266) (lf 1006706695)) (node (lf 99517413499013) (lf 1116999921515298860) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 9298185926231953539112) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099008067021611172) (lf 891787497707929608) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 10403094675) (lf 3375413) (lf 11006574628) (lf 10403094675)) (node (lf 15906218149) (lf 1035951072684589152) (lf 15906218149) (lf 15906218149)) (node (lf 1695887) (lf 8412670162993851039802) (lf 1695887) (lf 1695887)) (node (lf 13429788191944845590572) (lf 693631314334793740) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 101165338640532) (lf 3211615) (lf 990895278289092668) (lf 101165338640532)) (node (lf 3825639465) (lf 8412724187497681911832) (lf 3825639465) (lf 3825639465)) (node (lf 53332287332377) (lf 9372063005305799114848) (lf 53332287332377) (lf 53332287332377)) (node (lf 1859763) (lf 693632410088325134) (lf 1859763) (lf 1859763))) (node (node (lf 52229017165839) (lf 878304192119652376) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100906021021) (lf 8412670146501176623132) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202833862871) (lf 16577511494) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889558109) (lf 8781713106670514438158) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 2751537157) (lf 3260681) (lf 11006148640) (lf 2751537157)) (node (lf 11342766215) (lf 954870335466537012) (lf 11342766215) (lf 11342766215)) (node (lf 8486466157489704943750) (lf 8265006130714777223212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755045) (lf 122054918258696) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 99516071190675) (lf 3309885) (lf 8707854084876131860516) (lf 99516071190675)) (node (lf 1071961176664227982) (lf 7084252369413516525592) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916691) (lf 9150593972437638709312) (lf 14295916691) (lf 14295916691)) (node (lf 69826438324271) (lf 6936714439023520940044) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 120407194820755) (lf 3457383) (lf 1044957166320730180) (lf 120407194820755)) (node (lf 12416524441) (lf 9371657643955939688476) (lf 12416524441) (lf 12416524441)) (node (lf 6376087579) (lf 135799081533452) (lf 6376087579) (lf 6376087579)) (node (lf 16712114389) (lf 999877188910317582) (lf 16712114389) (lf 16712114389))) (node (node (lf 18144022470681) (lf 878304192388087836) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298023808193998979228) (lf 9298194926834138529820) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 70925010329689) (lf 1112510066856788028) (lf 70925010329689) (lf 70925010329689)) (node (lf 141304224719037) (lf 999880487445200916) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1335429) (lf 141304358756543) (lf 891794094777991188) (lf 1335429)) (node (lf 1351843) (lf 1026927928028200990) (lf 1351843) (lf 1351843)) (node (lf 17114325167) (lf 7084324435803647606824) (lf 17114325167) (lf 17114325167)) (node (lf 15504023779) (lf 8707493781512778776584) (lf 15504023779) (lf 15504023779))) (node (node (lf 1155085) (lf 3424537) (lf 1044938474622779424) (lf 1155085)) (node (lf 128104447385737) (lf 1008913531800387648) (lf 128104447385737) (lf 128104447385737)) (node (lf 876621) (lf 9150548925446248644652) (lf 876621) (lf 876621)) (node (lf 136904835915945) (lf 1152996279988191240) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1237015) (lf 3457353) (lf 120959567364166) (lf 1237015)) (node (lf 9002857885867424759972) (lf 7896017195049270280216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134154714497172) (lf 8486529204579442917448) (lf 134154714497172) (lf 134154714497172)) (node (lf 17248936169) (lf 1062926485121695756) (lf 17248936169) (lf 17248936169))) (node (node (lf 51129505521685) (lf 3539315) (lf 51129505521685) (lf 51129505521685)) (node (lf 35738222026781) (lf 9297933718055750565916) (lf 35738222026781) (lf 35738222026781)) (node (lf 105181121531399715726983196) (lf 98416223354900) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 113643749955258445950943320) (lf 122055320911886) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 4630618117) (lf 70926889394241) (lf 84668301180954) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 1116999921246863400) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441906360) (lf 8265096200508301541416) (lf 140750441906360) (lf 140750441906360)) (node (lf 130307766132963) (lf 8559955857719852957704) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 113261375774854) (lf 3260709) (lf 130849266401312) (lf 113261375774854)) (node (lf 128654538801314) (lf 1026937276360065108) (lf 128654538801314) (lf 128654538801314)) (node (lf 6241755149) (lf 8264979113515059462196) (lf 6241755149) (lf 6241755149)) (node (lf 1941739) (lf 6936642381429482881036) (lf 1941739) (lf 1941739))) (node (node (lf 48929945329673) (lf 3490135) (lf 140752253354076) (lf 48929945329673)) (node (lf 1564851) (lf 9298059816646293913624) (lf 1564851) (lf 1564851)) (node (lf 53332287348821) (lf 9371954912317672259668) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056437) (lf 666610812324053006) (lf 2056437) (lf 2056437))) (node (node (lf 103914386137229) (lf 3539325) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570810909) (lf 7896071240443822080028) (lf 68723570810909) (lf 68723570810909)) (node (lf 1826911) (lf 135804450734112) (lf 1826911) (lf 1826911)) (node (lf 16980599019) (lf 8781541969884674048014) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4765048839) (lf 17248821441) (lf 140747824168986) (lf 4765048839)) (node (lf 8412526040113757855906) (lf 878307492130979886) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 56630687899719) (lf 6862999537914772619308) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029942616135) (lf 1062924286098145288) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7748434236364146507923) (lf 3506485) (lf 129753378816036) (lf 7748434236364146507923)) (node (lf 103915460010125) (lf 1035953271707844708) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 8486403099391829803072) (lf 16040845519) (lf 16040845519)) (node (lf 13429788191944442740780) (lf 9395503116) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1269787) (lf 3318163) (lf 1071960072789884988) (lf 1269787)) (node (lf 4362543129) (lf 8486529178191163850776) (lf 4362543129) (lf 4362543129)) (node (lf 66526963769417) (lf 9372063007504822370404) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389599349) (lf 693632413846421518) (lf 8389599349) (lf 8389599349))) (node (node (lf 122606218076311) (lf 963877532842246168) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557073053) (lf 9371900838335818137628) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202699612319) (lf 16577691740) (lf 140202699612319) (lf 140202699612319)) (node (lf 68726792364093) (lf 84672327663636) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 40134926082057) (lf 3244301) (lf 990882084149297184) (lf 40134926082057)) (node (lf 11745419399) (lf 1035935128759353396) (lf 11745419399) (lf 11745419399)) (node (lf 40136939708425) (lf 9371810775139363586092) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500754985) (lf 140746616209416) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 117110136283283) (lf 3440961) (lf 12617187388) (lf 117110136283283)) (node (lf 1532083) (lf 9150287705672744402968) (lf 1532083) (lf 1532083)) (node (lf 8043744303020015894674) (lf 9371972915721065496640) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13503516619794991923246) (lf 103363488743436) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 981886983952629915) (lf 3309929) (lf 1071965570348023878) (lf 981886983952629915)) (node (lf 1531963) (lf 7379454319987958022172) (lf 1531963) (lf 1531963)) (node (lf 14832853147) (lf 16577036300) (lf 14832853147) (lf 14832853147)) (node (lf 16980549813) (lf 1152999578522615822) (lf 16980549813) (lf 16980549813))) (node (node (lf 35736342749209) (lf 963877533110681628) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592287) (lf 7379472335485979164702) (lf 4362592287) (lf 4362592287)) (node (lf 53332555800609) (lf 135805256138820) (lf 53332555800609) (lf 53332555800609)) (node (lf 139104664527069) (lf 90169885884436) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1597575) (lf 9445881521099733975230) (lf 1062930883168206868) (lf 1597575)) (node (lf 1859747) (lf 1144021518340046878) (lf 1859747) (lf 1859747)) (node (lf 11806208975238779568160) (lf 9297969753449839362088) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15504007331) (lf 639585919782993928) (lf 15504007331) (lf 15504007331))) (node (node (lf 94568470126724) (lf 3162395) (lf 122052099473440) (lf 94568470126724)) (node (lf 1044928033423917192) (lf 1135014321366990912) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99740291233317385855844362) (lf 9150593961442522431532) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 136904835899593) (lf 9445804897225986129928) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10268893331) (lf 3260747) (lf 130855172161606) (lf 10268893331)) (node (lf 516153) (lf 9297996766251510611992) (lf 516153) (lf 516153)) (node (lf 52232775721031) (lf 9298194951023394340936) (lf 52232775721031) (lf 52232775721031)) (node (lf 1941737) (lf 8560181039900245147660) (lf 1941737) (lf 1941737))) (node (node (lf 33537050976269) (lf 3424633) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860085) (lf 9150368772665060474908) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890978005) (lf 12013748250) (lf 123709890978005) (lf 123709890978005)) (node (lf 113643749955258445145505848) (lf 140747018862606) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 9463472261) (lf 141304359002337) (lf 90170288537626) (lf 9463472261)) (node (lf 125905424130211) (lf 878300894926897196) (lf 125905424130211) (lf 125905424130211)) (node (lf 680003) (lf 8412679160297501147176) (lf 680003) (lf 680003)) (node (lf 130307766132901) (lf 693629111553441800) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 2214715405) (lf 3424553) (lf 1062970465587003424) (lf 2214715405)) (node (lf 1417261) (lf 1144030866671910996) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 9298023803242437673012) (lf 7449731143) (lf 7449731143)) (node (lf 2056427) (lf 8117234002149041668108) (lf 2056427) (lf 2056427))) (node (node (lf 84628054252200188107210772) (lf 3277145) (lf 129757942218856) (lf 84628054252200188107210772)) (node (lf 1564823) (lf 8412670144302153367576) (lf 1564823) (lf 1564823)) (node (lf 53332287348809) (lf 8486511197877514797142) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056439) (lf 7305577264003856629774) (lf 2056439) (lf 2056439))) (node (node (lf 846763051944411276) (lf 3441023) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115557187757) (lf 8265042150715703230492) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825364418591) (lf 16577232932) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114816731) (lf 1062927584633487374) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 13355786375) (lf 3260675) (lf 84668301475866) (lf 13355786375)) (node (lf 8412526040113757855876) (lf 1008913530592428078) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217785703672605851654) (lf 7084387488397454164012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777095) (lf 7305649318299359805448) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 46732801155093) (lf 3424567) (lf 891802890871013412) (lf 46732801155093)) (node (lf 1062952877763625100) (lf 1117019164512288870) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1695945) (lf 7896161332227578953792) (lf 1695945) (lf 1695945)) (node (lf 139104127639725) (lf 76971719786508) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 85232590831888008332066826) (lf 3490145) (lf 1044943972181000260) (lf 85232590831888008332066826)) (node (lf 8120639513) (lf 6346391615862070296604) (lf 8120639513) (lf 8120639513)) (node (lf 103972048137830297584173128) (lf 1112466082901360648) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 8389566565) (lf 8781343811501069385742) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606218043535) (lf 1116999920173121560) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100905971885) (lf 8486511165991677591580) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371954918371161194654) (lf 15839158380) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224768237) (lf 8559982885914686996500) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 92919001325701) (lf 3162383) (lf 12616957984) (lf 92919001325701)) (node (lf 57728185999397) (lf 878307492936286266) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745221) (lf 8486403088396713525292) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731139051561) (lf 1044909887320522760) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 99516071190661) (lf 3178821) (lf 129754989428796) (lf 99516071190661)) (node (lf 33538661720085) (lf 8264898033328603856920) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972254741) (lf 7896161336625625464904) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040943847) (lf 120955675049996) (lf 16040943847) (lf 16040943847))) (node (node (lf 18143888236565) (lf 3260781) (lf 1044956066809086040) (lf 18143888236565)) (node (lf 11585104750433446281242) (lf 8486258964412544385052) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 14698569883) (lf 1112510063635562508) (lf 14698569883) (lf 14698569883)) (node (lf 9298276040562678857908) (lf 7305649321597894688782) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 53330676293663) (lf 1116999920441557020) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523341883) (lf 8264952079822667284510) (lf 8523341883) (lf 8523341883)) (node (lf 106390194929471084095537184) (lf 135804450734168) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445872513900345131228) (lf 9932668948) (lf 9445872513900345131228) (lf 9445872513900345131228)))))) (node (node (node (node (node (lf 90119) (lf 9445872510601273245884) (lf 127553281785876) (lf 90119)) (node (lf 53330676293661) (lf 878300893987373086) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575599) (lf 8412616104405159706654) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490653) (lf 1112519964609069148) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 900812293645844612) (lf 3178773) (lf 14898937888) (lf 900812293645844612)) (node (lf 89464347826474012186542088) (lf 1026927929907249210) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 15638012103) (lf 8265096202707324796972) (lf 15638012103) (lf 15638012103)) (node (lf 13282196222757233557544) (lf 8781541966586139164680) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 117110136283269) (lf 3342661) (lf 14764703812) (lf 117110136283269)) (node (lf 103916265447573) (lf 7895981166252251250712) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974708232082422267924) (lf 9371900862525073948744) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114718415) (lf 140746884644876) (lf 17114718415) (lf 17114718415))) (node (node (lf 33537051025429) (lf 3244399) (lf 33537051025429) (lf 33537051025429)) (node (lf 16845873339) (lf 7084324429206577840156) (lf 16845873339) (lf 16845873339)) (node (lf 68725718605853) (lf 666610818162524174) (lf 68725718605853) (lf 68725718605853)) (node (lf 974935) (lf 8781388847497343172622) (lf 974935) (lf 974935)))) (node (node (node (lf 1089541) (lf 70927023841377) (lf 1044916484390453268) (lf 1089541)) (node (lf 24741763391493) (lf 878307491728326696) (lf 24741763391493) (lf 24741763391493)) (node (lf 11806492703664571351072) (lf 9371810772940340330536) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 55531981545509) (lf 6051198663690790535176) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1171471) (lf 3326235) (lf 1044943972181000224) (lf 1171471)) (node (lf 15772016813) (lf 1026930679290298440) (lf 15772016813) (lf 15772016813)) (node (lf 1925315) (lf 9150620983040286703660) (lf 1925315) (lf 1925315)) (node (lf 136904835670185) (lf 7305550241306580729868) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14429642899) (lf 3391829) (lf 15838576728) (lf 14429642899)) (node (lf 319511) (lf 9298023787849274884120) (lf 319511) (lf 319511)) (node (lf 122609976631495) (lf 8265105231896812109908) (lf 122609976631495) (lf 122609976631495)) (node (lf 958563) (lf 8191345237617185357836) (lf 958563) (lf 958563))) (node (node (lf 85837127663781805736280076) (lf 3187075) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738221977629) (lf 7822257242551085383708) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103322218653) (lf 1466400) (lf 139103322218653) (lf 139103322218653)) (node (lf 1121531563521933496) (lf 1044913185855406094) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 11074183301) (lf 17249050873) (lf 108861986488346) (lf 11074183301)) (node (lf 125905692598437) (lf 1008913530458210348) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115943860034904130) (lf 9371954888128416448552) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1062977070778040484) (lf 9127067656) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1204243) (lf 3359023) (lf 103365099356196) (lf 1204243)) (node (lf 1351112876580175884) (lf 1135024766928781398) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 1695943) (lf 8412580091001303466042) (lf 1695943) (lf 1695943)) (node (lf 68726792429645) (lf 6936669403027247153164) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 101715094446217) (lf 3293533) (lf 140753461313646) (lf 101715094446217)) (node (lf 9076653869361316282518) (lf 8265105198911463276568) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 66526426882073) (lf 9298185957018279116896) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056403) (lf 8707529813608332689422) (lf 2056403) (lf 2056403))) (node (node (lf 1302559) (lf 878296495538143256) (lf 1302559) (lf 1302559)) (node (lf 139100906021045) (lf 9371846795140289593372) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025195735) (lf 1466436) (lf 123710025195735) (lf 123710025195735)) (node (lf 2072701) (lf 8781650056275731136526) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 8191345245313766752282) (lf 13356032135)) (node (lf 6912598055) (lf 878304193998700596) (lf 6912598055) (lf 6912598055)) (node (lf 8486466157489772093634) (lf 7379562415175108132908) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9076870068535266164902) (lf 108860778528776) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83418980840616371454885892) (lf 3391803) (lf 8781541981979301953572) (lf 83418980840616371454885892)) (node (lf 12819226767) (lf 1144052856904466556) (lf 12819226767) (lf 12819226767)) (node (lf 102157552558725185994768402) (lf 9371900858127027437632) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135037413930598572) (lf 1071933684510359564) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 120407194837147) (lf 3539301) (lf 130849266401348) (lf 120407194837147)) (node (lf 12953526441) (lf 8412426952121298173980) (lf 12953526441) (lf 12953526441)) (node (lf 6376104027) (lf 16577003528) (lf 6376104027) (lf 6376104027)) (node (lf 7852433461) (lf 78069889237006) (lf 7852433461) (lf 7852433461))) (node (node (lf 999903581552459918) (lf 878296495806578716) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9298023808194401697948) (lf 9150611967044938924060) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332690051161) (lf 17181892736) (lf 53332690051161) (lf 53332690051161)) (node (lf 139105067049149) (lf 891794094777696276) (lf 139105067049149) (lf 139105067049149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 115457138711704186634747966) (lf 846758098370002964) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 954870333990141982) (lf 6510092321) (lf 6510092321)) (node (lf 12819325087) (lf 8412670147600688250910) (lf 12819325087) (lf 12819325087)) (node (lf 6913040483) (lf 76974940848136) (lf 6913040483) (lf 6913040483))) (node (node (lf 106507) (lf 3326229) (lf 17180917792) (lf 106507)) (node (lf 128104447402121) (lf 900827140743299136) (lf 128104447402121) (lf 128104447402121)) (node (lf 127556839325832) (lf 9371900847131911159852) (lf 127556839325832) (lf 127556839325832)) (node (lf 16712016103) (lf 1044909887320686600) (lf 16712016103) (lf 16712016103))) (node (node (lf 7822230218758660702340) (lf 3260743) (lf 15972810820) (lf 7822230218758660702340)) (node (lf 134702859460757) (lf 9371720692151699734552) (lf 134702859460757) (lf 134702859460757)) (node (lf 134155184283858) (lf 9371909869724328706120) (lf 134155184283858) (lf 134155184283858)) (node (lf 9372022478413690945710) (lf 76971720081420) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 51131384569883) (lf 3482023) (lf 51131384569883) (lf 51131384569883)) (node (lf 1548349) (lf 8412490002516081475612) (lf 1548349) (lf 1548349)) (node (lf 68725718556701) (lf 98416223059988) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023639) (lf 108861181181966) (lf 2023639) (lf 2023639)))) (node (node (node (lf 4630585349) (lf 70927023611969) (lf 10335027226) (lf 4630585349)) (node (lf 55528894275589) (lf 1008913530189774888) (lf 55528894275589) (lf 55528894275589)) (node (lf 1153027620231151800) (lf 9298059825442386935848) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 59930162274341) (lf 666607517547266056) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 113811198828687) (lf 3178785) (lf 122052099637280) (lf 113811198828687)) (node (lf 15772016803) (lf 1144024269602144328) (lf 15772016803) (lf 15772016803)) (node (lf 7315497029) (lf 9150422825756193669166) (lf 7315497029) (lf 7315497029)) (node (lf 16040960235) (lf 5682263784414951669772) (lf 16040960235) (lf 16040960235))) (node (node (lf 1253401) (lf 3359063) (lf 127558113624156) (lf 1253401)) (node (lf 1515687) (lf 8265042148516679974936) (lf 1515687) (lf 1515687)) (node (lf 1108003719927611542) (lf 8486511196778003169364) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 811091) (lf 8707908114877520871436) (lf 811091) (lf 811091))) (node (node (lf 103914386186381) (lf 3416479) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311901) (lf 9150422815860589019164) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135030266232520860) (lf 135802974158880) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8389615675) (lf 891790797451083790) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4764803079) (lf 17249018081) (lf 127553684439066) (lf 4764803079)) (node (lf 125906229502117) (lf 1135014320024813612) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 9371972902526925963304) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 74772696530952) (lf 1892455) (lf 1892455))) (node (node (lf 14161191059) (lf 3391797) (lf 120957285662756) (lf 14161191059)) (node (lf 12684992653) (lf 1117015865977405536) (lf 12684992653) (lf 12684992653)) (node (lf 14966972615) (lf 9298167921729048674362) (lf 14966972615) (lf 14966972615)) (node (lf 13429720636300764741676) (lf 8117261023746805940236) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 828746454143238280) (lf 3244383) (lf 1044938474622844988) (lf 828746454143238280)) (node (lf 3825639449) (lf 9150593950447406153752) (lf 3825639449) (lf 3825639449)) (node (lf 66526426865737) (lf 9372081019704308629600) (lf 66526426865737) (lf 66526426865737)) (node (lf 1728691) (lf 84671925010446) (lf 1728691) (lf 1728691))) (node (node (lf 52228882915343) (lf 878307490654584856) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557138605) (lf 8486457122796149047324) (lf 106115557138605) (lf 106115557138605)) (node (lf 123710025162911) (lf 1466456) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889492573) (lf 9445795893325266255886) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 2751668233) (lf 3326217) (lf 846766893925957664) (lf 2751668233)) (node (lf 15503532199) (lf 963877534721294388) (lf 15503532199) (lf 15503532199)) (node (lf 1646665) (lf 8412580083304722071596) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 127552476479496) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 117108257235091) (lf 3350935) (lf 9445777891021384646692) (lf 117108257235091)) (node (lf 434227) (lf 7379400274593406222360) (lf 434227) (lf 434227)) (node (lf 14698602707) (lf 9298167925027583557696) (lf 14698602707) (lf 14698602707)) (node (lf 69826438291503) (lf 738667309266403340) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 120409073901723) (lf 3539303) (lf 990900775847395398) (lf 120409073901723)) (node (lf 16711622825) (lf 6346436651858344083484) (lf 16711622825) (lf 16711622825)) (node (lf 14967087323) (lf 9395658764) (lf 14967087323) (lf 14967087323)) (node (lf 16712114357) (lf 1044913185855111182) (lf 16712114357) (lf 16712114357))) (node (node (lf 2214846493) (lf 878307490923020316) (lf 2214846493) (lf 2214846493)) (node (lf 1564735) (lf 9298275991627431346204) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 12013207620) (lf 53332690018337) (lf 53332690018337)) (node (lf 141304224653533) (lf 1044916484389994516) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1597573) (lf 140203773386943) (lf 81369766592532) (lf 1597573)) (node (lf 15235063971) (lf 1035935127282958366) (lf 15235063971) (lf 15235063971)) (node (lf 17114325151) (lf 7379472340983537303592) (lf 17114325151) (lf 17114325151)) (node (lf 15772459235) (lf 8781280757807751200776) (lf 15772459235) (lf 15772459235))) (node (node (lf 3020005381) (lf 3473689) (lf 108856349327392) (lf 3020005381)) (node (lf 128105521160329) (lf 1026927930309902400) (lf 128105521160329) (lf 128105521160329)) (node (lf 745551) (lf 9371909854331165917228) (lf 745551) (lf 745551)) (node (lf 16712016101) (lf 8781641045777941495816) (lf 16712016101) (lf 16712016101))) (node (node (lf 2080579607) (lf 3162443) (lf 122059079008326) (lf 2080579607)) (node (lf 9002857885867424759956) (lf 9150395792063801491480) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364884) (lf 9150611991234194735176) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1958121) (lf 1071933684510654476) (lf 1958121) (lf 1958121))) (node (node (lf 33537319477261) (lf 3252619) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723839311931) (lf 9371720694350722990108) (lf 68723839311931) (lf 68723839311931)) (node (lf 105181121531399715726917660) (lf 135799618699284) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 113643749955258445950943288) (lf 127552879132686) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 2483200005) (lf 70926620958785) (lf 990876586591125530) (lf 2483200005)) (node (lf 88255274414894044227608580) (lf 1135014319756378152) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1597507) (lf 8412670153098246389800) (lf 1597507) (lf 1597507)) (node (lf 128108474425509) (lf 8707529810309797806088) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 113261375897743) (lf 3309861) (lf 140746079010848) (lf 113261375897743)) (node (lf 128655344124076) (lf 1035944475614822484) (lf 128655344124076) (lf 128655344124076)) (node (lf 7315496973) (lf 9297996781644673400884) (lf 7315496973) (lf 7315496973)) (node (lf 16040943843) (lf 666609715228344332) (lf 16040943843) (lf 16040943843))) (node (node (lf 48930482233353) (lf 3539287) (lf 127558247841886) (lf 48930482233353)) (node (lf 1466535) (lf 9371846792941266337816) (lf 1466535) (lf 1466535)) (node (lf 48934106603593) (lf 9298185950421209350228) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007267) (lf 6051198666989325418510) (lf 2007267) (lf 2007267))) (node (node (lf 121506572181645) (lf 3359103) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570745373) (lf 9150449837458353291292) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825498701911) (lf 135804584968224) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980599003) (lf 9445624756539425865742) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 9597689991) (lf 9482770506747171569856) (lf 846761396904886298) (lf 9597689991)) (node (lf 8412490009117514285188) (lf 900827139535339566) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56629748359175) (lf 7084360466799689891884) (lf 56629748359175) (lf 56629748359175)) (node (lf 108203214782563847118798886) (lf 1152996279987732488) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1220629) (lf 3522869) (lf 130852890460196) (lf 1220629)) (node (lf 130304812884133) (lf 1117018065000661092) (lf 130304812884133) (lf 130304812884133)) (node (lf 14966972559) (lf 9150485886046581620800) (lf 14966972559) (lf 14966972559)) (node (lf 15906726117) (lf 846753699786391564) (lf 15906726117) (lf 15906726117))) (node (node (lf 32437673631771) (lf 3342687) (lf 8560280145480326545468) (lf 32437673631771)) (node (lf 8120705081) (lf 9150611964845915668504) (lf 8120705081) (lf 8120705081)) (node (lf 53332287234073) (lf 9372081021903331885156) (lf 53332287234073) (lf 53332287234073)) (node (lf 8121131109) (lf 8191048001141289992206) (lf 8121131109) (lf 8121131109))) (node (node (lf 105014032031887) (lf 1008913529116033048) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472877) (lf 8265105201110486532124) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202699579551) (lf 16577708126) (lf 140202699579551) (lf 140202699579551)) (node (lf 114852675792889672658419772) (lf 693635711039127572) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 79791760605869319544422404) (lf 3260685) (lf 999889283538255904) (lf 79791760605869319544422404)) (node (lf 15503581351) (lf 1116999922052169780) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745223) (lf 7822320301741961707564) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273269289) (lf 8781496930589865377800) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 86321931657349) (lf 3473729) (lf 120958896275516) (lf 86321931657349)) (node (lf 1466531) (lf 8412426949922274918424) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 9298276011418640646208) (lf 1744981) (lf 1744981)) (node (lf 13503584176538449985582) (lf 9395798028) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 981886983818403986) (lf 3178861) (lf 1153030364848652358) (lf 981886983818403986)) (node (lf 11584834534455804051482) (lf 7822176177757792567324) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14967070931) (lf 1112492471449255948) (lf 14967070931) (lf 14967070931)) (node (lf 16443547861) (lf 90169483231246) (lf 16443547861) (lf 16443547861))) (node (node (lf 53328528793625) (lf 1008913529384468508) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523358271) (lf 7895981169550786134046) (lf 8523358271) (lf 8523358271)) (node (lf 70925010313249) (lf 135802974306374) (lf 70925010313249) (lf 70925010313249)) (node (lf 139104664527037) (lf 738671707312914452) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1335443) (lf 9445881518900173848766) (lf 891794095985967124) (lf 1335443)) (node (lf 1351717) (lf 878296496611885096) (lf 1351717) (lf 1351717)) (node (lf 11806492703664705601592) (lf 9297996775047603634216) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8634112179769926238370) (lf 8707502788712033533960) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10470137988) (lf 3195163) (lf 127550328700960) (lf 10470137988)) (node (lf 1044936279962468488) (lf 1144021520621748288) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1695939) (lf 9298167914032467279916) (lf 1695939) (lf 1695939)) (node (lf 136904835899561) (lf 5460875833932270125068) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10671562903) (lf 3293515) (lf 140750776959046) (lf 10671562903)) (node (lf 466983) (lf 7379562404179991855128) (lf 466983) (lf 466983)) (node (lf 52232641470535) (lf 9371981927318366765128) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105581) (lf 8707754992490189996044) (lf 2105581) (lf 2105581))) (node (node (lf 51129237020685) (lf 3449251) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064438813) (lf 6862999529118679597084) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218715) (lf 16577151002) (lf 139103322218715) (lf 139103322218715)) (node (lf 141303956283577) (lf 846754799835119630) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 10000343173) (lf 17249067257) (lf 738675005847797786) (lf 10000343173)) (node (lf 99517413499043) (lf 878304193461829676) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630403) (lf 9150548923247225389096) (lf 1630403) (lf 1630403)) (node (lf 134705812644005) (lf 84671522357256) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 2214715401) (lf 3457321) (lf 1071977664975962144) (lf 2214715401)) (node (lf 33538124849165) (lf 1008923977362178134) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302181903) (lf 9371846808334429126708) (lf 5302181903) (lf 5302181903)) (node (lf 1941613) (lf 8191020978444014092300) (lf 1941613) (lf 1941613))) (node (node (lf 84628054252196339615170568) (lf 3178845) (lf 130857453863016) (lf 84628054252196339615170568)) (node (lf 2023615) (lf 8486457120597125791768) (lf 2023615) (lf 2023615)) (node (lf 66526963769431) (lf 9150593984532266614870) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023651) (lf 666610816082149390) (lf 2023651) (lf 2023651))) (node (node (lf 990878240020267148) (lf 107215269134347) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115557187741) (lf 8412616103305648078876) (lf 106115557187741) (lf 106115557187741)) (node (lf 105785658228184424664186958) (lf 98417297096740) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17114816699) (lf 1071934784022446094) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 990876586591420442) (lf 10134610055)) (node (lf 1368103) (lf 1026927929101942830) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 7379535393577343860780) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143297191) (lf 738665111585325064) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 46732801187861) (lf 3473719) (lf 90165859614756) (lf 46732801187861)) (node (lf 1433647) (lf 1135033563021803622) (lf 1433647) (lf 1433647)) (node (lf 1843407) (lf 8265096213702441074752) (lf 1843407) (lf 1843407)) (node (lf 16980484325) (lf 990868890009731084) (lf 16980484325) (lf 16980484325))) (node (node (lf 85232590957989897477251082) (lf 3514795) (lf 1062958370958917700) (lf 85232590957989897477251082)) (node (lf 12953526453) (lf 7379409283991684235292) (lf 12953526453) (lf 12953526453)) (node (lf 103971162662587912732344344) (lf 1112470480947937288) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8389566549) (lf 9445426598155821203470) (lf 8389566549) (lf 8389566549))) (node (node (lf 122608365592719) (lf 1135014318682636312) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100905971869) (lf 9150593952646429409308) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918371161129118) (lf 16577822828) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224768221) (lf 738671705165398036) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 110511187370117) (lf 3326223) (lf 557088) (lf 110511187370117)) (node (lf 57727112224777) (lf 900827140340645946) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166948361) (lf 9150485875051465343020) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500509225) (lf 891787498916200456) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117108257235077) (lf 3195205) (lf 130854501072956) (lf 117108257235077)) (node (lf 93091568025198314593337380) (lf 8412471985918548705304) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132995510293) (lf 8265096218100487585864) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114718443) (lf 122055186694156) (lf 17114718443) (lf 17114718443))) (node (node (lf 18143888236557) (lf 3309933) (lf 1071977664975962200) (lf 18143888236557)) (node (lf 11585104751532957909018) (lf 9150341751067296202780) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16846119067) (lf 1112516660705427468) (lf 16846119067) (lf 16846119067)) (node (lf 2023543) (lf 738668410120208398) (lf 2023543) (lf 2023543))) (node (node (lf 2214830105) (lf 1135014318951071772) (lf 2214830105) (lf 2214830105)) (node (lf 4228243487) (lf 9298023791147809767454) (lf 4228243487) (lf 4228243487)) (node (lf 12987084341976450695200) (lf 135804584968280) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872513900345131196) (lf 108861583835156) (lf 9445872513900345131196) (lf 9445872513900345131196)))))))
set_option maxRecDepth 524288 in
private def p38744 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ac297488b932e222a4adc99d12b54bc644e89a711f924ce4cf8932a5df085412c52ed88861aec25552eb8d7a1aec3a848af934e22ba458c8ef116149de3c79276a5d30aec00d80b8a5cf032407052e5804212aa971c21d05754b8602282cb01494b7e2218750a5bb1ae425552db842a094a96cc05701694b5e2f48596a5ab0ba4969c057234d4b460598011013d4b3e16591eca59b011410a92c290f723bc43d52cb803602d2964c2e9016925064d48940a58f25f4962d1c90b2d4b0e1658252a5830ba435c920ea57f1dcc3ff52bd819a201a95dc05701654ae635c82baa56f033495ac57b02e54ace3c7878b0bb14ac619b874d0cc54abe017862d04fe25d64ba844aa55b217c48248a39316228a955c21505751f863f087ed0ea14aa631590dea54f0b2410a8256a54b1b44951c97f128d4a8617c82f700494a7e8d486d0a53b021c042836d02994a6e1329186a53312dc018809b23521b3a4bfc95512fd17861b681508bbb178425085dc8e0f128c25485da8b931ef43c588410b92206237fc7070dfe12aa94bc1270a5948963c58411244920763c5881ca52b0dbc14f529385e603e41b18316a5233b540c690849243248424e47a58f121e928edc78923b5493e3c486a123c91ea63c487a8936f493c4db4979935225e28dec7892379489e9138300a51f0dc48de52838d464a0a946c40b108610ca945c19920950dee178815706f54a26178837aa50f0cc419681e0a50b26e44db52838f120dbc3d152818ada073c0ae527f867a10ca47fc9a911fd49f64848976a4f702f4847527982ba46ac43851db8d4e476a93bc4e90a5d49d643d88ef120d49ce1a081e0936b02f47ce48f991f223ec4da48d1933e2342938c0dd060123964dc88e4a4df06347eb52358d3648d2936c69324d538f60c68e3ca4d709bc33252699fca3adc0bf8fd6a4cf046c2728522a4cb079c180521f8f120dbc90f52638f16173440e833d0a6549863c4869f0f45497e3b886df0ff948e63c08351247149763c4836f0ed21a8c3d1523d8ee248f292dc69b04b5496608085aca4af1e043ac919d0f3624be927892ea4ab0fcc20e48d78eea0c62432c86511ad0c061778300a4a71e2c3d98818924f26bc493525180e6491209fd249027d493e4dc8998a48b0d6c3c09244917f263c45f524d8dc6200a925c8f5133b267c4ce524990c6268a18dc2f30635491e3d987fea48b0a243cd9243917e263c4d0524185e60d7c18b523f8dc61ffa91ec6df0ffd48ee1ad878105de1d6c11292398f360bfc0f3c8cf1335078e0f1833d03cd48de0c48ec2a46b1dc436f86430e8a1ff2919c775100148c643288f8a45f18543214895933e2252916c06f028125b64c7896c93231e243b783650f45219e43389910e6148ae46788929c4f03741158e26a45318543324c39865230e420e522791e6233e4d788cea44b1efc40e48d990ce236419448bd933e22f24b4c9b912d1488e13b87050ccd488644a899f11e9487e3b487a29fa706647e9521d8ef20c6244cc18d02fe3faa431c8631131486e17a878b0f7e1d4218ac2f306290c661798318a43344343e79106a42f1ebc1bcc2f106f148564dc892ea4271ecc40d52118d6a483e10a82b4a41b4824071520b961a152c5825209920622364c5888ca40f13a428a48078aea05ca189c2f30625200e4038735100548163c7812309d214b2901c7890ed64762900c789240146be3b988049e830fcc2128329187346bc478464d8f1230e2323c78d04e6187433144358c8e1cdc326415389f213f47a0414b82a60cc40a54431886a0cb4218520186de1db43d351ff819a05ca8fecc930a7e32628fdc7770c8547e6636882d194147de1b6829ea3eb03ec8f9c043013d47c61b4815092eb2414341885f90be25d28f7c2d923db011405051eb92f624064cb8900a3d30cec21745258f0e14928f3c043036e027a8f2c36b0f51478e2b191e191fe26a449c446b887e11aa8efc78923b70dbc3d44519a3b60cf440f45118a221ce428c51dd8e6a1d1c28751db8f1614b43a38818854309bc333429d853a0cbc15051d986de1e9a621d1d916822d2c29a8b4e987f040428a4c3b86e21ea261cc3710f4d30d66198c3f188614d461c4c33986630ec29c8c34986714fc2a58c32a3b3475c5a385391675475e29f854b1671475613b86150cc5474e3b587a0a3a3112c42dc90110b625ec36751cf887212bc314802f0895473625786290d9d472e43b91c9931625128e3c439095e18bc01d844aa38b1ad425551c38d5e12aa8e0c03b0872112c11a88b7920a255445b51bf8af612aa8dec7690f4946ee00a91b985a602828dbc36d053546d64d789929213269c48451b38036005404351b1865223348d7c9b911b145de23a9176a35b0a54043519b882e1ecc8cd487d934e21f28d5c9a7113946a64bf895510f1469e26680b4a34b128c27151a386420c9421051a18b121d7c3ec495d92be25728cfc3f105e20e4c1bc519d89ca14828cdc78b0ba220f440e40f781d603dc01251998f1a09bc1a3424b88221efc1c6423d847a092c012519786d205328cac3f503fa1092386c78b0e1a464e13b8668a32309bc331518f86960bbc11683a505fd4636091852c9a871e143c38d42995f0fc41f98caea3170194236518986960e4420f51878c1e195a3cac7810f292c5e1a58355162d) (ReplayFast.packedGroup 6 0x3240c2898ea72708743245391921a250a9c7c51d08b54e3643d8920a717419c3a886b309554e2633c8b7ea70f0ba415d5385922e25329c1c74b0a594d5e25e9356871715fc1c58176a7030d943d24113819e13d2086c113002604329bfc5730aea4c429bec57d0ea14c963fa87e320ce4c943a85343830a4d0a9bdc03d23714db6256936ca6f3134c05a537789fe038a9bac4fd08914dce239936ea6e31364964536f8c5a112a9b6c4ff08914dae1b0877b062d4da620887bf10414d9e30a8662a6cb13a42965363807a02829b0c8a309394d7e2b68921114e05729aec5670b254cee2b3933aa6b74d6422453578c5a11cc9ab5359921223f29abc44b0caa23f4484845ca6ab103498853538b824d464a8890e8d0b1a14114868090d324244345341a6824d2a9a7c05d052a020a974c03925d14d3627680d49027204c2ec534b819206240ae53498f860e329a3c347268b04940948024a68703240ae46c389fe00e425986c50d8616644a29280a6834bc4940533f8032021299ec8fd0ad6237a99dc5e70b2546fe26a91bea6730174012486190c2248299bc91f12854cc649f8592a5fb016404152e98d9e47ac94052c7911e2602961c8e711e54abe2b38920a53713e42245299833e00c404d528189fe113a93cc98d0de900368d5856b02ba003446f41618ad603240b052678caa117292bc45d24731bd48ebc98d1221467626c80b68cbb1974235518989fa113a8c3c4d300c602ca818c05d087e4cc261fc4d925d126e617a92fc935f01149614975887225d24d6c481255d26a60479298934f00c493c499f8eb648e24cbc53924ad265626b92c693271e1c933498f81264a024c5c785253522660c2889893071dec61f45198f1614624b9c55923ad25963c291868cb31e1432c465b8f0a196a32bc7850cad112621c8448889b10e4226444f8872113a223c439088d112e21c844a86ff0bc41bf437785e20dda290c7870a41257e3c3919c8f331e043cc479d8f021e723cbc7810f2d1e6e3c0879a8a471e1c29148118f062042406c7831019203e3c1880e86fb0bc41be4161812605820afc09302bd116621d845888bb10ec22e415d8126057217fc2ef05fd0c0e177830281570244055445b8876116a47dc3f12311026e047809a91df135c81848c191f6230244dc8fb1135221647d888490bb267c42e486191de2182453c8ef114d223e477888e90ff23bc43f49179352245a459c9a9116524d64af89349257257c49548a992be22a24b1c98f12c923164c788c49107263c4414915931e24524aac9af1325252e4d789ac927b26bc4b148e7935e239a463c9b9118d23b64aa88ec9277262c49e4923932e25ca48fc997127524364cb890c89cf269c27348df934e237a42cc9a710b124764d389829237269c4a54731932a1cc2273c92309cd127648e849c9233246c24e491792321272470c91f0939237e48b849c8653238419448dd91be0ca242ec8dd0651003e42e800e90c32184007485990b2003a99ac439090218a401791d1895e4742947c789251d493e428924ea4d71e34935526d8f1a49b294bc4f1252d484e3c59212a4c30dbc93052238f1a488a914c78d2451474e3c491d2a3cb1e248f251d98f1247628eac78d23a90a863c682a0a39f12048e7446d887e11b2233c43f08cd462e21f918a90331e2c40c4b1786ae2c5a410c78b1041206e3c5881a89eb110427a47a78f121e9a3d1c7890f451e863c487a0903f1e2c40f40d585f2035218bc2f3062d19963c68664a3271e348c946698f1a19a2330c78d0cc1463e3b2918ea3231e348c846638f1a198a333c78d0ccd11a621f84688c3f110c30f518d8f1e4632295c78f0a5514ce3c785328a5b1e3c29645318f1e14c2958c7432561497626692baa423211c92e5203859a484234fc69f2405350e3c08d428def1bdc2e18989931225464c58950a4f3023c0c280c924f2026a154c01f055205da435c8ff10d54cce26884aaa0cf15cc833533180824cbe10a8024931b25544c6532d90161bda02cc05900b60d1a995c6550d0121be01e809e811b23bc437408b8116004404651b58ee21ffa46dc7d50b2d09761948731236a236a12ac25d002a0952994c77110094b8e0e98346a0cf15c43a848e3865223ec471489f9352227a82cc6bb25c540c62bd81d920cd3b1e8188ed71d8e060c7855031a06205fc0cc9058a063424c0c6903090e726a44395327848e0a72992c441095545468a687cf22a14c8e2ba84aa84970bd41255321952a2a7c4158a9a928b25144c58902a63f15bc2d65067a5fe05ca793d0671e4e063c76850678316068c833531d8f7a207298dc2a709554c661738346a62f015c01f8082a5fb16bc2d687b90ee64bf21c6c2f5081e0e3298ac2b109554b4696881970302066c76752d1a5a2068c0c78ec2a5a33b7c0c59036a58f076496844998932125c24887d5258d30ee3c48c3aa62717dc2cb531185ea0e32987c2e90d720ad2986c5f719dd43063e887d5218114be3c784410a5d227644e80e3134e221a985c6bd0ea14c261659307842a0ae2982c78f0a5d4c0e39c87fea58f4b1c368499393261cc2980c17925ff006405952e985d21ae497448ad92be22b2457c89d115e084297ec50b25f74bb43a852f98bea164a97bc11f25394ade0ec92b6911326a444452f5823e47c2979c5d90f1e)) (q (ReplayFast.packedGroup 6 0x2c46a1f830295db536c57680db162132e633d92449623036465c4aed96222bb2999c43f266553ae17e8aea96232c4406f8b2084bb183c12e54e980c6134c23454e782464c12a72c33d065a0542972d2e502ed4ee600893b8a9c7132427154e183ce0c0aa6fc01f04b1506601f941901055376352829ca94f12fca5354db95da2e8406e8bb2a9b3013c42c54d78a3a11c467e54d5a02e18b481354d38ff61fe432154d183720432a67c5530eb21e62a66c5a30ee61ff2a65c5d1284f105c40f4f83a84e3dec7c186291f09509ea13862d0c5e3f22a13cfa90c563e9a62ad305284e14b207fc78106ba045c42e40ef81fe03bc0124b878a5a25ca1d8c3ab07620e7c6594b8398aa31745c18391170d317662a83950736315a62acb8518aa0e9c62e54bd968e3c0a632d4bd1df13166a658c7318b20e4463254cba99631741ce8c56a9970e5c1d48c54a993046c4cb54c79ffa061c82254c5823e07aa686c1011a19530e23f847922b91b5622a9172823b048408e80248d9b1b3424a86d4a9831c142354f2f8fe616ca778d275013534fe257844a9a57049c0124d1185ee087483349ad887226b2686c77b063134266958ef496970b1416190c6968f43f415f90d4965f3bc43178f2e965b104c20792b88a7b14f45968b47165e14fc5994b478a8e15046884b2d8a7a342459685591a1914f629e8d3f168e15545a54d3f8ab6155c69f453d8a7a150c2a28b4e9e83098c7a054bf80a212fc05553ff8eb64ffa698c051009a399a695c2c11dd5349e0238108988718a43158dbe92e7310c4b98d270a8214ec6984d279a56153469f49738aa625cc2a38d26a847011c086810b05e6508aa5eceff0a3a3beaa5dc18d0ad60572a5cc05108b952de254816f057504a6094811f010952d63dc8c2ca96705ec08454b1a392166aa57c4cd09c552b640585c2a957246c47e529f896e4a7c04d54a98a3a529e028845aa94b09bc14d416182c2039c1ce8598a9471f542cc534b8ad64d2aa50c6b50571527e27d933aa93b25142cc549b8912138aa4cc8a71291525e22489450b2552560bd91f2a9270b3c0515491828e523e1838108a91b05dc00f82b8a917013c22d5489805e11fc9ba5487819a52161c28176a90709943388286a903094c12b86971321476635391d8a8ff1d5c3ca547d8e0a09dc331547b80ea19fc2ad9244a8f30504300889b12c1148608c834f027a22444499215119e14843948300a8ef00949508271068d51d63da87b70955203e200880ea8e719b44b254718916017432e546f8f6620f43fe546d8eb61e6aa35c7b1251151a62029310a6f3018c9bc54678f5a203aa32c83b082a1c2490952498eb2154c09e92490f31518e414946187ee1082a2fc7350e721734296833d10395176381881ea8b70fd421054598dfe206aa2bc53912bd515639987410a29514e1ef9292a8a3152c3cc4d1581ba04f2616c165071930ae68a8c2d185619b46144d15a8a219ec33a8d14a8a3346c3388d16a89f20cc1ab879924961082a26c7b310394b5e2b392d6a89715bc26a84aaa85f10eca1754498caa511e341885f122151163dc82b8a887105c41054418362028a383c4a30e0e176420b881aa87f22fc46953f3a7e647fa45dc283117618c2a16c56f285922ee49e88baa87b12a42d6543b808606dc05254398aea05da409c4d5102550de24e91c90b2150d699d856727dd50ce16f80b6a86304d4071542fa4ce1ab4a07542d89ae176aa15c9790d9d50a62b58916a6bf03249af5427899e11aa8e8c43923a150962bd81e8a37f1ae48df540b8ef2502a9c3c6b9270d508e065834691c349e44705421a70a1702a0fc4f908e2500a45bc7b9262108ce45b8232a83b0094078825aa83700bc25684f908fe4be44a2844883bb077405954198032043aa0bc01b056950562bc86bd0955504e4bf88e0a82300ec317844ea81f243448c540d808606a404f540b849e0c52a01c4ad28061122a04c03d280f06c404f5405895a13fc9b69403928a4d72a00c7cf0bee166a9ffc3510f2d474631491d0a767032401c93b327ae221c24991ab02b94ff62578448a7f716bc2d687730f6a1d429fcc0c927814fde3df93f58822206a9f9c40f02ed4db601c936ca577135c0ec92baa7e324ec48753efa392127297bd2f701094fb62a4853508b54fae48688a0a5f313e497c53e990f6026a9f3c347028e4c5a9f2c12b0a614f8e2b49288a3c311248f0855ea7c31dc432253df8982237a9eec17f0ada072c2e0894d129e227c486815d0012116a9edc4f50ea14f661b18316a7af13f49d9920908914e5e9cb809aa7ab223c4a453d38a161ac29e8c215059a095a98cc2e526314f3e0ee81df068d4f362789304a6bb17ac9ae53cb835a4f260668176a78f15bc2d553c5848600929e1c32d03c94f060e5856d02b94efe02f8061068d499e25e9266a5c7075c971492992c624a29dec14700b14eee06380e2a773006c12c53b791b222e414453b389fa4eca9dac0c901c54ece09980e2a7631ab436753af8fea14342d853ad843a187a089c1130ea14eae1b18150a7530ad415c826b081a0bb232ec4d10cb94e9e2f48590a74b222c45053818ede4e029d1c51d2731342e32a8d0aa7430d9c14d539f847600929cec1090ef6042a9cdc36106294e6625e865508b14e5e93a844a8d631acc3588750a72b) (q (ReplayFast.packedGroup 6 0x70ab1cc4b1006a0634b1b91cb0135077602f81dcac6f15ac0c68596ac6b00640bc56338f1a1e3cb18c06308d9544ea8986e6ac5f58bc0d1819f1fc558be849819d1fd558b6274850eac57067427e9629813649d422452f1a6da4bc49a54fefa176067c7f75627897a522ab12c56d11bd588e3389510ac43013cafd561f85f20bd40bb561d824a047c693561b89ae07640595619842a584ab0bc7770a29585606681ab008e0c2c088537d8afe4df2b09c2b926aa0ad2a77c047061653bab08c7930ac548e632a9238ac1f4c142f1560d819a05e2b05c7790629582639a87450c91581e3c7812b068d58161f2816507d94e4e35a82b92a4a4e4a996c4c12659580e239844aabcb051498b551f823e0532294c1270a5108ce01d823291f320a447c4f4186a63d029a0c03926814f5e01c93d6a7bb12ec9ee52e989664ba2006c093001953ee25d951e98bb53ec0f143b187623172924c35d24914d5e01d9356a76705f49d946c389361b0aaeac4af2bc9549e25695d483cf0d440f354a9897e52a2a61c02f2a4d524624194c2a8a300fca4853738eb25142273c03b26e510f621e84e6a50300e4940499f85de267a1c0c2d1070154ce01f9532ab570d44ad55535808254d2acdc3f72b3552e625f94b8ab270ff4ac9549b898e526aa95c6712a5554be3ad952eaa2b0b24a8a5411895e5042a36c35128d951ae1fe946aa53312d494c498b8ce2262ab00c4af10b6112a920c3d12481549635a95249093212494753ad8d764eb2686c3631a19514e3ba9452abff048c93b52978f1e4a5a930c76b24c157f635a86e6a66715d499955fb88e6499aafcc5752b8710fcae155f7880e0bb2afac35f086557ce14a808aabe3159c2e055498bd252b2294c1230a525522af7c4f908e2545aaf6c7790c851a3630a868d232154f6023953c801f223400752bd835a4af2af5c575036616c2a02c19528090e0635a8381056d57a616d80a0a5ef015c92e92f725a526e626486051371579e2f7851d097617029a1d34309fa22844809516abcb13f4a0851ad808246b2af1c3710f49578647f8984abbf19544ba55dd8ad64be625692f8abb7131c23455d9933a23a294ec03d00ba131c94e55d7899e12aaaeac4f92675574e07680248b3f167c25555d18ace165aae7c4ab25bf110496f55cd836215d4266809f0146004c00b8177055612aa9fcc17d27f14ed60be93b4ab971db43d055c98876159c25d88deab8f174440e55c58d6a0ad2ae1c4c723894d260b79348846708cc22555c189d214aa9efc56727bd079ead581e727fd56fe0668170a71f12ec9c754638246053247cc7ad11f2518aadec7af0fb14b463b283008faf1d743eb4ec7a5a23b1aaddc77b02024f62adcc7570cf656de1ad87968faf1b243d783a10fad533e1ae94ce827701bc09d558d87fa5632adacfd5031a3acaad9c075051147663b691d8ab63098c14155af8ec20c0247cc8f90fad56b635191deab571d6c17f55a98eea0c52ad3c0f90299569607c81bcab471564a7ec75b29f956863b487a0ab3f1ebc944559d882a207aacdc8292b331eb44085597a702096a910d221027556564a5899aa89f1d54a2755938f622042832c1cd20c956463bd9206ab1f0d843bc8249063156363d885bb10211976243865cab0f1dbcac3558b8192039aac4c365062d561e1b287a6ab0b0d943b78314a4831dec0829240a0c7418c81a818d2159418e0bf819920c5560eac18f6b03963ee2ac1c1cf039242baac0c4b7013524664808918aaff10fc22094e6a5ef104c042808702524bdc0a3826b068d55f63b6864caaf730ec8ef808aaaf3476c61d8082aaef0f54218557580820c141488252aae706ecaad557183620292ab7c0850d4a020aab6c575290955ae3fc8750aacb15bc2649564aac715d40d99562aad30d1c98c83810565521e0d59486aacf0c141498252aacb18142ef5563870a05d2ab0c1af0145556e022955aaabf011416a80a0aabb129c387555b85aa0292aacc3670865555e2698063230e11a40e3851b0b8155561b18312aaa70174043555180a2499aaa7c4fb0abd553634c8434aa97129c0125549a73a143c08555478036191c2355239897a48e4a885545898e122402e846aaa871e4c681486990d201daaa0c00902b954fe1b08312aa7b0c2c129553b8592483aa9cc0630cb954de0d592b6aa6b0a341098252aa67032c0a2810eaa630b5c35a95148def02cc05a81c705be1bdaa97c351060554b617883fb11c554ae13286598c1e1962a94c385056d4b962bf838925c9549e23f929aaa4b0b34983430d84ae095410b830d0ea1548e16d80a2aa43015c97b925caa3f11e4027851d26a6116aa8ec56b0306057246dc19b0bd6159c25988daaa3700f4a8cc2cf0141545e25880350891545610a83850571544e25486d90b615446027845caa1f1814271550d842a0acaa85c449128a1642a84c9052a0f25fc36555058332506aa81c4e92a0304ac29654ff8d12475294ec489010a11a4091929c9a2b034c27a495f928624042234729857a0282284c56f2389140e28487290a050c861a78d148287046c4af413b82860c8409d54fd86a21e62a7dc01f01a22cb40f454dba9b643f2a7cc9a50f3553de25e845aa9eb007c00a810ea9e70a0ca78d2430f3553be10a825aa9db4bbc16e54db8836422a922c4e50a09) (ReplayFast.packedGroup 6 0x390abbad1fb0e961452bb9d42502ed5dc61ed810ea3fb47f4651576f80de2cd2bb6c5f32c215dae3c985f923c52f3e5bb8bcf0cea2f42aedc05d0912576abb4c341065e0532bb3c009271d5d96a3b8275068d5d76bae9374aec720a45d9426184420982a22d4452c254ebe2a9854d1939044e9d785b10fc6044abb0c03f2d06044417c83469a8314742f6880b1a8122ee25485b084c3098430888baaebf086415d575da6b252a2badc7d30b354c7e302931eaeb305fc8355757a17a063481d57558af6521aba9c7fb0dcd39463a0850e9c7b38f472854ad898a15b40e794acaa271feca8953bd807e021c9de808aaea30dc40a6574fa7021e943b58258ae9b103c0f4574b8322026a8ffc1ab23fd5d261a283330299554e2449552aadb06ccab6574789ee4f1aba2c199032238c2ba1c4cb09555d068de87a50eda16c2b77c2f32ddd5cfe2ba89b887731f4420d83b8ae7b0bd417b82baae771ab48e856d196ea01bc57754f382f64a7a9a1c56d268549d6b459668a2fb1f44368517186b653ca743c47f08e23a1a741ce8308fe11d48b851798c5e5b42740ce8108fe11d48b75177867619a2877c62f0c5243ba744d1771d2a11c4744517788fe45da742c4b1253249d49404e7f9cfe11f4239916e9cff45f423891789cbf397c742847d08e639fa742ce5f1d1e11c47424e5f890211fc23a91729cbb397c2388e5cae73130c46f53df89824f7ab9bc7cf0da15cd64c88258ae67240c44680e8ae634a3c64e572f893a47242cc543785be4cb29efc7cf0d5a12c404784390bd2159c9ef943712ee1114b93572d92fe5c9a99ed33d26d95cae2a9879aae531ab43e786caae4f1ab43655725860e0d1ab15c035096258aab91c6ad2e3d5c869c08258ad3718bcb4d91c6ae3f1f440ce929e99af20a44128cd6ae3b067404d571b8e7e190a99ac6ad26695c6628e95f0ae2f023c48288fd120e25fc46f887b0da6161c04d5715a6fa05e2b89c621089d122e24595529de300d425895ef03463bc2b88d35927f95c3e31786d2ae1b018c2344e839d1a11c47414e819d1611c474053138f9e4c4ab85c0350b5616bc27b817b2c513fa67f484f91fd55c262ba81b30b5d5c1e01f92f6ae0b58cc031843f007e4a8497b5659835a59626fcd6331bf14c2e15d905926154f1e30293c68097012c9c757038bde59eaae8c5eb2ba15c0631094eeadff0e1481b56fd835a4ada8c0d1810c5a43a2797c1b91e5d473635691ccabbf18a4aef5603896200d43149602abbf12c401a84732bbd528e27f856729455ac606596b0adf712ecb1256f980ae46b210bc443042e0092b7bc2c908595bd613b8666ade71dc432556f18d7a0ad2b77c35f068d08ce3168232a68315ac9a056ed89825892b73d4c30ad65b9a9bac03926e95bae09a818901c55ba6067850eadcf5b2447e56e58d5a2382a4cd6e129324d2ab71d2a30d995b6e8e3862f05825b6ab70c56b09fe06242c956df86120432b6ed12f222a195489956db8faa5a6a93cd27912a55b663ea818f0b2d18c64b18630adaf0fb415283e6adab09ac14d56d3880e10ba973c18102620bf497356d1895e112cb67d1eb0da55b36027938ead971ab49ef53c1913e4f02b64c6ad097a237ab63c6ad097a245aa61c4ad29855b1627e93b4ad8715aca0d56c1a6da4824b3256bf90aa10c2964c40b103d012e26c804b25915af60dd80a2ad770b3c12556b98a3a5a12b5bc043036a0b3c04e56b5a6da13fc0ca94b1a962240ab59d4071c7d42b627f84fd21595ac606681e4ad5f479c71246d18d5a1b42303c6070b554f260d493c8931725544b5898aad5b0854164830504b55aae26c878b0f1a0ba435c870ead53471c4a288daad4f159caf356a583b2461ab51c0932d45349e0a38d26ad4715b49c285c0ad0b04ccb4256a1819205f49eb569f87b60962b4ec00323565472b4dc90512fe1b329afc09326bd5a6620483d508595a5e3a58642a0f318bc3149078ad2b18bcb0056938752079ab48c62f2cd15a3e9218796ad1b0bcc17b8258ad1718bc31490d2964b083c1058b24ad1309141b083db06255a1e27c9402ad0b00e427e91e0a6df00ec9b75683807e0514065810aad030cec0f2567f85220a341a3567d835605dab3dc51d0b8159e608f83469a4f0c246935671842a59c2b3bc90924cd59d601280cb263159ce05a849f0946135c01282bb016205ae092816aace30b24a9e566f837216b2b36c2c9258159ae10a920f04a6095c35d95ecacd31ab4b00565580820a44b2a5667803e094aa77c2c929dd58ce2699632accb060c017813101924dda980c4d703b24c02b31d2970049597e2b5965eacc30114a03565f8306164ab2ec93f11b5595e10a9656a66357242b385eb032a13fc998565b836259662ba85b0acaf0e1416482b2acab0c241295653826222769fc817d01922272b28c97f0da517060e5856d0b814d86049856d26c24fe2ab0c2cf2ac14d760ca84ff26b950862b385eb284158960499624ac1b15ecb06564f8c7e1d42b26d2972061592e0d98174ac930ba49bc5647881210b2b22cb2d03c905ae207816b03c9590e0d781e4a7971fac83350378aea4f2a7edc05700824a827e9c05700c6123a44cc8991fa606440cf90369fa722647e98fdaa78b09449e2564185e60bdc12d563f8ba611b2b1ed193090e198ab1dc1c52c1a)))) (q (q (ReplayFast.packedGroup 6 0x472e25a91caadf710ecb7d56e1895a5b82b82c4892e09594e0159652ac7b09dcb1e5341895a4d029f9c0cd27e54c060c89300974b1d9c5d2576787fa5eea6c7c1971b1d5be601a9766a79b1234b7c5281895a4a0248bc12b122d049e09393cc8def130437b49b98ade26e2186d68d061950be25e942ea83b011ca0e53fb89524feac0cc7bb0955605ea65959d016d5b3623c96ccb02b551401e86932aa5604e2449706b0230724b4ec5f509f212b42b592f9292e5a7449f54ffa9fe4972c07c0cd27e6084ac06c4bb2955602e0e493b290d300b4434554f8bce553ac04d61b0381601e30490f8a4f34de416f84d300c611acaab864f24f15b2621d96c88c770a5424546358c6a18eac02c44b128a165ac01c2d30d6a0284255801526920ae2a22d4450dcd600626693710d720ba400d801d095602dc9a492b8afff11fc9d954ff838e4eca9f0c70529fd4c0e36f93e08f8304ac0bc40d1887e15d426384ab260605dc3e080d0a607131c032801901a614b423440d1898e019421f857509565ffc981846b0c3603442d684e927f50346263843f0c160342981c01900c64c0abffc06529d211a400c9303ae9a201a068c575238a4c0a032c06501a211a40958806a6074d9429693030b614e6e11d939a922f173c9b245858c521ab4257843912f223fc48b85852e4d4cfe009933ea60f0b2498357fd8f9e58e2bfdd38102115fe6aa891d7a3ae5fde32a86ad097a1bd2bfac5e726a55fce8fd87770e96143abf8c3d52fdf0efc15c57eb9f5e11cc7dd57e3afc65faab4fd69f04ad5fb6384841510355fae88384fb1ff95fa68c982770e9a0d1abf3c4711df15f961a68e50968f2d2c5a357e389fa13e480157e18c5a44f2befd7cf22195f76bed8f1109f63adabedc4fd09f23af28c0d68b23015f6620682b8afaf1d2c8c657d588260bb2be9c4132c0d33be412882b19dd5f46882912109fe4002bc0c0352f012cbe7798b2eaf035e0404d57cf85864322be6cef3221a18ac7774ef38c5218b4779535d895a4d729c1d4e900c613342359187234e04ac9c1947caf9715d40d685ac8e171c2c13b97aca95714742f395ef295657c21c4c57f07115f269c793512bcd575e2bd843f2bad59be302966eaf8f1ad435d8644af8b0a9405b550f8992543abe1c76d0f4d5f0605080152c255efe01e95e8ad27461ca5785cf29d114be302856f03ba4b4c38487010bb214bca255637896a58dab3ac1af2ab51876139861d0cc953e610a9674a6a7130c28e9353294d4cbe08b855b2a5a53e28e9c8332d25394617f943f050d2e961a780dd06051e8634787a10f521cdc197866297431a5c8e9498b8f0a183c4c5474fa1e20afc86442138a2203346938b9f0e9e47740208059174204040a283472cfe084c12c80250eee4b7a5d0c511019a2e7c3a791dd273a4b7c9974b9f8e6639423a7c74f0e76143a5c1c0c120f90ec65c183b1174a2e7c1c98ba0974b0e941cc8ba4af7b011c185825a8243047c09080b2a69b04940b180f326993fbe05a841301653ca67948fef1dc53ca6bde8f29032240b2bdec19503323b02bddc7b106f15ee6278812701a95ede3b687a4af6b018c269846aa9732424a5c57b38a2a16aa357c6af28955ec63168dbaae7b0af46cd570d8d6a5cf2b0fc2f705ea4e1aa50c07d00f200926d9c2d11b370bdc17a94a09b1f0bd498081a30316363c6d990371b35509619b833505ee0bd415982b90d720bb299cc6b505ee0bd416982b8846b00dc11a4ccf807a333a19cc33506720bd417c8171284a587a980c17b033e06146d98cbb1b35333e17b82f9087e4ce2662c43f05ee0be401f9338998315ec9804bb997720e745d24cbb8aea587a65ac2f505e632ec65a8ccf0722330265ac2f505e60e5c1d48cb499770bd41798cbb198a0e74677567d82160d8c088463b8c764e2ab31c06309a610fcb8695472cc50e2606683892cf95e6e0cd979aaf5f4d942d857ad8c36198abd5c1951e215ea6b9d91cd000259dc4bb5733ae661122bd3c80b166d5e06bc088748c0f15bc303578983964fe42b69788962b4f9458a52cb870a54a415984a325955e9625e851d2d9a202cb10c90f12a216faa23c4750c5a195413f94472c41003e064800eac1b0764b0657a3819a59f29f4d3e913015cde2599736af43473c9ac962090d311ec027827f10d2499a93ed26724fa1b3abcfc35b05055e760d0979b8faa166abccc6b12ea55e0e000938eae9700c4ba545c18b824fe28e5c19f2532472ca4f4957897a202c2f6851d0b89229e2f797828b8317044538956af2f003449f53a388ee4e8abcac51d2bce4d449cc5793947a08ac52457918e8e1ffabbcc62b2ef15e3e01b819305fa0382091c1230a6108d617e8234af1b5d9c75b80371ddd5d9e01980311fed16162c28446913f14740e585c10ada06044a6894f113e2434bb3815c930f26144c388ff121a112c00092669a7b138469e51838c5a460a0eec4d703b93c8e7918f1d08fa3c62791c47308e23c8abc5c73f0c915e2644f894d0b855e1e2609360af0b1474a1057838a3a5a8abc0c901089d22d644688b4aeff17bcb5c5759aaaa022aaf2c1992eb14f9eaf293e6a15b48741f24fe9a15a3fa2bbec11f03c953d632487790eee53d2bbdc5cf0a595de6161956aaeef1fccb84556b8d5a26a23f3c7e72ad538f671e819902fe) (q (ReplayFast.packedGroup 6 0x59ecbe4894d00124f02850c43f091d423e9549162913b227484f50798b9e4f9282ac74b0e8a1602806d079113a430a4afc4ad09f2257c2cd4f9d895e471c73e890309364b1273ec03b22f139d639a87450c95379e3a587370a1d379608f8d318ba207924dac43f13692ed62598d30913b227483d862d214126d626384aa913b18a431590708973397c8b194911cf9119694b802508ca04b429844998cfa117611590d285d7010c8dc4233801a39d422e912b08fe4442006c45d08de0bac89d908f001a1794a71400d88ba11bc119900d0d62010c6f28de710de4d8c97b817b057a3e74895800d228a1c74888847d22810036119900d0d62503482a81c908ba11bc175913b2a1e44d42b596b7220212cc3ea84990b2e251c49f897f001a1b343569147259e1c5c877911088bb444422e913504664034358908f136a05ec0d49055113a39d4895981109725a7244ec45d226a08cc80686b1136a06a482a856b02f6227484749b5846640348f986b0913b506c895445d88ba1ac68888f07113a0bac89d8233201a37946f384c9176a44d42b7860521b226d473a803f30264bdc02b92d308de12347f781dd0a5e1c8c3f193c70b5e5c2c285850d01f649dc15e86b1262e1764373967f2c125fb23f1c7e30db21fd4ae749b5936a3c1a5dacbb521b343647ce4bb5976a447c7838233201a37946f3981330612ed686c8f9d1e0e2ed488882eb227644acaf789032392423c06092f91cea15ac95d9054a1b349ec7834bb58332423a44ec4b122210bae895889d226a159c2da8233201a423c306911105d639d4a82941b292a3c1a175c2eb2936447a4dac0c1211d227644e908e80cb4af481b81ad00ca5d324cad4e52ef92276119900d132a379c6f28233201a22740608e752e0e26d244ec2eb223e122473a982708bb08ccc1042eb846640341758f07113a2ed4119900d05d63c1c847845d228e010c050940d2d6e41548808093304a34c62b396c92cb92ed6119900d05d63c1c8f39135095a44424cad1e71e0d22768f3913488bb08cc80682eb1e0e423c22e894d0976479ca06913520aa17acb3d912a88bb25041758f07046640348f391350e26423cb5b914511b64402175c4bb08a216d4119900d1bca379c84780c1017a39d47ce803f24ba4b4c97b80572222071c209846f091a5ac489593e5228214742f794ab27ba44d482a81ad03a61174a2882eb28ee5fa48a386551585117684780c11cea02f47ce80570466403401f8de7220210c40cb8bb513ea0824a3b814715e508ce888845d1cea08cc7ce80bf211d1bb6064818701c508ce119908e8dd7032401c8185241a545a119c89d08ba39d40988233226a00e4266912b09fa11fcae690552d8a5ffcb298889038e07ec89d8939016e157c302851b30391176119913501ae423c44e98372812415489593b3038e072422e45c388e252a225cc1c708bb49747ce423388ba08cc89d933b305e3c1c01e8567095a035c6f28de7211e4bdc94e935d0bd650147ce911f127e02440e684c308e64cc443e891b0b8652fc8a086ed0e2e451a22ec23322764cecc178f071cea159c27f84ad007210e4c15936d11fa240c8e4845d2dc260cca4b445d921221f42f294af09c63e7425c84cb098e024469888df228e447c22d845d0dd616e40554233913a035c4ca983726da240c8e4893b30722424847819509fe12b49b1929d057a447cc0f848d225645049eb92f9026617d40058009092e126c2b1845d0cea19b411992e921b20b648a2581f932a21bc9b195770992035cc1b936d12064724847819509fe12b42c1803909c644ac28885e502665a84669859b2e6641541d481af220126568478e7530565b0405f90551f3a2654c11981eb07312b406b88fd26da60dc73a9489225560de94e911f08e244aa99dc89d26760624c19c1a120aa5584880533b88de4db448191c909fe12b499d912ab05f025444e540385865e0244ecf070072423c0c8889d226a13fcc17913b28064d742b380bd08de44ac4a1941b1f3a11f409991cb1116240473a8057228203a494091ad045a4362c17c89d226a3c1c847982f225611c488f982f08de02f4b498f9cb05f02f40608f9d1cea497495d81c725e2415244ecf07211e60bc8478f07007260dc89d9839225660cc27e8133113a4152c1cc4b1017a3e7489585ef2d0a5ae428d911f091253a2c1bcf07211e60d489584b12d42415405e92bb1f3960d6237950eb0673c1cc198575211e26d423780d7099a4b4c92e95212256138c00b804109fa11f423884ab21b2450488f871d2a8a53a48a28689054e245c161862f191160ce7839831a11e60be0608e74b05b04cc9da56198d6a5862c15c47f225560a616781c0b04f0304783582585a64512c11c02f02f606c40d791352202423c25684ff05fa04c4b995821a3ce4032c0fd2cf21b160762ed85dd0af25fb2175c2eb25c5606e33d822b23a55f4e1318073051149961b095a8a44f09acbe9468b8d1e51f2213c2f306c20d1a211c68b26cd0c76213831d084532ce41f97ec99230d2c913946097f70ecc1d08cb297f31d6c93293fe97ef2fdc6488bf90b7a32825fbd81b17ee16dc5fd581b8b7216ec64b4cb787260eb41d28cb6af832d1c77a57bb85a65f02809c1990322404aa4cc4ad293133be4168ceeaf0312c4bc0572989665ca2bd4c4732f51) (ReplayFast.packedGroup 6 0x10e423f847d096200d473190fb2a1e1c7406890fc8a5f130c8798113009643dc8f390f108fe4a7473144c3822611c48784113a1e2130c7c581131cc6030477a804b21ee52542ed90f28227130c7c5804b21ee044c77a940923ce410ca7f8ffa8227130c7c5804b21ee13342e3950f09121234879852f21f643fc08989411212436487e45c78962130c7c590f91a1652ac2f790fd1ff62d2cb5c90f2898702fc73194fb009643dca0491e72086602c7fd404b80963e2c261846f0b8e122424690f121e643ec87a8b3511fa2424aa890ff0e32130c2e390f50bea43c427c84ad091a43ec237804b1f1644043c986fd1ff653ec26185c721ea43c4237804b1f1621bca06817b3022410a59ac4f9095a57bc22384e71dea18a4a7190c68dfb4dd409991e28b8f012ca608f8a8b0b12cca0044c380963e2ca6084c321f213242c290f300ba11a4aa2804b166a43f421f84e30c12171c88084ab0f9e1aac37e8723302a1a4c8d68ef52aa65f040cc8027253d2cd621f84c91f16138ca018e6300ba11a42e391c48b0b012c7c585851b8a500c7314585a1e243f426190f90992138c30491010f9e160c40184310bca43d4259804b1f1613e423896b51a0a336405e8ffb04123bd48fa8b3489872e0c731804b1f1607342f584c30b6a02442c190f524f243cc263805d09c611a430687190a361c7c39090ff2be243f487d90f1129a11f42c25279a1ea2e0c731804b1f1607342f58567012210ecaf393531b8a253423b90fd21f612cc38b96c721fd3716a8293e897074ff4025d315009649e477a9627262a012c93c8ef5033212d487c8dc51b864bdcb8390f1004e01047fd90c709fe4d748b1894321fa240438e844f0c5a43ea025d0f91706012c7315279a62a43e4c0090ff098217ac2b384cd267643cc21f918724f2600c35690fca6774c5487c90f12b9e4d8c0508e63008611d499d55cfa59e431c01d980121fe37146e182bd05a643f431786ad2c024ba423a8ffb2e0e398a36ec6dd1005538e8f790fca62b538c77a84cd262a573c87a56278182398aae7d0f1006a066425a84f90bea525c23784712d2643ca98ac5650ad6410cb0d81d91982007498a80b6a9c7160c9679801218e43fc87884ad0076573c15e82d321fa18bcb0994e3089d584e356885aab9f028c050801100866022ac1c6090e45544e2f987cf2c6d4b5e3e792d69a17012c38e93831a164fa2a7dc0bd1de9530605f8e62a1df018c26394c126f12e0e5c190ef21e52e0e2b385eb08de43d409b96cd0a3a2e0ca7d890f1dea072c49d90432a9e50347fd50ef88de121c87890f521f600bc06090ef280a3bd40bd91f31ff5541638e950526f63bd2a82d0fb21e201442399267121623fca8b960321fa250487b94e389f243d2a55cdc51b862e0c731804b2e0d5256ae691e7230e410c7fd81c7276643d29fec0bf1f1525064a08f8b017a41f24a0c4511b8a370c266871d25a643ec87a8d0b0caa15bc302907d0e3e488c3f19101278e17e43c995cb1a91176e8f38ffb1cc643d427e8475005e11444a090f90992543c302856f091e1c7438b872121fa43fc9fe88fd1212589c28d85d90bb6105c40d92130e8e1cd4bd949419cc611d401796cd1282242c87d88ff27fa1c7487e49419cc643d4b668913011a250423d804f005a09fc03b813720f9500e05f907ca7d31c4c87f53318962112a685d0f921e643d428e804b0e3a497496990fb27ca43c4911847d1a152d2e2588035087243e499890f701a243ec3148b4b10ea2404225847d21e94f062ba89b4969741f42588dc51b862d2c7fd9813017a3e2a5a5c489098e0174234974b2c9a2d2a068d07d21f21224263805d08d2146caa2864f1b8a370ca38872121fe440426086ad101617c4b5186f120862614068887302f6026c8d68b4aa66312c401a808f0872122483e93c1266243ec43894712d9643fa025c48900954f0601a819921de43d2998c1991b8a370c04d80bd16963e2c02092f6a1b323f4b0191c71dea250696790c6822713246e28dc321e6497495d81c720864ecc7fd89412d3a044c87b88fd23ce15bc77a96032a2e43f427b87e3278d25060bd817f10de3bd2089c91d23564aec82192d305be49740e384c921e65a7487b852f21fe12f4933865500121bd424d815c809743e4879848d0226242c0259330822743e424690fb21e643d4878894111fe044c77a886f02f6549c87b81b120fa410c26dc5ef21b1044e87a90f321f214746e28dc3091a43ec878846f096257bca8b960326ea43dc27b90fd1ff641f42f793dd20865f2c95e81ad0aea136c9f292ed0225012e87c848d21f643d4878846f27823bd4025890b11fe580c38990fca7831c6488085ed20fa21bc0bd90d920865024a0690f7267750147fd404ba1e243d42e18f8b08de012a998d0f521e643ec9d190fea4cb0914932426984d2009298bd19f258b4b0c20f52a98d325dd293dc7bb1031470e0dc9512a2f314742f6855ca2c718bca01400585fa00128a3c03503464e5a8a2c26b05d9450601a84b727d2473289dc4d9238541968c380b300be14c281ad583206a41947aa4237a44a105c0f181e9263a04940bb42318d6a0ada002c237000a08c289ac7c32c2544ae867912f04fe39aa88fc62f0c5645a2888d4a926b2471a44fc4bb113d43be23e9686a1b315b40e584770976))) (q (ReplayFast.packedGroup 6 0x433a251c069079e0eec1b182f3029a054407e80ed061e128a27acd370bf9128e0408433067e10242058407056e416425184a90d7a177c3a884f52aa6048a45dcb7d043209d415946fd8dfa2e0445d8c9e9703163c2c68c86908b01e45a5806906c605340a880fd01da020403d8855079e0f4404e830b08520eec1e988452dde2df610c954b057122ee2c58c8c908b21142468dda908b1e342308dd51a6e21143158dbc908b36040cc8db88e8b5f9c77d407986c63fec03c430d8aea15c406a407996fa01a41e883d300f218148c684ef2f5d01e65be836300f20cfc305843280f32df45bd806907a20f4c03c840b108a181498e85b080f301a41b18079061e053210dd09f0322406a03cc06907a60f445bd93ab11760f3c1dd836305e62e0403c831901fa086c20382b68437110c17996ef00b2086c01240798e8a110c3a5804100f20c325c0d0671bd92df603483d107a62dec2d94079808201e49cf4b7b86c604040a64b73861605325b8cf4f017a40ba5b4d089017a3e5a5adce0f1e0209fc7754b4b80d20f3c1e995fc92b7215421945fd97d22f342c48bda80d30d8c034833b08590ede0aa946a86f70fec1bd43118b76100cacc423b874656f20bac95b0bf901f64d1895d0c0501a6188866b2b0e0c440ba83b72b4a314481d80690cd60d8c14d91f700fa01e40408249047602c4231867913fa0092231c9f9004902c64f8802480d32e14188866b02ea0edcad2903b1afa102483e95bb2d7e16cc03490f716f22efc2308beb0162118c5b48b7117022d6c5a58b7696d319ec5f48b9b16ce2f345a5c58901523e4a231cbd117de2da42c48f9288c30e7c6aa8be6873f0e7c5bd866d16f90e7e33a867b17c901a60ba83b72b4a2e14add96bf0b660c443358c51207635f4204833f20fa355c5c1836328162dcc2318b9d00f6137405b806908c22d2c5d7839f0cea2eb45f683a117212e761b18779062e582c12195bb21b12e5624f955c88c748a421f84630bb52dce3bc83110cd605d41db95a520762dcc917871326cd0c461888b85909a10c25b5cbcb10622f422dec2450d260a6a188cb831aae41f46be8175076e16f4b5f8c5127562dbc18882dd16bb1c7c2184311ab760cfc11f90d900ba0c4411f95bb067e0bcc5ae82bb261612a427a4b5d8812539c09184ef0992177a2dec175076e569481d8d7d081241f46ab8b8317562e54b5f95bb0b7a1d8c2d98b9d16d616245f98b5d172e2e142dd8bdf21f62e4a5f9c6c9046244c25b5cbb117e62dac5ef90fb17dd2f7e2a5882b17bd2e56add90fb21fe2e545c58b97170a2e4c3d788252202171c4d591a121e543fe118950d2f812eae5d5804aa1f75434ac24bab82ea0edcad2903b20fa2e0c1b18bab2a1a582a5d7cbaf17de0e845c950f390aa2e325bad2852b250ede1db8b74a0d7490c834c35b04c60a1a5bacb7523ce43ca5f0c35b26e52ea6418882717e12dae5f08b6b0b762fca5cecba920d22f825bac363173a05425b9cb7516e52e760ba906b10dd2da65b480a9173943de87b867d271143de5f3867f16f543ce9709554a0d703e40e041759afa10245c1836320d612a4ad38174a0d70d8cad3906aa18f19ac3328c2a9aa315d42d54bdf8f2a26dcac94bbf9aa22efa5bccbdf17b619ec5bc506ba0fa2e0c6be84092b7e4aacaaa503bad7e05ec6be840920fa2e0cadd836316de56fc8638ec70b6650f495595a89a8f41ac87e819b031e40ea69bcd470b16163469b4d479a5a163c6a3506ba1fa42f40c0906aa1b30c4407680fd05e609b410b84a5094e55fc6f65033a1b240cc84d818120bd43668a6905703064242819c19b031e40ca863c17b23e62dba83ec363080e10b2628c36301da3142834c3a11719416e4158bf297c72f7c5f0882517c5410e0cb818b206540e625285ac9ff703b40a64f9d84c645c27c5c2632f3e0d6c3ac94f08b7b2e2c5d383a117a5050e2de81429e4f2cbc7894ef596ce02a45cd4bc5978a454487e4bc58fa61f448b54bbd97762f142c48bbc9cc7398c84a905b0306455a731ce632072063c85d4e63833606048344b7f88122dfa5a5c5dd169643e25bacb750ce619fc5be4b7596ea19d45e04ded89ea1f143a84dc58dbe190a6abc78b08165bba5fbc82b1062355a140c35b0502490c3cc4beb80f6118c034919d0ccd2dfe6e281e096e72f0c5bf867717d52dbe1b1814c876f03e48cb439f873e2dcc5c083a116dd0e7e2ee8f2717ee0edc1cf8c1e9aa32dd433d8bc2985731246154c51862e1ce406a42e38dde0b8a624cc490cde19f433c8c5098933124339867718953126624867f1aa135565f5867116fd354e6aa8d53104e35126e2d77302e12eae5f48bab07422e3a6d6c4a700460aea6bec363085935de2c7858d1565342e10c80612ce52f5e0cd82c10faa3e725c1c363080a10b25b1cb631ada35f40cd8d7696c72d8c6f681971b692d8e0cc81a31b592d2e5a58b6317ae16f45f14b638b7616e45ec4b4b96ca2d8c2db8b6c966b12cc25b8f10928318a480348c98faa068427f8bd290d73bfc16291388dfb2e345ca85891715176e9e2960a84db03f4ae9426984da09a22e3c8e52ecd14be1f9931685c70fe4171837911ce2322261c4712a4e4e449c74113805613ecb7540d184fe18b403b886b0899012e83e90f5009643dc089846f098643cc2978ef521e2) (q (ReplayFast.packedGroup 6 0x346b893390d621c540068d7105f235946ee92cf1b7600b46e389af2c010be617c8ddd1b8e18bc38dd2cf1b750be638e91ef05f2376238acde10e921cec19b833506560bd43568ddd0e3a1c7ca928d9b1b664ac46ec881b04661e8c14d8dbb0dc21b8c6e1842f1856138465a89a917ee354a006c6b10e9a1d2439d8337066a0cac17a800d0e2a371c25887430d9e377438e871f2a4a366c9588dd9103608cc3d1829b0c921b8c61584e10e36354a3a1cdc7006a12c419b833506561d0c179897b1302240443d844f013613dc0bd97612602364a4d7c47f1b9d003617a800d1bba1c746ec89a92a4a36ea4d4c62d1b8d0be6bd88dc6801b003417c8715279a2e2238acd650dfb03046d342f99bb218a46e3400d9b16003438a8d64801b1ac45d3800d0e424ac45ce400d8d6250945d3800d0e46371c6ee8b8f1bba12bc6f086ad05f2372c17b82f30d9e260443d86fd1b7626bc1648d711b8600d46c7809a8dfb377425786cf12f6240437e91c685f30be4c0a9031198a35c46dd8d931b8e18bc98089a8971f18843178b8f1b752eaea8d804a974f1ac419b833505da5c325c8c8c1134a56da006c32b066e003414d82f52a4a1ac4006832b066e0a7c5c88b9daa8a2e6e6ec8de11b8e3774bd48dca801b1ac45c8869b0e421c7400682951b16359405d92cf1ae1003619b832b053255140068dbb1bc235c46e38dcb1bba00d431796690dfb11c46e7400d9b760cdc195829926c600346e38ddd0c5e1bf25c8c69325612e3e020968c971336ec3178dc6970323cc18e471b8f26373a358c7131bba1c4c38d87171712376439d87190e9a2e3c6dd82c90c861ac46e38b8100952e2638b832b0e761c643d187130e361d3419b82f705ea087c14d864517124ae438287091bb230ac62484e10d62371c6e7969b0f261f1c6a94b8fac3e50925c4d68b188637ca38dc7130e352e063148b7296ff19cc56b471b8e321c6c38b874d0e7608cc6ec8ddd26c6371c32186290dfb1bf45b9c7490e760cd419582f505e60e3c3e8842f0ffe33cc661839119a11c6e6b2961f1b161c5605f8da68dfb0b3c02542b78bae105c095881d0e8e14ca07ec3ff022e236202dc05b275503b637e8efc80f357643cd4069833e38a202dc06906c62dcc03482b7085201e43bc83cf07760d8c17980fd01da006c02d805700b21cfc324871505da0aca07ec4430c921c6c32540ed86c601e490e80ed01fa1de4012861916fe021c34d864896ff12343244b67a09a061480242b786c601a45b980790ef201a41e783bb06c626c45b397c7056d2d9e03c8b670d3246cc1b189b100d20f3c1dd82b296df1f1496f4b6780f20d8c124869b08660cec14d4b4b9e463c4a4d9c57b2f450b8e3d682e29363101c21947d986b6153c33f879a8faf19fc9284745830606346b645558e8a3bda27ac7d71db25eac75b44a3913226c47678ebd02fa3b7a1e9cec91e22062475b409d9e0e1f3c781407996f601a41e883cf169615545b7830b01fa027403c8ef71e0618bc775407980d20f4c1e8807909ea2dbc07e83cf013a128c076855507760d8c17981510fb22dfcadf89b31db23b7476184f9179a303c0ab8ccc93672e044d98ec91d4a060c0e48b66936726cc27c8ecc97032f340f78c0e9367060c5e68b6709f2072475449b1936248dc75849b1832a060c75748bb83123b1203cc0690aaa01e41e783d101463bf23ebc7d72032064484d47d78332067c7f24603abca5d5a2aac363029a1554251860301fa4eac179836300d203b418587d910aa0eec1e88b7f2b7e17945a583cf0866101c45d80992fbe1f5c05e8f7705863e623ebc7d71dea41b4317908a9177025445d86b1211641fcbfe902e917702f40cc8f8d171613e47c847d990aa10cc19f92f68faf3d847b38f711eea3d3416197fc8c07155403c83630c061bf684280c11cd5180e2fe8057099a3fbc4ad45fda10a02f47c9455580d20f441e783d30bfa1bf445d84a30776155463d8ca51912318c6518c99171e20c43af854f040a08ec301895d1365155603483d1079e0f4c2fe86fd1176128c1dd838f06c60bcc2aa8c791712317c63b8c8118fe1ebc3b188310a961f644d889ab133a23943ca8be106f619b460b8bf518fa10248cc455580d20f441e783d30bfa1bf445d807907761f5c2aa844500f2441a5b5c07d28fd155637e8c87191a3184645855510621d74a3f899d171626c411d47d78cf22e4c6458c9d088a081484d45fd9176128c5a58069079e0f441dd83d306c60bcc2fe84f501322ef45c880990fae11145c08b9a8faf2f2c5e98ba717a215545b586790fae5654a3f4b819b924c1ca868b81254d2e6e5cd8099173a1114be790e2973b2f2c5e98bd10aaa1b248744b9b81320b0c886844517962f442aa9126972301a425183cf077600548d282b88bfb01e45a583630bfa03f45c890cf0082053a2fec079169617f45c8c2c3226117f603c8b4b00d20f3c1dd836305e6433c6ea85fd260e54345c0c6b9080e09ac98c82ec8e5f26844cd8963124e18cc39785009177128c3b7878900d20d8c17995870f4a10a40a681512dde0a3c9de44a380d20f3c1dd836309461e243b787a5085205345c096ef01da22ea5c1d0d52d1643225c0c36301fa01fc0a44b7d8c56442a422ceeb1eee02f483645fd8bfa44c2251c84509c2128a2fec2c3254e) (ReplayFast.packedGroup 6 0x1e643ce87250eaa19d46928d1f078e4f84665852f1961144e66d8357106e4dcc68381012b1e34643ab87990a7e49f468741fd9a46336c689883706ae49a40fe93731a0d07f66918d1319b620dc93494fd0a7e343c3c78513166e07f43ad835709d24814aff84cf24f230c493e80d701f60c045e388cf040e2e0293ec36d28c549e669193ff0cd61d6c17d8357155e0c8c33a8d191a3e1ddc30a800d27c21d446588579118a23d446882ff043e5f1c255526999b6344c4d292311a4607f441b820f0639144e0fe88372b4608344d29231063907f641b8357071e0e941d383a90722320c5e38d2519960a94a5a8cb1181a07f428989a5246247d2932c5a9235d144ead1937329fa2cdc683853f01f616a43b98512a4a34dccadc8d071a32093c686414f8a7e053c687808700ba57fa915c3ad2456349209ec0d7020a04f42a98d06a48b245c6875243adaa0ad291bc84f2b5948be3dc8ccaa4570e4c1d58ccb178e22de0b2840f116d48a629f94fca43b0f74932520f871e0f6c1ee8bc7196a34928fac3f308493926122953e83e730c459b808b00de07cc72447b58f6a1ffa289c51309d2343a462c3f3083d0c8e65f8d23064647d402543239a4632fcc0d8d25045619ec3ab835b071e0bfc46988cf117e23ccad88cb10646320c15283e119962f1c1f8820308390c8e691867b197e08ac1ad875705fe234c45f88cf11e62314bcf828b0646030416351f5b0363494115867b06b60e9c1c883a5178e332c64182a5196256c446089a52b72208c41b8d130b4e49328f1c35f079e10b2191c26319620c7c191841d07220e9466582a51905475e18f8323084a492cadc51a1ab62332c8cec2a5196146661328677050d45ae2b785ae834b567c0d288a911d5455e3c38329126a14928a8d81928b1069e0d28dbb034d45369df80b8a23f01d487950ff869e56ba87dc0df01b6272a6a2cd45169a151c69d50f793ca27ac11589f8a1b349a46dd90d91db143ce3b2822b1ca143660be8ec882eb05d43cc507d822e54b282cc5590f3540ee1af83cf085d3fee3c68277068d3d360ca819b1d693c9ea0a92fa9e231874332844300493c1e1f9826306a64eda77ac5f72eb53b3e8b5911f21c13b3604984af08725b9a761c04f026a01da757c247241d37b6be68f2696eb2da4771495996ea25626f0d07f1bbb02f47c64dd9afc243526cecca91b39374e2b5818f05825b8c2cb4dcf84d62f926e5c2d72f31371e23893749b87475c9d146678cce488c13c91a688cf1e3c3c684669b7706440c2902e9a9f1fec3f987228c6b0b4435a91c50c6a5d4a6a6cd4d1a9e20cc6784db981be0c026d7c53924891edea6687b58f6e1ed426f84aa9b4f0f9462c804a995332a4639882518e132a64168829195136766568c75106632aa6cdd771021518d62b884a10c69364e0da955a9b1f0d7c1b382589b17101c15d4d8986a22fe26bec7730a1d1f763ee87e925bd35c63f287f725bd35b62b387cf274d35960dd94929aaf086417295c49aab1dd418b4161819215ac27f936d11fa240c8d5888d239205826a9d475257d34de19d832d053d34ae2e995009a2f099c377896499731d5c65c4d0581f25552456c8ad11d533461e495fc982f159c60b4ccf8266158a089c0c9022533363569786998b50ac4c24cc3835a15d495e93f303d132d63d7837a994b09ac14c4c8d8d7a0e1c9834c81819e3202644cd892c6636ba640c04703720c2c28581108aef13242bb84aa98fb11f49ba4c7ba5a6497417381e488d73fbc0f2406780ce197c2354c7985a6571263bc4af0faa530c27c94b08c77010431d4c638faa5a6a630c11d0299317e356847724f931462589356989326349964c43806a06342b59496982f0244b9c4c0fad264e0a5fbc04729f12fd61a892c497e70d5c5f6c1f128b5050e3ac8539028624bc3cc4beb8402036c2a98833289e0c9492447a386d61e8a5f4c75909ca25525f3c413268d2f96209967897c31d841d482fe97bf1db4af14bdb974a48ac1904bbf841601c4a3c4bbd841a0fdc417813d10224a1444845058e4a1cb42824baf807e02125d6c119028104e603a8138974f0d5446a88cf10c623cc8d181388edf1dbcac44b9d8ede0d9418c4b9b8eae156c3cd412d825a34aa5c7c6a72b0d2c463b2822b16220a1a45bc3cd116d2e260dd952296e7004c0b946fd8bda1bf24d7c5a30a1d248635684c512411d369ac85c28dfb11e4bd243378ace5f2219ac80b2f110bde3e78d04801b003419b8dd91712377417b8dbb05860b046b8833500950bde19b8dd9001a0af417b82f30e9a095412d82950df91d3619b8dd9001a0af417b82f30d36094c02086fd808a359437e8d70866b003415e87490e760cd419582f505e61c8405181bb0ffa10cc1f2471b8896346468b8905104a541a19bc00d057a366c38d866b001a0af43a6873b066e0cac6ee82c31b7626bc14f80410c86590238dcb730e3635c25c4d73d00192dce00682bd1b36377400682bd0582012c6b895611b3a546cb5b80a31aca371c6c981bb0902374cb608da6935f1d3439d82f30c8609524d4c16703c91176338845c8e8700d4b9d47158bd657c2358c1cb101617c460942f992ee2474bfb400d8d621d3439d8715001a35c417c9363199e371c99c82cb059e37745cd8dbb0c96370c390862f16e608ca17cc6b10e2a))))) (q (q (q (ReplayFast.packedGroup 6 0x5e25c0c38505a2523244fc5ef113d2dee2d581050b5d2dae08696e902112c4619783172a69252e6dd926f203124ae256950a918f067c0cc8d908a0b12b4b5a426f8a0a09bc0cb819b03263af2462c4ad293a4a0245dce3508ea408a41cc0bb1f251ede1aa922108491ed60878d9b2b091cb6ac39201021d1cae0bb801f05751c9626c82e922991b9637188471005191625e92568c2b0db46e745bd8f661da441c87fe8a5f36ec45d8efc8a270d9c9464507842a0b24aba4505ac5e09bc75881a11dbd13ae3dc880487df1dac32143c3a41615342ac8c8a87573acc0ca8efc86ef1ddcbba432794c620cc5304323acaa007c69343219076484a137c26f20263d34785426fac5e3b5a128d68f05150936275850e82730d3c3b2822b0cfa0c0c58888d5064e218c09c423f8812101c05b423b8eb25caa106c3590eae19ec82c414184160502103c75510621e620fec761044a0bfca1f95b083e71a8c61d414f8a760464190414982565dea08ec3e10291041e691814f197e041c08e8cdb03fa0f241f08ccb1a4a0fc44198bf5242d053e083811d07b6012a083c11d020e348c66d814f1a4a081c65f88330eaa2f1c1ab823b0f2e1e641068b3717d6151c6838d0f122e30345f988f111ca32d466583c3047e0d840f9423f849a502c68c420d8cd61d541b1824d1a321de412786e1041a582c3228d0d13560f0c3a58d0711ca332c11f920f18190936adc866d1862347c13785bc847720cc3aa8bc706ae266c4d2894b24622fb4606824d166e047c5bd8d070b1e08ec66582a506ed093641989a52462080418e420d849e0d8c686960b1a0e0f0c2c7823b1995081e6918cdb029e34944198755178e04741ab82fb040e474c3cb8bf9043e26844d280d701b222fc9188b3717da30341268c3102960c8c0358d190dc210d43448d1f04ca0a22103cd23023a2f1c0a78d25001a336c419875506ae19ac1068c0d04a2346410388cf11e60eac6188247049a0fbc9938b3700d608045d343ef86da5b541bb43ab86ae19d468f93e106ef2314658420785fe087c103425185f6348c66d88330eaa041c1ab83230cda30c468f878d04de0944a7e899b119e0934180425190661d541ab824d0602233c4798251166e2fac2a392451a0d094608f836d068e0fbc20f424d81ae036459b824386da547a106c66b1a4604745e3814f1a4a0bec66d88330eaa0d5c5f988f511a20bfc180821f01b22cdc1038d19064619b46188d1f06da5292103c66b0dc210d20a7c107155e212c371814f0f6e341a0a7cd2319b6041c08e8bc7029e07f20f0c70126f1053e42586e3029e32fc3ad83571b72235449588cf13360f2c66588cd11ca0fc41bb81e106f20f2c6658157181a1cb40aa80df0eb60b3c16482070b0606343fe87390ee23464106823f8aa614e459b8d0f0b9e4632106c75b28da3bcc28342079b5e141468785530b9e04ac59b81e503c631eca7241fd823a012a0f0c7ab0f720de4665414f8dc6212c557877507ba1ed208ec10719b6348c1c7811d1a4a053c5e38395074e332c65f87b90eea212c91f414f9a46336c083811d1a4a0e3c0a4c5a71096493209ec6e5265104761c7835710660ebc1d48397178e32fc665811d166e052461883611c92091408283151a0e1cd4a678c2d13463034431813c82930e3c1ab81491a321de4127940b06360cc419681051a0e533c4cc89a5118e48c40a7413d822e07d409e414986ae56e44cc89a5118e48c40a48331065a053e8ce83f304c610940fa8c0d02ca078405382e0829356e44d29231134222fc33d838f06ae0a9465883f32b62109410f81f5062a303439a8c2c823b0bcc557836301f23414a058e49043e093411f8d1918620474adc867b0292268403588bf290641a468f8cb1081a3fea083cd2319b60d5c0fe8cbf020e268445f814f06c608346418207071e502c68c82431a4a0ebc1cb8bc7199603e4b448d051862087c33d95b12339090e1b1838f281634641ab9453243a56a45e38c31043e0e5433d91a0840f083464181fd197e053c1b18d2319b6344c41b824328a648741ee8bc7186256eca0582071a0e34642a5858b0cf62daa121c20d1906348c0fe8cbf020e266c4a58cdb1a2620dc69288570eaa44041e183db19962f1c2c695bc841b053c69181fd197e041c4d292311332239466d8d13106e08341288d2510ae44041218bc7078a332c1f8921684a30834a298bc70487081c18e420d875a0eac6929453178d053e0a78c311a26336c59b820d1a4615640fe8cbf020e269491889a310c620dc1ab8425064a48b20a7cd1319b62cdc1068d2303fa32fc08389a52462268c431883706c2053c1228c83063a0d5c1c783ad075648ac6928bc7181a1dd408b813d062d053e0fe8cbf06c2344c66d8b37041a348c2ac8107134a48c44d18863106e0d5c0a7838f2b52215c85b414f8842468c1f98141196201ac652410799b6344c41b8357155e4dcc683814f166e156410687990f3a1d5c3358d19048630c4ac78361049203d408382690535090e1ab87990eae34643aa8d250f3a19ac39587250ef60bcc3c086751a3e1e349f0861519624c0c1f98f41049e109408c8c8311e2343c47284e9233e48bc3a8414f99b60d5c689883726e6341c55783631a1a56ec0808513186256e49288d191906090c128811d029e56e468c838f06ae) (q (ReplayFast.packedGroup 6 0x7cc8c7c76b0d2e190a0f9c023002e00849c08a7904b20dbcbdb91db15762ab40f989df021e03742a890169967008c00b8cb32b2e008c00b9261290132ce2e386650886463c659925b8ed6192a8c7c4a70046561487bc3c5057132ce4f68ad9149e1d3c11984a7004629e43b283a5231e08b446990db12c60f9415a8387063e32cc56f860f0c663c2c33891db241d27b62e38665094e008c40187690ffa1ee44f1c3e10571171e3a78665046627bc92d89e313fa171c41a882f13fe28043b487b30ff9171e4f189fd0b8e4e044f545c793ee278c4fe925b0e9e27bc33280170882008417d834b21ee2704084932913fe200c3b4838f0a2e1ff4a3789f30f7228043b3927113da171c466532985f6278c4fe925b0e9e27bc3328233088611043e38829178a28041f3910d24361f3c3b6901901ba27ca87bc9e313fa496c33282330046005c61d88492bc627fc3b5910d0d461f3c12c90f721c1278e3a789ef0466007424f8833106e20b44ff89f7140251948cd80b913d2278c993c1f9262b02a47b1525b8e9e27bc11984a50886110400e849f00424c2c98a89fd106e20b44fb8a010f1651948cd87b3001a02e44f4817313c61f9c96f824b0eea27b44f5839124b54c563a789ef26161994119844308821e2498a89f7105e280498bc00d0fce16f298ac74f13de4c2c42489c10b4627cc010801702161294220843f2e824e0419889eb260a03744fa853b202d4c2e11984a5002e110401089ff0b6220cc4fe8bdf27021db497dc1090a294b266ca87e6a4b702a47cf4d278046005c3b88d268783129c01183c0a13f005c04f49e7a0fe41140be8ffc8e9f344c3a78665221a427c11984a5002e0074010843125f626c41b4835f13ce55dc1de83d702ee042486c89ff13fa4afc41287cf14021c24964956f0c0a03b24f3d2fb13620d7c1b4836706660c7c332909f0e9e10c400682330046005c92d9567149a279c5278831104a291c52897ed2607138473a86a893cf110c00b844100420f643f389e7021213d297dc43125f60ef46d6474f86d626c425380230e9e10ca980c0731cc9496e2538023002e292c98383bb24b6094a97dc4a700460ad2962c70905754afe4ff89fd106227da84fc431094e008cbf8909f23ca10c411984a500425214885904520fe05fc4fe87932209427e2188cdb1ded41862e892249be7129c01182b89b5f086c7894a4bafbe3bda4a5c443087e292a1e9ca37155a2b6424c8a788713252c1e9421ba13e37cc6fa821b02fe06648309169071236bc28692dea5734ae495f8ad3104a2b4295fc82b10622b9a95ccae315ca209c56751938ee6145a382ca0b056e2a4a18fc443087e1c148c9428b82ae415a142c28b063e0a12958d793044a08a453952ab8d321a5c724527fa4fe2b9c4178ad0a4ff20d44148ad2a4fb20d441b8ae2a29b4534571883715a149e61ee83c7057149be29c8abea4d30374807525786ba2e6a4d7c773135d4946572882915c5199638e8664a427105c909524584664534419882929962b92917c233153a2a6c4128831153e532c54a522da1e2488620d907e87830f041eb82b8a41710146d646658cca442a8f4c831152945364198835159d35c64ee8833139d1d3e20282ba8ccb110c21f866b229a482c91086e30dbe1d3c91786650cf619e4554926b14511d3e2218023002e10fc56e8ad7149a49ac51a825704524322332d2210dbe1b8c006914d0cd6129c2218023002e127c21f922f0cf619943c587b3264a35c4919825b0e9e292e38186608e9f005c3a78a4a8ccb00341199245105a20ac91f922d088610fc3c686651ae20cbc8f45245888610fc570926b147148fe221843f153249ac513522f8dbe00341198443087e2b543c686610cca1c0c6b8832f06762b6c217882d152d4886905914d0cd6110c21f9221245e1c4c330522f84662b7456f867f10622aa4916c4e115994886905914d0cd608cc9108add1dae2b7c519882506ce4a345705221888610fc9108660a457110c21f8ad524d628c2910c443087e49ac3818a35146e209451c520b8cd6110c21f920b0cca0cbc3d4520f946e20a451c520ba29a19ac4c88a75002e008461d95cb13b6043c55b80dd1ff948162e6852aa4031e2c8e9c7b325bd468e54d866d152d2f861a58be09e172b643378aac96ff3c2c5bf8aa69e1719bc78551a1954219bc55a519f81ba3fda8cec6750cee2aaa8a6c7131ff51d3e050874f1ded408e5558aad104a2aba809c32714a93fee21f910f0caa440a7a6cef3146d3d062218023002e52043b586489e1719b45554ed79dae2b7a779ca27106628d276bcadd10662a62724ca8f155620cc5564dcf94e220bc53d4daf888611043f395ea974f12945d345e3894a127cabf85e29b3719ac8504d919202139a693c77504b1344e00b80a12aee027a1d0c5a501f614421c9c3a107260e5c52743a194820e8454e4d0d9a0e29041cc8a689a0f0e4c1c88a3c99b7005c05083d5013d332e3bd8514997f16d42994cb1893e329685084e282c3061c0b04c7b95662fe455c4161895a00e40b04c2d802e0074abc4bf9888210fc2ac853f13a6539c5584bf58ee2190a5f9c4b12e152fb627c89f2874727bc53e83a3153904fe08c835d0a8e04fc3cc4beb866249fa5dcd3f10abd2ec65dc839107522ec25e3c7392f212e9e01081730792) (ReplayFast.packedGroup 6 0x160c2e3874f0466110c220843f152e00341f78a9d0b4e16a454a8a910ec6114c513926d24222a6454d91a31056152c54f878b0fce1c14534946d13361cbc493850305fa452a229c74f152e0fbc54e8665221a003411181590b8e110c220845307c2115c3f392b11b81114e3a785c702b20fbc54e85a915221d8c2d38a950446160c3828a69045626fc54d854b0cf6114a4dfc2230e9e0fbc54e85c702b2169c54a870514d208ac33284a70046127c3b487ff0f720aec18f8a990ce2434c3e5c6a109c51c163a7866504661dd4ac287ff15361ecc4158a9e87df1994886822302b2171c3a78233087e1d743e887c90d9229043e58a9b0f0220944188a9f152a169454889bf144e27b433d835b14aa098c1f790db1bd218941158a691a0a273cb958999133603f45f48704937f171c253802321e20f24494c2bb0f4a218620a870922891f2e3a78665221a08cc3e882230b8e1f2cad68a268f970fbc86d9585045629a21f7d10d24c64322111c5c70046088c00b83ef2d3e0e3c3a78a970cca443422b8a690eca1b0454d90e323bd115e1ef83db153a1b2452043ef8e9e088c54b821f02b2160c2e3866504660fbc54e875d221a1f443648a4108ae2a6c4188a950b4a2a443608245144e19ec8a787cb15321a44547854f0e5e1f623e5c64f09c21aa2360ca97043e110c0118017087e29a412c95ab24da234c54c89630cda1526307863288af0fbc1118159094a008c00b84570b561db49c0928304b1115e119874f07de2a74332910d0fa2088c0ac85c7002e00842d28a9108ae264461d8a69139e043c93444578046005c351972087df088c0ac85830b8e1d3c2d385a9152a2a443a78a97043e008c00b83ef08ae2a6c90f973488af1d8c3a78665046620ac2a58a9f0f66252c3ff8a990eea19b453484538e5e51b21f7c74f152e1d8c10f8665046619ac1f78a9b1056152c54f872f0f6651b43ff877514d10fbe3358a970ec6087c011801724221a3c350825915322a3c3b7860f0a92035c31989290a05088e0ac85c70e9e1994119844304460fbc2d387710ffe2a5432187b3153e20ac34b8a9a87df1d3c54e86650466110c220843f221a1f443e591491bd60fbc335863f25561a6c34b8689144e2a6c54c882510620d6c1328455153e2a54549921b0b9a0adc8c6933b14f90fbe54e910d0fa2110c8a786430ed62a6c117c7932295088e10f81590b8e1d3c3328233094a110c1c7822307c20f6c1238a9d14d2289c3b0834d05fe233c4cd822f0c8647ec3b58a910b56138454d87d9151d08be54e92ab21c62a6c41887d9152a169454842238b8e1d3c2538223045e0f14983422f953a08cc2538023002e094c9308a9b104a2a7c80d8eae8447129c0f9c3cd260d05662e381f3094e1d3c0ac92211539056e01189e282b31d3c332823307de056421a8a971d9e1f3c8864159846619941f790e1178a1d3c0ac925b152e1a8c513822b045245a20acc2330cca0fbc870915b178a1d3c4df8443086e10fc54d8825221a2a7c3e7915f24da1a9434d8a99151e2a5c22a845308ae1b2436086c71526290415b83db07922e9c5058a6914fa417c117822302b2056c430515f8e9e08cc54d8831152a209454f86650f8e44347799263152e4aac344915f1531498e364822b22d329041ed8a68a2bf11bc3a78665088210fc32784550d522a4c73a926287df08cc332915b178a1f1c3a784430046005c220843f07de2a6c3c088250eaa20c48868a9f152a1f3c8af866b22d25a7c77992ab0c7e1a241ad921b153229f413284551526173415b918d2677282c99789cea2d31a9414a8a8f1cf611e48b0515f846619943a7910d0f9e2a6c4188a95104a2a7c8b4894b153219cc2708a8e87df08cc3328bc50886438c1f782330cca2f1401180172b5a5a7a871c023002e1a5c351969e83e748640f950e1a1c61f3c870515b887e457c3e7915aa673110421f9204a4fb110421f8a7114f629d45358455240a29ba90cc2330cca48620f9c4a703e6171c910c665100632ce1f08023079a0ae20f9c1f30b8e1d3c332823324fa2b8c8868cb326064ce415e821f0046005c910922d07b60f2416a969f14f22a2c59a86212b560fc436688cd12fa23948e491071dee165cb1b93e2a673087c5718357088610fc122824724da29e456c8ed70eb619b4307863312ce219491082fea60708cc571882d15ce129c011901b0569467e2218225045229e456c901d8ef2192a80dc4a700465fb43df82b8996708cc571882d15ce49f4568801d093e1a9c65984150e1209aca65901581660bb2659c23315c620b4573927d15a20c9c3d293271436174430646a784662b8c4168ae724fa2b4433286a713be1e944f68327264e286c20b811f0ba207a24f6c31f0e125fb498187228f4b007424f80b3016a1c24a6546a7825e28dc00b801d010601bc73241f38b8e27b465981f30d4e0f6cac246a783e629e499c836f0d4e1e923dac0dd08aa4052353c66524b62b6400b80210eda2aec34a89df233e1ed406e901d0c56406c35390170aa22ab234ac76d15760dbc220843f0f52539c8ed8695158e2ab456f853708aa456299cca790cca496c56c8441087e28dc115933906e22f7c55d87a929ce437c56385370d422ab299cc441233e4ca63b6850ea33f277c00b802115761ed48cf525b8886496a0f9c6650886))) (q (ReplayFast.packedGroup 6 0x3b2249ed0571e1205fc848492782b205ec3a78233002e008421f8927022204243b995ff125a168c49e83ef12cf1e2c3d98963801a4b7a49eca93152a14fc4158def1be2474c54f492d82b205ec00b8021022224a63b984410a1d249e0ac874f0cca11043b28a6906a21d6c1cd8803071e249c4cd88cf1b72464c548492786a251b42888a91047614e44e7957f15250e6e119874f02b200340bd801707362a7c4158a950b462a4406f8705201e3f940cb809f1d6d0e6e3d9878b02f61294221844100421f9c96f8773152216b406f919b201e05cc1cd824b14f91d961198441105a1d943b985148ecb1d940ac817b002e0c9c332880302b205ec492c4a5004252123dac17b002e0c9a3b2c15902f608cc25285ad0eca1ed4807841b1fc91ed60bd84a500421d248cd817304961ed41458a6701be2a02145c39505151ed650380df141d1d9622184410e0a1d243c5800d0fcd1d2655e80df14f51c1622184411b2e4b222e3c15902f61d3c1198443002e11040108a9b0506171c2d18ab90cfa29dc08883a701be365c6ca87048cfb08cc3a78a9b0cca1b1c33e47058fce403a0c2c77505e605ec221844106c64f6418c87e72ab6368c6cb81851af11b1e3ba87b9078e1ffa33ed22d0c67129c01185488b8f11046be86651006056425380230a061ee421b854987ba0ae221bc17b002e008408884368a072ae4332880302b205ec011801700421ff492f877515ae29dc08880df086e0f2c12d8a4d08a708b47fb443782f6129400b802102ee0c9e04f8388850705ec252801700420fbc567878b0f66003496f87730eea16b40888ab914ee162c111c0df203105663a786650466110c22085c702b2088c141867d08a60c9c28185a707de1e2c21b45038cd6087c0118017229a44342d285031e9a09641a992ab0d123b5c132854910662aec3ac854f22e1152653b8ab915c61d7c3e880731ca1140e3358443087e1a6c352926d1c923b5c2818967127a21944cd854914ee2f84571454990662aec53c854f28d9140e281883315762b6430787590c65140e56b8ae30eba1522193c4530cfa0a0c10f82230e9e199411984a70886140c32187350ee245343638a7715c649441a58be112965fb44698ed7064e22fc3828eaf1e991c16ad884e123391b1e33282330cfa1d3c28184430c861dc48868223229a1cd43a991fb0c420a0c10f843f106620b49818abb15ce0af4123894b2fda1b347a687a51dae0c9c4bb86751f3a24248ae8fa70a9e14e4a53450388a619f4141822302b2171c3a782330886008c00b843f04b249ac36388330a063b5c3828ad88a0720dc221843f24d6169c2818acd0e0b19b488546c788a60a0c011801704b6088c2e382330d8e0f8491646c7888610fc141801708a6008c12c926b0cfa2b7456b860f14ee1d9410f8223046645345718be111a613844b18b7f0c651a9e22195ec8cfb0a0c3328023002e56b4b9086258886463a308c2330b4e0f7c31242838506114e2e3861108a518963ba924707dd1846253802307b643da229c233245a088a141c22302b2171c3a786650466110c22084530c420a0c308914d221a16943be867d15c629dc92887d124361e9435390db045618947a646a783761894779822b20e23bbc05e8f7a8c4b129c01186248cfb0a0c22986210c22171c0ac8233044645342d2877d094e110c0118441106620b4573921b12521a9a312c8610575184611982230506171c0ac85a707de1e2c2218441086f00343f3922c87df0fbc569882d159d0fbe41b882f15c90a0e11181590b8e199411982830b4e1da41f784370b7a4a0c280ca2f105e28e221bc78902b2110c22087e7065646f21f7c2830ed2171c0ac85a708a61884111866504660fbc3a48dbf0ffe0f8495843ef8ed21e2422184410fce4b7c2de87b91b9e08ac86d8391150a20bc546428388a6188411183ef14f20d2c3b28437155a56b451b83d3045619f43478adf04ca183c319896711820a0a21bc43723b628da21bc159045610dc35090d2886f129433595cb09c216aa1f7c453044605642e386650466129441a8501221a1b2436387d107de16ac53884370cd6572a1f7c2330cca44343e884530d8e1b2413d8223105205642e38017003a13841f78a6b155e08ac21b87a5010e3dec72d866b017e22721f7c27b002e00741f744378eba10dc21f822b21ba436c5f081b9036606ec4698ff7207e5e347778963117e024c064809b0c660a14438861129b11406229875d044608cc41a81590b06171c332910d0f9256b45118a2f241e0bbc2d284e1267228ac5148a2d0a6e1e1c2728501124a24b443388650c4a2f82229c22302b2171c3a786650466110c00b8021087e115c229870524b62b645398a31106a20a45658adb24da1a8c2d284e126722b5461d8ab5154e2b044ec810f0f691c167a6870515b220cc56b47058d3610d222bc4430b4e115cb798503959620dc56b4457888611043c4925b159620bc98b8ada88a7088c0ac85c70466114c56c883510522b2c56d85a5267213845538ac1156a09ec00b801d08de14dc03980871cf1114e13d874f0cca08cc00b801d086a4aacaa683ef810e4c02111c74f0cca08cc221822307de192c73a843524b61dc43bc87770cd64aac54d8a9d14d22a442a788250d360d44a368a9f144e2684bf688bf2fa629521f7c22302b2) (q (ReplayFast.packedGroup 6 0x278c99c84e12bc630ec10d876b2b5a5d3c347858f03122ac455a8a6d154228ac55b822b08aa4102111ca7101be2aca10dc18502b210fc27095e318761d4c3b595ad0cd61a3c10d84fd01be49f48b7421b887e2ad45368aa114562adc1a58e81045609940358e5083d720cc53b80df0a222ae20c2d0fb14da03644e94159846619940ac817b030a086c0f58223050608bc886832715ce1f3c80c832b8a221d22193c665030a08cc14183270c4a05640f5882907ee29e456c834b074e0cac4ef820101b24b441cac8cf11e61072195c665030a08cc10d8283064e189456c81eb14f2088c0ac8023002e0dc45ef95e315761a54ba780df241e08ac7fb432782b205ec0c28283044608bc0f5874f0cca08cc54e8a69221a1f3c80c80d901be273c5ef8a90851749fc54f8a9d104e2a52141c283030a1da4111878902b205ec2528443002e11040109741013e0cac96f87e70f7205dc1458dbb1e12061c764428ba01e3f5c0c58eb6850706143b4822302b205ec33284a7002e127c40187fd25ca0c9a111c1eb030a05640bd80170042088a10dc1eb030a05640bd80170042086c111c11117be042210dc74f0506086c5348a9d030a05640bd86650466110c220822f178a0f9c90d876d1522163c1114283830a05640bd8665094a1da43d992010ffa0cacba0421b830a05640bd84a504362f7c2d8921902b205ec00b81eb0042061410d8bdf022212942d88a791576037c80c858b15a2278c3da421b843605640bd818503d6005c0108109243208be25284410b621db428a421b82b205ec0f58017004204244ef8a79040203647f241eba70206160ac817b0e9e199411984a5004206142088177045e0e6c10d8a8905e20fc41ca8283229a2b8c886894b0a061f3c76b87850516171c06b87a5040606940ab8a19082e532c2e894c503d61c246b8811520260d541c4c26718710a2e8a68a89072a00840bd84a502ee10fc1f3828b2292452c83c85d1158a147487c428387360564208821b15120e54117802102f612940bb82330506114c8cd8a1902ae368490084f50eea10da10dc39b045e086c1c4876505e61dd4900421b873608cc419822f030a1d3c8a6894b1dae086c339851f89c2392210dc39b02b210445458395030a140c789821b229d0e6e117802102b205ec252841102ee06143a786650466110c21f8a9b14fa1e04178839b153a0e8c886894b0eaa1f243e788311dae2a546658a0b245e105c15b85d10dd21c24549881d20261cd41338643152e468c307896522ba45b44b5851f12a90e6e3a78a9b045e061400692010ee21dd454b89270cf619b491f4389845e05640bd8233002e00842a4892702221e4c3b98def240108be010815902f6129420881770e9e08cc1178a9b153e209454e85030c660e6c496838887371d3c117863314d22a6c1198a9f104a2a741f7815902f6005c01085a302220e6a319c2330e9e08bc2818a9b153e209454e85491279140e3978158845f08cc0ac8411030a26fc281882d151a0e5400686330cfa08bc8a7467d888611043f394d30f1a37d456d866d15c118ce319892d0ec918ce010815902f6129420881770e5e15241c44503846626fc3a783ef02b210445448395001a114c27a8633086f11046be843689eb05640bd8443002e1104010867d0b461f9c53b81111572037c6cb445382b205ec33280170042200c33e85a314ee044455c80df201d10460ac817b0e9e19941198017004210441f78453137e1ee436394cd02221d9455c8a7701be0e9c2818705201d114e119874f08220fbc0ac817b0cca005c0108a9b153e209454e87b90d8e5334534811115221d6c1cd80df1006497c1c783cb0d822a5c2298a4087df0fbc99044118e9e08cc22184412436104427a914d153647a454e44f582b205ec33284a5002e00843638773022216b440183cb014a13d2208c4410886486c3df815902f6199400b802113c6092c20883c7299a1fe41e58111014a0e22208c15902f6278c12584a700461efc0c2874f0cca08cc4a597ed1dae54ec15a84e1086a5aec5bf8dae830b1d3c119818513da2a6c54e8825153e10440ac817b0e9e27b41198185153a2a6c4188a95104a2a7c4f18665221a1f3c3e487d1094e008c6658a0b258a48ba665ca7d02f61294220815706f6415c82f88eb07ce16c445481a703da260c4e749ed82b205ec00b809f046606144df89ed082310443df8717103527b64f6818502b205ec3a783e7199527b60ac817b046606148a689bf13c619942e38ba719960c2c1838d05299635e44f6841504d60bb492e82989af326fc2e38ba71b59341625380232589332e0ac817b046606148a689bf13c60a2c38b94ca8517332c4198a8905162862665ca8b0516286a5d3c4430882092c187921a93c71294010817720c205ca4dfd251106620b457345c782f61294220838907bb332c2d841858cd605640bd86650466129401085c7124e0bcc3ba86c702ee48042a483dd105a0fbc3978389030a168c4f08abd0aa6036c80b472f82f6427a1eec2f30eea48040ac817b0e9e19941198017153e20ac54a893d014a48741ee8a2710060c6c9ec835b0b06168c10f824f139e2a4454b855304761d64397493d804205640bd84a50cca1b1c0bb90d88a9319943638159004205ec2528177094e008c2a4817b23e624f48218ed90302) (ReplayFast.packedGroup 6 0x99433886a1154a0cac5ef89d700ea43cc53883af86ca041418b90e3063109760fa8101029e05641d7838909c20c7c1f99339082a1c24bf694cb103e1cd43d587bf0b6a578c941825d045e0fd41f38a2b156e274c5588a8106a6099408c854507b90f9e2228a3115aa27645608a8706a6099408c853b07bb1154178915684bb28a45508aa713a22a8c53f8aa906a609943af81190f0e139417883f104b907d6080814f02b207d41ee83af08220f9c270838907e50f9e0ac933920c2532c0c287350f56578c27083890dd20f9c5148aa1154e2a8c53f87030ebe1394178898b15510f9e381841d088a297c5188ad513b22b0454387850cee0f9a20eca5914562adc4e991a115622a043c283e780ea04641f3441182b249848ed83f3030a1cd494143f3955e2b6c2228abc87bb08cc41a843f24fe297415b8abf2b5a08cc93f8a2f072a0d4c131866b0d1e1a5c3508acd15962a94195845517be19644eb896f118256ca0fac101029e08cc41a81f524fe297450995ad145e0fcc1cac3dd15960e261c4839487e708cc93f8443088219ac34786a1159a2a943c2832b17be1db44eb921b022e01d454283e785e23c1a1eec621145e008c00b899112960964538845d15990ebe220876d04464c2c2874395a4c21a5c7a041f58202053c27081f487131b8431242238882169499441f5803a127c05c8159002e088c1c4808703ea2f7caf18c3b0e6a1daca728717045e206c9938a648713007424f80b902b249841b797b7064f08bc9938a5f088a2962117ca15088a283a111c01d093e02e452b9327141907d600e849f0172088c53289c9140a4ce40fa807114b615147274223887e4c9c50e89c314064ce410480711422358c6b08e4d023211cc78341f18152386a0f5c443087e2aa49368a28829f08cc4198419003a127c4fe89bf029e28640f58a890f7e5fb411141eb829e08cc20c8833094e008c1ba87af072e07ac6b881f106a60d2c7a68a7701f25a2415c41f1846608bc8a682f1083226fc0f88a1907ea007424f8327082a56742e68ac502360de4474885d04be4052193ca190832007424f8222845f28644df8419003a127c3848223a02602e499341eb872e1ebc1788419046620cc8a689bf03e2053c50c83f506aa07d408b81eb10ba080610087030e123b5c13390128403097c1198443087e19a476b826720261054ace85b505da029c0e888ad06f107c61198443087e1e143c38ed7158a1c0c33485cd0676207a0f5c2331066053c50c839707ea23a490b414f846626fc8a68419106610fc20b924520c2174415b945d0e122a245628ed71a86404c65782f1072e099c0a789dd06aa046442e88e92b3e05540d2c7a503c5053e119914d137e174420b811f0f4a07a2080c2331066106400b802102f60ebc0a780d7044645344df89e3020204244ee939d02162e9c1008a8907e2069450c84170ba251740f541a58882055c0d285830a1d04060bd8233044645344df89e301ae0ebc419821b143207c411783f5020229dc1a583952b5d08be0f880d7075e05ec00b802102222ae45d3858f15120fc40ab81a4844705ec00b802104462f7c9c08110844705ec00b80212ff507ae76b81eb0f0a05ec119914d137e278c20c80d7075e20cc22184410b06143490d8a8905e20fc4111810113ba0d5410081a502ae286492289170e122b1480981190711088e06b83af02f6005c0108a7702120d2cad788cd11ca32d450c821b882e37920f5c785046626fc8a684191066110428791dd0ef6517cbf68a77158a404c177834b2b5e0fcc13388cd11b2046c50c8185882e571a0a7c185029e08bc11988330a2207ac1118a7683d705ec119914d137e278c20c83af1066110c220843f05de0d2cad788cd064e35c4aff8ac50a2a1e1c39a87772fda2b5c80983f303d63d34936836d1dae086c13388d8864f0ebc1a595af119e23cc11989bf0832110410085150e6a5fb492a9012845f05ec1198833094a16c455c858f2005053e0c28327029e19ac9c0817b045e14441d782330d1e1a8c34b83dd0f9e1f342c78a6d156e28ac55a834b2b5e183c115863111a50f7600b809f1d790cae0ac8ab30d2e1114565414f864e06149c0817b045e14440ac843f07ba053c1958ec110de22ea195c47309023ae44378e2c864f06149c0817b045e14440ac843f064e0cac810902d08e6053c1eecc2d2141053e1d78233106a2a945358aa1155e30ec1a595af2672274446a8aa30402218c0a7432b82f6056421f8d770b1e063455e84e113c62a847ec84731fb90c9e0c2817b045e144421f83271aee163c0c68abd0d1e1a844f19339156e2a847ec845515610c9e0bd822f200506160c2938102f608cc419841902b245344df89e31b76088c1938ab909fe036c6b8832b0ef22b5c1cdc4450a3d0cae1b1817b27b20c64aad8efc864f1104141c77b0a2d088e0bd84a508820f720c2c3af02f608cc419841902b212942218441087e06142c185af0b6208bc4df8a7713c60bbc1a5876101b235c4aff8ac50a2a1e1c39a87772fda2b5c80983f303d63d34936836d1dae099c10d88d911c623344d5896f17c218bc31687db12ca1ebc37493f51511086e08a814c83d70fcc3c3834b05de08ac1318be1119a236408a811b1432105c6984185875e05ec11988350046005c21f832b03d614440c283710446)))) (q (q (ReplayFast.packedGroup 6 0x40454f8233022e080407f436582ae02a47508dbb1e650d3625380230f7e0ef4bf682b485170404119880905164ae41b2882515360f741198825069a101453b8023002e00842188433077a0efc1b38369149a27f451a825313ba042411280d91fe90d36119882514ee1eb43c184a7094a008c0108a8907fa10c46f983d513fa05dc1a68a3506ce26c415d434d97d60e743b082ef087e0d342298a6104c610bc219840914320dec0ab88e9205e234442e81ed1b72046c4ee8ab92bfe2b12217c2ef065a0da44ee80d92b5e233407e842f11b1114e1a6839d05de101c18f89b115ba0da413289dd01b256bc46688e511b20dec217c11914322b1420ec5cf03c90f76145810104660d944128a9b094e008c1af89b105760d7c20283dc86cb08cc14588092572138420e8abb02022a741b2835f04660a2c404800d25720564811844515b21de4208895a883b2024119828b001a040454e83650ef6104495c84e120460ebc4ef924113fe0d7c25384a5002e0074217903b0776293c05080850f8a02640388d5d25bd104625384a5067e10145b743dd877610ba1d7c44113050d961458ae302022a741198809088610fc53c835108222aec20e836724da2b7c1d7866b0d361a9456c902306ca26644b48d171362298a1d7c23305162024221843f083a49b456f841115762b8c95c8159002e007427090230ce6397c04295ff07ba0eba20ec28b0466202495c8159083a13848118437802e007421f8436883b104455d828b14f208cc40492b9083a138451b8ad90cd62b8c1a890230d520d9418f89a114c622fcbe9441d88222aec1458ae302022a7411988092572129c00b8441093e008421f86890d321ddc56f90230a2a143c2d2810906d257fc4d88ac714c61c3c2a184550dde45d2208c28b15c608cc40492b902b2110c00b801d087e1044936841d09c21a248118437810e397a20ec443087e49b451b8a790046005c56c8259088a19ec1158aad0d22434a208c2330516202495c815915be104420e8ad9088a1384556441d85162b8c11988092572056400b801d087e138434d90231cbe153c33983af0109104656f8a7904660a2c40492b9146e1384811807305162b8c3ad87d91336233c4d088bf06a2040454e9199044a293c20e8411060110760808a9d01be55dc4ff428b8516493c1c4841d15b20a2c1b58159155a1114bdb8aba883b0e24145836b101208cc253849f087e209c20e8acb044613849c08ab5154e10dc61d89b12afe1a3c52f870f15822b54377853708aa45d221bc38914e613845538223156a005c00e802113b2043c2a880dd23ca1a8c0448a3100ea38ba20ec28b249e08cc413828b06d6107421b84532f6e2aca229c28b06d620240118017087e088c9c08a6d08a630ec4d895ad2afe5d3c3478b9514b228ac5588ab70dde08ac22a90e688a7088c1b58a6d13a605640118017003a10fcad6974f1456022411580751cb910de552822315411076119882705160dac3c18159088210fc2228aa523ca19ac34786a3155228a4132938114d60bbc1a6822b083a2a8c982957f20f204544e88a0d174a100c8d8441d84560d34119882702b21114552875d0f5a139420e886505fe0e3cb5f441d8c1e1e0c4b787311a2e0bbc1788a5714d629fc1dd96d288230e3c218428b901204040ac82330516088c5488393871207d62708a9703e31114547410182b208cc20c8101101220a414589bf09c2088c1c48aad1576111456c410182022b9c11981f5229a1064571835703e22b6428f8ae302b208cc220843f0cf2111455d8365133226944b492150726532c50d93f7151610449028ac688231e042a1811b2a5a0fd61198443087e097c3348ed704ce115480985250b6a56721c9c6e90e121c0c8098ed704ce25921b2c6790eae10fc5cd879b13be150caff8ac683e307c4119841903ea040457383d31dae4534571835706ca0e4c7a683951c92105438497ed103e532c3df85b50b9a286c5458ac707ea0bc42a184550236455a0f8c233083207d40808ae707a63b5c8a68ae306ae0d941c98f4d072a392433f8159003a127c80980730512104437494cb143602e40f844119182269445c89690cae196c39384710f350f9e4ef957f158d07c600b801d010e01cc0f843d38d12252a1cac26504c63b5c18f9012872708cc221843f0d3649b476b839304ce404c384901b0dc21c8a1c9cae304663924221843f24da3b5c339869b072a0f4c55d95ff07260f762a18ac687a719cc2a783af887e55fc1d7439595c608cc7248443087e49b476b86730d361e044ef855b07262aec11d89a5072a0ebe36a8ac6872b10fc2e682b7244a286c83e8a8a87271a6c22184410eee47ec90d86490dc22a2c10f82490726267c53c436583ea08cc270914c83eb0e240fa4223802e11040108bdf0eda5edc111836525f507d60808ae706562b7c56c8159088611041ca86a30d4228dc556844515761db490d81f515150e560808ae706562b7c4c88395155a476c53c8ad90046005c51b825908b90e564c88ad902b2008c00b846f088a2aec3b6928304b20f4a195c68f1295097635095ca83eb2f7c4ef835500ea07d49c08a7883eb19c4132839121e5053e3b683af132104061198443087e20d4080814f03ea09744fb927f0e1a5fb41c48acd0e6a1efc5659283150a28bc1ca839706a6) (q (ReplayFast.packedGroup 6 0x22601c96c480f310ecb63407580f210c404484a700465fbc11980ff00ea01e404492b9251a0d7c218834d07d5022603c823301fe01d495c840b094a005c010957720764a3421892bf0b5e344c1b483bd021205dc251407589c203fc03c828b04661294220801d093e008421f807506ce144c4d88beb08662b948118409080a287405c81792c1e14cc5648543206901d607f807900ea02241e98157146a28a451986730eaa1e042058441251a2fac218811b06920da41af838f1442271451182670ab60bbc3cd8999133603f44678a0321fe49c42e8818501ae036451581e50e6a27940d9851682af0f4c0ab8aab15521d548ce8441087e07f49468beb06d24c144e88547154507f61e98aa904ca0d6c3cd89a1117e4a341b481ed0511055e0ab81f186d24a320abc3d302ae2b744ee867706b2129c011928d0862046c1af838f14c229dc0fe8a4d03df0ef415d41578eaa0d6c33f815704c64a34218947b071e0d7c00b8021139607f44e383bd07aa27344f181091382344c3d2928706ca270a0abc67f06b61d54946843106be0e3c08d8a531392156c3cd923b133628ec46783d521fe03644f4411ba51a0cbc38487a52bed022603a80ff00f20a2c1198ae5204628e43aa835b0cfe022453d811b14ca26c42188369071e27842ad879b2476266c52888cf07aa43fc06c8a0082370a2c03a823301fe408c51c8ae50eaa003403c826302ae0da4219835b0f0211042048405082228742f18a8d0eee463455e8ac90fb2046ca9689a482af28e4131947b13c10226006807906be1de40f74075801a03fc03c828b02b208cc0448ae507e62b6c8118a3902ae26c4532807514f61dec0f7c411086501d633c843f045601d44f095ff07422b245008543076a267a03ac67924ae01d4835415795b62b9433c8a390046005c1b4835f1b1e278453d925700ea126411589a10d5222fc18f906914c9022603c80ff08620e3c00b801d251a0da40448443087e0cbc86380231b1e0d7c0ab8a351462288c51489c524ae01c44cd8e59119e08b487f8a1f01b20f544f24157886207b472c8157256229dc4e58a6b07aa156c4f581ff1c9d07b6037807313a1055e0118017003a008472c92b104560f544ec810908c603640ff8e2481ff01e4145815906d603fc111838909c24a341f94139a56228c4511822d143d03fe0ab8079851604040ac844308822a7c07f8a6900f20e241958201152e2a644e7834f027211143378a910eda486c9418a7d144e0e74132911e8273040403c81ed152a08044e780ff094a2a3c12e85ab041604e20f6c079020206961118a910726056203cc101088210fc0f680790a562a4a03cc23302020a2c54f80ff14d21d8454d835110622a540f6922514fa0e742708e490f5e150c0f781a5245e086c384870302aa404c76b83f90ce601e494441a583de040454d823305162a7c07f8a690ec20d444188a9503da489453e84e11c92150c0ac8a0b034a0e845488445152e0f4c76b84550ce6264c497879a83df08cc080828b153e03fc54d8831152a1384724815903de07c45484237839e40ba0f8c10105162a7c0f6922514fa08cc54d8831152a18342d287a5046e06920f7c9cf1536150c5348017004210fc27b80dd088a043c80f8a9708aa0f4c54c41ed820208cc54d8831152a03fc53483510ec20bbc1458a9f0b6a17342e88a93141607bc53e87af03da273c28f81011536151c177835103de29f408d8781046607c449b89352a5a268c1ca946d0cd619cc91f41f182022a6c2a3811b0f020a2c54f81590a4a11542398a99265e1c0c1fa41ef8236040454d878104660a2c54f844308821efc90d93f72fda1ba438190131dae0ffc13388dd065225b449a947328ae2a5c3bb8a9083db04041458a9f04662a6c4188a950b9a2a4c2e88a0b023616d407f8a6906a21e0417781a507422a44a2b8997126224dc3358be92a5a252c3298ed6834b0dd40808a0b153607bc4f740ff8516040454f878b0466110c22082f327022a6c3aa8831152a07c44f7828325be486c3d58a7d07460a1c54981a50b6a174450580ff06f6046c0f688e9139e24cc1d7945715210696080828b153e4e0454d8755046620c454a81f113c60adc0d28a0a856f1104221828b02022a7c141921b27022a6c3aa823310622a540f889ef038e07be0f780fe850f1104221828b02022a7c141921b27022a6c3aa823310622a540f889ef087e173415b918d141603fc0f689ce850704049c08a9b046620c454a81590ef61de4548839b152d07c6119851f02020a0c5488159088611bc22281f1152e1de43248249086d0a0e22081050b4a0a0a0f8c101153608cc179828b153e1e2c0ac84a70886008c2208445152e1de434d92df24363d3453e87d9134222fc0f889cf25260f6c15c41f184661a6c7a6839502022a6c1ad866b0f0201d499782871416087c91787111ce9053e4c8815907121a840a78a9703e22a42100c389152e05641b88bdf1522111454786a10f5104e653480170042273c09c8a91021e16242a680dd204904e61c48a9708821db412e851725062a3c06b8a2700ea04e20d3c0df2005055e24f924f09c5045e512806f139903fe01084a502f204045058a7d0f5e27bc1d1837b02ae23a447588d11152069c2c1858f152203fc4e783af14d214441a880d72b5d03fe1fd82f10516) (ReplayFast.packedGroup 6 0x194c89291372dba080ca0f424f8e4232c209fc24f027d092601a93968477118c51b41eb94c22a6c9938a1883a3110c32491ef0c8505063b58017003a021c041869d0c9904fe221901c822b147484140f9827e03e41458441087e4284035808109c2277c568820b02822b1c2959305025609142da811503ba286c4308a6307fe02a40e888ab110603120a0c0f9027e0a2c21f84e115a2428404089df041601ac221926d15be04642a081eb15c60d740a088911126226c90a89a504760a3412490a2851b2b44252844107b651b43a98a790a2a2dec2874249888619543368ad923f61c4c85a423b95c60d74568854102321e1425285ab15761d64272937328ae08ec2918823257216d42f486510202102c40e8dfb0f5625520f5d0a10102277c00b802123b22e3c34f872d157629e456c8bdb01ba535209fc0f90516110c21f926d155a04fc0f58ac70a8a150c29b89df15c655f455d41eb802e110400e81ea827f03e45568443087e49b456f828b002e110400e813f08aa2b1c0f5d57f18aa02140f7413f955a10fc8b98f0b0ce61a7c57140f98516110c21f926d04f6005c220801d00ea1c7c09f84e1109e215430586090a5607ac07c8085051a092472f80711cf109265478209210503e621f84410a56178c03a882306da09241e883af151e420c1ab81f904061e6450689f11336547c46780d701f20eec53543d180ea208c54c908306ae07e41018799142e27ec4cd951f119e035c07c8a7507770ea4ad743af8ce64492124c43f15ba2aac5628455222507ae03a8855109e110c21f8249051a07ac56e8aab15362b1429b845515720e848fd89fd16fe080c85341eb80ea2154427882308860f440f58a8f154614e455083af23f614445358b7f07750f4603a88230a86153c5498ac3156219cc1d7851114de0eee06b83a91b110a3600b801d087e02144ed89dd13a219cc25c424984922aac2a28ac48493151c2ad8aa283df0cc41a0829e827f01d438c8441093e10fc27184f5027e0924146852b260a04ac122881503ba20fc8a2833b03de273c4e1932713910cee54a8a5d264e284a171cc7b05c6154c2a68ace85c7275c1fc89dc851b091c8ec825f84be27542c789d284bf097c2c785411565097e55f854d156109264288843048a091e12385c7157e1564562424793ae277429f89d4848b1294220849f087e14ac103d3050256177a0f7c441087e171c10585591ec6298456280a9260a04ac50c413f89ea01d41458443087e49b4006801d093e195c1cb836710a2210c09f8d37053e10b412f826b071e02d4124833b04160efc5668ad314ba0b8c542413f80ea13d432b8397108621441b3849f0516110c21f926d001a129400e802100d607bc122813f085a10247f784050bbe05e481a8a19142e284c1038a1c848b0d9c2538023248504fe27a8657072e01d4214828b0e3e1c6424f8443087e49b44288843048a07bc03585e306ce208c00684a50046005c00e8021051a091c05a824906760f441df825b23f616ac08781bf02f2581c1058acf157e2acc53880dd027d0cee10581ff13ed091e03a842906ce129c2528017003a127c010914501664c1c1c29227077e0eec2ec85af0212144425189f3140227dc2bb89f483df0d9c0f784072dee5b520f7c367094e008c90581ef085909161b3849f094a005c00e809f0142336cb4c842d0166177c19d8407080a186414d8631048e091481a860f0932284c50e85b721f1195e03a87190e3e0a2c13d8017087e42c485a90a3213242ccaef97a90e523b72329c43f21124204723908b211a5e8483f44f5893e138c14584f48c670d44a7094fc8a67110421f812b0a6518c625280212c8e05e230cc441087e14aa307cac315922afc5628a5b15822844377866d0b7646122f1c4430ea61d543ae864315ad173657285b7159d09264ed89e113ae09244ee45c78a8e1504567458f8a7614d44eb45778b6e16248bd4549881a5492192c3a911f10c465bf922b155219e456e420786ce0924105820684931d5403a882308860c444de899d0f2a53f433689cb13b209243bc864886231eb403a88230622270c19289c90a92489c37489d50b6e2032192c6ef101d081e3d680751046110421f835d040e26644d1928510c605045d68115064a2044a3385b50dd21bbc2998a5b04d657da1cbc3970412082c54a4397939e083c4eb428b872e0d9c390807505164a3457343978e4204021bcc7af07e20e5c1bc454984d65f52292d24b0849147e21f91030c5e446a080c10100ea2a72289c07505162b9a281d0a1155113d604090a0893328241ce8a06883f0fc41cb841e88c7288c1d48a2688bb159c0e6935288a7087c8cf442f89521c1a208c4712efd07f616281fc830b06840c243fb90821e921fcc54b17f10fd635a8b8087bb12cc6b643db86ba41621eac7671b710f4e2208576869f0d3c93843b585ca342a1d6c4b325ad0e8e1d68bfa873712ecb8143958ade59ba06cc03101b102260998088872700d49984311904e0c4211dc35d04750dee1b4951e869b1d643ec432b895e2cd2194c4ef1a55019e268806680eb1f1c03a42ef89665c5a15bc4ad26790a1e23b9794850700e4b994223895a525a0fec0312e3d061625994a282af060cc08411b83065a7207fc4b32f3503f630c94f481b30b14b9140b989664c4a016c02d25cd))) (q (ReplayFast.packedGroup 6 0xe5c006805b088611044fb83ff16c606761dd875081b7040406f8397001a016c25284430882008411983c101b627dc0ce87510f7205dc0d3d291205d06764fb805b002e00843b987690eea4e741ea838f04dd036e119810101be0e5c02d80170042036c18a810b033a1da43ba81a6833b20bc08083c1001a016c1f392010716280455e874903390e2e25384430882127c179876f24021d4497284a31401036e08080df072e016c49489cf13de005c010810b1522162c06d8fea833b162c7f540df8202016c00b8021033a0e3c1c587730fda1da43ba823302220f540d389ef15222a6c534858b0a96037a0d3c0170042044441b8ab913fa29dc2c581a687ab04041f7805b152a27dc5598acf14e2080c1ab83d5119e5194479925514b90ffe0808a95071e016c221844110461fc400687e124021e3c3c6878915a62afc5668acf07ee0d5c21088f5133a0fe456586430cd61a643ce854315490fe63ab866d0f2d0e2e02d838b04664a3c1f3c10100b6259c1f743c18f121e2c1f7438b833a016c2218441093e1fc400687e10686138c3908643124a0e2c04091f687171e243c68d9f1baa35d46ed818d08c106761e0802100b612941c581772afe06743ba9233079f1c7c275419d80b624a4010801702220f3c00b805b12520084088810107f206741f38a91152614d42c580df81be40920ceca6f14da14d42c5902522a6067479043f9952a29c41f3c3a700950f6e390871d10050f4654985b7153d0f3e4fa89f313ee14d4be843c18202016c76389ef13ee083c036907f210624a45f6410182022e1402d43bb894a00843dc87df02ee3b1a1d7c05b075311044d743159252016a189c0fb0ee60a2622085a90a2d07c62dd81f084a302ec79c423b87b210c2112c6df0c9505062a989e10a7255fc56441018782016a07cc159071213845188445145101d65658acf14e21d5c319406d841e421202dc05b020203e400b801d00da020c043806b094a10fc11d8075109e21440a086a12afa561c32685ab0ea61c6412882250b125b72112ca2f159629c454a82650ce208ac112425181f2005c00e806d0106021c03a86a10c9a1d4cac3957d02820404428823b0e3e016c0358a2b15222ad453682650ce20ebc112c3a92fc901d6128822501f2005c00e806d010e040438f80832afe110c562807509c21a6456791fb0a6a2ae203ac22501f2005c00e806d010655fc5628a3504a208ec02d810100d6008c2208ad70ce201d410f825913062ae4142853511722b3c4b4928510aa2104a958a9b15ca1474acd4075847603e41128a350ce2016c1328017003a01b4041957f158a0944080871f00d61104189822b0a3e08a453b851d149a260c03a8ab9153614d41a98acf0512210445c8ae5250a566a189c72121a50946080872104a10bfe88291270c5e4332128c23b020210fc38c9113224a1954894423b844a03e400b801d00da021c08083bb0e3e008c56e81410d422b54ac383af04b22e0a112c0f9002e0074036808702020eec38f80832afe016c411806b0eaa089411d835b062a0c4c882912705fe19ac34c82510c5e2b5217fc71f0e320bfa1ddc443087e1a4438c8660862b0d6c132867517220a22189cacd0a7e2b0a17fc43f088619840118017222644148939125225219d433d97a915aa0af4aa686a704a508ee11280f9002e007403680832afe016c0808087145a28bc29f82ff0476449217fc721020108ee21f84430e3219845198a2f145a14fc3c8871f1046129424f866d047628c442191fb0bb228e451585ab0aed093e86990eb0caa4392112c0f9002e007403684e1010d016e07c8017003a01b404384e115a2016c54e820f01f2040400b801d00da020c112883f15c6420cabf853f158d0896568805b153a083c252849f15ce093c12285d9210d016e56880f9146e04044118017003a01b4041884310a20da45738ae3049e0c4c17f842d071e0c5408f805b14f253f44cc899b250a233cac995ab151608941de8a4e862b0404421885115c60c4c5688ae7049e129424f85df143607ec85742ff95a204044218ae7049e129400e849f080e3fbc2048a630bbe286c0f8c0a91f29040607c8017003a01b4041810103e2144a11dca27146e19ac51a85e306ae19b43cc8a311336553435388cf043e288c11d82fe86272b4429f8245158d093e2da85bb0b6e286c2998ac680eb0d7c2538023079e0c5416e83130e6a50348f194691b1501b607c8443087e01b438f87130e3a01d408085130cc228dc2058adf10361cd43d18ae30cea39bc03990a1155901b607c806d049d0ebe1468b7d22190a36316862f2279093e127821f01f210fc0ac80750202144c51b84530816293c81d8a7904562b64aa6828b1559093e07c824f00ea144c51b828d0cd6252c56f86710cea2b641c48ae2851b03e41278075146e04040ac843f05162ab427090a1249e2b44348869915c62b7c56c82650eae45c429f855907cd0a2e0398e6708e239a2127c0f900db01b4127843f0e4244648858e6f08ea4284514424f81f2110c21f866b0e3219845198ffb1b3610dc514406d80da19ac850843f088619ac38c8661093e138c427919d155219fc56e406d888610fc39087192232442c737866108ea140c390849f00da2154652406d8e4239bc036843f2232442c23a8719049e1384304860b151e) (q (ReplayFast.packedGroup 6 0x45c93283d50f3226644d288e5246204f454288b7054a284c52e81f923e904f61c89766822f037403a823300b629c441d8ad307ee005c03680a1013e0f843728acf0eb60d2c39a87ab0f722a141c8811707aa04f44cc899b11ca233c944830102aa035c0e041178202016c144831301ae0e5c648407580b6005c03680a100ea027a06ec05b002e01b4050809f01ba01d6411807481bb016c119883b041e01b402d81f101ba1cd43d587b9044a074412f8b17022e04f44cc89a5250a48c421082b5072229ec408958d0b6a16dc503853314dd0ad654688110b6a16ec2db84051411097e02d801700da028404f83e10dc90746122892904bd04f63cc94fd0f3a1d5c33581d114e503760f8831f00b6005c03680a1013e0f84932813d100a1d4c3b48b1705c6083c06e82a5044a109447a899d0f32045a06ecb17002e008408782b511ea23444ce8799157229dc56b89dd01ba2e947fe862f20110ad621291f507ee299208bca77022e2a220f8c31f056a07c218fc05b002e01b437180a0856b083c02d801700da028404f83e10dca0ad418f811714ed0c7e3dc8225041e0d5c2928280856b016c00b806d0142027c1f086e50f7208943d584411512299c15a8a8d29fa266494288110b6a16dc8c68a8283e3083c02d801700da028404f83e1094a007424f88050ed20c7c53b8ae5022e2a2445b82a50166177c50c81f114c1045e1a58ae50722518447892852b2656342da85cd022e286218fc05b0ed21d4c00b806d013e0c4c107835707aa1e644d29231063e0894212431f86ae083c02d801700da027c18983d50f32269491891f5014222dc152919514090ad61228929150614d4540428186260c0ca7e87990eb229b2112c3f707e22a320cec721091d04662218224820b041414440df87ee149206dc4a70046016c08083ef28ca0ad203ac3e1249901b606d810100b601d406f8823001a48041f7806d251e0e5a036c05b10460404006920107de0c7c90881190a020e24140819d00d90a0602d828115950c7e1c492110046005ca40969f24990a06836822b14e20f7cac241198712016c90881010046005c00e814f14d208045138a9704b20e5c4e7808300de08ac72240df81b6037c08c805a81bf08cc03a805b079e036c0e181550466037c080805b094a58ec423883b15362a2457283f10f620dfc47389bb102216d42e681178a662b1206fc07501b6040402d84a70046056c11980df001a480408c81c3038a0eec08b815501ae291c54a8ad30dc60d5c1fb84eb100a0b7454287ab043e0aec1bf831f11d22b34468899d2a5e0fe4538813f159504662538cb2822f036c03a815b0466037c006805b24020d441dd811702320f3c51f411994a20fdc0e280d7038605541ab805b094a0dd43d8963b07fe239ca358d0728a604144e38a4324924dcc08c8999148a4a1429985b51021045e06d81c501ae070c0aa807502b608cc06f800d00b648041a884a50dc613ac40282dd2c761eac10f83ff119e239ca97811707e20dfa08bc79100b6299ca298105243a04fc1718a81144a045c543875923ae0a021ffc35713760ffc54683f7102216d42db84058a662a0a1ffc8f307e210921a8c05b240208cc08084a5153e0d440e181550776290437184eb100a58ec53e87ab07fa0dfc47389bb2b260f9e2da853307a10eee6d58ed500961f74162908a86a3016c22184411b561f820adc79107cd037e02d80db02020e5c18987910606514c41183bb041e2a4453481fb0eb20d44a7e8a0b133622dc4678a7d02b6071406b86330602087c06f8d0c82b7016c253815a8777016c080839706261e441819453152a29c40fc94fd1426269445b923111f62a1206fc6e305b901d606d810100b61d4c3b987710ed21dd406f839707fe0c0c1dd88230fda1fa40e280d7080a083c5658a7100ea087c11682dd148d101654b8a690c66087c11682dd14810ffe0808a9b041e2b3a1ddc23301be016c3b9876902020e5c18180db077617dc89043bb80b61dd43b881010046005c54a8acb0836012c1f087f704b60bfa06fc05b0ed21dcc06f83bb21060f56171830398f655fc18143bb84662b3c1c5d085033b17cc84140df80b61dd43b4877301b6005c01087ed038a043c0ce80df18f655fc1818315959e14d456243038a9649ba0cec05b0fd21fb441187750ed21dc43b980db0202008c00b8a7114d229b453b835726e6269491891f514a60c5412d8a3d168e3b5206fd09900b61fb40e280d70fd2208c3ba87690ee21d4c0808023002e067454d8ad70696037c18188cf11e647d4530831504b641b218ac775002e00843b987ed038a043c3f487710e761ccc25294ed054a1854b1d419d81ae016c3f487ed10461dc43a9810129fa18cc1a8899b043e233c16e830101be29241d28a9681bf18bc85940db8202016c00b802101be0e5c06d8823033a1d4c3b987ed0ee21da43ba939d0fd20b8c13789c113e627e44fe89eb01ba3f947f8862f0c65067618a810101be0e5c006805b2402036c41184a508861104010819d13de2704500838b0fc21f743a884eb0f5605dc817824506aa2804252849f0bb227d42a081190b6e2ef487c909d177e058485c438b894a127c3c792b31b6e16dc4fa419d81b6040406f8397001a016c0ce8b631b6a1d14492902e833b110c22087e103390c5606d810101be) (ReplayFast.packedGroup 6 0x45c03a805b0f66497c006920100da517c1fd946523360c44306807d01ba0d5c2da814f02b72a8455194c91419053e03e80dd00ea0564117814f264e29620a7c07502b210fc222854f2fd602a452f4139828601d402d87b324be003490081171a4e1aa4615813921a5050e02d8443087e1c0c8bb8320827301d402d87b324be0034900877528ca129c0118139249a0f2c15d413f802e0074043807d00ea056421f8a2b05162a8209dc0dd00ea04ec1194105801a016c3b8920100ea0e24082413d9556111456b4105820a2aba09dcaab105a2aba082c05b0ee2036c344869b001a48045728a3915c21d6413287d6820311143b18a7f15460bc42728bad1122225c43388bf0c46189c14240df93a211144ec40dd80da040402d80dd0ee62a4403a81590ee207d206ec06d09c20414080807500da056402d8a8f01ba289c34d80de81bb04040828a8f02762a6403a806d034a2a6c02d827b06b601cc3548119043e466446089a5069a037209dc10100ea01b40ac805b0d12037e06f8a96820b041408bc4e100d9041608080db152e01d40ac806d00b62a3c06fc44501bb0ea454840db80b6110c6e2407d875e01b203ac05b109601b6080805b00ea01f411988471536040403a807d0466016c03687df0fd62a5425284430882127c006883b0ea21e3c9598a9307a204ea03ec10100ea01b402d84430882208c1e0800d0fce01f41f78a9b0f664804a32923d0ee61dd452a8a9715220f5453480db144e19ec1158f8a81b701d4080882300b6003403e83ef24021dcc221806d078211043f387b3247a2a5c3ba8a6915360f54a328a55152a160c21f926d1532468c133946d1332268c4b4895d28e61ba49099253141616d40fd85fa80fb208c02d876901b60374080807502b62a6c1e0882300fa2a54036805b0886008c00b844113de081400687e7270248443128a6904b2289c54b822b20dd0376080807502b62a6c411807d00da016c00b801d00420e3c3ff87b92422080451383970106273c03780db013e27bca1c8e0d031640ba06dc10100ea016c9088a270402273c0378017003a020c03e8625152e01b401180210b52053c5488a6904b2043c713407d80da040402d84a70886127c3f7823307820034992407580da040402d84a7094a110c00b8441093e01d441183c100fa0e3c006932501b6027c2d6877324021d441f787b92702484431294ed0761036e22184a700da040403a83c1093e016c03e800d264a005c06d80a108360e3c411815929b60b2c22b862f20d9036e22184a700da040403a83c1093e016c00693251046008c00e80db01ba0fbca3280b5057622dc0f588370675037602d8023002e127c908862504b21f2c4c840db8886129c036810100ea0f0424f805b00fa0034992838f1046110416e80dd01b634343b485bd0ea2373c3dc83a5147d0376ac2861080fb01d408083c100da016c2218441001a1f9c025407580da016c221844104661fcc3f587df00ea0034900875100fa16a406e804b094a127c95987890f1e160c06f8117074e29bc53b8105027714fc6ff411793fa27ac50089f506ae1d6c2db853f02e9041653d85b714dd037e53883a713ed0376101820f13ed01f603690390466037403a805b094a127c3c78345067e1e243c592b301be01f45388ab315a62afc567834b29fa050c4cc8a1311ca22dc54281e507220eda03ec2330f12037403a806d0b06016c107810506ae01f41404105894a127c959878b0f121e3c5728ac50b6e36da06fc7890f1e0c0c18a8c7a81bb037406f878f0f1225cc08083971b61037e02d806d0fbe1fac4b140dd80ea01b402d87eb002e110401085a925f501d602d806d0fbe1fac3f981010886110417987510666355403a83970f121e3c1238db080eb1294a29925880db040402d801700da027c05083e101ba0bcc3ba9453020a4874900839703a201d408b831f09d6089406f8ad313c22af451c835500de10943db88f501ae26743b7937315c9037e08b80dd05e6016c3ba9201002e01b4050809f07c201d418f84eb044a04fca2981d102020e5c90e80df13ae28bc5428acb00de04ec8eb8cb881bf016c00b806d0142027c1f080dd0eea01d408b831f05e648042758225027e514c0e88101072e487408281f106aa04f406f8a81156a28ac106813a83e327344e28353084a23c4942958d2b26270c2da85b70a66275209ec05b002e01b4050809f07c203743ba8075022e0c7c179920109d60894a2981d102020e5c1aa80df26e604f4037813b0f6e07c4544413d80b6037400b806d013e028490e83e10dca28d209dc355088210fc03784250f6e23d447880d7112a4a146aa876f175a564c1988cbf1589045e03a805b01ba0bcc3ba9201002e01b404f945303a204041cb80a1243a04141f08a95022e273c5488a27153e29f41ac813d137a267444a937302762a6c0f8c0d70edd037600b806d2372040406e805b002e01b4050809f07c207c454f883b100507c600b806d0142016c37188090202037408b8a7d14d22a5402d801700da028404f83e11006208c09e89bd133a0914549825f24522a6a09ec7b107fa2024ac6881107ce282a08bc101152a016c00b806d0142027c00e849f116e0a940598a0b14aa07ec98a40dd80b6005c03680a1013e0f8406e8a71069601d4119831f0dca20ec5678ad30eb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x177218bc215059600f414a8257259a18fc18b8b11065a0bb4b7893112a190f0635c8246877744c48f790ce876f135413386b9034d0ebe1e68cd087530b4c35a91bb28890e9e4278c2a874b5b7ca1143978af208021c4c6b92a290e1e1c28cc086ff4a9cadd92ee86cb3b1495e8eb286ab15d41aa43598d6a0b44ba9435583660fd21a9c61f20cd0d46119841b00950d362b784d7040108d600582348697177cb0385d886770bf427d813300050c9e0cd8ef48643024ca14431f870e0ae218ac24b0b01005e00b86348627005c7934311802e4542181c0171aa50c0600b859e85f3005c9a242f3802e2f9a178c0172ec904b600b812c85c7005c63042bb802e5282134c01704d109b600b826c856b005c2ed42a9802e44ea145c01708c90a2600b9802850b005c3574281802e2fda13ec0171fb509e600b938a81df005c0774273802e1422133c01725b9097e00b91be84b3005c950424b802e51d2123c0172895091600b9476847b005ca0e422f802e5052115c0172389089600b86fe841b005c11e4201802e12aa07bc01701ed009600b8024831b063481741f5802e015c10a82cd240659545fb41f1aa7e5d620f6d49d088d07ae8dc908a83a313fc2c941cf882649cc17641a7a26a0ae20d2c01726c6135c2b7931b25b105d64a1888b000505ce167980082e30ba48dd8c7882b716e4a454159838e07649a5902e829f503481740e9836e50ec2ba80e8827f1f546e940e9802e0334021817327e607a4154934481cb5f8cbe8400381d2000c072413d8a36576a09dc01704e609e401240f9802e4c74c0c881c81bb00c46dd809a816303e40588e6501ba39a416782c916b60b4473884b71cb218ac15e847d238e0924483887b1c8e5d2c0cc817f1c5244acb7f8e3e822f1c64119411582fe38fa07cc0dd059e0b4415e95db01f23c0c77c8117022a3a8a08bd2d305d23bdcbd48f04822b005c07c82cf05a23c0c06e82c91dd618acaed8ef9057a12fc0288ef7095e11ccbd484e71e0a241447e86b912fe242422d86cd0e32027477e944b18c903e600b95db01ba09ec16882c9057a03e408b84b7022a04f409f96f902763fd479c8fd51ffe3ff4315805118a211ccb018249201623f4800818d0d7224249c7900328962d9a09dc4b71b76026c09d9080827f053c09d80bd1f1d04f616482d104f603e415e813d027e053c43a89012c0637720a7c4b7017a5d2c79c414185f2041209fc2bd027e3f840a09299210904fe00682c90aea06ccab680d3028604fc8364143802e132430284ab25da4acc9fd413faada558c7b18c5d20fe0144628908c827b0b2415e90cb1ffe420400b862b096e0644ba5977910ea447448086b9099604f49919114827b4a048814115822e0b24168827b01ba576c07c82cf057a04541c297a3019a55b40d58171136615940e3813d027e3d8c8429087210611dcbfa414190ea2404b01907e827f12dc05e8f771f263e540198199013621c448d95e71f2104e638c951304650456aed8435108a00cc3158b71027e05fc08a8f63210241fc09c84732c064eb447e864f297104fe25b809b027604f67c780bd210104ee43a89012c06378208ad5db16e205ec08c931f03c605fc7b19081210e073c08a8c108273211431584b709ee04e408c850b0a1a04ec0bf80bd1e9d04ee00b800d1ec636ac840908300a21d448338c5f0d7a5d0c8464139a2c6378208cc1a702fe4a2a08bd5db05a20b2413d80dd01f23e6405e908a81f30af496982e505d2045c07c828d0c56443208bd0d52196435c080d7a9219103e607c887910ea25fc4808101020a446c88684b109cd041625b93b08203450c88e9603221d03e607c908b21024234bd4907e81f34b4c16f84cd00ae3fbc00680f90202377c9f3910d201212c4ba54101801a12dc9d8974b12ee2474bfb8dcd27ce3ffa07cc00d2286378c25b93e72e96402a06fc27d10b90376058827b1cde037406f910b08e2449206fc2cf1e020b4489e84b71bb60b24869800d057a42245b4805725a613347f782e522164f9c31782490322401a06ed5db223102c616480b1059e01ac5ad80db81824222058c2c9059e01ac5ad827f00fb03048364075993632643388c1880db0b04025405b8eaa0d5c3cb89b72b35008e8598131205100862f585ef1e41007625786d0802f110c220843f00b601b403a8159001a037403e80210f1213843b4884924220e248de8751240204fc19883490f561ee41f980f901be4c143c181ed0412005c5518aa70a76040200bc07500da008402d921109c204fc07c8017003a21240428159087e0a2a010c07d01ba01d40ac8233022e036c01083f3105a04f455c402180fa045c03a801700b601b408285a7013e0034221802308820074010878b233651941fd920113c61f9c3ba824b022204645068a5701620d9453f411980da0fec02d9465233601f403a815901b60c9c06e40db822e0374006807502b208cc02d801d087e1dc408c80db0d3648048d6813b051628d44168a38820b01f408b807502b2016c00e843f020a2aac55c813d0ee2046406d9235235a0a2c51a410580fa045c06e807502b208cc416813907e62af40a08104827303741ab807d022e003403a806d00b61ecc8cd946507f64804a2f925f027219ac0a185b502b601f406e8075064e05620a1c71724a504e609c827b0286) (ReplayFast.packedGroup 6 0x5cec48382bd011a47b4209807687770eec842438388ee0144933890f12a224444c68655098a202c1c1895687770eec3a9d1e71da90eee3a9907f0eba44543ae8e7f0d7e3bf47c99003225e03941dd955100721d623aed0810eba42248f784731fc23d8c841906d007213f43ac95508ebb12f47918efb1e023a8c75986552aa2242c48888ff131a31f424a875b1dfe1c7c378880b04651d6e2b784c904551d66485862d0eb11d4e83f9081211211cc7f0908b1ec61d4c841475991fe11323a9c4af0c950b863a797f7097a195435686f1080212bc9ab805100aa0b823a7c629095e261a325c64b26e91d365e393c68e93123ca87470f8e1e3ffa3a2d6331af51cbeaa384988cd3012c33482328e5b3a8410a81e8864706ac19146e58ada1b92394c2c109fe0684344472780820854172850705e50f9e77d83e71e0108d6099823483ef13fc0fb472589f65e7238dc4f90abd04460d581108d532cbc21a86ef0d511c46317865a862f55cc01e82cb2ae20c5a13ec215059609f20bac4fb05fa04cc0ba470fa00a227c7ea470da07a227c868468daf7a1a34a9e47078ad65b92382c215076a0b24b5695688e0715ec10044d1aae6134435c8267042a0b2c99981a68dff06c42ba8b73280d1bae09a86ea802f0b441ac80171aae4d9a37cd525240608ac206937e8ddf5f6c75d84ff1e410e8e166952524064f441d18d57081a109a372c0910d5a4e14a5646d585825a6a363d70107f111a6236869108d11b06023920307460c2414046afad161b32354c5111a01184602384068aa33234a778c812c9d039e162861081c3032401b82fd030e263c450888b01ce154407046a7a58e000a34ec56f04cd1a663b992068d2f04d434ad6cd0a3a2ee230fc3412d0116f694b87c10a5914be2c1852f2b69063e0cd818f205d127630f8619026a3f82209c27f20d90f3621d856b011e1ab424e88a300f226144858655285e4e6437880090a3620241e6438381521be2011c023026e16f216bd65f27aa4ed20bac19502ea03fa10ed5150952521a109c30b05ae58540d581110426379c9be83830fee0faa10ccdb305a21ad41ea83850572007c10c821d05da57dc19f832d08265c543fb90ad0dcd07de06480390ad6060c0e89281268207dc906411186160442191c30b064647fc9f995352c3a0d1a344c7d50cff12b431794110cfe241424d96508cff12b4a4e94108cfb11c494d44218fa6108233bc0c90ce752a49f5898e8cd31f443e9913085df0bbca08466589d216aa330c56b1da109369ce824d0215038e07196e08cb712bca84928088c718a4231465987f21d0a071c55701c5163e21c84f92e5d0c863ea843b0ad60c8446f890b127e163a32bc4772ff1194e020934e8ca311f4326c629049113ce27993d08c974d64aa8463f922621fca5f45c18a3a170231ac1af009518ceb58863185460092313d3f9274a0222261c0010985189627c892a8c4711f41f3461f826e18668418e6902624002308c0312e39183ea388f008bf744bca38913283d34af42ba8047035a4fcc0f445e3a6b2371a2efc4bb281e5b322eec74d1b8d176e25684f90b8611c49ad45cd842a0be2278c471222113be27784f102ed171e71b8e91026639522dec1351fe116ee9f2906487fb0ff408945b984021c2c23645b7a8924e8a2d8c1912ad516a60c994ea8b3f1364133459980da318a11ac2352f1d163e1f993ed0b3115263ba85488b1749ec40c87bd040115de4a885c48a0715d411543c38786140a2a4c7b9078e2002279d20307eb15248a243e789660fd21dbc5f507cd09f612f83b6828715bc0a14119812a04620fac27d03e90ade04982b685eb0bd427944e78962139a1f9c4b307e5069e25481a680b720b402d4537ac3e14da299c4790a650c7e35e831e869f1d9c1a74559895e1c6a2a5c00d0fc504fe259813e875f0ebc98842b788720ada29bd6ab0e49005e6d980168a6700ac761452b81222482292c4b51885148e806889c8a3f12d48a34517ad16423a289c777255107b625681ec87e30fc43be8217842e4f6a287cca118da20a464f44f38f8613cc3a845098b562decac8450396124ebc64345019fd2426227ac0132ccd13ae5cb8b9310562e3220bc41701f1139e01a962889cb2f8c5d4905b17dd12fe6a68cef1a9620a467643a3842a0b3412d4399897231641d18cbd0732332225cc419196e3162088c0cd008e603c08844ab846644bc3c99120894f30846228829188d11ae23580b2894b15ac24fc47d086d074625681d0893300fc2034465839252620e8d281128a0742231c4ff1189114e23e845284630b7c1ba8230857f3ddc15f804a88c301440e697c888bb17d422e445789fe00e411144558e665e2a229c62d049312c4124431f85a20c7a221c26905350aa62ba82a888830afcb15443fa9864d64b6644378bea1012216c471113d10a618d877b0fea16c211bc1cd046d10961c281c4884317ccb1b440b897614742f395f08813582482a85810e721922203c0cd0049101627c822287ff09fc86a43fda74a4d2a1fdc4ff08e612b4a4e936c87f30b1402543f78a1a4f4a1fac4f90c52111a1f9c56b2db10fc600994de872f1acc1cb40b9830615ac05c413b82763c421f7c4ef0a550f9e27d8cce87ab1ad4168952887a315d413341e985f207a21e7cf9109f23e4a1e6d4bb038e)) (q (ReplayFast.packedGroup 6 0x3994316847d072623f4484891b0eda399c3ad86b5098e080473685751c7e1c7c209823287732644ae5810c81bb3f842c180d101ba41b438e907f211612c427e86ad05865044317885a81bb160c06880dd046b02ec72340e7896e039a06ec58301a241b45b4858301a21ba47f0907f096211f49b7844111fa241c025890910f61db48409545046a1cb406e8219211508d632382bd0586422cae291d506b107c61629580830f04bc02880e90f36040401e848d10de4d8ca04950f23ce05ec0dd82bd206a078c0f891e7219a400489190f5209203249fc82fd114a22848dc88ed1116449c1dc978f0466082c3058bfc81d304bc02880e10b8206c42ba818701d24f242648605256626e20c3c0bf02961d7c7149561036208d40c3804a8b83040407091e70ebe02fc7148e651c7e1e5c2d4c71d1ce113c62f785c0846b0c6c3ba877b2cb5061e09985a881c30404c0a848d10de4d8ca0491e72a1e06ec169804b01c21c340c3911b20a210b489c4187809618bc27884fd046a11c40c344f1a00a13c47ff470da19611c438640e1a08a1ddc8648ffd01c244223cbd5d524120222080d2cf02011e1625796a0820304047cb8f911eee1e1414e8e1b1f1a04dc13f84830c5a479c0a58f3915fe08d421a8b8900951e167cb803d0dd221bc9b191e70dca06ec15e8f910f0a3e3c7c68f39009611dc31682348f0b3dec7be97a923723e12080c1010f0a1e5c3cdc0bf1cd11e5e3cb875f017e479c5c48e651c52012c316847d04691e5e3af87970f291e6613f8afe8f2f02fc738872d057a5af40364795817e3992080c03d237204023c3d10b2232401c827863f88e2602a11ac03b0266064c17e84fd089a48240014101807a1ba4437936328121b948f381bb057a04048929127220a5ea488941018202434c885913d223218fc02541018202012c11a890b0eda446c3969102846b222411a910d20a20224804423591662224396862b046a3ff2080d0d50202432a3c2c0bf1cdd1d7e05f8e58830f012c7ff9117208e04cc0c3472d807611f493a469f88fa4eca31fc4af085104b631f876c80a33bf409780511d4604b420045b78bf258421ccd5870d3e4b6a1c1c399220104b61c1871d070618ec2db8ea51d5a12bc35684391d523a9c25e812d1d5617bc28e84112d461cb474f412d87060a5402086e90e4204b22dbc3830c7616dc77d47598c165dda096c605099215bc10a822f040210bc096930524ee1ce49e3931f0ffe0f7c1f092da8b6f0e0c2468ef90aaa1c84119950f1dfe07343af94a887073a8c77d80410dd21b942db87590e3e3be47808eff070608ca3acc75b0b6f1ba413180410eb2157c77c8f011dee3c0c77f97f90c525ea42db82df057a09ecb3547599e02157c3ac8ef88f07085496d95ed04ad1d6677b95511e0612bc314890b0d5a25e447f86cb088e1d4e3e397468abf1d4c23b8b4a899f12bc2084051825e01447518401817e383a170c47f0eb23c4a028c12f1d46014438e84c500a212347818efb1dd60b8426395db2a8a1c8428d864f1dee08cc21c84af08023acca878eff00ca133c76244018bf218bc25786ad026613f4aea8905120625fc4c6893b2e4e1bc4412856085c33bac77d8f0300a2123477c8ef709e2543c77f40519d463bec374805105c2100401f800d1aea3be426395db2a8a1224aa3828b0ade0eec1fb84618a964f1a200cf011d663bac77b8ef9026600dc27e847d0c5a576c226851b120624ec2af85f90e3e08ca170c0510dd23be4131c4c70912138c305872280a33bdc1318f0108e20144775875b26ae3bfc249846084c73c042388f031ae635bc77580df8c5a00ec32a84bd0d5a12bc3a782e12fee4d5c4ba86f111961004131805301bd1e06302916a857700fc15d4779afae46423b6c4772aa110a6160862f08e2584c8e34235858208d2097d08501a3034476a812f23ce10a2339c605263e0c0c8b54429890e131c39098150dd2543c2c5814b2106391c119849d210e41fc23f97a6825f3b547b187812a1e04bc8418779085104be3c0950f23ce21bc01e940902f640bc84187210e3a41fc21c812f08e242a4852876d215504be33b84390ce60a548d695f3236604bc1718363277218843b38ff11fda3fcc3b6c4af099d1d9e01c84fd0192483422646738ce63f9c7f88fed09e23f7a339c0c9210219cc84346778cee425a0c3c037030d10a68f3814b20fe1d9c7238fe1005e47bc5c491e709fa04d48409087009641b40c3851d05fa40bc0d885750dfe10a458a47678eda3f84840908b0ece421a3b6ce4d1c4a394c3b68e548f0311bc38e91e720fe3f84967803920da422c3b1862f009659a40dd82bd01451de63bc8e4d08fe425a3bcc47108f2392a33bcfe50cee42723bbd10522123ff482294c70cee440a3b8c72104651dbe77c8f032e2252a23b6c4af2eb9061e06481870dda4e944c74767a95200ac27e97108ecb147468747638c5e0b04b34475fa6a2255a3aec0852a8e03da3acc75908fa120470947599e1e120c70847539e463c32068d0850ea60342372d5450912576c323950f05150aee02e95450912576caa986472a1e2ebc94b82ba899f13142f686e482874c7c2858142882717b4a5643bb899e15bc10040d187763b5494e8fe120fe391c8448f63210600e424e8483009a13f4209908b23de03448364413a39e) (q (ReplayFast.packedGroup 6 0x29608891e7022203840a780a509f239ac43781b500964b3c0a78e6b26c60af407084af219e10a488a98150e5a44ba052c111058e038425780a526c621bc15e81b500960df420692cf219d103608880e1095e4d8c15e804b06fa1ab43d184290cd24454304949a86fb1ab42fa87d5254a03fa052c111058e132402180e1095e1ab40a784c51cd617d415a8e3f035203342bd80a502ee0aac10042c780860b1c0bd809e858f50348f3804301c212bc3568439029e1314374809101425adc02582c7081a0df427c912d2096229c88a437d85960df2163c4391cd613e4163440db02a1de21bec0e1095e1c34342842922290b1e73694351cd5044605381110b060bf2088c27501c2131405380bd00a23c0c2fa84ad09f21ab417a82b51dfe04442888eb3075604cc3e0840d043e0e3c7628f030d5a029c02884f9095a131437480912cae0b241c287c316762c1458d8609058e0274461858f11ca15a41be440d817a044475981331e060384053805109f212b4775826d0819044605e84c5014e01442fa80e1095a13e478186ad056a3b1413a82f51dfe15ec0888eeb0c5e1264a0887cb120a161cb9641118af613e42fa8f030222012c3ea80ff128624043118f01091a1c8431d843106a2200c2aa8cd88f8307140258bcb0f8223223e5c6850c6f521c02542f581c2029c02884ad0872131404881cd05ea508409e8ef884eb053c05e8e0e81c303840f4814f0c6d03860f4814f014e3994886936304ea0b2c070427583d209d40a78e6510de4d8c3568ffd098a441c07285f509660ad482281af009605d416590c88f93040473547c5aac238fa136c26d0ee11f0ebb482ed067a0cb40a6470387ee080231bd37b1cc909d613a82eb03d109d60f4814f04ea399488381b710dd09d60f4814f098a17d4732910d10de1ab4259817b035206d48228275009503d635a82cd01ea08549d484c92a7a18da353c4c90e050bf605e805083d302f477b414f814e013417e802f08fe053c05f81e9093a02ec0978ed52986241c046807723de41b413f871d211107a60a782eb0f85053e17e802f014e02fc845814f1fc2127427e80bb025e3b54071902f03d24b3c83641e98d5a18bcab081a0829f02fc17e8439098a0244053908b0d5a12bc3e18095025e530c47e88df0ad6053a0d6c215206e06b4b9f81e885fb02fc83f41a18966012c03687d503420bf435386d28f8702fc05d8ed48f831824401477b8e3a3c0227ac4c90ef50c1618284f48f7f3a0473d47b78372050a082d1a902091e5e0cb82c50fa24a7a365d75307ee470a159c2b90e160aca0f3c195026600e42fa84ad09f211c42e085050506240c3e787d51276079c1db46a988e2055a31ec62f2e5113cec039100815746acaa080aa89bf13243cb440d814e01442c1851101ba17d421a84f9165e34b42568439098a0244356840d1e52434c760943502663cb413686091e61103623e84e10d510fd627c968b0faa1a144af847d21a508be264822e85eb10ec04881cd2f090ad60c181c92f2e597a13ac3f303925e5a136c1950d5a1f3c2c28947128625fc44597370d9608b400140f5808e1ad4166952524060854279840d07ea18e431e864107320bb4b38825306820d0c197827504da0ad406780f505ea137c5c347b58ad641323d9c0410c761de23d8c7cf04651ebe23e847122311eae24695f28ef3122402e95db2a8a554c3bc80848f4b12b426280910d5a1f542c747a38c5e504416096ce8ec71ad4bdd46378d6a08bc38185e28aa3154431b94ee87e35a341f8432189660c82339c4c90ce50866a9882188bbf10ec2ef402b805650c224cc4af09311d3e01d96908e4b00ec3b1433b83420cea344c4b30e491a1616086888b8f008c2e3449d80d6127233ec4bb2e310ee661d83b88c9711cc3a745e3859a58622e0c4ad0cf916562be8d14842f096410b42b7a00644bc88a8e7f0c9508d69ac876c8313446c89e90090bc61db2071c6ad09f212b421c84c5012215ac15b8189019208d446f888f127e038a295c24b0ff914964b98127021d095e12b936b04b50bbe25a8684846b12cc29540dd846a1c7476a80dd05dd126621c84c501221ab42ca42358b82037476a82350dd2149484287a3098e122402e954716d200cc83f908708fa13e42b385e70446067c08c84991fc11e8e019907f0f3b421c2ed90808a4b41d4869907720e2159c2f3803508fa13e429285db044640bc839819f098e122402e872f1fbd170606e85c11daa1c74177c4c520da41fc84282ef2115170676a823501ba3b5483685c1210a12d45b4803320fe11f4316844b120a23f442f89090eda420435a95452bae1c7c32781190466104c22947978af608aa177c4f905dd1deeac184e285df10e401986ad058618bc177475f8e3a44e2367c47d08fe39ba342c19f293d166e951972889bf137c10042318a3a243c49d954e815721f48d580ab0462057a2cac9192821124e2cd84930b29104e3c9868481bb160c06880bb01ba160c068907f20da1c7401a84b1098a391c84586ad058618bc20990812a8a1c8432782330d9e25dc4bd8981123a240443d86f12822560440584f702f64c7c84344138c5e0b0c01a84712c01037606e858301a22da405d85c10dd241b4209907f096211f49b788fd12121db415d90808b834224836907f21160b0c39644139cde) (ReplayFast.packedGroup 6 0x2f402880dd0016450c8998f05017e39cc04e805d281a44743549052813b014405f8e7310de17d4805929d223a11c40ab850520a61f5431a400b81ba02f404e80e9226212bc05f8e6b10de4d8c38b817b225e11f431480ff281a5adc82581c9259e012c8988629057a12bc26590cf238e099c47e85652356057c0ae800b23820e74b4d40ff8e2e44bc23e80e52006111c0998903127616dc08b40e9817a037404e80ff029e06b4074886f02ae06a482841ad8bea21bc9b1871702f606d402582cb07e9053e07f85f5017a037404e81a102ae053c828900910de14140d787190cd1068638b929d0f5d053e2fa886f0e2e05ec0a7955f00961f54282894112bd053e437817b07ea2eaa07fc0dd017e02f404e80ff029e02fc0ab940d1c7d03fe05e80dd013a02fc07f814f88fa1c5c73740ff81ba02fc71481950a2239c427c85f502ae501422b840d0936068204ecefd1e060cac2fa80bf09f2383c0968157013a3b1438b83e71206472407f804b03560e2477e81571d8a033405f8e0f007e13e42fa8eeb029e00ec2be857b049a3bfc8c695db0edd053e7818eeb17ae18da096c55508fa183a04eceb3007204cc05484f90bea501428291e108ae3bfc04e851b0aca04b206ed10700a207a43ca910f0e2e442c0d69109029e440c06e949a835b1c5c885910d26c621bc38c82332aee1f3c0f581b5035a200c1a890c9086a18ac67941eb9ffa4a7408881d588ee440a0e7d2a30b0906b66c9827c831702fc7394189890604420a7c47708b9044627d819502660442096c60910250446bb693370b0903d63ea87cf09e5039e05f8e3e81c7138c06ec7190c1901660d9804a80a3029c0288059025e038c04a907f0962421406e814f1c8e01043748fe101ce422463e88fd12121db4372908081cf01440718fe1014e0164097809520fe12c4842814f1c8e0374246863b21021774a87908681c7029c0288059025e025406e80e30dd203d2071c051014e0164097809501ba422c83f9085006a038c84080e7211208d4b0140e7a116029c25b8dab001a06b42a8902f07f2012c0c5958110f225fc8be877081c701640289085029e391c37482bb029e01440538059025e025406e863b1c8d016607180e7007a46e4028805901c6039c7f0908b2a364b3c025906d0e5241fa073c051029e391a071c0a70dd2053c028805901ba038c90187c32406085416686b52fb20bb41978343284a4ea4723804125f9038e02880591fc23b54845803101ce40bc071907e81cf014484586ad1daa12d402c8fe109f6067c05380dd029e391c02082150b061314048907f0a2210e4a1a908701ce012c16483850a0e595c17182df0222420432b87ab2111044610a95450ca60aca073cfe109f63b540cf80312116160c1c780e7058a3bc4b1587c110ea42042ab888b277640c202ec86f00866054263848900ba1d72052c4c709120174397405980a2053c723803f00b207ac0288059029e391c43781a9205e15ac0da804b02f61e9483f405980a23b5425a80a701ba053c7238583098a1ba404880f521161ab402c902f023215ac83f843909f200d43d288df009623f4b8994ee80b3033410e903107f2012c8408ef120fd014602c80a7017a014405282d3029e4d8c38e87c881c305fc0c88fd48153160c0cc83aa80b317d402c80a501c2053c05482d302224d8c71484651c7d044605280a905a61ad407080590b06144427c85f5029e1a9c9b1814b1c5204cc0888b3a8153038402c85830a2213e4096852f037e06240548b988313038402c85830a2213e437480a70f86073c5788b61026607247ea40a981c2016409685f5017a02a475994991d8904b62c18059014a029c374821904de038427c81c50a2217d45e586b50d4e044638f860c80b302941758058815712b421c93ef25f1016605382fd04ea003405280e1014e160c2fa84ad09f202f46ba81110156084c02c803b108902ae26280aa80b3044405e8d7504ea00fc00680a5019a06ac15a82b728a24ad44d981c7081e075402c834704d2554c0438ef9091a04b47804111814a1ba405380f50096066c05e80a501c2029c422803b03123b142b58110831302f407080a50096066c05388450076062426f8efe81573b140c181c90ad6597c49f82d101550ade0d580cd0b0609d401f80e11dfe0bd42ed86ab1df2576c4da838509de463412642b585be0f520c4c5670223127c3bd40a581c2053c08880a51ce203a40c491e728124024c0590508313038408880a5029e39c4074886f226217d4256815720a206a40d79009253a14140c487210cd103a623e8471227a605488d40a58222025437480a7014a0ad42c1810101d20c5c08880a5056a160c04a80a701d2038425786ad029e38a415b8e6d2cc238fcc1a980a856f160c04a80a701d203840228439029e13149b096b2856b029407084af0222053c15a8e6b20064a749b1886f222a0adc15e84711b8e5a84482904b0e4225fc0d786690da10ad608880a5029e0ad40bd819510de38a215ac4c50bea1ab407084af014a039415a81110a2210e40a78091286a0b1c2069363057a0b541be804a881b17d47368e3f029638a4b3a813300962cec3ea860910062d0a163c4c501c2039425786ad0bea0ad40a781a126c60af45d584af06f9068607285111c7e052c7148e59026618bc57881af0341)))) (q (q (ReplayFast.packedGroup 6 0x3bea197c6ad2659042e085810d01965c9217ec43928260bf2195c64b2fed0c863149726862f18bc9404315895a11d422542fd85825c3a17ac5672a910bb68c6874b2ed2198a175c5f106690b2e018819f26ed0b1e27f9281128a124a15bd3fb02590416161862b020a026a15ac47f0dd50ace2b685de846304d423c82312d9909f61e48cc1037d02260ca808927aa577213ac093064109a60d180b084bf011c360805f0745087616190cc842704e400592cf1df507261618e58836b38c40be8e42817f06bc43740bd80161e6c84140678016420c05e800b00ce02fc13a800b0f36038e9bd9126817f019c005826880cf002c841821d017e5adc03391e70d7e1c64401825f036a132c005835122424124334821303922ffc2e5826680cf019c07142758e2642ca071c00b0e26449a033c00b043a441405f91e701c611bc00596b70996019c8419123224243d4b5490cc84d31c4c792418d83320632123c9590c0108d668494bc8427200c218823306a24c320f6c439095a4aba0abcf03239e3c0205fc713017d045e2578117089102fe0ab80bf03b7002c841415783da055c12381db046a084c00591128427002c893800b04260f04890819f0e2e1c64892823308e618a432687cf0d86196a109c00b04d24484891819f04261c5c892426980161c5c89291232c0623f48d59395013a41220edc2350016076c10e826920521c5c13a800b204e407c23992cf2a363fe42cc901084eb002c81242698016449c11a821d0e2e076c13490850e32002c851803926c60af4437817b001642c423991d109360fec3e790b684d34d8c15e886f02f61c5c12684ff0e3208cc3e78585128e25fc96786ae849b002c89041db83b6091e005900083b7002c84180390016087438b940903b641248919113224a4fe423988a11202449c11bc6291a7d08d609c81ed253a08760058efa8427159c25884390c52118c74292810d8a305c47e41ed801639a20abc00b220904e600580bd2105045e4a2858481fb20ec2ec40bb88e24472058c4f909cd0236abd80518a2208cc0729542809b02c416e400b80160144026908c80ef348468e8675185d0136005907f0e2601340ab40679b26045a026c0bb00ce03f4005866b08fa421427c84ad259e148c2238907011a391c845906d009a00bc13f8077093a47ccb5b817b0d0a012a05dc0bb00cf132c07e800b00ce1c5c437951b04ce05ec96785650a4604e485d90c3212a434c27c8684827303f4005847d027213e425681ed088e240c8e485930be61c6486290c1220104e623e80fd001642f484990750daa1c64860406780ce002c053871716e9019e053800b01fa087427c847d1daa422c01a95170c52240c8e48235027241b48b1819f02323f841c280671366084a09cc00b071204e211ac3f90a3e012a09cc139205d08762fe8ede8433395c09a8ff28427002c3ce41ed89f207b20f5cfe909f63f9207ec051001642341e080fc83d318a43b341db8c0a0a142b784d510de4a740dd81d58e32089407385d9178e13a49e340fd81fa055e38b800b211103f607e91e70e26002c83f81db001603f40ea81570cd6134421a8523014e078c035814b210e127411b8af682af132c33581b1025a1adc0ab907f00d6052c335849d211618a4970829d0f3241b20eac0fd001607a40ea81eb1ca6392c72687190b86395c4878793127645e427e96ae83d703f443781b702f65024005902f0e2607a433b81db8016422c25781da83d3391c0c5c86f036e4a7207ec0510016423407e80bb831602ec0058e468317002c76a412d8aea080207ec7130e2e0f04005907f001607ac0c5812d013a029c0f184cb0016422c84490870c5208dc1c988fd1212170c84082670ae203f20c5c12d013a132c00580a71dca3b64771862908fa1ae413382470aca15c40f18ee1046e03f476d93530bda1c6477440fd807e1224aed818b180e463410a80fc825b027409683c103d107ae23e908883d3002c81790891fc241fc843847d046e4d0a096c09d0996002c0538ee51d623b64771862909fa11f435c8267048e15c40f18ee1025a08dc2448c012c2e301a0edc00b1fc2421c2ee908083ab11dc23e9096825b002c7728eb11db63b640968ee0839b0c54100418babb60a2caa2400b839a002c028818a8017002c9bd81cd00a202f478241cd8e26002a0dac7190861068627c867e822f0b2c10a92e104ce06a40d340678912019c26584672bb603340d5833928a2045c0d0834703b64ad2071c4cb01c506b638b8748834300fcaa295db0f1a197c294852d068e15f49f9414f807e051c1b78082822f00fc0a29683273a58b2074d31f0d321e02073c6050ade4bccab2400b80a2002c08b80e7031601444379409036e414c805929d223a18fc88740e781ce053c3ca40e7822e002c8f3814f034203a407387170d9d039ec0580e6834302fc714415786ee2fd4b2d414f8016132c34e800b022e21bc0dd804b036e4a7438b94090f0e053c0ea8776829f002c08b886f0376012c0db929d28120684387980b20a24134823812d895e177208bc0bd080202f4005811700a20f047824117801602f40288f0509963c0c0538eff0bde073477b812d07a23b140f1856d26a63be424494710e323c0411986290f26301c5d08c0a81ff5dac63e40e9813a002a06ec793169d027626583d08017) (q (ReplayFast.packedGroup 6 0xf3e00583ce8e1f002c644470d80163e0a0a9c00b02a51bc60058f548dd7002c7af46e58016387a36ac00b1c41030e00580c28da3002c7d946c380163ea2357c00b1f311aa60058f708d3b002c7c946998016386a33fc00b1f2119de0058d8c8cbf002c7a5465780163d1a329c00b1e85192e0058f328c7f002c79a463980163ce231bc00b1b0918d60058d868c1f002c7da460780163d42300c00b1ea517f60058f5c8bf3002c7a745df80163d622eec00b1ead176e0058f968b87002c79e45b180163eba2d0c00b1eed166e0058f7a8b33002c7bc459380163dfa2c7c00b1e6d031600580c48b0f002c7ba457b80163d8a2bcc00b1ed515c60058f668ad3002c751455580163d6a2a9c00b1e7515460058f448a6f002c7a4452980163cfa28fc00b1f8d14660058f9a8a0f002c7e844f380163dca26fc00b1f7d13560058fc289a3002c7cf44cb80163d92263c00b1f4513160058fac8957002c7d5449980163e32241c00b1f71119e0058f9488cb002c7b6445d80163e9222bc00b1f89111e0058f8e8883002c7d0442980163ec220fc00b1ed110360058fb68803002c7e643fb80163eea1fac00b1f950f9e0058fa687ab002c7b743d180163e1a1e4c00b1f090e8e0058f60873b002c7c4438980163df21bcc00b1f790cb60058fce85d7002c7e442d780163872116c00b1f0108ae0058fc083fb07f45838c950aa632120fec1fd160a151c64541fd8a7614e458641f58fe657ac30381e4806f17d40998037030f13ec16b4179901613042f89788829f5aacb0f92e30a6d048e1bc92c3083d034600c80110211019626b81d92f8a583202cc08d00b2543c00580650466048c06887211f2d03460058759009650247518f63032e002c7c6871f01a1048e005806504663e4430587211f2e002c7ca8f4f1ec6078c2f781cb180a11f47c640d19f3201e61fc914080cb002c7c8800b1f2a202c41184c10dd217b403c805d098e5514aed8ea30c9e146c28c8f631f1a10e4258803501a24f0403286ab1e721bc4099819109fa2614439888911fe026c001844f045a1ecc7bb40d180163d8c7ca81e31e9e05fc0e596a316da304c35585a1040101e60058f950bda202c41184c10dd23e3c28e814f02463d3c049856d0b7e25344a7890d27463e5c0bc80d10e3a3e6425b807882f3002c7ca851d03963e342388c030a3230320a7c00b1f2a3e3c28e880b10461ba4a1393e51a1e11c47c641238016502475185751f2a202c41186e9257a3ce40a78123103e4da419e832d02f2053499f412380163e547c7851d1ec610c409983511652048c674414f80164af479c85751f1e147440588230dd206ccb25880727ee049c5ec81911ec5016602b84cd24ba4b4ca8794af038e0b7c305823300b20d14b198dcd1bae37442358957025a254c3558c4880b352bc305823325a60b7ca87800d25ee5c1c0098027007a010402c814f03fa061c843907f20da07d484541fda01240147598ffd1fea1ab425b832f058618bc6624187a95e182c11992d305be543c0c38eff1dee3bac78181f5865e5784aea41878dd21334a57950f0c16605c11992d305be49740c3910d227213f425884c110160bac2089051223604b40e995db26ca0a9cab68b47191d061e0c886ad03fa012c0c3958110f221d44c68901065e4424aea90d0830f0b0c868956d09820bac81e414f85fe449c77d9083200208742d84059801a5c1ca57860b04661334a8780592106400489184c105d6140c8244059a95e182c38e957b001a4bdc020803d2e0e1ba4266950f302e08cc92e81c725a601648858f01200e422489b84b1082213041759119209e551438593c080b31e4c02c91091ffa3bdc83f880b03222fc42d0822a80b31e4c23e8d231016421c8028eff21a24ecc0c88441209a01645e1408d801639ac0068f931baa441c890838922621c74897847d029e5c1c38f808c829f002c8908f931baa441c1c491310e3a44bc23e937b1dfa053c258898511fe4dbca8b90cf03ea03920a7c38922621c7c0058efd0912421488a84bd1f260e24898871d0dd25b7496996f522420b7c92e84cd00ae37540068233095617e437a81870d5644b410092bb03ba172c98c811917ba35240a781be8713002c7c9910725a60b7c19a848d091244bc1959114866b002c7c98dd5220e003497b9707007a010480180e51dfa433c8b1819121090c7e28e9621271d0b060318fef230e4de435a82d3045646ec17282890572028c0b3831f075e4d9cb1f8408849b1384687418788a216d42f7851d27ca34f209cc47d0e8502f605e8200814f12342714067895e18bcb6794108017093419a80670272029c00592cf030d0016160800486fb26242e2424d80ce093217ec101025d084e3a587370c72372a0edc80b0be233c2071c59b0b0902f621783770bb102461be886e80cf0244005c00b00ce44a2048c1db066a002c3cd80e300160cd41c496b721ea084c86680bd0ad6131404884b30d5a1f5417e91048713002c0ed83350f3621bc05e81550b060df6a8d81c0817b076c19a800b017a4dec3cd40bd80160df489382130016433419a800b071243d405f80bc87130cd4005940d20021ca4882437d80164122103c7470af20ddc10385d886ef15e43dd820086871c74893405d80ba4a72190c32123d6473a19ccf170caa3c4a19ac00b0272) (ReplayFast.packedGroup 6 0x4cc136417385d24dc435c8173282d167e7328e470e4221547348511029610d427c8b3d04123382052c4892d25014624c867f045a15a401a85830b3a12d433584f908fa112448191c90d3215ec22381992bba12242fc871f2af60294028459d845a15a42cdc0c10af5164e38e85da8b231c8426242cb8aae222c16543cd897a0f322c0c7210bb500a601a80291cc915f62b784c925664c7c27493fa89b72f1c332441b983e30741c88c2484eb44f4892913f225e4464827804b0d5a12f413a43d98b3a245c2dc421980d6086409881372055086610c90b685fb1b84aa642d78bce101211bc62d0ecd086e17e8835105e314a0fcc583046e086c0fc95cd1c7d07e611b94af1cca543c266858b23ce052c0aa841d0b7607e47468e831c6605f427e81331656169457741f9839607e416b93b31c7638e4716880b0ec90b5e74484711d0e05e471642378b0200dc36a41f9812a16d40aa82d7295e08dc3068e8b0e4207e211bc15505ae1334a57841d0c16479c74a8e2f007205e49fc8e9311421c4c38b89011ce2397c11b8e8e85ab147423893dc84371c641c4860b295d07e670785eb1c7e072ca4c81830d321334a57841d03f2136c71741f98d321334a57841d0b6a5adc72f857c80ef16a403b86991cde133423984e3083a399a03bc58f1c7e1a647078e6f1ce213340bf871f0e26138c1198e73083a399c333865517820b54025807719aa08240fc8b311812086c61d8d1f105a346a03bc713047e10cc1b5836707b230ac68d80770dae209410085c91a3d0b561c7841b05a9163e0b48e708b0308b4372441d80c6461ca748fef025610720dac45d0b3d06062bf81811c4606540c98e431aca39020c0c57f030605f40c081b51aca38aa2bfc1151c1605f470444db9c5a388c26d8e348afb39a47368e3f1cce227c0254579899a152c2d5437d90160df2278c721090e02f493b874d26090df6260851d0caa4e8c488890f131a25442df85c50936071ca1986fa865f0df41974483899a076466086a708cb0ac405b445d85d24dc405b801b00be2cb4a5b81e4831b001caf741719036077c0b8406982f6063495b8068882b12d4ae843af899a13241d784650bea120a1d7c4cd0bce17ac2bc43a98ace5b2218fc22d006e115a16dc4af096e3bda169c4bb063d03e620a80f882d308b40b486b305b61334100857f07520b4c0b442db8d660b6c3f286e705a747bc38e960882d308b40b48b892b9a1d8a160d443104205c620a80b682d31ad411684cd040205c439c874b0afa05a411691ef05b6548caf48011002a13347f7871d0c920ebc15c4171845a13341008171058205a611684cd04020b4c8dd82b90ec605a405142c1845a1334bdf95232bd206bc00885810166172ca57871d0582123a20fd02f20fe4bc47f043a3a00e442c978904e8713023474b42c1845a47bc26682c082e305c4116c713045a146217ecc27104e309217bc04301410b562188cd4845b08b48f785a084db13f4590422d8e3a12642bd82d326c61a642ed822d088e570c2b2867f0142073c021869d0c720654a0d422da6c61a6443481310142010c31c41cf8b06025417e412f89b617e201bc12f043e047401b86bf0d32073c116829d0bb618ac13f80d70b06126421a84ff0a2230da116c0370d3215ec0e78131023a04bc259849909fe09b20e7c4990c7204bc2bd811d2d6e160c025819b079e1a120d4c5f518ed04be96785a0823b00dc34c8095025e1a7408e85a10cfe126423f84af008a479ca0386392d4217e200ec4af12f223fc00e87530891047624c869d006e1a6433f847f0e4a3594025410181262ed201bc06b0d5a040404681a9023a00dc9b182bd0c721ab4974403789664d8c2638553039e134416a80bf0b36180401b8570839f12cc9b182bd0faa1b4c4be91c90d1206de2fa8570823b06a408e848d093206c631485da835301ac080808d10de05ec374805d035219fc24c857b0d5a17e405584bd088d02ae049856b015504760358101011a21bc0bd9363057a1ba402e803d036e1324271811d0c1208b40d882f7098e14a411584ff039d0bde035808d05ee154c26284fb039d0bde310806b011a18a40a981cf073a0b8c1fa422d8a2215c420f85790b0e054c23882f6836f06dc2b88621007a18a431783a305c60f520dbc06b0202023443786e900ba06c4967822c836312cc31784c70aa617d401b81750c0206bc2684101a6c60af443786e900ba00f404a8583036e06c40978101091a543c27883890c420b8c116862f08b90b8e24682950f5646b48d982e306c64ee2278c6ad098e16c429484830de210e425784bd26c10e261c4845d888211742a98601097a13c21c4c6ad095e4ec44bb897b12020e242e186532df6192a1c4c039231108b61c4859b045a163c26785928abb352c2708d2088b31dcc295443d928a188a209c7392d2d100eae595a1278d0d7632a841280ab47ac31e40538ad6060c01d849e800f147425d847109f2179c2b384ad11fa240c484891b127647249c784590cfa16fc2ae871b0b22001c004805300aa100c3d6875506ba572421e88e30c261cc2261c5670986088a13cc3f90c72521c2fc41cf839e5cda057ccbb0aea0e14ab192eb0e5602bc096421384261b2c640864104f11cb69fc81cb0be222ba286c4b32d91142e28582bf8a1a4baa005c00b057d))) (q (ReplayFast.packedGroup 6 0x2bc12496490f7d02be03c806907120ba435c80af01b205ec7238e3d2e8a0e140a7406983da143c25b802900ee072404d8875120221c47328439011e01a47368e592d960c5c71480af099a01a40b08e72829f03349c38c3f2ebe0054b3e81d7029d0586174937108ba02dc00d805f290e591203bc0af2cda060403c83891cca143c03b816109f20cf408a8e7282c301a47468e931c5e13fc08a4077815e59c4a77869b015e53bc310804706160b2410a966d0d1a0364b0a967100f20e24732850f099a01a403b81ef03b654ec30b86430e7214b4b1884b7011e397c1c9816111f9076e69b81ef099a036403482e523ee043c0f292fe830301e40f0416180d239b473983a91ccd034e2b382d6815f39940b08e0f00f2034c73586e9011e02bc01a818103b60784ac041db895a10e403488712d9639b20c0c035015e01e473584ad00d201dc74c90fd0346026c43b91c92a4e39a2069d8011ce502be03b83f91ce101e606980af02c2391c03c8e0f0c1600a473980771ce2012c11986ad0f2d01e606980af00d209340d38e6d0d7a1aac723806900ee01e41a884311032060401481db1cee3a6c3cb8e9c83b7391c0ed82328303058470b81db1c3101e606c85ad02f639940c08e3f2f9601e40b08e091c8e0364709814b02660a4e2f784fd167501e603b8e731ce201e43908e6e8303391c2b68180849b391c06980af0aca15d471f833d0303024c732843900ee05847078e7100960b6c739802902fe1ab4260938d03e1034ec0080af899a01a40da8e47049a399406c8069015e57ac0c08e3f1ce60a4c73640af9ce601a473687f905aa169c723824d1cca05841a08e3f2ada034c0578d5d2c6635a46af8d6b096210421a0ce4702aa060414942d5849a399426680d902c2359c16a85b3287a16b43fc812d1a220cf41a08e731c8e38fc2bf829286834c3c1e5938685ab01a473681b31c7e05ec732824d099a01a414981b51ce50a4e723843900ee05841498e151c1212bc666429380ee0a4c3568e70852712c42608e47039610e49af8e28849b05847078e651c8e5bfc71f824d05261334270841c849b5bfc7238e3f02fe036412681b900d216cca1e85ad0ff20cf40e582d52c66344493c94d1046617c44ca8b64867b01a473642d59cca391cb7f8e3f052739a40348e6d0bde0b54733424d8c163cba0ffc24d1a8107860f6838881b3078427b806900ee05847368e0f1ce239cc06c83891cca04540f6c1991c8d04562b384c10d5a12dc0478439006a07b4b65972f10f623f404d86c9089d03660348e6d03c239cc26080771ce21ab40b08e0f096e13dc73280290872391c06c81151c7e458cbc396251cb238a443888fd01361b1c22740d9852638a434c857503fe11bc73281e11ce601dc73881611c1e01a473484710d9e399c39094e9046613a406c85bd070a012a149c1ff08de399434c8069257a39a40e9847126ca53a473341ff89ee01dc73881e11ce61ab40348e6d1cca391c21c81611c1e12dc34c84cd001a359ca8b890511fa241c4c696ed10f638fc09681ff0a1638a20ffc0771ce21ab40b08e0f096e1a640348e6d2e960af41fc8759259650dc11941e19cca391c04b81e109ee1c6438b8e6904661b3c737951709ce240c0ff893b0b6d078603b8e71057a0b0c34c92c11cb104e6207816f03c9025e0b08e0e80d305847078e650a1e01a473480971c521a641fc84b71c8e0e1c71f80892d4260d473540978a1e01a41618e59042a00346b3869907f20af472380472a6e59c408a8e3f0f6e39ac2b5809703ba0ed4ab482931cde39a424f8e6480d3391c34c806902f6064408a92b71c5101a6723806908de399473480b11cd615bc3028bf30f8e1a641a686ab00524a7c28740b1833202c2034c0690e4201a472387170a1e08cc73986ad2a1e0e240cc87cf00524a7a034ce6f1cca1a6409c8e690a1e0584328806901d904e634c8139069a078409c834d0d6e39a438c84030ade18142648077001a089419e85d901ce15f493b84db0372052c30293c707c20f0a09cce690a1e39cc73781391cc90cf6198833d06820c441a5450f80ee39c2232c34d099207642328cc0886f001c31143cd993a568428742f5896a0f32139c47d12bd07e626082f4834f13341004185806a066421b40779c8e1a6426686b502c2383c7328e6903f239ac096811500ee0af41668e5908a6061203bc69902c2383c03b8e6d1cd217bc73286b5099a07e4735812d1c7e0b5473382011ace1c74031845d016611ac194918b002e191c0d341f99cd205847078e65006a1a6426686b5040215940cc849f030b1c7473740778d32133435a82010aca058470786bf04e61a9c73581191cd2399401a843708de01da0b0c58f0b6205840fc846f030907e60fc8e46830b1a640b095cd1c7e39940b091e71c5212bc72396a11cd105862d88e730d5a3994735859f02c238a4b5b8043009602843ea82bd1cfa4b3c72c41618b3e39ac34c8e6526da240c8e485a9009606140b08e6d090638fa2d4c699099a3994aaf8e590c5e16a400880b3038e4d043e2459f9cd616c473986ad0d321afc732846f295e4b3c72c862f0b7238a438887cf0b3e08ca2dcce650d324b3c72c862f08de52bc2f296b7281a012c09f8e3e8b6305cc34c45a9ad6e027c0dd81af1c8e39ac71481f71c7d16962888af084db) (q (ReplayFast.packedGroup 6 0x14640298037045a15a40288839011901463748051006d029e0b0803680a71ba43358037045a15a402e81d70576111a01bc67f00ba029c0578053006e075c2ed848d0e2e0752077c4f30c1e17f41cd851e81cf03dc07785ac81b334dc8fb83a4814f00dc34e40538af6014c23e849880a700dc02e849900a6029c2b480e70d3a1abc23381b901b205540bf81cb03c6166c0978b5f01ff122403440d980ba035c2fc8575013a09e43a18518814f00dc053805c80a700dc02e805301b2039e357804b07f2065c32640d98ad2029e8f3869c80a7003401b805d0f6e1a7201bc4990d5e19fc01b8069014e15a42bd805d0352036201bc0370cfe01740538569281a03fc35486c30aaa014c07340ff814e15a496780a70ad24d8c15e886f02f60174a06951b006e19ac33f870d02221f5436680ff12f615ac48086230c01044626884cb0b32014c30340ff89661b344bd897d1202472431181b70b2d00de01b86ae81cf4b3c1e44037814e15a401b85db0e2e146206cd6b70095029e2bd8de10332160c02e80a70cfe0f3c35791630b42166c03482950c7659c4223804b07f23bc2053c0350332017406b867f0bb61abc24f86510aca15ac13c407b83c617e42bd84670d6208ca02ec3410c7215ec02e80d90e261c6403480a70d5e176c11981890cfd01762bd863900ba029c38f8713045a15a425a84990bb608cc028847301fe19fa02ec6390cfe0174288849901ce054c3048823014e0724133857b095a31f4481893b08fa13ec2fa813327ae5a141db8cff1676031c28d848900fe01ec0408c33027619d469740e7814e039c0c081af02220bac354910d08fa17d4282411181ce13ec13380a7031a15c426283e70bea04cc2c281110f26250c23b891f088204f42b0418d814e039c0d78267031a17cc0d882c6831b0fd42c3818d0bea09ca0d7c1af03a212b43d882eb065a11f407f418181ce029c0e7818083a3098c36141cf86f21f3c11541af8d521f3c2c3418184ce06041ea86a90ae2118c314849b0cb506060c084c706f218a41fd418d87ea0cb431484c48303099c0c085f707ea0cb4262865b0936118a0c0c267058e131a073c0a70aa218fc32b865f0aa618a43e785f701ce09cc29440e782f606640d740a7830218e41288267014e15a4073859109fe458c2bd866b0e420e7402082950456079c245840c81cf126405385690af618e4128826709fe458c2c2894312024a0431085a100820b8a053c22d0e2e029c27980370d51029e12881530992029c304929d0e2e08b431c826701ce00e427f86af006e137c307850708e2045a073c22d01ce1b0a0a9c18d0ad208b40a981cf0cae00dc38b8536839f054c0c68569045a12641a0867f007209342b385e705ae034c0e8847f08e201a438b929d039e089216bc26704a31c5c06c424d863e1c5c28f415380ba19fc24c8153068206342b4824d04a208b42ed846700ee1aba128c26700d20364a61847f026a240c49d8719067a176a126c18d0ad208b41a0805d0cfe12640a986530aa2195c3118037120614dc8e483dd0e32197a0c6c341093219fc0c680692986240c8e484ad049a067ca4f8466849b09440c6c389049a19fc24c83410ca618d431b818d0b860b5ca3885370e421c7432f93df0cad0e26126867f09320d0432986350c6e06342e182d728e214dc04784ad00ba054c21c951711fa5b2c38e865685af093433f84990682194c2b3855108fa061431f424d89320d0433f805d02a60b5c0cf80350bb6093423342d785ae11c40cf844708ce51c428c811503010b5e0cf803505ad0d0602e869c84a30944034433daeda08ca133c17b033e06be4378568817f02fc0d7814b15e1098e3e784c4844b100431792cf07a1073e01b86d0831717941d784e2823b07540eb400b845a15a437c800a80bb15ec31c8583031601a402e8519018215a4116811c80bb19fc0c580690932017404e80c10ad208b423f82630c4e17e20c5c49900ba073c33f8713044a15a4a04818b0e2e1c64133847108fa10a2133c2630c4e15542ef86eb095e03fa131c4570f0a1772112c467044a12c420885ef2d0a146caed8446844b11f438b85da839f126402e81cf0cfe08b42b4822504c6122422342638b0607520e7c58300ba12640e7848d03a9073e0e7856904c619fc22382258962104423341cf8316073c30784010a3e133c26f40ff89fa04cc07f411d823a1aba0eac06b00b21462073c0370e2e12aa02ec4990af61814264833d0ad208b402e845101ce029ca04886f039e06eca87846f03aa137c20085370f0a17f20eac6050ade13240ea40e78ade132419e80d900ba11442b4822d0c0a1c6411285d901ce03a40dd84da80bb0cf42b4822d0d5e15bc19e8569006e099c06c805d0c1d099e2648266867b0304034830d078218e40608069032212c4302950f293611bc2ed867f088e146463e93d711fa0024b3b430d891a543a185c5ed0d2d061e2fa81868353066c0d442d781a6119a097c447025e119a16ac4e11795093623e80d283db0c342d641e18e961cdc28a41db811a135206cc0d90ad2075e2cd80688393160411941818e3a1aba0b0c59d00d1053e2708b3a81b3146401b822d0d5d02be8f38568812f0304034c0690d3101e67f78245234d01a6034809680ef10f4a93406980f2143c7328077039201a41c48e610c5e) (ReplayFast.packedGroup 6 0x586005900124ba04f40e3846f02b34bc4824415380d2052c0988af0827b002c02095208277008c8414129801604a4241955f0381016e02d813b02d204a209dc00b09ae04ec11f871f004623bc09e84a316ba0e3c04884330a2201a41b3836b06be4b4c389871d014a0394b7a82d116ee2f445c58ba3179e48ea09ed523086104ee0b4813b025304a40df413b801604ec26b83970e3e23bc25185110e2605c40728bd517a62ecc4148232827705a400580230a221c7c048806924ba4aec389871d2426128c0df95a101ca2f545d9815917a104be0348091a106030477d405b8046420c00580232242400488282ff03ee120c824403185d2002a011c11300620244008400f801e60b2008c00b022600c401184d7016600440509829013d008e00580690062044c02d8137026a04eca578511025e3f9409e955f02d23f7ca6e80232a9a18bc0378c36827b04bc2888feb00d207047f192e1031e53740378b76827701a402d8137026a3fac0898031001601a430482190bca04dc817813509ae138420e8fe708f23f942b58069005e18943e781690b8d016e005803109ae016c04f80a3002202d409d800b0062135c02d809f002202d4288813d25c2028c0a58113295e0bf40a981610512398c81985110296351c07286291679058600586a112e60a9c2e981a682a700c4a49805b8296144402d85cf01ca01a459c815309c248dc59585431681054e57c807309c22caa02dc00b0a2200c408981c102d2557c0ef814b09ae16d4a57954d01ca2cec59e94dd15f2054c24387170e421a841038b4110362d14415805a82a7148c2fa912a80b719ecadc8999250a564c58d88b7077e2d0c02d8b20827b052c07285a48277172c15381a6806300c4bee800b0276054c30481dd022606fc25180310a2204f40a5814d232e0dc492e8bb317a217445ea8159905a08ca09dc00b02a6044c0df84a3006204ec034925d0b9e1444bee8bc90a8a13845dd41538016077408981bf094600c40a98159027601a492e81c70a225f745e5820b0aae40bc7588edf25e23b620a9d1970a225f745e581531765056608981bf094600c409e4153841e3b5209ec5112fba2bc209dc137026a3ac2089c483001500c6018811320fd00c609e813b096a044c7fe80310266061c822413d812a04a209dd1070227002c04a8511022601a495d8899037e04ec09e808d2006002c92e81c7257612c482591332d421a7c389846f08e217ec19a911a827b002c92e81c703ba4aec27c85f5179618242e885cf04662f54aed813d011204cc8238af108e2465cbb18504827b3f547ff8471023504ee005811300d24aec92e902f02763f8400581c702b2526497880c90596228209dc08d006e42fa089c09500d603b423f80c1096200d47f484491206223404a8fe1022604a4817412f9fd2426c0f585008253002c660842511dd04760ee930480f7586c0054051ad4a002a00ec03700f640bc028830d00d200748418ed5001a422c1fc87b71fc203f627e82b4803b0144a87848708de422c006800b0c0a15bc00e8bf30f8e0c34034802f069a1aec35584d70e4202f4a79857c803b002c1868069005e135c2b786051dce3b9476d801d009e242ca7b851b0e4202f2028c00b069a135c2b78605256640bc07e8051001a1c8c6a787b722d64f1c0bd84f7023a4974969950f03ba4d3498c872705620abc153846f004a10ac29183e5004e113417d8903111a562c7f0411da78e13dc302916b02f601a4845811d21060ad47f0411d80d23b747588ee305c204d40f4405180a206f4077867280a3002c07e834d09ae014415380b481fb002c3028fd3295d0146005834d0d7603ec26b856f0c0a4acc07e8215008e02bc3c1825b00ae018402f805081fb00340a1817b01fa04465a3823481fb03f477290b320f6114c86140fda11a3b548a09088815f08540239641015d03ee5fa91fb278d03be005860509ae15bc0de878101d203f2057c23d0285029e8468ed521161964844407b80160d3481791e7034a543c034846f259e359402e848f26f20a9c051908902f63f84841849d046e41b202ec00b03ba543c30284d70ade13c2029c00b0c0a135c2b7878101d21fcc05e40519a6e109a01bc0370782002c26c81b4806f002c01b81731dbd00de005803725aa01a201bc09500d603b2005c0370e3a029c33f80370e26002c03581db0932014411685692bde240c8e484f900a61c7c00685db08e612c402e857b0cee08cc0c280b10bea597c1938565057a17e4191804a80a700dc38f871300a212642ed8473045a15a433f82332bde241442f857b016214641ae8844801700dc389800b09c2160c116811d0ad1002e01b800d00ba002c264856f25661c0c01b800b099215bc95984608017029c057807b006e1c7c02e80fb09c6002c12e805280f70144228805d0a620fbcae085092a65002e07d800b006e1c7c389805d014e051466185190b1601ea005c49900a2114401b871f0e2603ec33f8471015e08b42b4897309ee545c47e891b001615d42c5807b01dd002e01b822d0ad201742d78bf30372002a07dc0af014e00dc38f805108a2017425084dd0b5e16acabd80fb2b8214f433f40af806e1c7c38992530db2029c057807b0a3102be02e803f257a04b466184dd0251014e8ed958718765062028c0510b2600da028c0370e26))))) (q (q (q (ReplayFast.packedGroup 6 0x14022400983721fcc3c0400583b241140019107014a01a483f834d00c60a248f3816103623ff4885870b08da03a40dd804b02d24b3c88680052191000e2c180292356000c83f80092206018c0da81b100a2071c88290450046547419f80c700d2030477b8043006718c40504009800600a401981d9208a024c2b5813d221e143488680090b96103a004c029000600cc0ec9045012615ac09e910f0a1a44348d5907f038e54740048909061a11bc38e9267221504f683f81731dee03041df8068808b030477b403385ae01a4001907f0052030477b8113208a024c2b5816902e6062a001d07f221200a448485830bd604f477b9105006601a409b96cd220606d40fc81c7221a000c02180451ffa039428890c907fa06540ba9045017e012a001c289005224248849105006601a4b66910300c60e740d881b5027a3bdc050863300522424882803300d25b3488181b1027a3bdc05081b5013e0a940bd81f9221a12cc0e381370bd6160c7fe80e50a22052ca4f83fd1636250c4a49045111622c405f800304220e440254033a20a04f477b80291236372400682d7007a071c1c196a70065062e886850d221d04f604b802912360b5c0e391052d4e440c19f848903163ff409e910d2f9e472a05cc48705f500a683f893f220a0eb477b802922120bbc7fe85670172030403482d70e3a0cfc0e3910b22060a1c168402981720eb477b84b5011e44144b8893f0b063724006802320fe03042fa8069063e1c4c193871d067e0de438f82df221e4114885910308de08cc25e865504d615acb1b843b0842238431087c700961aac01486e681730eb477b9105127e160c6e4800d221a0cdc884802320fe03040348327067e10341bc90452206442c23780b904661c6430482f5221d0cde88683ad1dee12d40479105127e21c46e4800d05de3ff483f80c1033201a420a82d7067e0de40e3910308de10ec19b851d09760004a1086c52b010eb6882893f02d2443425983ad22120fcc02596b71ffa527c0ca907e87e70eb488488db20fd0eb62c18023022641fcb5b90450bea0fcc02541f9923606d40e3871f046607e4168c713221d062e2b3871303160ba4260910e805305a477b871f005100ce24491028053441c1688233057a3724006910d075a00cc01490c905ae0f5418f43ad8332560443b91c901720eb48229755221107de7808ec51e063bdc7828629085207dc75944299dee4cd4bd48069067e3be2212d115225e3bf489981412261107608c8efd03063b1220bc71d091d103e35a81a6881b12341bc4403844a4a5210dc21b094d100630b8bf483a35dbc6174107820e335c0e8400b883a002a1bec37d00150b06160800a87ff117400543fb88ca002a0b8c17100150e1e1c3800a814b029400543f5ad56002a0d3c1a700150d361a6800a87df15e400543eb8b76002a032c0650015097e12f800a87d31c14005427d84fa002a1f3d64900150f763a2800a87ab1c9c0054017802e002a1e8c6c100150f3eb31800a87974e1c00543c988d6002a154c2a900150efe96a800a876b59b400543afa61e002a0b9c173001508fe11f800a875343bc00541218242002a1d2d7b500150e8eb49800a873b3fbc00542818502002a0eec1dd00150e6e965800a872f5bf40054389a79e002a1c1d2f700150de6b83800a86bb53a400543419bf2002a19fd70500150cf6b19800a86734dc40054335a5c6002a196cfd300150c9e95d800a86475734005431fa5a6002a186d4af00150beea9c800a85d755a400542e9aaae002a173d42d00150b9695b800a85c74c6400542e191de002a16bd25d001502d605a800a80c3018400542d385ca002a056c0ad00150b2e173800a80af015c00540b7816e002a059c0b300150b1e8d3800a83b3076400541d383a6002a15dc4d700150ad6269800a85131334005406380c6002a118d1312272446c118900884f315b4169411d801604742dd427383a23492135c7932655099e15e9605022104ee09d826716b220d45944267904e20bc59340d18016034408496b10165098e333800a81b73c0406d806884bb002c2c5820702e109461ff913c849b002c93b81dd2b8108f62d993cb0b5908de77d821d843a449a11ad115225e44b489991311b864482116c37117c901e600584cd00f108ae5808afd0a7e2bea112c00b00c209ac8d3419b9dfa012c0cd8ed48043008476f85e71db90866005841701f202da109cd9d070507fe1a2833f03c907ae0f3823283d3002c91191a683cf12fc0f38831105620dc67d41e783ce20bc41a8d5883cf33dc4138cf883c70fa4afa83ea83bf0eac76a412fa59e04ba0edccab195a20c465041d7859a084c37c41d5981e002a05ec00b099a18142b780bc8157060c05541d18aba20b466c41cf9d963b6c78c8f1b02363c320e5c06f16322c741c88b26805b002cb1e861b20aa069a002c27f0c5600b445a800483930cc49e141b780161ab403184d3101617b437b41b5a30e002a0d8d379001506beb68807100e62ba20d2c3391e19063e5798af10a722bd20c6c4bb2d9a14742bb890e831311ec91c4187901611e428e81fe80bf002c02f81d3016506160d2800a83033b3cb45918321d9058600584872d25054e1d1912e82772d4c5a888291645016e005805b025223bc97084a30046144409d9105224240040b084ff02a5) (q (ReplayFast.packedGroup 6 0x176000913322621d3c867404582e6001a01bc001222a4214890912d085a412a015c4ad300900460e5841a800f000c00380011df23bf40088eff087e3bea008c0071daa000c77e800102263bec20e96c31d89000e00780070512479c008802b006e000c77f81dd017a18142b7811d24ee1c741ca84da8007001c00791e7006e3c1477d801104663be4027800108ea000c40585ed031a09e40e38364806f1c5c015c001000e003c8f3806b00561c4c0ab88fd12123be477d81ad2d9a3bfa015c0010512001c00791e71e023be46ba800d1e0a02fca2381d71dd50046003800f23ce3be439087190e3e02fa007c0030022003c80340118e2e000c7ff90010022400c3908233000e3acc8058037200a1c74015403780063ffc80080112006001c759880b0dfa17b40c6856d038e1bfc7ea401180d600042c1843f00224012007c003000e3acc7ff800f02e6402a007c0012f42511c80491ef1fe9001e001800701823f82003c00f000e0254060804500ba423404e83c1011e00dc048408f85121aac1ff81a680bb0304022908b000e0a2400097a10d5a42243908233210600dc0aa8397014a030a01bc583000212c4047902f056600da022c0c11b56001c144800d0e261c7484481d70089001e04a806b001e03b4060800721161c4c060908d1b56013c000802f001a1c7484495fb008a242c47f825f0c420c52003c0c1012a01ac0768091000200bca6184f9087e241c843887b000e56048b183f920da5d541da902f1d9a4232007c0c12101001e0bd82e50231000e0018007001e035c02d912c801f003c8418007001e01ac891950f00ba0d0c247405d800e003c06091232a1e01ac35f8efb035a00ac247400f800e01ac007805d0182030e84383fb205d0176061950f082e0172061d04d06463bfa02ed50f07f606b42478ec50057359402e400f80020374003800302aa003c01586bf006f0074843402b8002001c00180dd001e00dc015888d1206030c248948881870374003800f0002000c01b802b111a21b4299847509fa00bc481844d110e2424b1180c280570004064813509fa035c017802b0dda05ec0258053210d030e000800700060374007803701fa0324049813509fa013c23a802f00d610e4443888d1112242442c890310da24e4a88845b089a14cc132851b0442030c4408885117a2584bcf85630bca17fc1868823091e02f43af400f812604d400084fd009e11d40178439305a05f4b5093b3001e221c44688890ece1244257890910da24e4a88853303f619c42b1835b0eae098206ec007000601ac0009117222a4204a8783fb08de411c889848f2d421c74257911a800f001c8408001000e000c88a91130c4e030482383231df1001e000806b08ea001c27e81350d2a03742f28233033a0c3205fc0011e023c14bd08f02800f02440008003000e02fc390823301ba1c848418173046644a40bc83232091037623a84fd061502fe000847501ae448407281350d2a17b43b84007800602fc0039120817f000423a806b09fa04d434a848f0bca0c32003c0d7000d025e00090d3238e44f2022c00120da511c846400780020a2403584750b6a18640a5848f061a182c1198219166e202c0b9912880070004001800588ea11fc88940038b06035c02d800109fe00bc0029087032a001c11184970b06035c02d8003000a421c0ca8001095a13fc098828326da030477f9117000e1414481888d127623f4484806b2916146c2889123029602fc1db8b3b00961e4407a833b076607f411882d921a1001e2c1805b210e17d4891400580024db448191c926ba42046d48da5000e420a001c00126da240c8e4888d11fa242406b800326ba107c840902f0976056cb70400380024134b329086800304f404b910d000a440c0019107221e1ab40008069008a442c0c4872305be182c163832d061901160019107008a3bdc8f3910f012e037402e81bb00a503761448721046644140008069000a440c88480a587d608640c34045a21e0114000c097221a1ab483f80052206000c8838dc9001a01ac16b831f00b2123416f910508de442cbfb8dc30caa2614884864510e60fec0c28001208a3bdc16d817f03e2041402583d52191025e882871f20fe08cc06e9109014a000c883809706a23bdc8f383231ffa279c82281330e5903760028003220e3724302856f050a077438f83ef24ee02f2052d07f220a05a477b8003220e1fec002809722124f1c142871f049a02f204bc0052206000c88382890a3a17bc38e871f221608cc23b837d27ba443c1549044800b000c883800523ce3bdc19f8045812e41fa014c28900c60e740da830d06ba0754b58860b001604ac29693650e3a55b45e39658800b000c002806909120ea402c910e800b000c883800520fe0c8c0224005a08a3ff406480290096531c00291090ada06d40e3815d1142222c8828063051241fc1e481332f1e04ac86495db00d203049678ef6805300148848003220e00a43f987fb0466443405290450ada44140db83e7221d029600291090006441c01487f3046641fc2f88ffd220a04cc0288489090e13840a5910b2b420372028c35d252e55b2014c00500c6000c8838289036a00a4af5970903a64d941ae848707b206c2014c2890052138400540298006441ca4d806920fe03046b28ef6800b06d483f80a500d2) (ReplayFast.packedGroup 6 0x11b40358005090e5374004806d0bae01ec13f8c4f18821a1c41587910466004438f92f5003a082c57f407d8012000c0da828900c600dc236812b000a01ac1d294dd09c2121c000912f22564484842862d188204dc1078aff23e2308a036c0012a0616ac897912b224244b4842862d0bde310202ec1111b4d002600784a9081e010c00290d7000600dc1d2848721a64334270846f0512018c236800f095206d40e380010e46435425791cf266a0c8447e87c700ba434403d906d207a046c34f90cf1fea00248f3811080bb246c28d81c70b6a1304a8185ab219e1c548364037801e12a40218005000606c416f81b5038e018c144870b081e121c3908469234a0e8c119851b0bca00dc86b90d521a2202c260832e806f003c00186bd03621c2c39097ed0466121c1d182a70d2612a4207805d27c21aac0028001005e00dc036847f05fe448c4058073189d01b6000806d0c5e44e44058c83045230c2036c0011a3215644059138806f003c02180030d7a06c438587212fda08cc24384a9081e01749f086ab000200bc8a191290c5e11fc2ac400f8086001400181b105be06d40358001006e193c9f0805d001e19ac240829d00da18b413f89ad1852312c3418491092a117c2708971187a310448e853f0dea44a2036c043000606d401b800f0cd6191c02e81b104ee193c00282df067a000400690d700da1c7c86a81d5136a12bc8e793350d5a13841908905057a1f1c4c682b90dea1bcc9a484c110124344008842b071101b6002800f0cd6010c39181691dd6001403e400f800606d4002806305120244036800f21a50246035871d02d2036a036c003036a00dc031828900da003e007846880db010c0018005036a071c000802f0c8e44fc892913d08fe49d415e806d05860ae478083851aca024202ec043000a000c0da81c7000200bc3d0871f10a2211c02e868f227e434c89e91252b0e1ab423f9695057a01b416183ed2c0a3c040dd809185ee054a02ec0430f42211c41f88510e3e000c19e81b1036a003413b822d0f224f84327800500d60004335829d2b0e51f439b87a70692017486a8251051a313460d8c2315fe313c3b0820906490176240866b2d16473c9568680806f018c1448036809f067c7f04045ad16376200bc19b0096068c0cb9084800b000c002871d036206d419e8063051200340ea8713002e0114254832908da4754b1e9525059a0f443a5816f0dce016c0e640458006570c002401785121c4cafc95c3036a0cf403183290ae611b400b85e2800b000c0028487074a1a3c0028003042a121c1ae83a5036a013c2e7828b008e4b3c00181b5090e0d742e780630cba05243a3944300d612740a587210512000c005835d036a173c00082330c1a0144218804508fe0242027c0050006121c1864045963e2cdc4168b32800b0014021c3e7000500de236800f865226d2002c003036206d419e80630512003496782d3001e01ec1c48005077618142b792ed2f5a0a9c39180fb08da02bc29385d701d206f41898d4f08561e7c42b400580060cf40d882d3036a0034007838900c601ec0ee8215259e01ac000803700b6011c021830900963b1c0e1812f014e04dc022825325de0af431082490009011618485e106ce036457591dd235e0e345d84043801e016c023800303ba06c4169806305120e7419e806b001a0b24a7796710bc25fcc1cc810b05920cf40d882d3036a00341c4821500c60a2409494ef2ce21a34209836708da05242eb8011080207ca008c85703d5003e10a800303620b4c9678063051201ac000800f03aa11bc008857500be18449e0849d02965eb415382b108da16f42779365082606cc053812f0086561c20182548087012c00084e1078621ac14980428023000c00781d508de06c416992cf00c60a241ce81b500d600440f289950392127409581ef08da108c38586630e6e07843d3804505924c1c12a83c5078e13842d940458002012c0de80a7025e063c07081931d65010e75983f9201100b62578320802306c40da833d00c600340e48280801f085400181b1259e06d40e380630512000400780370022011c01283cf252e00b42364011800200448018efd209603f489040118a5e004201bc48108fe4492008c001002205648004011800200bc069900507fa4132007c00300c6000403586110a2212740a580e501da024423f8b2b029e001e2f385f5210d00160fb8efc8007001c967800700d60014247830d008a098c00791f302f65034b5b8003053a0044027816904ea10d41d3872280570a2416086bd0f7a069a00cc01901960f22008c005008a001c007804301420af40009119223a4cd40b4911a800b0114003800f2d6e000c02e80050bca0042002c005000100460018007001e5adc022805d0096503401580110c1200dc2b387b48023001c00796b700860284001804500ba00ac2b281a70556012c03582890862183436e81dd011e02949c080bd017e476c00881690cd102fe03580070006003cb5b804500ba18340ee80bd0e3a56b433481d0817b0dc40a840a584661c74270866904e5023e1bb817080bb0a24186872107b61a84119843104ba079a015c045000e003c02180a1057a47cc0bd96b7009650340018001005e05a4967802b0c1200dc20291132246420c82491290202449a015c0010cd2017420282ff0055))) (q (ReplayFast.packedGroup 6 0x2c028803d0171055e305823282a7010409a40bf816a00341448057020200fc14080c5088601b2033c057067202fc03340d98022036408884311b3903660d981e2819756b4ba8808a817f03142c180592119019e02b860b06721c8c008c0030021014e01f806c8057032c06c83468023004438e806a8023019c1ac805306aa1d6c3fd80570e260a2438f871d016a00ac05983c91742054c5f584e10021019e02b87130eb6019c144871f0e3a02d41318061005602cc1ce83c90df210c40e4977d02a60d143d4829b09c201b400a80bf0021054ebbe81c900d2022c02096d4827b524489284810279054611f8432829f0034144839d2c0e02ca0a5c23f2ab1052670086591c0502fe00682890fea1b6436f83530a9500e627c814900723afc05f8eb88293034c3308404828f02348bf41458006015a017c02f08fe050e2f9862480c3018416982c681eb089407a413d88f6456209bc0dd026b036c0364133a27a1294828413180ae037403c411b851215ac08d8183038e506c02b80b2823f0cc4092811f05f201b411c8442818f449405a82df12ee25ec48e8901018e3bec1c991592fee00c48b340c792f6248c48089772356449414480570166071c05a803d013e0284036817b054a09ec3418031054e4c241518201049e00942b28167238e031c0ae905c825f069c20787010e450476002804f83be013c84240d580ae0a2405980b504de047402080c925de104c09782a3054e009406a816d040104be96d811d8a22044416e80e517150276124800080cf0a24281405d815602e477d805d00ce15d40d380b5061a031438080870239019e2ba81a7016a0274033830d018a1c0439188470239027605580b91df604bc033c60b013a02ac05c8efb00ce047202ec60b086202d42ba81a7054e1384380806700b904be05a8575034e0a9c18680c50aea069c14480570166074c05a812f00820abc012825702c607b2097c1111bda47f2033c28904961f1c2ba81a70d56015c05981d3016a10c418187ff236a1ccc39d87750ed20b8c15382af025e185412a80670762058c2d3802500fe0c32033c1111e123ad487e8eed09fa019a097c37303fa036c088411d815602e42ba81a70512015c05980b51df60a9c157811d0c161c8418685ab0b5e4d342898025008201fc0888ded161632642a08c92823b02d42ba81a7054e10c402e810b818a1c8a02ec72301920174aaa953f011503a607f835c817315d40d3828900ae02cc0e9839d016a14c4296806b01fe1ce43a3874b0e3a032439080b9074a208408882dd063610c43ff868b0562084a055c1130155039e05a822f26a902ae05580030ade0aec77d8057016a18140ee950f073a0d3403180ff0e020244074803f02160374073801f048903a61a68605037a03a4077842e821702d41a6950f01fe00342b7860500c6015c15d839d0166077401f806d044a109c1c482af02860dbc012934d0a4902ae0558efb0006015c097810b023a008a097c3391da5047602b803f04b20aec05981c706723b9c6c1811d1e2d04a623781008217015c19c8f2a81573bf40e18ec70156042a08ec10108de046a085cefb00463b54781871f0e3a08cc1a8843107723c043c98bb681573bec01182bb0d5a00340008ed51d8a35d402580ab035212f408080ff1df1032602080c9018a01f205ac28900ae02d2082c057007e18c405a410389c2040602b803f016602d407ec07d0c2a01a2035c0ff03a901462708050809301ac02440f580d60a7a076c06b0531020e035829c80d3020c034407d80fa01a2036c06d00d1022e045806881c3051403440dd828e01a206dc29100d10206040806881b30a5c03440cb851e01a2064c29500d101fe03f8068818b1234034403d807a01a201fc03f00d10106020806880af015c03440c3a7720fc2060d1f9079902fe23884c2817b0aec1a540af84fa0712014d50f005100262c180088033033400c408f811e162a054c7890459029e34881e880170ad40054097857605c2048c2bb040d016602c8068810f1b6c20040858f5e0002041c057010901f602b808680db015c041406385764aca029c2cb0701010e00180c4806f0764817402d867a37da00ec33d1b99003e3f9875900a64f1cbdc934d05cd002600e8000800b0eac05481912005000e00280030002003c3558037074a11bc243800900c61f1c36c828d005a000404b913d120a12bca83402d80c6000c01b83a5090e010c00786d90e4621340048001051a1f1c002807d00d65374270827f1882308c107908b005a4232031c00f0952103c0008005001e000c01b83a5090e01f403684ad0b06002403594dd09c211bc0d881b500c600bc146844b120a240c42f893b012209fc6208c4d0d0e16242c6839f186e14449a68103014b0abc01240918512000c031846d0a360e94243846f0002449484481370bea1c6a03ec6d7086901b6004800500d6000c01b83a529ba1384243846f0512018c236800f095206d40e3833d00020034036807b00fa16ac048828d0c5a0fdc892904f21124ecc8034091800600dc1d284e1001e12a403e85af02f616ac144806308da01ac0da8005090e5374004806d0a4e01ec237833d000200340489125209e422409b8767057e401a048c003006e0e94237800109c2003c254807d0b5613dc017844d120a217c0da828900c6) (q (ReplayFast.packedGroup 6 0x18e050800300790176004828900ba08fc411843117d6051405980632d6e016cb2180a280c70024144814501660b1c02e882302a20da40a58beb00c608fc4048003011601b406284e1007e04bc08e805b135213aa038c28900cf0514059406385120174411836b02a10176411805d00ce56b46548073105a018c63f808f014e03d4038836d1619029e004808f246a56b46518c7f001a0a2402b80b5016604bc2e580a70c2a1e346ed866f194d029e02b8225016a04bc2548289016601a400a804105360cc409c82b8811f002491a95ad194631fc144871d08b2322c222800080e7002402e88232b5a32a491a8067044a0a246338c7118de19e4039871d07b61164295838f18d21dd42a7844518ae267ca36821f1342266c48a88cf090a0d3c076836d160501cead68c7118ce0034144912503aa04f42ad854300ae02d45818c6b01661e3c30a406790461a94270806318da20ac4138c71243e31ca031c829105e20b464f921119390176404882300ba1384031882f105a327435080c080c7018c4118b03182a31b4037882b104e031463895a118e5018e411806318da20ac4138c71251e31ca031c823105220bc4169731193d0176001800900c60a2402e812100fa00fc02d9751001220b441788230c1a3272031c00900ba20244118c1518ce01cc03e803f00b6018c638882b0c1a47e2031c28902425d4202ec0030115014610c804d8512023c40b83110e12175405b404585121c4c0474033875e006c19c401380260ce2014c009015d004e00d83ca8013000c0044011987656b4036400f84e2101cbb4400980ae00440148289001a018418680b3018a002400780130ade018c1c48153004d004e0048029061a031402b82890166004400983c90196009e02280008027003c008802900ae0ce418680c50e4611bc05a800d051200cc3ac812d00be0ac481b805d00260b8c3a0878928aa2e1c6f881492249004e01480330022015c19c830d018a1c8c3ac80b5051204b4158903700ba15d407f83eb001e11bc006833302a602ec08884f700ce004c0bb817b09ce0002007c05705120e7405980330052003c028977c801f0c3403f801100ae0ce40628723051202cc03080b5001a0d342b7806302260e2415780dd004a003c0774009802200a402b8339061a031439182890166018405a800d0066009c1a6856f00c6044c1c482a70562002406e837b06c603bc6a783e480130044014830d018a009c1a686bb01f602d415882a700ae0a24059856f00c60184006838903ba002419c872301fe0e740198153009a04446a781f5085609341f2958700b308dc5928d44809b32641058b0a804f0024008802900ae0ce418680c50e4602d41448033004e15d43ac812d25da0a9c15882af206e014402691fb010e16aa028c0b5051204b41589037055e15d49768029061a03fc1f5801100ae0ce4062872301660184006974900fe016405d404d861a03fc14483eb08de00440268041026a095c12d8d550b55013608880511931009e014830d01fe0a241f58009018a11bc02b839d016602d4019801107925df40e48125019602fcb6a802700a232640268c4080a30004102820b049231945a44027816a015c14480b3039200a418680c50792032cb6a8011073a5df409280bf01fe0fac00480a70066009cbe182371a8a08dc10585ef04562d545ab8675226d009e014805706720c34062828901660f240658011006604446a78a4b057a0e74bbe80b503925b540368015004e03fc0538125017e4eb41a280090e46071c237800d047a16ac0bd84a90aca0ae41ba805102be22844808393089612bc7814051a09e41248269053050e411a004c0110052015c19c830d018a1c8c07f80b505be0a241ce80b3001a00cc6d5805100120fac05d83c92efa049405f80cb0a4602e48458ed501b30b0c83640cb8082173205fc057086a0834020806c81730a2400680110e4636ac05c80bb9aa204b42ca87eb25d502e6008977d211a02e405d8d3b1a5a14ec5a640bb81762cf42a08d288177153429a8b48817342cc8518edd02824492004c011001101460088dab00a20026089800880a3015c19c8029061a03fc062846f0512018405a800d0022014484480110002422c840906d1b4a42346d480de80cf00a402b830d01fe029c0088289001a02d403080512a9a4eb4062839d01660164157812d2efa0724b6a806c80b3009417984ed269a0adc0e4405180ae02cc0208215004a0bcc00c813501b6144c1bf4033807a501c0508057051202d405982a705460d3417c83c88053015c1448605016a02cc02883c9024a00a401e80328053182c302828900ae01441e48beb01660e74bbe83390052055c04780b50bca00442c184e101161c8c3518067054e0c0408380b900b244a205cc00100b202ea033c05705120e7430280b300a25df40ab833900520f240e4860b17d61384034804100221c8c04586a3068a049405f83eb00ce023c05a80b91b3a01a4020858301960364161805921ad036602c8f04819700442c18059228502e600883010b46169c46b82b107c604441a881fd15da4002028c1570512015c19c80b5025a0a9c15884e1206e5104144805f0aea015c1ce80b30c16023c00887230196032406c85a702ee004c034824300f900a61448057016602d4302800d067a03fc074802901fa) (ReplayFast.packedGroup 6 0x5c1c7831d11ee220c0214037807a546200bc01104661c7c004804b0006000484580451daa005c162803720da03248448651210500de004908b0096011476a82c5002e42146d5800300021ca401b8fe0808b0024025908521161f540018001007a4b3c050809f210641b415e817b034100de01f8057051202cc05a800d01fa11bc06280330a460272019c03f00ae04dc140402f801200f404f81c10037015c14480b3016a00f4050809f054e059c1004013842a0b24175401180220af403180030012006c0278033005e004415e86b50dce103c38e840903ba11544118013001a0a2402b80b501660b8c5d085cb03ce052c02a8369037e128c04740338036000400882bd0066013c028804502f6000c0148049043a00dc01a804f0022003414484f900b60b0c08b8dbd0251016e00682891bbe039409940498052013c76a8efb1dd63c1478184f90c5e038a022c05100220af40198289104601242c58003001200bc144882300aa183402240498012004400d80490132107476a405582a2052c1b48052809305140288011009e044415e8033005e0a2441182c701660e7402481e327ee000c07684e50b960802028c0090022013c088801b037e016c14480671046004415e80330512162c017804f039205441f68b9d0145012616582b103c5006e0308011057a00cc017804f0512208c028811107360e141c382cb0b16078c0d5801b057212a40249635016501260048011009e01440888385057a01841cd82cb104600cc14483870b1600bc0f181ab00360ae40568163004a0124085860d2349006e008804f005e0a24411801b002a02cc02a805d02a20da404b405d802200bc0278267173a017202ac05f0296099c1b084270e660c62028c289028a02cc1ce802f00220af435a871d0dce044c4118013081e0a2402f8061009e04e40b382b92726078c00a876b086201740f38083236e1384034404f809e004415e802f104600cc00180c92bfa1c8a027c04f00220af402a92db00a2208c009938100bb00bc0f384e1000601f202ac0511046004415e8215002600cc017828924c2079c34d87232a4a103c0a280b3004a172c0b540518512208c027814b0512208c00882bd25b60d7c0a8404f80060102017c009005e085400882bd001a0a244118145000602cc06480410196013c3dc854924be096a027c009042a549415c8803017e021c1f4404d88de040419e80851ba100ee144805701660104006806d02a608946e88335209100be00882bd00c600ba01bc0d9211500be0048011057a00cc3e38001006e3bec7828eeb1dfa00ec27c802f1e060154a08402f881e159427c85f3005e24ac38e806b0abd00de0088037043a002400882bd0066000401b804d104602fc3e3800d0512000c01484f90be6124c4a189012a2e11bc08080230c1a0c32026c099002100de000803500220af401987c7081e159402680370012420c0cc9120809b12c43e3804d2106002400190cd22421c7403585f70b2e44948898d911285013601a87c7006f000c38e806b010a050c014c009011a44ca009c28900a1004601b805d00260024008805b1046013401480030512015c06b80b280530b3c4118029061a079c8ed86a101da086c61d806f0275004600482cf0512208c306821900520c340f391db0d42086c61d813b00de00f4008401380ba00dc411804f002600a400180091046183403980b9008b03b40f3402980124932009c8230052000c05780ed01ce004c02282dd01921c8a022c28900ae02cc4118045081e172c05d81e680530b840328028809f017401b804f014e000c411804d016a00c441180ed0512015c05980df01ae079a076c03f001a0a243c4801101cb031408040df8512015c05980bb01af172c05a80c1854e069a05fc0090e661cf43fe40bb90461b8c39180c50619029e02782890032000c082407380e602d2027c04f0512208c0578218812f000c036404f8012208c05c83e1012e02dc0048511009e029c5d9404f80121444027882f014e2f52027c0091796080c02740b98012144441180af0c1a02dc05c80bb1a6a20a469940bb905e20d469c40b999ce33944138cde816f002407240af8012016a051c0091046079c04bc05b0c19017600480370512208cabb843102a2052c1eb836b06d20174051860d09ca0b3c04b80a780120472051c00900b6208c144814b02a20da404bc00300a5023e004800d0512139402d84e1035e040202ec009051205441b48431077a08fc81d957700ba016c004810d23ba004c04b405d851210c41de80130b1500de0048289104601740a2839d00c6000c01b815102960dac1b4806d007e016c08e860d011e08640ed408fa89a08ec5cb4037828a0b1c4118037009a01ce144882301f100de004805d104601cc004805d18ea023c5cb820300c60a240a280b300f6028c76380a70f8e00da053c8231b3a4e041f6408f8012017463a806300060a240a280b3001a208c04785b500b6077403d81c3014632842e78c97014e36743c48102814f0e3c001803f01ae0a240a2839d058e0f7c62d80a7161e01a403682090a42476c2a38caa806f002401b9084814f00fc006884901ba0e840758cab05e2323c29c8dd0806f000401b96391da9028e0048c75041e0e2a047c00900ba208c039c0730c1a3282039c00918ea083c84285e9210d)))) (q (q (ReplayFast.packedGroup 6 0x14c0308721259e0a6c1b78973001201ec01b93a105fa013c8b290df2132417428b8b25027d00560a28003018e032405a8057001601ec00a801908de03fc06280b30036069421d8f151e2e3b2425984bd01261c1a00dc00b0032051477d846f00ae002c03d8ed502363b1200cc0490c120c3200ac7190091002e00a800b1dfd005602e800300e2051401e80a10546006c17c80aa8017031c02e804900ae002c77d80151e1a102c4a7890d00623c5c9d187211e2500560388003009203a407f83a5025614b43a5872128fa0172005c14500ba000c06380c9012e015c0058015007e006477d802504e2007c07f80c500420144029802b01663c7478f805f00ee109ca59402b818e102c4a6894f11fe2434bc185c08043032402b877f1b020f746ad84371afd007e02e800300e2015c77d84f901861e3c1ee809929ad0056001807100163bec010807f015a005407f80b1003e017c2ca84e100d60dec9278b86803f015c04e8038802b01240388003028a01fc00f8cff10a60dec681808b165608941b38547029e33f2005c05d0006033c030803108de3bec010807f015a11f423883dd00c6022c00a809d00fa002c5e5401580e2025c001805f010e00ac1b38ec1002a3b8a005c471019e11bc02b800b1d963b6c0448eb880c701c402e804900fe11bc1bd80a900de150c03180b1074a1c8417640cf800611bc05e8efb08e20f7202bc1450006023419c805681931c7c02440c7838e01c205ac2df00b9025e0a2809680bb000c05a402f85120172006c00d051200ba009c00d002500ae006802a801300240a340c3801a03f2060c00901a902fe1448104817b0a24006810080330a2400c40bb8012109205cc009046900860048020816700240e740a9801a02a202fc28900bd008e0048022802b005413640118022091a058c28907d50236004808c815b002437740ab85120f22053c009023100160048004814b00240c040a3801a2f9204ec009094502660048b9e812f0a241ce40918012180a047c0090681021e0068334810b00248314083801a0b8a03fc0090a2101f600481be80eb00246fe4073801236d2037c01519c501b600a8cf480d7005466f4067802a33aa032c015198d018e00a8cdc80af00247954055801244ca026c0091c0d012e0048e04808b00246cc40338012458200fc01519a5005e48d82e8802b0a2400680150092000c02b803f01661c840258001009a1c7c00b940d23e60284967817300d6047c030810500520f2407880f301d61824029829b06de149486696db224d005e00b801500920114001872100961c7c144800d009a000401f80b500ae015400f8025003202ac38c8029005e00cc0884055801200046ea8ddf1ba235d41628268803f007c00a8003007e0114028805300c60154084406380120054001801f00a2014c05a827100920114025871f0512015c059839d007e00340e1816500be0cd42138135021e0b748ee92650971017600f80d100ab4e749cd4051807e0384098404b808a012a027d0fd007e0a248f980a1259e01ac15e810500c2006407880f301d6182427a805308de0a6c1b78525224a145c8a59155018e4732023c00d0065011600180490e420a2402b80b3002a00fc05a80450092003420c871f00c210d402387330fda0c3cb6b804f003e03cc179879f00a1013e01f8057004a041415683e4808f002402280490e3e10d405a80310512015c00a803f001a011c198833301ba0c1c080805316d603fc15081ab275a0f24304803f016a015c00680910ea2033c05283d2808f0114024871f086a02d4030828900ae02cc00a803f001a0a6c3d3806d00fa03845f28047079206ac270804e808f0184006828900ae02cc05a8015007e011414d806d17ca1e2c0a780490e3e10d41ce8609017a1594023804f802e083c1018b791bb5011e00480490f16106442b8b9f016a00c407496f5008a1c7c21a801702f60f841078dd11bb601d461a8001005236f4113849e808b012400a800d008e1c7ca77800300ae02d4064813705021cccb8d402f8332013402280b1224d00560018015006e00ba00ac0490e3e013cba48014809f00240088017016e14441048203009e0a2402b80b3016a012457881c5037e059c0b28155163601541ef8b9d16862d041ab812280ab005c1048b1b08322c4c0318011071e005c104820f167620f45a2946b258623ea00ac009002e02dc2888203041e0a2402b80b3016a012400684190242053430a8363002a2f2c06a884b2dad00560048289024205341b180b500ae02cc057839d2efa14440278049083207140b3816502c6015400a807f00ba018e06083e480bb0f8415c884b234901561448057016602d400680fd004a03fc062861d07d610d42ca82a32c0a4eb43f040518fda1df2027c009015e0a2402b80b3073a02d4024800d002e106406480410a22080c10480b7009e03f407f83eb00a20484bbe800f029a02a4040836300ba07140b3816502c6015401287350fda030c12083e480bb005c101820f05a901560048289015e00340208057016602d407e80ff07d614440e2816702c6323410b40518012010414480570166003409a806d15e2089419a81be809f002405b85110f1a1ccc39f87891bb65d243218b41167e19b459e4049802208ca022c64d09ce13e489240438012023485f40178022) (q (ReplayFast.packedGroup 4 0x1f401880b909f2009c5e6400d8092002c05a80030192003400980110e3202bc05e846f01fe006400d84f9014a02ea00dc009014e139a00cc00b00ba012400480c90006003400980af017a03fc01f871903ba182401a80110222020c21580dd060e014c1b7852524ee0064048908b00b600a200cc0090016032421a968b05860164836400d80e2012406480030012004c0ff8719015e36ac6de80011bbe00a4161800c8027004400c805d0062004c0008ddb1bc6007405a832a803303240088ddf0027017400180710196011c04180230391004606491250022449c0048071028a000c0208019057a0fe4030821501963744009802501b60c1200cc00900ba000c0388041003218a4042824908de11cc01680c2803301740018009018e12dc0198df120ba15ac4d38047202d004689280150032145c00880008033032400a90e922ca18b400840158012032410e40118012000c04282492f0211bc239802d017a02da005c09500130174024814500e2000c064800b0b6a182403d8015006e00f404f80a1259e02bc18680e7054e0a8c05f80610e420bf407f81a701ee049c07985d500a64e8414d836f12e600248c0806500da019c59280108013051402e80490006032400a81730016182418680ff015e00f405080bf024e027c07982a301ee) (ReplayFast.packedGroup 3 0x13200ac00d003205140018097002600fc20380cd00a201e4029948f005d001e000800900ba000c00980c9006a006c00a80310052001c27c801d211644e48a1941f01a6159ca9384c1223611bc00b893e803b01740018013001200c401482c321a2045486b401b8006051400d808d0672015200dc0090192004c2588035013621dc8e4801b09f2549cbc090d10c5e44e200dc0c90012000c2588035013621d4480912705fe43346e883170492400423780bc8033017c006401382260032008c155001b0124390800100e2025c0a2800300ba02d400580c9002610d4008800d0392187cbbe829b029e014c074807f013a))) (q (ReplayFast.packedGroup 2 0x14020974900d211bc01a803b01a6375a003c145001a001410a8610800b00240638013000e05ec00080050332005c00a870f1b6260346db40178012001c002819f03323f82002c003028a001c0bd8017000a0ce402140058016001200dc009002612c403a808f009601cc2088044802f000c046801507ea) (q (ReplayFast.packedGroup 1 0x51400680710192000c00c800b00020014020800f01460d8c00380c30102085496d80250592058c0604001800e000400d80090022000c0098007118e) (ReplayFast.packedGroup 0 0x6001402080010012001c09a400980ba0064041400780ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38744 : (runProg 6 (evenMask 217) (s38744,get4 s38744 0) p38744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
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
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h24 h80 h85 h88 h98 h102 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s38744 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3207,(R (R (R Z7231 u24 24) u88 88) u108 108),(R u1 Z3 1)⟩,⟨Z789,Z4188,Z789,Z789⟩,⟨(R u27 Z1571 27),Z5268,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2460 u40 40),(R Z6644 u108 108),(R Z2460 u40 40),(R Z2460 u40 40)⟩⟩,⟨⟨Z187,Z3394,(R (R (R Z7425 u24 24) u80 80) u88 88),Z187⟩,⟨(R Z1010 u24 24),Z4480,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1834,Z5471,Z1834,Z1834⟩,⟨(R Z2668 u56 56),Z6850,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z501,Z3635,(R (R Z7642 u24 24) u88 88),Z501⟩,⟨Z1330,Z4949,Z1330,Z1330⟩,⟨Z2138,Z5755,Z2138,Z2138⟩,⟨(R u120 Z2836 120),(R (R Z6978 u24 24) u88 88),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z674,Z3817,(R Z7827 u108 108),Z674⟩,⟨(R u85 Z1475 85),Z5086,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2325,Z6092,Z2325,Z2325⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7090,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3263,Z7259,(R u65 Z32 65)⟩,⟨Z887,Z4260,Z887,Z887⟩,⟨Z1629,Z5366,Z1629,Z1629⟩,⟨Z2541,Z6746,Z2541,Z2541⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3445,(R (R Z7450 u80 80) u98 98),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z1041 u88 88),Z4556,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u101 Z1895 101),Z5493,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2690 120),Z6885,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3670,(R (R (R Z7667 u24 24) u88 88) u108 108),(R u91 Z546 91)⟩,⟨(R u27 Z1365 27),Z5003,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2193,Z5786,Z2193,Z2193⟩,⟨(R u120 (R u104 Z2902 104) 120),(R Z7016 u108 108),(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨Z690,Z3862,Z690,Z690⟩,⟨Z1509,Z5116,Z1509,Z1509⟩,⟨Z2359,(R Z6254 u98 98),Z2359,Z2359⟩,⟨(R Z3099 u108 108),(R Z7128 u98 98),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 Z3298 120),Z7311,(R u65 Z64 65)⟩,⟨Z916,Z4328,Z916,Z916⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5397,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2585,Z6768,Z2585,Z2585⟩⟩,⟨⟨(R u8 Z364 8),Z3515,(R Z7478 u80 80),(R u8 Z364 8)⟩,⟨Z1113,Z4628,Z1113,Z1113⟩,⟨(R u37 Z1972 37),Z5636,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2758,Z6913,Z2758,Z2758⟩⟩,⟨⟨Z590,Z3743,(R (R Z7684 u24 24) u88 88),Z590⟩,⟨(R u91 Z1390 91),Z5026,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2230,Z5822,Z2230,Z2230⟩,⟨(R u121 Z2937 121),Z7047,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z720 u80 80),Z4052,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1530,Z5152,Z1530,Z1530⟩,⟨Z2404,(R Z6364 u98 98),Z2404,Z2404⟩,⟨(R u121 Z3149 121),(R Z7157 u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3327,(R Z7358 u98 98),(R u65 Z126 65)⟩,⟨(R u27 Z938 27),Z4412,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1800,Z5445,Z1800,Z1800⟩,⟨Z2641,Z6800,Z2641,Z2641⟩⟩,⟨⟨Z480,Z3578,(R Z7525 u98 98),Z480⟩,⟨(R (R Z1169 u21 21) u24 24),Z4708,(R (R Z1169 u21 21) u24 24),(R (R Z1169 u21 21) u24 24)⟩,⟨(R u120 (R u104 Z2054 104) 120),Z5719,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u120 Z2792 120),(R Z6941 u80 80),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z643,Z3764,(R (R Z7748 u98 98) u108 108),Z643⟩,⟨(R u91 Z1422 91),Z5064,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2246,(R Z5969 u80 80),Z2246,Z2246⟩,⟨(R u57 Z2953 57),(R Z7068 u80 80),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z771 u80 80),Z4120,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1546,Z5176,Z1546,Z1546⟩,⟨Z2433,(R (R Z6486 u24 24) u88 88),Z2433,Z2433⟩,⟨Z3188,(R (R (R Z7190 u24 24) u80 80) u88 88),Z3188,Z3188⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3211,(R (R Z7235 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u8 Z794 8),Z4208,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u91 Z1585 91),Z5272,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u104 Z2469 104),Z6714,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z191,Z3413,(R (R (R Z7430 u24 24) u80 80) u88 88),Z191⟩,⟨(R Z1014 u24 24),Z4504,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u104 Z1851 104),Z5475,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u120 Z2674 120),Z6855,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨Z506,Z3642,(R (R (R Z7647 u24 24) u88 88) u98 98),Z506⟩,⟨Z1347,Z4959,Z1347,Z1347⟩,⟨Z2143,Z5761,Z2143,Z2143⟩,⟨(R u120 Z2841 120),(R Z6982 u98 98),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z678,Z3822,Z678,Z678⟩,⟨Z1483,Z5092,Z1483,Z1483⟩,⟨Z2341,(R Z6112 u80 80),Z2341,Z2341⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7094,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3268,(R Z7275 u108 108),(R u1 Z36 1)⟩,⟨Z896,Z4276,Z896,Z896⟩,⟨Z1636,Z5376,Z1636,Z1636⟩,⟨Z2553,(R (R Z6752 u24 24) u88 88),Z2553,Z2553⟩⟩,⟨⟨(R u8 Z308 8),Z3456,(R Z7458 u80 80),(R u8 Z308 8)⟩,⟨(R u85 Z1073 85),Z4572,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1901 101),Z5506,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2697,(R Z6894 u108 108),Z2697,Z2697⟩⟩,⟨⟨(R u91 Z555 91),Z3712,(R (R (R Z7671 u24 24) u88 88) u108 108),(R u91 Z555 91)⟩,⟨(R u27 Z1377 27),Z5011,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2211,Z5790,Z2211,Z2211⟩,⟨(R u57 Z2917 57),Z7023,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z702,Z3868,Z702,Z702⟩,⟨Z1513,Z5131,Z1513,Z1513⟩,⟨Z2374,(R (R (R Z6303 u24 24) u80 80) u88 88),Z2374,Z2374⟩,⟨(R Z3103 u108 108),(R Z7134 u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3302,(R (R (R Z7336 u24 24) u88 88) u108 108),(R Z87 u98 98)⟩,⟨Z924,Z4348,Z924,Z924⟩,⟨Z1734,Z5403,Z1734,Z1734⟩,⟨(R Z2591 u98 98),(R Z6782 u80 80),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u1 Z411 1),Z3538,(R (R (R Z7502 u24 24) u88 88) u98 98),(R u1 Z411 1)⟩,⟨(R u85 Z1126 85),Z4648,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5661,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2771,(R Z6922 u98 98),Z2771,Z2771⟩⟩,⟨⟨(R Z612 u80 80),Z3749,(R Z7688 u98 98),(R Z612 u80 80)⟩,⟨Z1394,Z5030,Z1394,Z1394⟩,⟨Z2234,Z5844,Z2234,Z2234⟩,⟨(R u121 Z2941 121),Z7051,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z726,Z4068,Z726,Z726⟩,⟨Z1534,Z5157,Z1534,Z1534⟩,⟨Z2411,(R (R (R Z6456 u24 24) u88 88) u98 98),Z2411,Z2411⟩,⟨Z3160,Z7167,Z3160,Z3160⟩⟩⟩,⟨⟨⟨Z139,Z3351,Z7384,Z139⟩,⟨(R u91 Z964 91),Z4428,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1813,Z5455,Z1813,Z1813⟩,⟨Z2646,(R (R (R Z6822 u24 24) u88 88) u108 108),Z2646,Z2646⟩⟩,⟨⟨Z485,Z3593,(R Z7549 u108 108),Z485⟩,⟨(R u85 Z1190 85),Z4905,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u121 Z2093 121),Z5731,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2806,(R Z6945 u80 80),Z2806,Z2806⟩⟩,⟨⟨Z654,Z3784,(R Z7755 u98 98),Z654⟩,⟨(R u91 Z1426 91),Z5070,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2284 37),Z5996,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2973 121),(R Z7073 u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4136,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1550,Z5181,Z1550,Z1550⟩,⟨Z2438,(R Z6493 u98 98),Z2438,Z2438⟩,⟨Z3195,(R (R Z7195 u80 80) u108 108),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3234,(R Z7241 u108 108),(R u65 Z19 65)⟩,⟨Z800,Z4224,Z800,Z800⟩,⟨(R u91 Z1592 91),Z5286,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2497 57),(R Z6721 u98 98),(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3432,(R (R Z7434 u80 80) u98 98),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1029,Z4520,Z1029,Z1029⟩,⟨(R u37 Z1873 37),Z5481,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u120 Z2679 120),(R Z6866 u108 108),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z510,Z3649,(R (R (R Z7651 u24 24) u88 88) u98 98),Z510⟩,⟨Z1353,Z4980,Z1353,Z1353⟩,⟨(R (R Z2165 u98 98) u108 108),Z5771,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u120 Z2886 120),(R Z6995 u98 98),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z682,Z3833,Z682,Z682⟩,⟨Z1501,Z5097,Z1501,Z1501⟩,⟨Z2350,(R Z6176 u80 80),Z2350,Z2350⟩,⟨Z3052,(R (R (R Z7111 u24 24) u88 88) u108 108),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3276,(R Z7296 u80 80),(R u1 Z40 1)⟩,⟨Z905,Z4292,Z905,Z905⟩,⟨(R (R Z1656 u80 80) u88 88),Z5381,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2563,Z6758,Z2563,Z2563⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3475,(R (R Z7470 u80 80) u108 108),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1083 85),Z4592,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1912 37),Z5550,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u101 Z2732 101),(R Z6902 u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z576,Z3718,(R (R Z7675 u24 24) u88 88),Z576⟩,⟨(R u91 Z1381 91),Z5016,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2221 u108 108),Z5799,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2929 57),Z7033,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z706,Z3876,Z706,Z706⟩,⟨Z1517,Z5136,Z1517,Z1517⟩,⟨(R Z2380 u102 102),(R (R Z6324 u80 80) u108 108),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u57 Z3118 57),Z7141,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u120 Z3308 120),(R (R Z7340 u24 24) u88 88),(R u1 Z101 1)⟩,⟨Z929,Z4368,Z929,Z929⟩,⟨Z1765,Z5409,Z1765,Z1765⟩,⟨Z2597,(R Z6787 u80 80),Z2597,Z2597⟩⟩,⟨⟨(R u65 Z443 65),Z3566,(R (R Z7507 u24 24) u88 88),(R u65 Z443 65)⟩,⟨(R u85 Z1130 85),Z4668,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1996 101),Z5696,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2777 u56 56),Z6927,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3754,(R Z7696 u98 98),(R (R Z616 u80 80) u108 108)⟩,⟨(R u27 Z1398 27),Z5040,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2238,Z5854,Z2238,Z2238⟩,⟨(R u121 Z2945 121),Z7057,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z749,Z4084,Z749,Z749⟩,⟨Z1538,Z5162,Z1538,Z1538⟩,⟨Z2418,(R (R (R Z6468 u24 24) u88 88) u108 108),Z2418,Z2418⟩,⟨Z3173,Z7172,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3372,(R (R Z7401 u80 80) u98 98),(R u8 Z159 8)⟩,⟨(R u91 Z973 91),Z4444,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1820,Z5461,Z1820,Z1820⟩,⟨Z2651,(R (R Z6826 u24 24) u88 88),Z2651,Z2651⟩⟩,⟨⟨Z491,Z3614,(R (R (R Z7633 u24 24) u88 88) u98 98),Z491⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4912,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2106 121),Z5737,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2827 u56 56),Z6955,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z665 u69 69),Z3793,(R Z7777 u108 108),(R Z665 u69 69)⟩,⟨(R u91 Z1430 91),Z5074,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2307 101),(R (R Z6054 u24 24) u88 88),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2977 121),(R Z7079 u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z780,Z4152,Z780,Z780⟩,⟨(R u27 Z1554 27),Z5191,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2445,(R (R Z6544 u98 98) u108 108),Z2445,Z2445⟩,⟨Z3199,(R Z7199 u80 80),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3258,(R Z7251 u98 98),(R u65 Z25 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4244,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1606,Z5320,Z1606,Z1606⟩,⟨(R u121 Z2523 121),Z6730,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u8 Z261 8),Z3437,(R (R (R Z7446 u80 80) u98 98) u108 108),(R u8 Z261 8)⟩,⟨(R Z1036 u88 88),Z4536,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1880 37),Z5488,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2685 120),Z6875,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3663,(R (R Z7656 u24 24) u88 88),(R u27 Z522 27)⟩,⟨Z1357,Z4989,Z1357,Z1357⟩,⟨(R (R Z2169 u98 98) u108 108),Z5778,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u120 (R u104 Z2893 104) 120),(R Z7002 u108 108),(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨Z686,Z3858,Z686,Z686⟩,⟨Z1505,Z5106,Z1505,Z1505⟩,⟨Z2354,Z6212,Z2354,Z2354⟩,⟨Z3075,(R (R Z7115 u24 24) u88 88),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3291,(R Z7303 u80 80),(R u1 Z44 1)⟩,⟨Z910,Z4312,Z910,Z910⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5387,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2574,Z6762,Z2574,Z2574⟩⟩,⟨⟨(R Z352 u69 69),Z3508,(R Z7474 u80 80),(R Z352 u69 69)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4612,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1958,Z5599,Z1958,Z1958⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6908,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z586,Z3726,(R (R Z7679 u24 24) u88 88),Z586⟩,⟨(R u91 Z1385 91),Z5021,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2226,Z5816,Z2226,Z2226⟩,⟨(R u121 Z2933 121),(R (R Z7041 u24 24) u88 88),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z716,Z3881,Z716,Z716⟩,⟨Z1526,Z5146,Z1526,Z1526⟩,⟨Z2389,(R Z6340 u80 80),Z2389,Z2389⟩,⟨(R u121 Z3138 121),(R Z7153 u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3317,Z7347,(R u65 Z116 65)⟩,⟨Z933,Z4388,Z933,Z933⟩,⟨Z1786,Z5441,Z1786,Z1786⟩,⟨Z2618,(R (R Z6794 u24 24) u88 88),Z2618,Z2618⟩⟩,⟨⟨Z471,Z3572,(R (R Z7511 u24 24) u88 88),Z471⟩,⟨Z1140,Z4688,Z1140,Z1140⟩,⟨(R u101 Z2000 101),Z5715,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 Z2781 120),(R (R Z6936 u80 80) u98 98),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z630,Z3758,(R (R Z7734 u98 98) u108 108),Z630⟩,⟨(R u27 Z1402 27),Z5056,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2242,Z5872,Z2242,Z2242⟩,⟨(R u57 Z2949 57),Z7064,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z765,Z4100,Z765,Z765⟩,⟨Z1542,Z5171,Z1542,Z1542⟩,⟨Z2429,(R (R Z6478 u24 24) u88 88),Z2429,Z2429⟩,⟨Z3181,Z7179,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z175,Z3378,(R Z7407 u80 80),Z175⟩,⟨(R u91 Z982 91),Z4464,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1827,Z5466,Z1827,Z1827⟩,⟨Z2661,(R (R Z6841 u98 98) u108 108),Z2661,Z2661⟩⟩,⟨⟨Z497,Z3619,(R (R Z7638 u24 24) u88 88),Z497⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4943,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2128,Z5751,Z2128,Z2128⟩,⟨(R Z2831 u56 56),(R (R Z6973 u24 24) u88 88),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z670 u69 69),Z3811,Z7783,(R Z670 u69 69)⟩,⟨(R Z1469 u21 21),Z5081,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2316 101),(R Z6064 u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2981 121),Z7084,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4168,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u27 Z1564 27),Z5215,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2454,Z6580,Z2454,Z2454⟩,⟨Z3203,(R Z7208 u108 108),Z3203,Z3203⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3208,(R (R Z7232 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u8 Z791 8),Z4192,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u27 Z1572 27),Z5269,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2461 u40 40),(R Z6648 u108 108),(R Z2461 u40 40),(R Z2461 u40 40)⟩⟩,⟨⟨(R Z188 u72 72),Z3395,(R (R (R (R Z7427 u24 24) u80 80) u88 88) u108 108),(R Z188 u72 72)⟩,⟨(R Z1011 u24 24),Z4484,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1838,Z5472,Z1838,Z1838⟩,⟨(R Z2670 u56 56),Z6851,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z503,Z3637,(R (R (R Z7643 u24 24) u88 88) u98 98),Z503⟩,⟨Z1331,Z4955,Z1331,Z1331⟩,⟨Z2139,Z5758,Z2139,Z2139⟩,⟨(R u120 Z2837 120),(R (R Z6979 u24 24) u88 88),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z675,Z3818,Z7837,Z675⟩,⟨Z1476,Z5089,Z1476,Z1476⟩,⟨Z2329,Z6096,Z2329,Z2329⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7091,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3264,Z7261,(R u65 Z33 65)⟩,⟨Z892,Z4264,Z892,Z892⟩,⟨(R Z1630 u24 24),Z5367,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2544,Z6748,Z2544,Z2544⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3446,(R (R Z7454 u80 80) u108 108),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1069 85),Z4560,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z1896 101),Z5496,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2691 120),(R (R Z6889 u24 24) u88 88),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3697,(R (R (R Z7668 u24 24) u88 88) u108 108),(R u91 Z548 91)⟩,⟨(R u27 Z1371 27),Z5005,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2194,Z5787,Z2194,Z2194⟩,⟨(R u120 (R Z2907 u88 88) 120),(R Z7018 u108 108),(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨Z691,Z3863,Z691,Z691⟩,⟨Z1510,Z5118,Z1510,Z1510⟩,⟨Z2367,(R Z6256 u98 98),Z2367,Z2367⟩,⟨Z3100,(R (R Z7130 u98 98) u108 108),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u120 Z3299 120),(R (R Z7332 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z918,Z4336,Z918,Z918⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5400,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2588 u98 98),Z6773,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u24 24) u40 40),Z3527,(R Z7483 u80 80),(R (R (R u8 Z377 8) u24 24) u40 40)⟩,⟨Z1114,Z4632,Z1114,Z1114⟩,⟨(R u37 Z1973 37),Z5641,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2760,(R Z6917 u80 80),Z2760,Z2760⟩⟩,⟨⟨Z591,Z3745,(R (R Z7685 u24 24) u88 88),Z591⟩,⟨(R u91 Z1391 91),Z5027,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2231,Z5829,Z2231,Z2231⟩,⟨(R u121 Z2938 121),Z7048,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z721 u80 80),Z4056,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1531,Z5154,Z1531,Z1531⟩,⟨Z2406,(R (R Z6450 u24 24) u88 88),Z2406,Z2406⟩,⟨(R u121 Z3150 121),Z7161,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3337,(R Z7377 u108 108),(R u65 Z127 65)⟩,⟨(R u27 Z941 27),Z4416,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1801,Z5448,Z1801,Z1801⟩,⟨Z2642,(R (R Z6818 u24 24) u88 88),Z2642,Z2642⟩⟩,⟨⟨Z481,Z3579,(R Z7528 u98 98),Z481⟩,⟨(R (R Z1170 u21 21) u24 24),Z4724,(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z5722,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,⟨(R u120 Z2794 120),(R Z6942 u80 80),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z645,Z3776,(R (R Z7750 u98 98) u108 108),Z645⟩,⟨(R u91 Z1423 91),Z5065,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2249,(R Z5971 u80 80),Z2249,Z2249⟩,⟨(R u57 Z2954 57),(R (R (R Z7070 u24 24) u80 80) u88 88),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z772 u80 80),Z4124,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1547,Z5177,Z1547,Z1547⟩,⟨Z2434,(R (R Z6488 u24 24) u88 88),Z2434,Z2434⟩,⟨Z3192,(R Z7191 u80 80),Z3192,Z3192⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3219,(R (R Z7236 u24 24) u88 88),(R u1 Z15 1)⟩,⟨(R u8 Z795 8),Z4212,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u91 Z1586 91),Z5274,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u104 Z2475 104),Z6715,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R Z192 u72 72),Z3415,(R (R (R Z7431 u24 24) u80 80) u88 88),(R Z192 u72 72)⟩,⟨(R Z1015 u24 24),Z4508,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1854,Z5478,Z1854,Z1854⟩,⟨Z2676,(R Z6863 u108 108),Z2676,Z2676⟩⟩,⟨⟨Z507,Z3644,(R (R (R Z7648 u24 24) u88 88) u98 98),Z507⟩,⟨Z1350,Z4960,Z1350,Z1350⟩,⟨Z2150,Z5763,Z2150,Z2150⟩,⟨Z2845,Z6986,Z2845,Z2845⟩⟩,⟨⟨Z679,Z3823,Z679,Z679⟩,⟨(R u85 Z1493 85),Z5093,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2342,(R (R Z6122 u24 24) u88 88),Z2342,Z2342⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7107 u24 24) u88 88),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3270,(R Z7277 u108 108),(R u1 Z37 1)⟩,⟨Z898,Z4280,Z898,Z898⟩,⟨Z1645,Z5377,Z1645,Z1645⟩,⟨Z2554,Z6753,Z2554,Z2554⟩⟩,⟨⟨Z326,Z3464,(R Z7460 u80 80),Z326⟩,⟨(R u85 Z1077 85),Z4580,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z5507,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2700,Z6896,Z2700,Z2700⟩⟩,⟨⟨(R u91 Z557 91),Z3713,(R (R (R Z7672 u24 24) u88 88) u108 108),(R u91 Z557 91)⟩,⟨(R u91 Z1378 91),Z5012,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2217 u108 108),Z5793,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2918 57),Z7025,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z703,Z3873,Z703,Z703⟩,⟨Z1514,Z5132,Z1514,Z1514⟩,⟨(R Z2376 u102 102),(R (R (R Z6304 u24 24) u80 80) u88 88),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3105,(R Z7135 u98 98),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z88,(R u120 Z3304 120),(R (R Z7337 u24 24) u88 88),Z88⟩,⟨Z925,Z4352,Z925,Z925⟩,⟨Z1735,Z5405,Z1735,Z1735⟩,⟨(R Z2592 u98 98),(R (R Z6783 u80 80) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u65 Z434 65),Z3539,(R (R Z7503 u24 24) u88 88),(R u65 Z434 65)⟩,⟨(R u85 Z1127 85),Z4652,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5671,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R Z2774 u56 56),Z6923,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3750,(R (R Z7690 u98 98) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u27 Z1395 27),Z5033,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2235,Z5850,Z2235,Z2235⟩,⟨(R u121 Z2942 121),Z7052,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z728,Z4072,Z728,Z728⟩,⟨Z1535,Z5158,Z1535,Z1535⟩,⟨Z2412,(R (R Z6458 u24 24) u88 88),Z2412,Z2412⟩,⟨Z3169,Z7169,Z3169,Z3169⟩⟩⟩,⟨⟨⟨Z141,Z3352,Z7385,Z141⟩,⟨(R u91 Z967 91),Z4432,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1814,Z5456,Z1814,Z1814⟩,⟨Z2647,(R (R Z6823 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨Z486,Z3595,(R Z7550 u108 108),Z486⟩,⟨Z1193,Z4908,Z1193,Z1193⟩,⟨(R u121 Z2096 121),Z5732,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2819,(R (R Z6947 u24 24) u88 88),Z2819,Z2819⟩⟩,⟨⟨Z656,Z3786,(R Z7756 u98 98),Z656⟩,⟨(R u91 Z1427 91),Z5071,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2285 37),(R Z6004 u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2974 121),(R (R Z7075 u80 80) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z776,Z4140,Z776,Z776⟩,⟨Z1551,Z5184,Z1551,Z1551⟩,⟨Z2439,(R Z6495 u98 98),Z2439,Z2439⟩,⟨Z3196,(R Z7196 u80 80),Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3245,Z7242,(R u65 Z21 65)⟩,⟨(R u65 Z859 65),Z4228,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1596 91),Z5297,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 Z2499 57),(R Z6724 u108 108),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3433,(R Z7438 u80 80),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1030,Z4524,Z1030,Z1030⟩,⟨(R u37 Z1875 37),Z5482,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u120 Z2680 120),(R Z6867 u108 108),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z511,Z3651,(R (R (R Z7653 u24 24) u88 88) u108 108),Z511⟩,⟨Z1354,Z4982,Z1354,Z1354⟩,⟨(R Z2166 u108 108),Z5773,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u120 (R u104 Z2888 104) 120),(R Z6997 u98 98),(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨Z683,Z3835,Z683,Z683⟩,⟨Z1502,Z5099,Z1502,Z1502⟩,⟨Z2351,(R (R Z6186 u24 24) u88 88),Z2351,Z2351⟩,⟨Z3069,(R (R Z7112 u24 24) u88 88),Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3277,(R (R Z7297 u80 80) u98 98),(R u1 Z41 1)⟩,⟨Z906,Z4296,Z906,Z906⟩,⟨(R (R Z1657 u80 80) u88 88),Z5382,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2565,Z6759,Z2565,Z2565⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3489,(R (R Z7471 u80 80) u108 108),(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4596,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1913 37),Z5587,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u101 Z2734 101),(R (R Z6905 u24 24) u88 88),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z578,Z3719,(R (R Z7676 u24 24) u88 88),Z578⟩,⟨(R u91 Z1382 91),Z5018,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2222,Z5800,Z2222,Z2222⟩,⟨(R u121 Z2930 121),Z7037,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z707,Z3878,Z707,Z707⟩,⟨Z1518,Z5139,Z1518,Z1518⟩,⟨(R Z2381 u102 102),(R Z6326 u80 80),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z3132 121),Z7142,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3309,(R (R Z7341 u24 24) u88 88),(R u1 Z103 1)⟩,⟨Z930,Z4372,Z930,Z930⟩,⟨Z1771,Z5417,Z1771,Z1771⟩,⟨Z2598,(R Z6788 u80 80),Z2598,Z2598⟩⟩,⟨⟨(R u65 Z450 65),Z3568,(R (R Z7508 u24 24) u88 88),(R u65 Z450 65)⟩,⟨(R u85 Z1131 85),Z4672,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1997 101),Z5708,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2778,Z6930,Z2778,Z2778⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3755,(R Z7712 u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u27 Z1399 27),Z5041,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2239,Z5860,Z2239,Z2239⟩,⟨Z2946,(R Z7058 u98 98),Z2946,Z2946⟩⟩,⟨⟨Z761,Z4088,Z761,Z761⟩,⟨Z1539,Z5163,Z1539,Z1539⟩,⟨Z2421,(R (R Z6470 u24 24) u88 88),Z2421,Z2421⟩,⟨Z3174,(R Z7173 u80 80),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3373,(R Z7402 u80 80),(R u8 Z160 8)⟩,⟨(R u91 Z977 91),Z4448,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1821,Z5462,Z1821,Z1821⟩,⟨Z2655,(R (R Z6827 u24 24) u88 88),Z2655,Z2655⟩⟩,⟨⟨Z492,Z3615,(R (R Z7634 u24 24) u88 88),Z492⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4913,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2109 121),Z5741,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2828 u56 56),Z6956,(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨(R Z666 u69 69),Z3795,(R Z7778 u108 108),(R Z666 u69 69)⟩,⟨Z1446,Z5076,Z1446,Z1446⟩,⟨(R u101 Z2310 101),(R (R Z6055 u24 24) u88 88),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2978 121),(R Z7080 u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u8 Z782 8),Z4156,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u27 Z1558 27),Z5192,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2447,(R Z6554 u98 98),Z2447,Z2447⟩,⟨Z3200,(R Z7201 u80 80),Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3259,(R Z7253 u98 98),(R u65 Z26 65)⟩,⟨(R u65 Z872 65),Z4248,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1622,Z5346,Z1622,Z1622⟩,⟨(R u121 Z2525 121),(R (R Z6736 u24 24) u88 88),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z272,Z3439,(R (R Z7447 u80 80) u98 98),Z272⟩,⟨(R Z1037 u88 88),Z4544,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1885 37),Z5489,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2686 120),Z6881,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3665,(R (R Z7657 u24 24) u88 88),(R u27 Z531 27)⟩,⟨Z1358,Z4993,Z1358,Z1358⟩,⟨Z2170,Z5780,Z2170,Z2170⟩,⟨(R u120 Z2896 120),Z7003,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z687,Z3859,Z687,Z687⟩,⟨Z1506,Z5109,Z1506,Z1506⟩,⟨Z2355,(R Z6234 u80 80),Z2355,Z2355⟩,⟨Z3076,(R (R Z7116 u24 24) u88 88),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u120 Z3292 120),(R Z7304 u80 80),(R u1 Z45 1)⟩,⟨Z911,Z4316,Z911,Z911⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5390,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2578,Z6763,Z2578,Z2578⟩⟩,⟨⟨(R u8 Z354 8),Z3509,(R Z7475 u80 80),(R u8 Z354 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4616,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1969 37),Z5601,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6910 u108 108),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z587,Z3727,(R (R Z7681 u24 24) u88 88),Z587⟩,⟨(R u91 Z1387 91),Z5022,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2227,Z5817,Z2227,Z2227⟩,⟨(R u121 Z2934 121),(R Z7043 u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z717,Z3882,Z717,Z717⟩,⟨Z1527,Z5148,Z1527,Z1527⟩,⟨Z2392,(R (R Z6354 u24 24) u88 88),Z2392,Z2392⟩,⟨(R u121 Z3142 121),(R Z7154 u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3322,Z7349,(R u65 Z117 65)⟩,⟨Z934,Z4392,Z934,Z934⟩,⟨Z1787,Z5442,Z1787,Z1787⟩,⟨Z2619,(R Z6796 u98 98),Z2619,Z2619⟩⟩,⟨⟨Z472,Z3574,(R Z7512 u98 98),Z472⟩,⟨Z1141,Z4692,Z1141,Z1141⟩,⟨(R u104 Z2042 104),Z5716,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨Z2784,(R Z6937 u80 80),Z2784,Z2784⟩⟩,⟨⟨Z634,Z3760,(R Z7735 u98 98),Z634⟩,⟨(R u27 Z1403 27),Z5057,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2243,Z5878,Z2243,Z2243⟩,⟨(R u57 Z2950 57),Z7065,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z766,Z4104,Z766,Z766⟩,⟨Z1543,Z5172,Z1543,Z1543⟩,⟨Z2430,(R (R Z6480 u24 24) u88 88),Z2430,Z2430⟩,⟨Z3183,Z7182,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z176,Z3380,(R Z7408 u80 80),Z176⟩,⟨Z989,Z4468,Z989,Z989⟩,⟨Z1828,Z5467,Z1828,Z1828⟩,⟨Z2662,(R Z6842 u98 98),Z2662,Z2662⟩⟩,⟨⟨Z498,Z3620,(R (R Z7639 u24 24) u88 88),Z498⟩,⟨Z1307,Z4944,Z1307,Z1307⟩,⟨Z2130,Z5752,Z2130,Z2130⟩,⟨Z2832,(R (R (R Z6975 u24 24) u88 88) u108 108),Z2832,Z2832⟩⟩,⟨⟨Z671,Z3813,(R Z7818 u108 108),Z671⟩,⟨Z1470,Z5082,Z1470,Z1470⟩,⟨(R u101 Z2317 101),Z6068,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2982 121),(R Z7085 u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u8 Z786 8),Z4172,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u27 Z1565 27),Z5221,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2457 u40 40),(R Z6629 u108 108),(R Z2457 u40 40),(R Z2457 u40 40)⟩,⟨Z3204,(R (R Z7227 u24 24) u88 88),Z3204,Z3204⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3209,(R (R Z7233 u24 24) u88 88),(R u1 Z6 1)⟩,⟨(R u8 Z792 8),Z4200,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u91 Z1580 91),Z5270,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u104 Z2463 104),Z6656,(R u104 Z2463 104),(R u104 Z2463 104)⟩⟩,⟨⟨(R Z189 u72 72),Z3399,(R (R (R Z7428 u24 24) u80 80) u88 88),(R Z189 u72 72)⟩,⟨(R Z1012 u24 24),Z4488,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R Z1844 u40 40),Z5473,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z2672 u56 56),Z6852,(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z504,Z3639,(R (R (R (R Z7645 u24 24) u88 88) u98 98) u108 108),Z504⟩,⟨Z1344,Z4957,Z1344,Z1344⟩,⟨Z2140,Z5759,Z2140,Z2140⟩,⟨(R u120 Z2839 120),(R (R Z6980 u24 24) u88 88),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z676,Z3820,Z7844,Z676⟩,⟨(R u85 Z1481 85),Z5090,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2335,Z6101,Z2335,Z2335⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7092,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3265,(R Z7272 u108 108),(R (R u65 Z34 65) u69 69)⟩,⟨Z894,Z4268,Z894,Z894⟩,⟨(R Z1631 u24 24),Z5371,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2548,(R Z6749 u80 80),Z2548,Z2548⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3447,(R Z7456 u80 80),(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 Z1070 85),Z4564,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1898 101),Z5497,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2692 120),(R Z6891 u98 98),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R u91 Z550 91),Z3707,(R (R (R Z7669 u24 24) u88 88) u108 108),(R u91 Z550 91)⟩,⟨(R u27 Z1372 27),Z5006,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2195,Z5788,Z2195,Z2195⟩,⟨(R u57 Z2915 57),(R Z7019 u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z694,Z3864,Z694,Z694⟩,⟨Z1511,Z5127,Z1511,Z1511⟩,⟨Z2368,(R (R (R Z6301 u24 24) u80 80) u88 88),Z2368,Z2368⟩,⟨(R Z3101 u108 108),(R Z7132 u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3300,(R (R (R Z7333 u24 24) u88 88) u98 98),(R u65 Z67 65)⟩,⟨Z920,Z4340,Z920,Z920⟩,⟨Z1726,Z5401,Z1726,Z1726⟩,⟨Z2589,(R Z6779 u80 80),Z2589,Z2589⟩⟩,⟨⟨(R (R (R u8 Z378 8) u24 24) u40 40),Z3531,(R Z7487 u80 80),(R (R (R u8 Z378 8) u24 24) u40 40)⟩,⟨Z1115,Z4640,Z1115,Z1115⟩,⟨(R u37 Z1974 37),Z5656,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2762,(R (R Z6920 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨Z593,Z3746,(R (R Z7686 u24 24) u88 88),Z593⟩,⟨(R u91 Z1392 91),Z5028,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2232,Z5840,Z2232,Z2232⟩,⟨(R u121 Z2939 121),Z7049,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z723 u80 80),Z4060,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1532,Z5155,Z1532,Z1532⟩,⟨Z2407,(R (R Z6452 u24 24) u88 88),Z2407,Z2407⟩,⟨Z3155,Z7164,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3339,(R Z7378 u108 108),(R u65 Z129 65)⟩,⟨(R u27 Z945 27),Z4420,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1811,Z5452,Z1811,Z1811⟩,⟨Z2644,(R (R (R Z6819 u24 24) u88 88) u98 98),Z2644,Z2644⟩⟩,⟨⟨Z482,Z3589,(R Z7532 u108 108),Z482⟩,⟨(R u85 Z1186 85),Z4728,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u57 Z2067 57),Z5723,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2797,(R Z6943 u80 80),Z2797,Z2797⟩⟩,⟨⟨Z647,Z3780,(R (R Z7751 u98 98) u108 108),Z647⟩,⟨(R u91 Z1424 91),Z5066,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2276,(R (R Z5982 u24 24) u88 88),Z2276,Z2276⟩,⟨(R u57 Z2955 57),(R Z7071 u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z773 u80 80),Z4128,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1548,Z5178,Z1548,Z1548⟩,⟨Z2435,(R (R Z6490 u24 24) u88 88),Z2435,Z2435⟩,⟨Z3193,(R (R Z7192 u80 80) u98 98),Z3193,Z3193⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3232,(R (R Z7237 u24 24) u88 88),(R u1 Z16 1)⟩,⟨Z796,Z4216,Z796,Z796⟩,⟨(R u91 Z1590 91),Z5276,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6716 u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R Z193 u72 72),Z3417,(R (R (R Z7432 u24 24) u80 80) u88 88),(R Z193 u72 72)⟩,⟨Z1018,Z4512,Z1018,Z1018⟩,⟨(R u104 Z1863 104),Z5479,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2677,(R Z6864 u108 108),Z2677,Z2677⟩⟩,⟨⟨Z508,Z3645,(R (R (R Z7649 u24 24) u88 88) u98 98),Z508⟩,⟨Z1351,Z4963,Z1351,Z1351⟩,⟨Z2162,Z5765,Z2162,Z2162⟩,⟨Z2850,(R Z6992 u98 98),Z2850,Z2850⟩⟩,⟨⟨Z680,Z3824,Z680,Z680⟩,⟨Z1496,Z5095,Z1496,Z1496⟩,⟨Z2345,(R (R Z6124 u24 24) u88 88),Z2345,Z2345⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7108 u24 24) u88 88) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3271,Z7279,(R u1 Z38 1)⟩,⟨Z901,Z4284,Z901,Z901⟩,⟨(R (R Z1653 u80 80) u88 88),Z5379,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2557,Z6755,Z2557,Z2557⟩⟩,⟨⟨Z343,Z3465,(R (R Z7468 u80 80) u108 108),Z343⟩,⟨(R u85 Z1079 85),Z4584,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 Z1910 37),Z5508,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u37 Z2703 37),Z6898,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z558 91),Z3715,(R (R Z7673 u24 24) u88 88),(R u91 Z558 91)⟩,⟨(R u91 Z1379 91),Z5013,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2219 u108 108),Z5796,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2924 57),Z7027,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z704,Z3874,Z704,Z704⟩,⟨Z1515,Z5133,Z1515,Z1515⟩,⟨(R Z2377 u102 102),(R Z6308 u80 80),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u57 Z3106 57),(R Z7136 u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u120 Z3305 120),(R (R Z7338 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z926,Z4360,Z926,Z926⟩,⟨Z1736,Z5406,Z1736,Z1736⟩,⟨(R Z2593 u98 98),(R Z6784 u80 80),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u65 Z437 65),Z3563,(R (R (R Z7505 u24 24) u88 88) u108 108),(R u65 Z437 65)⟩,⟨(R u85 Z1128 85),Z4656,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5674,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R Z2775 u56 56),(R Z6925 u108 108),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3752,(R Z7691 u98 98),(R (R Z614 u80 80) u108 108)⟩,⟨(R u27 Z1396 27),Z5036,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2236,Z5851,Z2236,Z2236⟩,⟨(R u121 Z2943 121),(R Z7053 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z733,Z4076,Z733,Z733⟩,⟨Z1536,Z5159,Z1536,Z1536⟩,⟨Z2414,(R (R Z6460 u24 24) u88 88),Z2414,Z2414⟩,⟨Z3170,Z7170,Z3170,Z3170⟩⟩⟩,⟨⟨⟨(R u8 Z153 8),Z3355,(R (R (R Z7399 u24 24) u80 80) u88 88),(R u8 Z153 8)⟩,⟨(R u91 Z970 91),Z4436,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1817,Z5457,Z1817,Z1817⟩,⟨Z2649,(R (R Z6824 u24 24) u88 88),Z2649,Z2649⟩⟩,⟨⟨Z488,Z3603,Z7554,Z488⟩,⟨(R Z1199 u88 88),Z4910,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u121 Z2100 121),Z5735,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2821,Z6948,Z2821,Z2821⟩⟩,⟨⟨Z657,Z3789,(R Z7759 u98 98),Z657⟩,⟨(R u91 Z1428 91),Z5072,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2291 37),(R Z6044 u80 80),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2975 121),(R Z7077 u80 80),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z778,Z4144,Z778,Z778⟩,⟨Z1552,Z5185,Z1552,Z1552⟩,⟨Z2441,Z6512,Z2441,Z2441⟩,⟨Z3197,(R Z7197 u80 80),Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3247,(R Z7248 u98 98),(R u65 Z22 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4232,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1597 91),Z5316,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2516 121),Z6728,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z247,Z3434,(R Z7440 u80 80),Z247⟩,⟨Z1031,Z4528,Z1031,Z1031⟩,⟨(R u37 Z1876 37),Z5485,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2682,(R Z6868 u108 108),Z2682,Z2682⟩⟩,⟨⟨Z512,Z3656,(R (R Z7654 u24 24) u88 88),Z512⟩,⟨Z1355,Z4983,Z1355,Z1355⟩,⟨(R (R Z2167 u98 98) u108 108),Z5774,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u120 Z2890 120),(R Z6998 u98 98),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z684,Z3841,Z684,Z684⟩,⟨Z1503,Z5100,Z1503,Z1503⟩,⟨Z2352,(R Z6194 u98 98),Z2352,Z2352⟩,⟨Z3073,(R (R Z7113 u24 24) u88 88),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3280,(R (R Z7300 u80 80) u108 108),(R u1 Z42 1)⟩,⟨Z908,Z4304,Z908,Z908⟩,⟨(R (R Z1658 u80 80) u88 88),Z5383,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2568,Z6760,Z2568,Z2568⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3493,(R (R Z7472 u80 80) u108 108),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4600,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1914 37),Z5591,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6906,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z580,Z3722,(R (R Z7677 u24 24) u88 88),Z580⟩,⟨(R u91 Z1383 91),Z5019,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2224,Z5801,Z2224,Z2224⟩,⟨(R u121 Z2931 121),(R Z7038 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z714,Z3879,Z714,Z714⟩,⟨Z1519,Z5140,Z1519,Z1519⟩,⟨Z2382,(R Z6328 u80 80),Z2382,Z2382⟩,⟨(R u121 Z3136 121),Z7143,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u120 Z3310 120),(R (R Z7342 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z931,Z4380,Z931,Z931⟩,⟨Z1773,Z5431,Z1773,Z1773⟩,⟨Z2600,(R Z6790 u80 80),Z2600,Z2600⟩⟩,⟨⟨Z455,Z3569,(R (R Z7509 u24 24) u88 88),Z455⟩,⟨Z1138,Z4676,Z1138,Z1138⟩,⟨(R u101 Z1998 101),Z5712,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2779 u56 56),(R (R (R Z6934 u24 24) u80 80) u88 88),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z618,Z3756,(R Z7716 u108 108),Z618⟩,⟨(R u27 Z1400 27),Z5042,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2240,Z5861,Z2240,Z2240⟩,⟨(R u57 Z2947 57),(R Z7061 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z763,Z4092,Z763,Z763⟩,⟨Z1540,Z5164,Z1540,Z1540⟩,⟨Z2424,(R (R Z6472 u24 24) u88 88),Z2424,Z2424⟩,⟨Z3178,(R (R Z7176 u24 24) u88 88),Z3178,Z3178⟩⟩⟩,⟨⟨⟨Z161,Z3375,(R Z7405 u80 80),Z161⟩,⟨(R u91 Z979 91),Z4452,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1822,Z5463,Z1822,Z1822⟩,⟨Z2656,(R (R Z6828 u24 24) u88 88),Z2656,Z2656⟩⟩,⟨⟨Z495,Z3616,(R (R (R Z7636 u24 24) u88 88) u108 108),Z495⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4918,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2112,Z5742,Z2112,Z2112⟩,⟨(R Z2829 u56 56),(R (R Z6971 u24 24) u88 88),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z668 u69 69),Z3799,(R Z7780 u108 108),(R Z668 u69 69)⟩,⟨Z1447,Z5078,Z1447,Z1447⟩,⟨(R u101 Z2311 101),(R (R Z6056 u24 24) u88 88),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2979 121),(R Z7081 u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z783,Z4160,Z783,Z783⟩,⟨(R u27 Z1559 27),Z5212,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2448,(R Z6556 u98 98),Z2448,Z2448⟩,⟨Z3201,(R (R Z7203 u24 24) u88 88),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3260,(R Z7254 u98 98),(R u65 Z27 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4252,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1627 u24 24),Z5350,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u121 Z2529 121),(R Z6741 u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3441,(R (R Z7448 u80 80) u98 98),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1038 u88 88),Z4548,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z1888 37),Z5491,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2687,Z6883,Z2687,Z2687⟩⟩,⟨⟨(R u91 Z541 91),Z3666,(R (R Z7658 u24 24) u88 88),(R u91 Z541 91)⟩,⟨(R u27 Z1363 27),Z5000,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2175,Z5781,Z2175,Z2175⟩,⟨(R u120 (R u104 Z2897 104) 120),Z7005,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨Z688,Z3860,Z688,Z688⟩,⟨Z1507,Z5112,Z1507,Z1507⟩,⟨Z2356,(R (R Z6246 u24 24) u88 88),Z2356,Z2356⟩,⟨Z3077,(R (R Z7117 u24 24) u88 88),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3293,(R (R Z7308 u24 24) u88 88),(R u65 Z62 65)⟩,⟨Z913,Z4320,Z913,Z913⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5391,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2580,(R Z6764 u80 80),Z2580,Z2580⟩⟩,⟨⟨(R u8 Z355 8),Z3510,(R Z7476 u80 80),(R u8 Z355 8)⟩,⟨Z1095,Z4620,Z1095,Z1095⟩,⟨(R u37 Z1970 37),Z5606,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6911,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z588,Z3729,(R (R Z7682 u24 24) u88 88),Z588⟩,⟨(R u91 Z1388 91),Z5023,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2228,Z5818,Z2228,Z2228⟩,⟨(R u121 Z2935 121),Z7044,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z718 u80 80),Z3883,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1528,Z5150,Z1528,Z1528⟩,⟨Z2401,(R (R Z6356 u24 24) u88 88),Z2401,Z2401⟩,⟨(R u121 Z3143 121),(R Z7155 u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3323,(R (R Z7355 u98 98) u108 108),(R u65 Z118 65)⟩,⟨Z935,Z4396,Z935,Z935⟩,⟨Z1788,Z5443,Z1788,Z1788⟩,⟨Z2626,Z6797,Z2626,Z2626⟩⟩,⟨⟨Z475,Z3575,(R Z7522 u98 98),Z475⟩,⟨(R Z1147 u88 88),Z4700,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u120 (R u104 Z2043 104) 120),Z5717,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨Z2788,(R (R Z6939 u80 80) u108 108),Z2788,Z2788⟩⟩,⟨⟨Z640,Z3762,(R Z7737 u98 98),Z640⟩,⟨(R u27 Z1404 27),Z5058,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2244,Z5956,Z2244,Z2244⟩,⟨(R u57 Z2951 57),Z7066,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z768,Z4112,Z768,Z768⟩,⟨Z1544,Z5173,Z1544,Z1544⟩,⟨Z2431,(R (R Z6482 u24 24) u88 88),Z2431,Z2431⟩,⟨Z3186,Z7184,Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z181,Z3382,(R (R (R Z7423 u24 24) u80 80) u88 88),Z181⟩,⟨Z1004,Z4472,Z1004,Z1004⟩,⟨Z1832,Z5468,Z1832,Z1832⟩,⟨Z2663,(R Z6844 u98 98),Z2663,Z2663⟩⟩,⟨⟨Z499,Z3632,(R (R Z7640 u24 24) u88 88),Z499⟩,⟨Z1324,Z4945,Z1324,Z1324⟩,⟨Z2132,Z5753,Z2132,Z2132⟩,⟨(R u120 Z2833 120),(R (R Z6976 u24 24) u88 88),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z672,Z3814,(R Z7819 u108 108),Z672⟩,⟨(R Z1472 u21 21),Z5083,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R u101 Z2320 101),Z6080,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2998,Z7086,Z2998,Z2998⟩⟩,⟨⟨Z787,Z4180,Z787,Z787⟩,⟨(R u27 Z1566 27),Z5240,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2458,(R Z6632 u108 108),Z2458,Z2458⟩,⟨Z3205,(R (R (R Z7228 u24 24) u88 88) u98 98),Z3205,Z3205⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3210,(R (R Z7234 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z793,Z4204,Z793,Z793⟩,⟨(R u91 Z1584 91),Z5271,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2464,Z6668,Z2464,Z2464⟩⟩,⟨⟨(R Z190 u72 72),Z3412,(R (R (R Z7429 u24 24) u80 80) u88 88),(R Z190 u72 72)⟩,⟨Z1013,Z4492,Z1013,Z1013⟩,⟨(R u104 Z1850 104),Z5474,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2673 u56 56),Z6854,(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z505,Z3641,(R (R (R Z7646 u24 24) u88 88) u98 98),Z505⟩,⟨Z1345,Z4958,Z1345,Z1345⟩,⟨Z2141,Z5760,Z2141,Z2141⟩,⟨(R u120 Z2840 120),(R (R Z6981 u24 24) u88 88),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z677,Z3821,Z677,Z677⟩,⟨(R u85 Z1482 85),Z5091,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2339,Z6103,Z2339,Z2339⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7093,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨Z35,Z3267,(R Z7274 u108 108),Z35⟩,⟨Z895,Z4272,Z895,Z895⟩,⟨(R Z1632 u24 24),Z5372,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨Z2551,Z6750,Z2551,Z2551⟩⟩,⟨⟨Z300,Z3449,(R Z7457 u80 80),Z300⟩,⟨(R u85 Z1072 85),Z4568,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1899 101),Z5500,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2693,Z6892,Z2693,Z2693⟩⟩,⟨⟨(R u91 Z554 91),Z3708,(R (R (R Z7670 u24 24) u88 88) u108 108),(R u91 Z554 91)⟩,⟨(R u27 Z1374 27),Z5010,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2207,Z5789,Z2207,Z2207⟩,⟨(R u57 Z2916 57),Z7022,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z695,Z3866,Z695,Z695⟩,⟨Z1512,Z5129,Z1512,Z1512⟩,⟨Z2371,(R (R (R Z6302 u24 24) u80 80) u88 88),Z2371,Z2371⟩,⟨(R Z3102 u108 108),(R Z7133 u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u120 Z3301 120),(R (R Z7334 u24 24) u88 88),(R u65 Z69 65)⟩,⟨Z922,Z4344,Z922,Z922⟩,⟨Z1733,Z5402,Z1733,Z1733⟩,⟨(R Z2590 u98 98),(R (R (R Z6781 u24 24) u80 80) u88 88),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨Z406,Z3536,(R (R Z7501 u24 24) u88 88),Z406⟩,⟨(R (R Z1116 u21 21) u24 24),Z4644,(R (R Z1116 u21 21) u24 24),(R (R Z1116 u21 21) u24 24)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5657,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2770,Z6921,Z2770,Z2770⟩⟩,⟨⟨Z605,Z3747,(R (R Z7687 u24 24) u88 88),Z605⟩,⟨(R u91 Z1393 91),Z5029,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2233,Z5841,Z2233,Z2233⟩,⟨(R u121 Z2940 121),Z7050,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z724,Z4064,Z724,Z724⟩,⟨Z1533,Z5156,Z1533,Z1533⟩,⟨Z2409,(R (R (R Z6454 u24 24) u88 88) u98 98),Z2409,Z2409⟩,⟨Z3158,Z7165,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3341,Z7383,(R u65 Z130 65)⟩,⟨(R u27 Z954 27),Z4424,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1812,Z5454,Z1812,Z1812⟩,⟨Z2645,(R (R Z6820 u24 24) u88 88),Z2645,Z2645⟩⟩,⟨⟨Z484,Z3591,Z7537,Z484⟩,⟨(R u85 Z1188 85),Z4732,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2086,Z5724,Z2086,Z2086⟩,⟨(R Z2804 u102 102),(R Z6944 u80 80),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z648,Z3783,(R (R Z7752 u98 98) u108 108),Z648⟩,⟨(R u91 Z1425 91),Z5067,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2278 37),(R (R Z5984 u24 24) u88 88),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2956 57),(R (R Z7072 u80 80) u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z774 u80 80),Z4132,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1549,Z5180,Z1549,Z1549⟩,⟨Z2436,(R (R Z6492 u24 24) u88 88),Z2436,Z2436⟩,⟨Z3194,(R Z7193 u80 80),Z3194,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3233,(R Z7238 u98 98),(R u1 Z18 1)⟩,⟨(R u8 Z797 8),Z4220,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u91 Z1591 91),Z5279,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2490 57),(R (R Z6719 u24 24) u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3420,(R (R (R Z7433 u24 24) u80 80) u88 88),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1025,Z4516,Z1025,Z1025⟩,⟨(R (R Z1868 u98 98) u108 108),Z5480,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u120 Z2678 120),(R Z6865 u108 108),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z509,Z3647,(R (R (R Z7650 u24 24) u88 88) u98 98),Z509⟩,⟨Z1352,Z4965,Z1352,Z1352⟩,⟨(R (R Z2164 u98 98) u108 108),Z5767,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2858,(R (R Z6994 u98 98) u108 108),Z2858,Z2858⟩⟩,⟨⟨Z681,Z3830,Z681,Z681⟩,⟨Z1500,Z5096,Z1500,Z1500⟩,⟨Z2348,(R Z6174 u80 80),Z2348,Z2348⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7109 u24 24) u88 88),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3274,(R (R (R Z7295 u24 24) u80 80) u88 88),(R u1 Z39 1)⟩,⟨Z903,Z4288,Z903,Z903⟩,⟨(R Z1654 u88 88),Z5380,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2560,(R Z6757 u108 108),Z2560,Z2560⟩⟩,⟨⟨Z346,Z3469,(R (R Z7469 u80 80) u108 108),Z346⟩,⟨(R u85 Z1081 85),Z4588,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u37 Z1911 37),Z5529,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u101 Z2729 101),Z6901,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z565,Z3716,(R (R Z7674 u24 24) u88 88),Z565⟩,⟨(R u91 Z1380 91),Z5014,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2220 u108 108),Z5797,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2926 57),Z7031,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z705,Z3875,Z705,Z705⟩,⟨Z1516,Z5135,Z1516,Z1516⟩,⟨(R Z2379 u102 102),(R Z6316 u80 80),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u57 Z3112 57),(R Z7138 u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u120 Z3307 120),(R (R Z7339 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z927,Z4364,Z927,Z927⟩,⟨Z1737,Z5407,Z1737,Z1737⟩,⟨Z2594,(R (R Z6786 u80 80) u108 108),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z441 65),Z3564,(R (R Z7506 u24 24) u88 88),(R u65 Z441 65)⟩,⟨(R u85 Z1129 85),Z4664,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1995 101),Z5691,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2776 u56 56),Z6926,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R Z615 u108 108),Z3753,(R Z7693 u98 98),(R Z615 u108 108)⟩,⟨(R u27 Z1397 27),Z5039,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2237,Z5852,Z2237,Z2237⟩,⟨(R u121 Z2944 121),(R (R Z7056 u24 24) u88 88),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z739,Z4080,Z739,Z739⟩,⟨Z1537,Z5160,Z1537,Z1537⟩,⟨Z2415,(R (R (R Z6466 u24 24) u88 88) u108 108),Z2415,Z2415⟩,⟨Z3172,Z7171,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3359,(R Z7400 u80 80),(R u8 Z158 8)⟩,⟨(R u91 Z971 91),Z4440,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1818,Z5458,Z1818,Z1818⟩,⟨Z2650,(R (R Z6825 u24 24) u88 88),Z2650,Z2650⟩⟩,⟨⟨Z489,Z3613,Z7563,Z489⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4911,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2102 121),Z5736,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2824,(R Z6949 u98 98),Z2824,Z2824⟩⟩,⟨⟨Z660,Z3792,(R Z7776 u108 108),Z660⟩,⟨(R u91 Z1429 91),Z5073,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2304 101),(R (R Z6053 u24 24) u88 88),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2976 121),(R Z7078 u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u8 Z779 8),Z4148,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1553,Z5190,Z1553,Z1553⟩,⟨Z2442,(R (R Z6542 u98 98) u108 108),Z2442,Z2442⟩,⟨Z3198,(R Z7198 u80 80),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3257,(R (R Z7250 u98 98) u108 108),(R u65 Z23 65)⟩,⟨(R u65 Z866 65),Z4236,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1598 91),Z5317,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2519 121),Z6729,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u8 Z259 8),Z3436,(R (R Z7444 u80 80) u98 98),(R u8 Z259 8)⟩,⟨Z1035,Z4532,Z1035,Z1035⟩,⟨(R u37 Z1879 37),Z5487,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 Z2684 120),Z6872,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3661,(R (R Z7655 u24 24) u88 88),(R u27 Z518 27)⟩,⟨Z1356,Z4988,Z1356,Z1356⟩,⟨(R Z2168 u98 98),Z5776,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u120 (R u104 Z2891 104) 120),(R Z6999 u98 98),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z685,Z3854,Z685,Z685⟩,⟨Z1504,Z5101,Z1504,Z1504⟩,⟨Z2353,(R Z6196 u98 98),Z2353,Z2353⟩,⟨Z3074,(R (R Z7114 u24 24) u88 88),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3283,(R Z7301 u80 80),(R u1 Z43 1)⟩,⟨Z909,Z4308,Z909,Z909⟩,⟨Z1659,Z5384,Z1659,Z1659⟩,⟨Z2571,Z6761,Z2571,Z2571⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3495,(R (R Z7473 u80 80) u108 108),(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4604,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1915 37),Z5596,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u101 Z2738 101),(R Z6907 u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z583,Z3724,(R (R Z7678 u24 24) u88 88),Z583⟩,⟨(R u91 Z1384 91),Z5020,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2225,Z5805,Z2225,Z2225⟩,⟨(R u121 Z2932 121),Z7039,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z715,Z3880,Z715,Z715⟩,⟨Z1520,Z5145,Z1520,Z1520⟩,⟨Z2388,(R Z6332 u80 80),Z2388,Z2388⟩,⟨(R u121 Z3137 121),Z7144,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3313,(R Z7343 u98 98),(R u65 Z115 65)⟩,⟨Z932,Z4384,Z932,Z932⟩,⟨Z1775,Z5432,Z1775,Z1775⟩,⟨Z2616,(R Z6792 u80 80),Z2616,Z2616⟩⟩,⟨⟨Z459,Z3570,(R (R Z7510 u24 24) u88 88),Z459⟩,⟨Z1139,Z4684,Z1139,Z1139⟩,⟨(R u101 Z1999 101),Z5714,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 Z2780 120),(R Z6935 u80 80),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z621,Z3757,Z7719,Z621⟩,⟨(R u27 Z1401 27),Z5044,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2241,Z5862,Z2241,Z2241⟩,⟨(R u57 Z2948 57),Z7063,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z764,Z4096,Z764,Z764⟩,⟨Z1541,Z5165,Z1541,Z1541⟩,⟨Z2427,(R (R Z6476 u24 24) u88 88),Z2427,Z2427⟩,⟨Z3180,(R Z7178 u98 98),Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z165,Z3376,(R Z7406 u80 80),Z165⟩,⟨(R u91 Z980 91),Z4460,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1826,Z5464,Z1826,Z1826⟩,⟨Z2657,Z6837,Z2657,Z2657⟩⟩,⟨⟨Z496,Z3617,(R (R Z7637 u24 24) u88 88),Z496⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4931,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2117,Z5750,Z2117,Z2117⟩,⟨(R Z2830 u56 56),(R (R (R Z6972 u24 24) u88 88) u98 98),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z669 u69 69),Z3810,(R Z7781 u108 108),(R Z669 u69 69)⟩,⟨(R Z1468 u21 21),Z5079,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R u101 Z2313 101),Z6060,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2980 121),(R (R Z7083 u24 24) u88 88),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z784,Z4164,Z784,Z784⟩,⟨(R u27 Z1560 27),Z5214,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2451,(R Z6576 u108 108),Z2451,Z2451⟩,⟨Z3202,(R Z7205 u98 98),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3262,(R Z7258 u108 108),(R u65 Z31 65)⟩,⟨Z883,Z4256,Z883,Z883⟩,⟨(R Z1628 u24 24),Z5361,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2537,Z6745,Z2537,Z2537⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3443,(R (R Z7449 u80 80) u98 98),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R Z1040 u88 88),Z4552,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1894 101),Z5492,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2688,Z6884,Z2688,Z2688⟩⟩,⟨⟨(R u91 Z544 91),Z3668,(R (R Z7659 u24 24) u88 88),(R u91 Z544 91)⟩,⟨(R u27 Z1364 27),Z5002,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2181,Z5782,Z2181,Z2181⟩,⟨(R u120 (R u104 Z2899 104) 120),Z7006,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨Z689,Z3861,Z689,Z689⟩,⟨Z1508,Z5115,Z1508,Z1508⟩,⟨Z2358,(R (R Z6248 u24 24) u88 88),Z2358,Z2358⟩,⟨Z3091,(R Z7118 u98 98),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u120 Z3295 120),(R Z7310 u98 98),(R u65 Z63 65)⟩,⟨Z914,Z4324,Z914,Z914⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5394,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2582,(R (R Z6767 u24 24) u88 88),Z2582,Z2582⟩⟩,⟨⟨(R u8 Z358 8),Z3512,(R Z7477 u80 80),(R u8 Z358 8)⟩,⟨Z1112,Z4624,Z1112,Z1112⟩,⟨(R u37 Z1971 37),Z5616,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2753,Z6912,Z2753,Z2753⟩⟩,⟨⟨Z589,Z3742,(R (R Z7683 u24 24) u88 88),Z589⟩,⟨(R u91 Z1389 91),Z5024,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2229,Z5820,Z2229,Z2229⟩,⟨(R u121 Z2936 121),(R Z7046 u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z719 u80 80),Z3930,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1529,Z5151,Z1529,Z1529⟩,⟨Z2403,(R Z6362 u98 98),Z2403,Z2403⟩,⟨(R u121 Z3144 121),(R Z7156 u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3326,(R Z7356 u98 98),(R u65 Z125 65)⟩,⟨Z936,Z4400,Z936,Z936⟩,⟨Z1799,Z5444,Z1799,Z1799⟩,⟨Z2639,(R Z6799 u108 108),Z2639,Z2639⟩⟩,⟨⟨Z478,Z3577,(R (R Z7524 u98 98) u108 108),Z478⟩,⟨Z1148,Z4704,Z1148,Z1148⟩,⟨(R u120 (R u104 Z2045 104) 120),Z5718,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R u120 Z2790 120),(R Z6940 u80 80),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z642,Z3763,(R Z7738 u98 98),Z642⟩,⟨(R u91 Z1421 91),Z5063,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2245,Z5964,Z2245,Z2245⟩,⟨(R u57 Z2952 57),Z7067,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z770,Z4116,Z770,Z770⟩,⟨Z1545,Z5175,Z1545,Z1545⟩,⟨Z2432,(R (R Z6484 u24 24) u88 88),Z2432,Z2432⟩,⟨Z3187,(R Z7188 u80 80),Z3187,Z3187⟩⟩⟩,⟨⟨⟨Z182,Z3390,(R (R (R (R Z7424 u24 24) u80 80) u88 88) u98 98),Z182⟩,⟨Z1005,Z4476,Z1005,Z1005⟩,⟨Z1833,Z5470,Z1833,Z1833⟩,⟨Z2667,(R Z6849 u108 108),Z2667,Z2667⟩⟩,⟨⟨Z500,Z3633,(R (R Z7641 u24 24) u88 88),Z500⟩,⟨Z1329,Z4946,Z1329,Z1329⟩,⟨Z2135,Z5754,Z2135,Z2135⟩,⟨(R u120 Z2834 120),(R (R Z6977 u24 24) u88 88),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z673,Z3816,(R Z7821 u108 108),Z673⟩,⟨(R Z1473 u21 21),Z5085,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u101 Z2322 101),Z6088,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2999,(R Z7088 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u8 Z788 8),Z4184,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u27 Z1570 27),Z5266,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2459 u40 40),(R Z6636 u108 108),(R Z2459 u40 40),(R Z2459 u40 40)⟩,⟨Z3206,(R (R Z7229 u24 24) u88 88),Z3206,Z3206⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38744 ok38744)
