import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s27379 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783712106397941788) (lf 57349) (lf 57349)) (node (lf 131403384938639) (lf 1080973874617188416) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553951430) (lf 990900779068653638) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16443416757)) (node (node (lf 9597722761) (lf 878307492533633076) (lf 9597722761) (lf 9597722761)) (node (lf 12416622745) (lf 1112516660436992008) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918370892693662) (lf 8117261028144852451348) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9445872513899808129212)) (node (node (lf 32437673631771) (lf 131956428857440) (lf 32437673631771) (lf 32437673631771)) (node (lf 55531042054213) (lf 999913478498795600) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738633) (lf 1153052357497454702) (lf 66527500738633) (lf 66527500738633)) (lf 3227913)) (node (node (lf 15101075613) (lf 1117024659453181980) (lf 15101075613) (lf 15101075613)) (node (lf 7449747535) (lf 114358336749576) (lf 7449747535) (lf 7449747535)) (node (lf 140203773255855) (lf 127558247841886) (lf 140203773255855) (lf 140203773255855)) (lf 3244381))) (node (node (node (lf 1597587) (lf 1116999920441557020) (lf 1597587) (lf 1597587)) (node (lf 1482931) (lf 1080980472223924296) (lf 1482931) (lf 1482931)) (node (lf 14967070875) (lf 17181016192) (lf 14967070875) (lf 14967070875)) (lf 13872528070710259417144)) (node (node (lf 14161240211) (lf 1026927929907249210) (lf 14161240211) (lf 14161240211)) (node (lf 106115557187765) (lf 1466508) (lf 106115557187765) (lf 106115557187765)) (node (lf 17248821469) (lf 108861583835156) (lf 17248821469) (lf 17248821469)) (lf 9445881521099734106302)) (node (node (lf 12684861595) (lf 1144040762276560998) (lf 12684861595) (lf 12684861595)) (node (lf 8486466157489704943750) (lf 891789701160681480) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899593) (lf 1153030364848504900) (lf 136904835899593) (lf 136904835899593)) (lf 3440927)) (node (node (lf 125906229469349) (lf 8264979106917989695528) (lf 125906229469349) (lf 125906229469349)) (node (lf 16040714383) (lf 666610819571810318) (lf 16040714383) (lf 16040714383)) (lf 141303419314385) (lf 3539303))) (node (node (node (lf 4764852231) (lf 878297596123529256) (lf 4764852231) (lf 4764852231)) (node (lf 466967) (lf 1144046260170244168) (lf 466967) (lf 466967)) (node (lf 139103322218709) (lf 1062930885449515022) (lf 139103322218709) (lf 139103322218709)) (lf 16980599019)) (node (node (lf 117110136348821) (lf 1135012668542779456) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362592303) (lf 1044933529370951694) (lf 4362592303) (lf 4362592303)) (node (lf 128108474425509) (lf 127553684439066) (lf 128108474425509) (lf 128108474425509)) (lf 141304359002361)) (node (node (lf 121508719730829) (lf 1080973871932833816) (lf 121508719730829) (lf 121508719730829)) (node (lf 127557309112518) (lf 7305577260705321746440) (lf 127557309112518) (lf 127557309112518)) (node (lf 16040960235) (lf 9445669823322025230406) (lf 16040960235) (lf 16040960235)) (lf 3359035)) (node (node (lf 15503532199) (lf 9298167911833444024360) (lf 15503532199) (lf 15503532199)) (node (lf 14430150867) (lf 1044916486806503444) (lf 14430150867) (lf 14430150867)) (lf 2007251) (lf 3506553))) (node (node (node (lf 11342651529) (lf 878300895061114926) (lf 11342651529) (lf 11342651529)) (node (lf 1368215) (lf 9150621013826612281444) (lf 1368215) (lf 1368215)) (node (lf 69825364418591) (lf 129751902093326) (lf 69825364418591) (lf 69825364418591)) (lf 141304224768189)) (node (node (lf 10671546503) (lf 1026937276360065108) (lf 10671546503) (lf 10671546503)) (node (lf 17114325151) (lf 2023612) (lf 17114325151) (lf 17114325151)) (node (lf 128108608413863) (lf 990900780679266374) (lf 128108608413863) (lf 128108608413863)) (lf 141303956250817)) (node (node (lf 122606218043535) (lf 8265006121918684200988) (lf 122606218043535) (lf 122606218043535)) (node (lf 1794255) (lf 1153011673688178696) (lf 1794255) (lf 1794255)) (node (lf 1135039063399366860) (lf 120960238452816) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3293511)) (node (node (lf 128104447385737) (lf 9150485876150976970798) (lf 128104447385737) (lf 128104447385737)) (node (lf 134705007206549) (lf 140748495356032) (lf 134705007206549) (lf 134705007206549)) (lf 8121131061) (lf 878294296514854936)))) (node (node (node (node (lf 1138821) (lf 878307490923020316) (lf 1138821) (lf 1138821)) (node (lf 130853629116558) (lf 8412724209487914467392) (lf 130853629116558) (lf 130853629116558)) (node (lf 9076798001593970114710) (lf 1071965572361470022) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 974951)) (node (node (lf 1712271) (lf 1008905281906409524) (lf 1712271) (lf 1712271)) (node (lf 12416524441) (lf 98416626597914) (lf 12416524441) (lf 12416524441)) (node (lf 70925010329693) (lf 891802896105521172) (lf 70925010329693) (lf 70925010329693)) (lf 70927023726687)) (node (node (lf 120407194820755) (lf 1135030260728823904) (lf 120407194820755) (lf 120407194820755)) (node (lf 11953940565910645915652) (lf 14765416540) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132506789404901) (lf 13289095238) (lf 132506789404901) (lf 132506789404901)) (lf 3244303)) (node (node (lf 1843393) (lf 1080956280149180446) (lf 1843393) (lf 1843393)) (node (lf 5302181903) (lf 120955406614536) (lf 5302181903) (lf 5302181903)) (node (lf 9372026984762365821102) (lf 140753058660456) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3375457))) (node (node (node (lf 1409359877) (lf 878294296917508126) (lf 1409359877) (lf 1409359877)) (node (lf 1482805) (lf 9150593976835685220424) (lf 1482805) (lf 1482805)) (node (lf 1810525) (lf 1071977666989375580) (lf 1810525) (lf 1810525)) (lf 9445854497302812360888)) (node (node (lf 29139004497941) (lf 1144021520219095098) (lf 29139004497941) (lf 29139004497941)) (node (lf 139100906021045) (lf 135804451127388) (lf 139100906021045) (lf 139100906021045)) (node (lf 7181475939) (lf 120956211920916) (lf 7181475939) (lf 7181475939)) (lf 2105473)) (node (node (lf 103914386186381) (lf 138554572824700) (lf 103914386186381) (lf 103914386186381)) (node (lf 40136939708425) (lf 129751768432648) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803241) (lf 14764703812) (lf 136905372803241) (lf 136905372803241)) (lf 3195179)) (node (node (lf 1026919682362613922) (lf 1080969474959999016) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1513262256791076936) (lf 9530605582) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 1153054011731804368) (lf 3482023))) (node (node (node (lf 10134610055) (lf 878307491728326696) (lf 10134610055) (lf 10134610055)) (node (lf 93696104730989123072213014) (lf 9298276022413756923988) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811344076) (lf 90169483493390) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 17114816731)) (node (node (lf 7822230220957885309074) (lf 954873085252239432) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4228243487) (lf 12013699092) (lf 4228243487) (lf 4228243487)) (node (lf 134706081079461) (lf 8781641055673546145818) (lf 134706081079461) (lf 134706081079461)) (lf 141304358969585)) (node (node (lf 52228882882575) (lf 7379454319987958022172) (lf 52228882882575) (lf 52228882882575)) (node (lf 1044949476249747592) (lf 1062930885046861832) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16846282987) (lf 15839313990) (lf 16846282987) (lf 16846282987)) (lf 3408193)) (node (node (lf 15503581351) (lf 9150611973642008690728) (lf 15503581351) (lf 15503581351)) (node (lf 14430134419) (lf 84671791136794) (lf 14430134419) (lf 14430134419)) (lf 2023603) (lf 3391869))) (node (node (node (lf 1155211) (lf 954870335063883822) (lf 1155211) (lf 1155211)) (node (lf 4362543157) (lf 1135043461646352504) (lf 4362543157) (lf 4362543157)) (node (lf 123710025195735) (lf 114358739402766) (lf 123710025195735) (lf 123710025195735)) (lf 141304224719085)) (node (node (lf 1253401) (lf 1117009268907638868) (lf 1253401) (lf 1253401)) (node (lf 17248559295) (lf 1466436) (lf 17248559295) (lf 17248559295)) (node (lf 9076870068535266394310) (lf 13959987280) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 9482770506747171700928)) (node (node (lf 15100797085) (lf 1080973872201269276) (lf 15100797085) (lf 15100797085)) (node (lf 1925315) (lf 1044938476770623496) (lf 1925315) (lf 1925315)) (node (lf 13503516619794991923246) (lf 130855843250256) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3342667)) (node (node (lf 1044936279962468488) (lf 1080987067548958766) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134154714497172) (lf 120958896668764) (lf 134154714497172) (lf 134154714497172)) (lf 7852564565) (lf 954870333587488792)))) (node (node (node (node (lf 1138823) (lf 963877533110681628) (lf 1138823) (lf 1138823)) (node (lf 385065) (lf 9371954901322555981888) (lf 385065) (lf 385065)) (node (lf 6241869851) (lf 999913475881549904) (lf 6241869851) (lf 6241869851)) (lf 2023655)) (node (node (lf 1712265) (lf 131954483036212) (lf 1712265) (lf 1712265)) (node (lf 1531963) (lf 16577429644) (lf 1531963) (lf 1531963)) (node (lf 1585337444088905808) (lf 1071946881200668692) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 141304358985967)) (node (node (lf 8043618171440365453450) (lf 1035953271707844708) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217785703672605851654) (lf 17181892736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404873) (lf 14899707998) (lf 132506789404873) (lf 132506789404873)) (lf 3375385)) (node (node (lf 11208532131) (lf 1144046257351671838) (lf 11208532131) (lf 11208532131)) (node (lf 14027448519) (lf 130851011411976) (lf 14027448519) (lf 14027448519)) (lf 141303419363565) (lf 3391845))) (node (node (node (lf 10000343173) (lf 963877533244899358) (lf 10000343173) (lf 10000343173)) (node (lf 101716973625493) (lf 1080989268317077576) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332555767837) (lf 1153043559793819742) (lf 53332555767837) (lf 53332555767837)) (lf 2056315)) (node (node (lf 83418980840616371454885892) (lf 1008911878976176192) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 139100905971869) (lf 135805256433768) (lf 139100905971869) (lf 139100905971869)) (node (lf 15772442787) (lf 1062970468271357972) (lf 15772442787) (lf 15772442787)) (lf 70927023808609)) (node (node (lf 12684861589) (lf 1135043458626453624) (lf 12684861589) (lf 12684861589)) (node (lf 57729796874309) (lf 639585918440816648) (lf 57729796874309) (lf 57729796874309)) (node (lf 9150666052579048063144) (lf 17180917828) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3473717)) (node (node (lf 1026919682362613892) (lf 8486403086197690269736) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 123709085573321) (lf 1071934786035892238) (lf 123709085573321) (lf 123709085573321)) (lf 958547) (lf 3473779))) (node (node (node (lf 13356032135) (lf 1008898684836642856) (lf 13356032135) (lf 13356032135)) (node (lf 1515671) (lf 9150621011627589025888) (lf 1515671) (lf 1515671)) (node (lf 9298154428528259072156) (lf 999889286759956494) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 2072701)) (node (node (lf 1237015) (lf 1035937878545055816) (lf 1237015) (lf 1237015)) (node (lf 12953575599) (lf 108863664980038) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 108862657577028) (lf 1892455) (lf 1892455)) (lf 141304358904001)) (node (node (lf 10671579279) (lf 9150341751067296202780) (lf 10671579279) (lf 10671579279)) (node (lf 876635) (lf 103365099978760) (lf 876635) (lf 876635)) (node (lf 132507057823949) (lf 9445723866517553774662) (lf 132507057823949) (lf 132507057823949)) (lf 3178821)) (node (node (lf 2751782921) (lf 1144046258022760488) (lf 2751782921) (lf 2751782921)) (node (lf 51132995625029) (lf 990876589812842522) (lf 51132995625029) (lf 51132995625029)) (lf 1859795) (lf 3359103))) (node (node (node (lf 918820095354028164) (lf 131953072824366) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4362543145) (lf 806222407751811080) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862863) (lf 15838855182) (lf 140202833862863) (lf 140202833862863)) (lf 141304224653501)) (node (node (lf 1261038683667218440) (lf 1026938375871692886) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 17248559289) (lf 936857586157355078) (lf 17248559289) (lf 17248559289)) (node (lf 9076870067985174806694) (lf 1153035864823038032) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9482761497348356702400)) (node (node (lf 1581215) (lf 8265096193911231774748) (lf 1581215) (lf 1581215)) (node (lf 8634058124478226382986) (lf 129751499440136) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 140203907735783) (lf 1062977069367754832) (lf 140203907735783) (lf 140203907735783)) (lf 3293521)) (node (node (lf 7181131811) (lf 1135039059170656302) (lf 7181131811) (lf 7181131811)) (node (lf 52232641470535) (lf 1146948) (lf 52232641470535) (lf 52232641470535)) (lf 16712114405) (lf 131951597019160)))) (node (node (node (node (lf 1204363) (lf 1035913685531148316) (lf 1204363) (lf 1204363)) (node (lf 434227) (lf 9298276011418640646208) (lf 434227) (lf 434227)) (node (lf 16846135515) (lf 14899314782) (lf 16846135515) (lf 16846135515)) (lf 13872528070710259515496)) (node (node (lf 10403094675) (lf 878307492936286266) (lf 10403094675) (lf 10403094675)) (node (lf 1126004373065261234) (lf 135802974732358) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15101321425) (lf 1044916484390289428) (lf 15101321425) (lf 15101321425)) (lf 141304358756543)) (node (node (lf 1279072873654468628) (lf 1144039662764933220) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8486466157489772093634) (lf 693631317556019208) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108608430249) (lf 936857579513495620) (lf 128108608430249) (lf 128108608430249)) (lf 3162395)) (node (node (lf 99517145063587) (lf 9297942731852075089960) (lf 99517145063587) (lf 99517145063587)) (node (lf 16040714439) (lf 1062977064535916552) (lf 16040714439) (lf 16040714439)) (lf 141303419363537) (lf 3359079))) (node (node (node (lf 11074183301) (lf 1116999920575774750) (lf 11074183301) (lf 11074183301)) (node (lf 9002857885867424759972) (lf 9150620998433449492552) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12839366271999406669852) (lf 846758103335731214) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8389615675)) (node (node (lf 99516339658901) (lf 131954281373760) (lf 99516339658901) (lf 99516339658901)) (node (lf 1135012671898730652) (lf 98417297702926) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1603345245998456930) (lf 891802896508174362) (lf 1603345245998456930) (lf 1603345245998456930)) (lf 70926889590849)) (node (node (lf 14832607389) (lf 1144052856904466556) (lf 14832607389) (lf 14832607389)) (node (lf 128107132035271) (lf 9445372551661757775880) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150666052578913616040) (lf 8191291226307494019142) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3408183)) (node (node (lf 6912598055) (lf 1080980470076440616) (lf 6912598055) (lf 6912598055)) (node (lf 16175079633) (lf 891794099475628052) (lf 16175079633) (lf 16175079633)) (lf 111830139851395718072385586) (lf 3408249))) (node (node (node (lf 9740205152082650513412) (lf 131954482937896) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1466519) (lf 9298276029010826690656) (lf 1466519) (lf 1466519)) (node (lf 53332690001951) (lf 103363623026702) (lf 53332690001951) (lf 53332690001951)) (lf 1711438235534573660)) (node (node (lf 10671562903) (lf 1144024265844047944) (lf 10671562903) (lf 10671562903)) (node (lf 12819325087) (lf 15839158436) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777123) (lf 122056797306948) (lf 131407277777123) (lf 131407277777123)) (lf 141304224751809)) (node (node (lf 14966579351) (lf 7379508363183486566428) (lf 14966579351) (lf 14966579351)) (node (lf 1794253) (lf 11006967816) (lf 1794253) (lf 1794253)) (node (lf 1135039063399416036) (lf 1062977068696666182) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342661)) (node (node (lf 92919941079177) (lf 1080969475362652206) (lf 92919941079177) (lf 92919941079177)) (node (lf 12544308438262509879364) (lf 114360216289360) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2007157) (lf 3506559))) (node (node (node (lf 1216014783430770703) (lf 1135002772938129454) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8120639529) (lf 1112497968739041288) (lf 8120639529) (lf 8120639529)) (node (lf 9371954918371161194702) (lf 9445777878926756741134) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 139104664395965)) (node (node (lf 12416393365) (lf 1135024766928781398) (lf 12416393365) (lf 12416393365)) (node (lf 581699) (lf 1044943977214443590) (lf 581699) (lf 581699)) (node (lf 57731273498665) (lf 1933476) (lf 57731273498665) (lf 57731273498665)) (lf 3547567)) (node (node (lf 12953297049) (lf 9298167905236374257692) (lf 12953297049) (lf 12953297049)) (node (lf 14832738445) (lf 8117459179931387346952) (lf 14832738445) (lf 14832738445)) (node (lf 132507191861423) (lf 122060555403356) (lf 132507191861423) (lf 132507191861423)) (lf 3424599)) (node (node (lf 909359) (lf 1080987067951611956) (lf 909359) (lf 909359)) (node (lf 122609976631495) (lf 130851279847492) (lf 122609976631495) (lf 122609976631495)) (lf 16980549845) (lf 1144021517937393688))))) (node (node (node (node (node (lf 155655) (lf 878300893853155356) (lf 155655) (lf 155655)) (node (lf 131404458745999) (lf 9150485886046581620800) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108007568553951382) (lf 999907978323411014) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9298276040562678857908)) (node (node (lf 1171597) (lf 900827139937992756) (lf 1171597) (lf 1171597)) (node (lf 16711622837) (lf 98415821291534) (lf 16711622837) (lf 16711622837)) (node (lf 9371950412022486253726) (lf 1062934184387100692) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9335178535360133824700)) (node (node (lf 10404368998033204142098) (lf 131956429316192) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11953940565910847266882) (lf 1044949474772582480) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 66527500738601) (lf 108864268189764) (lf 66527500738601) (lf 66527500738601)) (lf 3326217)) (node (node (lf 1581209) (lf 1135039057962696732) (lf 1581209) (lf 1581209)) (node (lf 5436465167) (lf 8191291192222633558024) (lf 5436465167) (lf 5436465167)) (node (lf 9372026984762366017742) (lf 15839510622) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3277149))) (node (node (node (lf 1597603) (lf 1135014318951071772) (lf 1597603) (lf 1597603)) (node (lf 1532083) (lf 9298113886230101524552) (lf 1532083) (lf 1532083)) (node (lf 14698569883) (lf 999920072951316572) (lf 14698569883) (lf 14698569883)) (lf 141303956283625)) (node (node (lf 7748434236364146507923) (lf 131954483085370) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115557187741) (lf 1146999) (lf 106115557187741) (lf 106115557187741)) (node (lf 17248821457) (lf 8117459186528457113620) (lf 17248821457) (lf 17248821457)) (lf 9445881521099733975230)) (node (node (lf 14832345243) (lf 136355549110392) (lf 14832345243) (lf 14832345243)) (node (lf 1646665) (lf 9396355080) (lf 1646665) (lf 1646665)) (node (lf 136904835899561) (lf 13959299140) (lf 136904835899561) (lf 136904835899561)) (lf 3490079)) (node (node (lf 125905424130181) (lf 1080966176425066536) (lf 125905424130181) (lf 125905424130181)) (node (lf 1712209) (lf 103363623616526) (lf 1712209) (lf 1712209)) (lf 1153054011731837160) (lf 3211631))) (node (node (node (lf 10134560903) (lf 878300894658461736) (lf 10134560903) (lf 10134560903)) (node (lf 516135) (lf 9372062992111659581512) (lf 516135) (lf 516135)) (node (lf 123709890928797) (lf 84671925010446) (lf 123709890928797) (lf 123709890928797)) (lf 16980599003)) (node (node (lf 117110136283269) (lf 1135014321366990912) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592287) (lf 1071955127135223822) (lf 4362592287) (lf 4362592287)) (node (lf 130307497681061) (lf 15838953498) (lf 130307497681061) (lf 130307497681061)) (lf 141304359002353)) (node (node (lf 8117414155484147122316) (lf 9371846792941266337816) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 114362699792520) (lf 81372987424776) (lf 114362699792520) (lf 114362699792520)) (node (lf 15906726115) (lf 120959567364166) (lf 15906726115) (lf 15906726115)) (lf 3440955)) (node (node (lf 11745419427) (lf 9371954888128416448552) (lf 11745419427) (lf 11745419427)) (node (lf 14698586323) (lf 1071938084570775572) (lf 14698586323) (lf 14698586323)) (lf 2007219) (lf 3539321))) (node (node (node (lf 13490135177) (lf 864786795295408174) (lf 13490135177) (lf 13490135177)) (node (lf 2023591) (lf 1117024664285020260) (lf 2023591) (lf 2023591)) (node (lf 105785658228184424664186958) (lf 1071934784022282254) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 139105067180253)) (node (node (lf 14429708439) (lf 1035944475614822484) (lf 14429708439) (lf 14429708439)) (node (lf 1581121) (lf 135802974158916) (lf 1581121) (lf 1581121)) (node (lf 131407143526599) (lf 999907979934023750) (lf 131407143526599) (lf 131407143526599)) (lf 141303956119745)) (node (node (lf 122608365592719) (lf 7822320292945868685340) (lf 122608365592719) (lf 122608365592719)) (node (lf 1925327) (lf 103363220373512) (lf 1925327) (lf 1925327)) (node (lf 1957999) (lf 122059750096976) (lf 1957999) (lf 1957999)) (lf 3162443)) (node (node (lf 828755251310133384) (lf 9371846805035894243374) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 134155184283858) (lf 12617613380) (lf 134155184283858) (lf 134155184283858)) (lf 8389566565) (lf 878300893584719896)))) (node (node (node (node (lf 1204357) (lf 900805696709787676) (lf 1204357) (lf 1204357)) (node (lf 130854635823246) (lf 1080987068756918336) (lf 130854635823246) (lf 130854635823246)) (node (lf 1794139) (lf 1153030365654286406) (lf 1794139) (lf 1794139)) (lf 974935)) (node (node (lf 1155209) (lf 1008913530995081268) (lf 1155209) (lf 1155209)) (node (lf 16711622825) (lf 135800021942298) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329681) (lf 936838892379308052) (lf 70925010329681) (lf 70925010329681)) (lf 115457138711704186634747998)) (node (node (lf 6862900449933387776138) (lf 1135030264486920288) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1630279) (lf 16577708126) (lf 1630279) (lf 1630279)) (node (lf 136904835916005) (lf 990900782289879110) (lf 136904835916005) (lf 136904835916005)) (lf 3293455)) (node (node (lf 1008911880251736216) (lf 1080959578684112926) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 7449862223) (lf 122054918258696) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762097385646) (lf 15973843054) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3490145))) (node (node (node (lf 4630585349) (lf 878307491057238046) (lf 4630585349) (lf 4630585349)) (node (lf 1387172460663054386) (lf 9298167929425630068808) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 53332555817045) (lf 1153042460282191964) (lf 53332555817045) (lf 53332555817045)) (lf 1153058410315284664)) (node (node (lf 46731190542357) (lf 900827140743299136) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115557138589) (lf 122057804316766) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504023779) (lf 15838904340) (lf 15504023779) (lf 15504023779)) (lf 70927023841401)) (node (node (lf 121506572230797) (lf 139654083993726) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729796874311) (lf 1152998479548645384) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789159081) (lf 14898937924) (lf 132506789159081) (lf 132506789159081)) (lf 3375413)) (node (node (lf 1026913085091496068) (lf 9150449844055423057960) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 184723389923400) (lf 990869992743075854) (lf 184723389923400) (lf 184723389923400)) (lf 1153054011597586640) (lf 3359091))) (node (node (node (lf 11208351879) (lf 900827139132686376) (lf 11208351879) (lf 11208351879)) (node (lf 1515699) (lf 1080987070233313366) (lf 1515699) (lf 1515699)) (node (lf 8265136760400524181660) (lf 936838891976654862) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 17114816699)) (node (node (lf 7822230218758660702340) (lf 963880284506996808) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8523341871) (lf 16577429668) (lf 8523341871) (lf 8523341871)) (node (lf 1099008067021611234) (lf 12617809988) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304358969569)) (node (node (lf 10551960982613777399830) (lf 8264898035527627112476) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 127557309112456) (lf 693629113969360904) (lf 127557309112456) (lf 127557309112456)) (node (lf 139104396091627) (lf 8191345269503022563398) (lf 139104396091627) (lf 139104396091627)) (lf 3440961)) (node (node (lf 15503515783) (lf 1080990365681238056) (lf 15503515783) (lf 15503515783)) (node (lf 14698569875) (lf 891797398010511386) (lf 14698569875) (lf 14698569875)) (lf 2056419) (lf 3416479))) (node (node (node (lf 1171595) (lf 1008913530592428078) (lf 1171595) (lf 1171595)) (node (lf 3825639465) (lf 1144050660901109880) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862875) (lf 8117504219226196017166) (lf 140202833862875) (lf 140202833862875)) (lf 141304224719069)) (node (node (lf 10330428896601853558792) (lf 1135023667417153620) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953559225) (lf 2023492) (lf 12953559225) (lf 12953559225)) (node (lf 9076870068535266394278) (lf 990906278237405264) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 9482770506747171569856)) (node (node (lf 1302681) (lf 9150485866255372320796) (lf 1302681) (lf 1302681)) (node (lf 1925339) (lf 936823494653018120) (lf 1925339) (lf 1925339)) (node (lf 13503584176538449985582) (lf 140751448047696) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3178833)) (node (node (lf 1044936279962452104) (lf 9150593962542034059310) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1098999269653364884) (lf 127555966435432) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 7852564533) (lf 1008913529116033048)))) (node (node (node (node (lf 1204359) (lf 1008892087766876188) (lf 1204359) (lf 1204359)) (node (lf 532527) (lf 1117024661869101120) (lf 532527) (lf 532527)) (node (lf 6376087579) (lf 129756331868240) (lf 6376087579) (lf 6376087579)) (lf 2023639)) (node (node (lf 114358739894408) (lf 1116999922052169780) (lf 114358739894408) (lf 114358739894408)) (node (lf 11585104751532957909018) (lf 12013633604) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 141302345490653) (lf 103364025679892) (lf 141302345490653) (lf 141302345490653)) (lf 141304358985951)) (node (node (lf 8043618172539877081226) (lf 131956697751652) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 127008023060679) (lf 129757271711838) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404841) (lf 15570796648) (lf 132506789404841) (lf 132506789404841)) (lf 3408153)) (node (node (lf 15235063971) (lf 8264925063722461151272) (lf 15235063971) (lf 15235063971)) (node (lf 14966989007) (lf 140746616209416) (lf 14966989007) (lf 14966989007)) (lf 132507192107217) (lf 3424613))) (node (node (node (lf 11074084997) (lf 1008913529518686238) (lf 11074084997) (lf 11074084997)) (node (lf 103915996881045) (lf 9150611991234194735176) (lf 103915996881045) (lf 103915996881045)) (node (lf 68725987057693) (lf 1153049057351958632) (lf 68725987057693) (lf 68725987057693)) (lf 8523849851)) (node (node (lf 99516071190675) (lf 1008913531800387648) (lf 99516071190675) (lf 99516071190675)) (node (lf 864795044787683484) (lf 15839158412) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 8634112179769926238370) (lf 8781641052375011262484) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023808577)) (node (node (lf 14832345237) (lf 1144050654123114616) (lf 14832345237) (lf 14832345237)) (node (lf 44535120437257) (lf 78074452492296) (lf 44535120437257) (lf 44535120437257)) (node (lf 8855486620552901755048) (lf 1153049056546455620) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3506485)) (node (node (lf 1368103) (lf 1080973873006575656) (lf 1368103) (lf 1368103)) (node (lf 132506252353737) (lf 1152999579328708622) (lf 132506252353737) (lf 132506252353737)) (lf 1007715) (lf 3539315))) (node (node (node (lf 1122313) (lf 1008913530189774888) (lf 1122313) (lf 1122313)) (node (lf 2023609) (lf 1117024664016584800) (lf 2023609) (lf 2023609)) (node (lf 9298167940976408625308) (lf 129753379094542) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70926889558109)) (node (node (lf 2080579607) (lf 131954818703432) (lf 2080579607) (lf 2080579607)) (node (lf 12953575583) (lf 114361223118928) (lf 12953575583) (lf 12953575583)) (node (lf 61029942616135) (lf 114360215797828) (lf 61029942616135) (lf 61029942616135)) (lf 141304358772929)) (node (node (lf 12819095707) (lf 7822203199355556839452) (lf 12819095707) (lf 12819095707)) (node (lf 1486246157188972610) (lf 90169080840200) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 139104396091597) (lf 8560289158177139441734) (lf 139104396091597) (lf 139104396091597)) (lf 3195205)) (node (node (lf 3825541129) (lf 9298275998224501112872) (lf 3825541129) (lf 3825541129)) (node (lf 64327672045637) (lf 1153006176398475290) (lf 64327672045637) (lf 64327672045637)) (lf 1859763) (lf 3383707))) (node (node (node (lf 1171471) (lf 131954482987054) (lf 1171471) (lf 1171471)) (node (lf 4362543129) (lf 806225706286743560) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862815) (lf 140747018862606) (lf 140202833862815) (lf 140202833862815)) (lf 141304224522429)) (node (node (lf 84122774184073) (lf 1035945575126450262) (lf 84122774184073) (lf 84122774184073)) (node (lf 1153027620231151800) (lf 1112503470458011718) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908841) (lf 14765293660) (lf 1908841) (lf 1908841)) (lf 3195139)) (node (node (lf 1843359) (lf 8412724189696705167388) (lf 1843359) (lf 1843359)) (node (lf 14832771277) (lf 1152996279988027400) (lf 14832771277) (lf 14832771277)) (node (lf 132507192058031) (lf 9445777915210640457808) (lf 132507192058031) (lf 132507192058031)) (lf 3342673)) (node (node (lf 1342130966965370914) (lf 1144046258425413678) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 12618104422856248672278) (lf 120955675050052) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16712114389) (lf 131954482806808)))) (node (node (node (node (lf 1335435) (lf 131951865454620) (lf 1335435) (lf 1335435)) (node (lf 483379) (lf 9372062987713613070400) (lf 483379) (lf 483379)) (node (lf 14832853147) (lf 15570403432) (lf 14832853147) (lf 14832853147)) (lf 113643749955258445950943288)) (node (node (lf 14161191059) (lf 900827140340645946) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 114361222922320) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248821471) (lf 129752304746516) (lf 17248821471) (lf 17248821471)) (lf 140204578824415)) (node (node (lf 156136825397274) (lf 131956831969382) (lf 156136825397274) (lf 156136825397274)) (node (lf 7896134315035445444742) (lf 90169349832712) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803301) (lf 13288128580) (lf 136905372803301) (lf 136905372803301)) (lf 3195163)) (node (node (lf 125905424130211) (lf 9371729708147047514152) (lf 125905424130211) (lf 125905424130211)) (node (lf 13893165199) (lf 9445777875628221857800) (lf 13893165199) (lf 13893165199)) (lf 141303419347177) (lf 3408231))) (node (node (node (lf 1006706695) (lf 1135014319085289502) (lf 1006706695) (lf 1006706695)) (node (lf 9002857885867424759956) (lf 9371981927318366765128) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12839492374438441861148) (lf 666610814739972110) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8523833435)) (node (node (lf 117108525703317) (lf 131954483134528) (lf 117108525703317) (lf 117108525703317)) (node (lf 1135011022429913244) (lf 98415820701710) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1603338648727339076) (lf 129753379192858) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 70926889394241)) (node (node (lf 103914386137229) (lf 8264843990133075312664) (lf 103914386137229) (lf 103914386137229)) (node (lf 114912455614601) (lf 738671711876186120) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925227) (lf 8560226107782356140102) (lf 1925227) (lf 1925227)) (lf 3424567)) (node (node (lf 11342766243) (lf 8412724196293774934056) (lf 11342766243) (lf 11342766243)) (node (lf 8855446076609906966728) (lf 936830095749414932) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 2023669) (lf 3424633))) (node (node (node (lf 11342520455) (lf 1116999921246863400) (lf 11342520455) (lf 11342520455)) (node (lf 1564839) (lf 9372063005305799114848) (lf 1564839) (lf 1564839)) (node (lf 69825498701855) (lf 12617629710) (lf 69825498701855) (lf 69825498701855)) (lf 1711438235534524508)) (node (node (lf 14429659287) (lf 1144024269602144328) (lf 14429659287) (lf 14429659287)) (node (lf 17114325179) (lf 16577822884) (lf 17114325179) (lf 17114325179)) (node (lf 128108608643271) (lf 15839035460) (lf 128108608643271) (lf 128108608643271)) (lf 141304224686305)) (node (node (lf 12819095695) (lf 8264952078723155656732) (lf 12819095695) (lf 12819095695)) (node (lf 1925325) (lf 990882087102545928) (lf 1925325) (lf 1925325)) (node (lf 1080994218402152652) (lf 9445777909713082318918) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3162439)) (node (node (lf 128104447402149) (lf 7822320302841473335342) (lf 128104447402149) (lf 128104447402149)) (node (lf 12544308438262509879316) (lf 1343628) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 8389599349) (lf 3539327))) (node (node (node (lf 11745222791) (lf 1135014320159031342) (lf 11745222791) (lf 11745222791)) (node (lf 8120639513) (lf 936847137911209992) (lf 8120639513) (lf 8120639513)) (node (lf 8265145767599913156766) (lf 1153051256509431822) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 139104127525053)) (node (node (lf 101715094446217) (lf 1144031966183538774) (lf 101715094446217) (lf 101715094446217)) (node (lf 1630403) (lf 1153057307581481030) (lf 1630403) (lf 1630403)) (node (lf 66527500755017) (lf 15973253230) (lf 66527500755017) (lf 66527500755017)) (lf 3383707)) (node (node (lf 15100780697) (lf 9371954881531346681884) (lf 15100780697) (lf 15100780697)) (node (lf 15906480269) (lf 8191246156226359771144) (lf 15906480269) (lf 15906480269)) (node (lf 140203773485231) (lf 127558113624156) (lf 140203773485231) (lf 140203773485231)) (lf 3473751)) (node (node (lf 3154436111) (lf 1144046258828066868) (lf 3154436111) (lf 3154436111)) (node (lf 122609976631447) (lf 140746884644932) (lf 122609976631447) (lf 122609976631447)) (lf 16980549813) (lf 878288799225069596))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 878304192388087836) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 104465350049934) (lf 9298059838636526469184) (lf 104465350049934) (lf 104465350049934)) (node (lf 1108003719927611542) (lf 1044943974597197894) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 991351)) (node (node (lf 1171593) (lf 954870335466537012) (lf 1171593) (lf 1171593)) (node (lf 12953526441) (lf 98416223944724) (lf 12953526441) (lf 12953526441)) (node (lf 1843297) (lf 103365100077076) (lf 1843297) (lf 1843297)) (lf 9445872510601273245884)) (node (node (lf 10404369013426366930962) (lf 1117015862219309152) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 11953868501719538221060) (lf 129756332187728) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 57731139051561) (lf 1540164) (lf 57731139051561) (lf 57731139051561)) (lf 3162383)) (node (node (lf 1843353) (lf 1144046257217454108) (lf 1843353) (lf 1843353)) (node (lf 6375989319) (lf 8560226073697495678984) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762366017710) (lf 130856782774366) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3162463))) (node (node (node (lf 7158066364012550996100) (lf 1144000076588236828) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 9371900862525073948744) (lf 1466531) (lf 1466531)) (node (lf 16846119067) (lf 1044956069225103452) (lf 16846119067) (lf 16846119067)) (lf 141303956185273)) (node (node (lf 1220629) (lf 1116999922454822970) (lf 1220629) (lf 1220629)) (node (lf 139101174472891) (lf 2023564) (lf 139101174472891) (lf 139101174472891)) (node (lf 1153045214564942032) (lf 8560181044298291658772) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 9445881518900173848766)) (node (node (lf 86322065875085) (lf 136355549569144) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535120453701) (lf 990868892963012616) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108474212521) (lf 1044949469739221060) (lf 128108474212521) (lf 128108474212521)) (lf 3457321)) (node (node (lf 125906229436549) (lf 9371783751342576058408) (lf 125906229436549) (lf 125906229436549)) (node (lf 53331750412361) (lf 78074721370126) (lf 53331750412361) (lf 53331750412361)) (lf 1085498367919587536) (lf 3285391))) (node (node (node (lf 11208302727) (lf 878304193193394216) (lf 11208302727) (lf 11208302727)) (node (lf 516119) (lf 1080987070099095636) (lf 516119) (lf 516119)) (node (lf 139103322218653) (lf 8117261024846317568014) (lf 139103322218653) (lf 139103322218653)) (lf 16980598971)) (node (node (lf 6641530511650192507012) (lf 1144019867797536832) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8523358271) (lf 806229005626982420) (lf 8523358271) (lf 8523358271)) (node (lf 134706081112293) (lf 140747824168986) (lf 134706081112293) (lf 134706081112293)) (lf 141304359002337)) (node (node (lf 1302559) (lf 1080987066072563736) (lf 1302559) (lf 1302559)) (node (lf 1044949476249747592) (lf 8117233999950018412552) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16846266603) (lf 122059079008326) (lf 16846266603) (lf 16846266603)) (lf 3506491)) (node (node (lf 15503515811) (lf 8486529186987256873000) (lf 15503515811) (lf 15503515811)) (node (lf 14295916691) (lf 1153002877863591956) (lf 14295916691) (lf 14295916691)) (lf 2056439) (lf 3187075))) (node (node (node (lf 13490266249) (lf 878307492130979886) (lf 13490266249) (lf 13490266249)) (node (lf 2023575) (lf 1117024664419237990) (lf 2023575) (lf 2023575)) (node (lf 105785658228184424664121374) (lf 108861181181966) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 139105067180221)) (node (node (lf 14429642887) (lf 131955623551060) (lf 14429642887) (lf 14429642887)) (node (lf 1441222253865320504) (lf 114361222430788) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 131407143526567) (lf 1071965573972082758) (lf 131407143526567) (lf 131407143526567)) (lf 141303419248833)) (node (node (lf 8191210140077751713934) (lf 8265042150715703230492) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1695883) (lf 891816089439748104) (lf 1695883) (lf 1695883)) (node (lf 69826438291503) (lf 127557308317776) (lf 69826438291503) (lf 69826438291503)) (lf 3195211)) (node (node (lf 1044936279962468516) (lf 8265096203806836424750) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 120960574963860) (lf 108864268763206) (lf 120960574963860) (lf 120960574963860)) (lf 8389566549) (lf 878307490654584856)))) (node (node (node (node (lf 1335429) (lf 900827138327379996) (lf 1335429) (lf 1335429)) (node (lf 1071961176664227982) (lf 9150593972437638709312) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6376104027) (lf 13959790672) (lf 6376104027) (lf 6376104027)) (lf 2040055)) (node (node (lf 14026907785) (lf 1026927929504596020) (lf 14026907785) (lf 14026907785)) (node (lf 16711622809) (lf 12013830284) (lf 16711622809) (lf 16711622809)) (node (lf 70925010313297) (lf 11007066132) (lf 70925010313297) (lf 70925010313297)) (lf 115457138711704186634747966)) (node (node (lf 8043492070650799079562) (lf 1144037459983581280) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 56630687899719) (lf 15570108467) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608659625) (lf 1044943977818423366) (lf 128108608659625) (lf 128108608659625)) (lf 3326223)) (node (node (lf 1335331) (lf 9371846796239801221150) (lf 1335331) (lf 1335331)) (node (lf 6375989263) (lf 127552476479496) (lf 6375989263) (lf 6375989263)) (node (lf 9372022478413690945710) (lf 17181802624) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3514795))) (node (node (node (lf 4630683653) (lf 900827138461597726) (lf 4630683653) (lf 4630683653)) (node (lf 11363716797751741530132) (lf 9371954905720602493000) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 51133398294557) (lf 1044957168736731230) (lf 51133398294557) (lf 51133398294557)) (lf 1121531563521933496)) (node (node (lf 46732801155093) (lf 954870336271843392) (lf 46732801155093) (lf 46732801155093)) (node (lf 139101174472885) (lf 135804585345118) (lf 139101174472885) (lf 139101174472885)) (node (lf 15772475619) (lf 140747421515796) (lf 15772475619) (lf 15772475619)) (lf 70927023841377)) (node (node (lf 121508719730843) (lf 139654084452478) (lf 121508719730843) (lf 121508719730843)) (node (lf 44535120453641) (lf 5460875831733246869512) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835670185) (lf 15570108484) (lf 136904835670185) (lf 136904835670185)) (lf 3391797)) (node (node (lf 8412526037914533249156) (lf 9371810772940340330536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 184724396580942) (lf 999877191997833230) (lf 184724396580942) (lf 184724396580942)) (lf 1007733) (lf 3391859))) (node (node (node (lf 13355835527) (lf 954870334661230632) (lf 13355835527) (lf 13355835527)) (node (lf 1564857) (lf 1080989269927690336) (lf 1564857) (lf 1564857)) (node (lf 9298167940976811344028) (lf 11007016974) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 16846119099)) (node (node (lf 7822230220957683957892) (lf 1008916280780783688) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8523341855) (lf 12013830212) (lf 8523341855) (lf 8523341855)) (node (lf 1099005867797004452) (lf 108864268959814) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 141304358969537)) (node (node (lf 10551960982613777367054) (lf 8412471988117571960860) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 647235) (lf 84671522357256) (lf 647235) (lf 647235)) (node (lf 139104127639781) (lf 8560280150977884684358) (lf 139104127639781) (lf 139104127639781)) (lf 3522881)) (node (node (lf 8486285992611741450374) (lf 9150620980841263448104) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8043744303020015894674) (lf 936833394284298266) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2056403) (lf 3441021))) (node (node (node (lf 1269899) (lf 1026927929101942830) (lf 1269899) (lf 1269899)) (node (lf 3825639449) (lf 1144052859924365436) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862871) (lf 9445669792535699652622) (lf 140202833862871) (lf 140202833862871)) (lf 141304224719037)) (node (node (lf 1261038683667218452) (lf 1144030866671910996) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 141300197728441) (lf 135805256138820) (lf 141300197728441) (lf 141300197728441)) (node (lf 9076843046387410583718) (lf 999913477492162640) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 9482770506746634698944)) (node (node (lf 12953313433) (lf 9298059818845317169180) (lf 12953313433) (lf 12953313433)) (node (lf 1794187) (lf 9127362568) (lf 1794187) (lf 1794187)) (node (lf 13503584176538181550126) (lf 8781641085360360095824) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3211601)) (node (node (lf 483375) (lf 9298167915131978907694) (lf 483375) (lf 483375)) (node (lf 134155184283796) (lf 108861046964292) (lf 134155184283796) (lf 134155184283796)) (lf 7852433461) (lf 1026927927625547800)))) (node (node (node (node (lf 1335431) (lf 1008913529384468508) (lf 1335431) (lf 1335431)) (node (lf 4362461225) (lf 1135039060378615872) (lf 4362461225) (lf 4362461225)) (node (lf 14967087323) (lf 1153035863212425296) (lf 14967087323) (lf 14967087323)) (lf 2039929)) (node (node (lf 1812111379) (lf 1135014320561684532) (lf 1812111379) (lf 1812111379)) (node (lf 105016045559963) (lf 16577036356) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101321437) (lf 12617678868) (lf 15101321437) (lf 15101321437)) (lf 141304358887647)) (node (node (lf 1286173) (lf 1117018065000661092) (lf 1286173) (lf 1286173)) (node (lf 127008023109831) (lf 639588122027474952) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835915977) (lf 1933500) (lf 136904835915977) (lf 136904835915977)) (lf 3490073)) (node (node (lf 15235080355) (lf 1080959579355201576) (lf 15235080355) (lf 15235080355)) (node (lf 16040730831) (lf 8191345235418162102280) (lf 16040730831) (lf 16040730831)) (lf 141303419363561) (lf 3457381))) (node (node (node (lf 10000375941) (lf 1026927928028200990) (lf 10000375941) (lf 10000375941)) (node (lf 134702859460773) (lf 9371972920119112007752) (lf 134702859460773) (lf 134702859460773)) (node (lf 68725718556701) (lf 1153052355886841966) (lf 68725718556701) (lf 68725718556701)) (lf 8389615723)) (node (node (lf 99516339626131) (lf 1026927930309902400) (lf 99516339626131) (lf 99516339626131)) (node (lf 1135012671898730676) (lf 130853897338990) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1876069) (lf 1071986463619268628) (lf 1876069) (lf 1876069)) (lf 70927023611969)) (node (node (lf 12684861581) (lf 1144050657881211000) (lf 12684861581) (lf 12684861581)) (node (lf 57729259970569) (lf 8117206978352254140424) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150634525732254580904) (lf 114362497499206) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3522869)) (node (node (lf 3154452519) (lf 9150485872852442087464) (lf 3154452519) (lf 3154452519)) (node (lf 15101206729) (lf 103364026269716) (lf 15101206729) (lf 15101206729)) (lf 811091) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 1026927928699289640) (lf 40134926082057) (lf 40134926082057)) (node (lf 1564851) (lf 1135039062526099552) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 1071946880798015502) (lf 1826911) (lf 1826911)) (lf 1711438235534573684)) (node (node (lf 5838675991) (lf 1117002671837872200) (lf 5838675991) (lf 5838675991)) (node (lf 17114341567) (lf 1466532) (lf 17114341567) (lf 17114341567)) (node (lf 108203214782563847118798886) (lf 1343556) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 141304224751857)) (node (node (lf 14966579355) (lf 8264925057125391384604) (lf 14966579355) (lf 14966579355)) (node (lf 1695949) (lf 891802895300214792) (lf 1695949) (lf 1695949)) (node (lf 139104127590605) (lf 8781650087062056714310) (lf 139104127590605) (lf 139104127590605)) (lf 3227973)) (node (node (lf 7046766601) (lf 9372080988917983051816) (lf 7046766601) (lf 7046766601)) (node (lf 51132995510293) (lf 12617810060) (lf 51132995510293) (lf 51132995510293)) (lf 1728691) (lf 3408255))) (node (node (node (lf 1216014782356905990) (lf 1116988374428614702) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 8120705081) (lf 98417297653768) (lf 8120705081) (lf 8120705081)) (node (lf 140202699612375) (lf 1062970467868704782) (lf 140202699612375) (lf 140202699612375)) (lf 139104664527069)) (node (node (lf 10268893321) (lf 131955758227542) (lf 10268893321) (lf 10268893321)) (node (lf 1597507) (lf 13289021510) (lf 1597507) (lf 1597507)) (node (lf 66527500755045) (lf 14899511390) (lf 66527500755045) (lf 66527500755045)) (lf 3326211)) (node (node (lf 15101075615) (lf 1080987066340999196) (lf 15101075615) (lf 15101075615)) (node (lf 15906513101) (lf 7674737322161552801800) (lf 15906513101) (lf 15906513101)) (node (lf 140203907735759) (lf 1153051260938616912) (lf 140203907735759) (lf 140203907735759)) (lf 3391829)) (node (node (lf 1433647) (lf 8412580087702768582708) (lf 1433647) (lf 1433647)) (node (lf 12618104419007622332438) (lf 122055186694212) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16712114357) (lf 1116999920173121560)))) (node (node (node (node (lf 1597579) (lf 131954482839580) (lf 1597579) (lf 1597579)) (node (lf 417827) (lf 9372081002112122585152) (lf 417827) (lf 417827)) (node (lf 14967070931) (lf 1933452) (lf 14967070931) (lf 14967070931)) (lf 13872528070710259515448)) (node (node (lf 10403111059) (lf 954870335869190202) (lf 10403111059) (lf 10403111059)) (node (lf 1126003273486450842) (lf 135803645821008) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 141302345474257) (lf 1071938082557165588) (lf 141302345474257) (lf 141302345474257)) (lf 140203773386943)) (node (node (lf 10537361557) (lf 1117019164512288870) (lf 10537361557) (lf 10537361557)) (node (lf 8486430125394151096454) (lf 103363489366024) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388489) (lf 990900775847247940) (lf 132506789388489) (lf 132506789388489)) (lf 3490077)) (node (node (lf 125906229436579) (lf 7084360464600666636328) (lf 125906229436579) (lf 125906229436579)) (node (lf 16040845519) (lf 1153051256106778632) (lf 16040845519) (lf 16040845519)) (lf 132507057856721) (lf 3424615))) (node (node (node (lf 4764803079) (lf 1144021518340046878) (lf 4764803079) (lf 4764803079)) (node (lf 9002839869819446395028) (lf 1117024662405972040) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12839492372788973043740) (lf 81373390077966) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8523833403)) (node (node (lf 99516071190661) (lf 1116998270033264704) (lf 99516071190661) (lf 99516071190661)) (node (lf 1135012671898681500) (lf 936847138313863182) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1603345245998456900) (lf 1044938477978583066) (lf 1603345245998456900) (lf 1603345245998456900)) (lf 70926620958785)) (node (node (lf 121506572181645) (lf 1080959578281459736) (lf 121506572181645) (lf 121506572181645)) (node (lf 128106595147913) (lf 846758102933078024) (lf 128106595147913) (lf 128106595147913)) (node (lf 909419) (lf 1062963874556936262) (lf 909419) (lf 909419)) (lf 3506487)) (node (node (lf 11745435815) (lf 1080987067146305576) (lf 11745435815) (lf 11745435815)) (node (lf 5839167571) (lf 9933258772) (lf 5839167571) (lf 5839167571)) (lf 2056437) (lf 3449251))) (node (node (node (lf 92919001325703) (lf 1135014319756378152) (lf 92919001325703) (lf 92919001325703)) (node (lf 1564823) (lf 9372081019704308629600) (lf 1564823) (lf 1564823)) (node (lf 69825364451415) (lf 9530015758) (lf 69825364451415) (lf 69825364451415)) (lf 141304224768237)) (node (node (lf 10671546515) (lf 963886881576763476) (lf 10671546515) (lf 10671546515)) (node (lf 12819226783) (lf 16577429572) (lf 12819226783) (lf 12819226783)) (node (lf 131407277777095) (lf 130852890460228) (lf 131407277777095) (lf 131407277777095)) (lf 141304224686273)) (node (node (lf 14966579343) (lf 8264979100320919928860) (lf 14966579343) (lf 14966579343)) (node (lf 1679499) (lf 999889286357303304) (lf 1679499) (lf 1679499)) (node (lf 1135039063399416012) (lf 1153051260267528262) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3211591)) (node (node (lf 101716168319113) (lf 8265042160611307880494) (lf 101716168319113) (lf 101716168319113)) (node (lf 12544308434414017740820) (lf 120957286056028) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 8121131109) (lf 3309953))) (node (node (node (lf 11745353871) (lf 1144021519413788718) (lf 11745353871) (lf 11745353871)) (node (lf 12953526453) (lf 12013600776) (lf 12953526453) (lf 12953526453)) (node (lf 9371954918371161194654) (lf 738675011216424980) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445872513900345131228)) (node (node (lf 12416393353) (lf 1026943873429831776) (lf 12416393353) (lf 12416393353)) (node (lf 1728707) (lf 13960110160) (lf 1728707) (lf 1728707)) (node (lf 66527500754985) (lf 999920074561929308) (lf 66527500754985) (lf 66527500754985)) (lf 3178761)) (node (node (lf 1581213) (lf 9150611967044938924060) (lf 1581213) (lf 1581213)) (node (lf 5436465223) (lf 8560181037701221892104) (lf 5436465223) (lf 5436465223)) (node (lf 140203773452495) (lf 15839494236) (lf 140203773452495) (lf 140203773452495)) (lf 3490135)) (node (node (lf 4228243471) (lf 1080987068354265146) (lf 4228243471) (lf 4228243471)) (node (lf 118211661586583) (lf 936857583540109382) (lf 118211661586583) (lf 118211661586583)) (lf 16443547861) (lf 756690508633669660))))) (node (node (node (node (node (lf 1106053) (lf 864776899690758172) (lf 1106053) (lf 1106053)) (node (lf 130854635823270) (lf 9371846814931498893376) (lf 130854635823270) (lf 130854635823270)) (node (lf 1108007568553853078) (lf 129755660779590) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1040503)) (node (node (lf 14026924169) (lf 963877534721294388) (lf 14026924169) (lf 14026924169)) (node (lf 16711688377) (lf 135799619289108) (lf 16711688377) (lf 16711688377)) (node (lf 53332690051153) (lf 90169886146580) (lf 53332690051153) (lf 53332690051153)) (lf 2089087)) (node (node (lf 102815008792731) (lf 1117015865977405536) (lf 102815008792731) (lf 102815008792731)) (node (lf 11953940559313576148996) (lf 1071971072536854608) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500509225) (lf 127555966140484) (lf 66527500509225) (lf 66527500509225)) (lf 3211535)) (node (node (lf 15101075609) (lf 9372062967922403770396) (lf 15101075609) (lf 15101075609)) (node (lf 7449731143) (lf 9445669789237164769288) (lf 7449731143) (lf 7449731143)) (node (lf 8855513644349823500462) (lf 140752387571806) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3318163))) (node (node (node (lf 1089541) (lf 1144021518205829148) (lf 1089541) (lf 1089541)) (node (lf 1466515) (lf 1080987069293789256) (lf 1466515) (lf 1466515)) (node (lf 9224371956933029675162) (lf 129757137174620) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1153058410315284712)) (node (node (lf 15944596496389) (lf 1135014320964337722) (lf 15944596496389) (lf 15944596496389)) (node (lf 103916399665309) (lf 120958292688988) (lf 103916399665309) (lf 103916399665309)) (node (lf 6913040483) (lf 114359142055956) (lf 6913040483) (lf 6913040483)) (lf 9408965512754617893054)) (node (node (lf 103914386186389) (lf 138554572365948) (lf 103914386186389) (lf 103914386186389)) (node (lf 57729259987013) (lf 999876092217769992) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803273) (lf 1153035862406725700) (lf 136905372803273) (lf 136905372803273)) (lf 3522857)) (node (node (lf 810740302977712260) (lf 8265006128515753967656) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1513262256791076936) (lf 891790800940744718) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 1153054011731837136) (lf 3309935))) (node (node (node (lf 13355786375) (lf 864783496760524840) (lf 13355786375) (lf 13355786375)) (node (lf 319511) (lf 9150593983432754987092) (lf 319511) (lf 319511)) (node (lf 139103053717661) (lf 103365100027918) (lf 139103053717661) (lf 139103053717661)) (lf 17114816747)) (node (node (lf 7822122132367603810436) (lf 1144021520621748288) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228341791) (lf 936847138716516372) (lf 4228341791) (lf 4228341791)) (node (lf 130307766132901) (lf 8560280126788628873242) (lf 130307766132901) (lf 130307766132901)) (lf 141304359002305)) (node (node (lf 52228882915343) (lf 1144046256949018648) (lf 52228882915343) (lf 52228882915343)) (node (lf 127556839325832) (lf 8559955857719852957704) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040943843) (lf 127556637229126) (lf 16040943843) (lf 16040943843)) (lf 3350935)) (node (node (lf 11745419399) (lf 1080989266169593896) (lf 11745419399) (lf 11745419399)) (node (lf 14698602707) (lf 103364428922906) (lf 14698602707) (lf 14698602707)) (lf 2023635) (lf 3219847))) (node (node (node (lf 7379454317793297612932) (lf 900827139535339566) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 9076653869361316282518) (lf 1144046262183510118) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424395685918) (lf 9445624756539425865742) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 139105067049149)) (node (node (lf 7895918115861830975622) (lf 131955624009812) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953575613) (lf 135803645329476) (lf 12953575613) (lf 12953575613)) (node (lf 131407143297191) (lf 1153030367264899142) (lf 131407143297191) (lf 131407143297191)) (lf 9482770506747171700960)) (node (node (lf 1302685) (lf 8412616103305648078876) (lf 1302685) (lf 1302685)) (node (lf 1794243) (lf 12617580552) (lf 1794243) (lf 1794243)) (node (lf 13503584176538450182222) (lf 15839395920) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3293515)) (node (node (lf 1044928033423917192) (lf 1080980470479093806) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1098999269653364884) (lf 1540236) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8389566517) (lf 900827138058944536)))) (node (node (node (node (lf 1597573) (lf 954870333855924252) (lf 1597573) (lf 1597573)) (node (lf 1071961176664227982) (lf 9298167925027583557696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8255152219) (lf 990906276626792528) (lf 8255152219) (lf 8255152219)) (lf 2089207)) (node (node (lf 1712269) (lf 1035935128759353396) (lf 1712269) (lf 1712269)) (node (lf 9150449853405299277976) (lf 12617932940) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1585337444088922204) (lf 990882087907852308) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 115457138711704186634616894)) (node (node (lf 8043618172539944263818) (lf 1144037463741677664) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 98530627489893313900199942) (lf 1933491) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803303) (lf 13960183888) (lf 136905372803303) (lf 136905372803303)) (lf 3277077)) (node (node (lf 319523) (lf 1080987066475216926) (lf 319523) (lf 319523)) (node (lf 7449731087) (lf 15838806024) (lf 7449731087) (lf 7449731087)) (node (lf 132507192107241) (lf 1062977070173061212) (lf 132507192107241) (lf 132507192107241)) (lf 3375461))) (node (node (node (lf 9463472261) (lf 954870333990141982) (lf 9463472261) (lf 9463472261)) (node (lf 103916265447589) (lf 8486529204579442917448) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725987057749) (lf 1071978766501003358) (lf 68725987057749) (lf 68725987057749)) (lf 1153058410315186360)) (node (node (lf 46732801187861) (lf 963877535526600768) (lf 46732801187861) (lf 46732801187861)) (node (lf 139101174472861) (lf 127555362455656) (lf 139101174472861) (lf 139101174472861)) (node (lf 15504007331) (lf 8560280123490093989908) (lf 15504007331) (lf 15504007331)) (lf 70927023841345)) (node (node (lf 10537312397) (lf 1135043454868357240) (lf 10537312397) (lf 10537312397)) (node (lf 57729259986953) (lf 738668413341253640) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579048063176) (lf 1933380) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424565)) (node (node (lf 1026919682161262724) (lf 8412616109902717845544) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 184724396580936) (lf 129751902683150) (lf 184724396580936) (lf 184724396580936)) (lf 958563) (lf 3424627))) (node (node (node (lf 13355901063) (lf 963877533915988008) (lf 13355901063) (lf 13355901063)) (node (lf 1515687) (lf 1080990369439334496) (lf 1515687) (lf 1515687)) (node (lf 9298167940976811278492) (lf 990882087505199118) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 9372081034554964132026)) (node (node (lf 7822230220957885309060) (lf 1026930679290298440) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953575611) (lf 16577232964) (lf 12953575611) (lf 12953575611)) (node (lf 1099008066820260004) (lf 120958896865372) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304358904033)) (node (node (lf 10671579287) (lf 1080956280014962716) (lf 10671579287) (lf 10671579287)) (node (lf 745551) (lf 8117261021547782684680) (lf 745551) (lf 745551)) (node (lf 139104396091621) (lf 8781641079862801956934) (lf 139104396091621) (lf 139104396091621)) (lf 3547567)) (node (node (lf 1384489) (lf 1117024660258488360) (lf 1384489) (lf 1384489)) (node (lf 1744981) (lf 10335911962) (lf 1744981) (lf 1744981)) (lf 2056371) (lf 3539325))) (node (node (node (lf 10537246853) (lf 131953073414190) (lf 10537246853) (lf 10537246853)) (node (lf 8120639541) (lf 98415687041032) (lf 8120639541) (lf 8120639541)) (node (lf 123710025162911) (lf 127552879132686) (lf 123710025162911) (lf 123710025162911)) (lf 141304224653533)) (node (node (lf 10330428896601853558792) (lf 1008923977362178134) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17248559293) (lf 135805658841156) (lf 17248559293) (lf 17248559293)) (node (lf 9076870068535266164902) (lf 1071971071530221648) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 9482770504547611443392)) (node (node (lf 15100797081) (lf 9371846795140289593372) (lf 15100797081) (lf 15100797081)) (node (lf 1925259) (lf 1044909887320522760) (lf 1925259) (lf 1925259)) (node (lf 140203907735787) (lf 8781650092559614853200) (lf 140203907735787) (lf 140203907735787)) (lf 3244369)) (node (node (lf 876603) (lf 9371954891426951331886) (lf 876603) (lf 876603)) (node (lf 1761367) (lf 114358605185092) (lf 1761367) (lf 1761367)) (lf 16980582645) (lf 1035935126880305176)))) (node (node (node (node (lf 1597575) (lf 1026927927893983260) (lf 1597575) (lf 1597575)) (node (lf 532521) (lf 1144046259633373248) (lf 532521) (lf 532521)) (node (lf 14832853203) (lf 14765097052) (lf 14832853203) (lf 14832853203)) (lf 70926621024313)) (node (node (lf 10134659219) (lf 1144021519816441908) (lf 10134659219) (lf 10134659219)) (node (lf 138001528627387) (lf 108863664783430) (lf 138001528627387) (lf 138001528627387)) (node (lf 141302345490641) (lf 990895282047385620) (lf 141302345490641) (lf 141302345490641)) (lf 141304358887615)) (node (node (lf 51129237069845) (lf 1135032463510175844) (lf 51129237069845) (lf 51129237069845)) (node (lf 127008023044231) (lf 666609719791747080) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835915945) (lf 17181409408) (lf 136904835915945) (lf 136904835915945)) (lf 3522841)) (node (node (lf 1017911383462019235) (lf 9150368779262130241576) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 14966972615) (lf 1062970467466051592) (lf 14966972615) (lf 14966972615)) (lf 132507192074449) (lf 3539301))) (node (node (node (lf 11074117765) (lf 131954482855966) (lf 11074117765) (lf 11074117765)) (node (lf 134702859460757) (lf 1080990367828721736) (lf 134702859460757) (lf 134702859460757)) (node (lf 12839492374438441861204) (lf 738671712278839310) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8389615707)) (node (node (lf 117110136283283) (lf 1035935129564659776) (lf 117110136283283) (lf 117110136283283)) (node (lf 9298023808194401697948) (lf 140749501988992) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13134604255219359170628) (lf 90170288799770) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 70926889590881)) (node (node (lf 14832345229) (lf 1144052853146370172) (lf 14832345229) (lf 14832345229)) (node (lf 57729796874249) (lf 1062927586511929352) (lf 57729796874249) (lf 57729796874249)) (node (lf 9150666052579047833768) (lf 8117504250012521594950) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3359031)) (node (node (lf 6912548903) (lf 9371846801737359360040) (lf 6912548903) (lf 6912548903)) (node (lf 16174948553) (lf 81373256253460) (lf 16174948553) (lf 16174948553)) (lf 679987) (lf 3375481))) (node (node (node (lf 9740205143286557491204) (lf 1035935127954047016) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1466535) (lf 1144046261780856928) (lf 1466535) (lf 1466535)) (node (lf 69825498701911) (lf 1153011674090831886) (lf 69825498701911) (lf 69825498701911)) (lf 14020102025499227619420)) (node (node (lf 5838725143) (lf 1135017070347386952) (lf 5838725143) (lf 5838725143)) (node (lf 12819325103) (lf 2023588) (lf 12819325103) (lf 12819325103)) (node (lf 108203214755541699262988326) (lf 120957285662788) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 141304224751841)) (node (node (lf 10671546511) (lf 1080959578549895196) (lf 10671546511) (lf 10671546511)) (node (lf 1679555) (lf 936838891574001672) (lf 1679555) (lf 1679555)) (node (lf 9298240007368016167116) (lf 9445732873716808532038) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3260741)) (node (node (lf 10920940896786378440712) (lf 8265006131814288850990) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 64327135043605) (lf 11007000644) (lf 64327135043605) (lf 64327135043605)) (lf 9224480056518695862450) (lf 3441023))) (node (node (node (lf 1216014783430647814) (lf 1116999921649516590) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 3825541145) (lf 891811141637423112) (lf 3825541145) (lf 3825541145)) (node (lf 140202699579551) (lf 8781650056275731136526) (lf 140202699579551) (lf 140202699579551)) (lf 139104664527037)) (node (node (lf 10268876937) (lf 1117010368419266646) (lf 10268876937) (lf 10268876937)) (node (lf 565315) (lf 1112510067527876678) (lf 565315) (lf 565315)) (node (lf 57731273498697) (lf 15570600040) (lf 57731273498697) (lf 57731273498697)) (lf 3514795)) (node (node (lf 1286297) (lf 9150593952646429409308) (lf 1286297) (lf 1286297)) (node (lf 15906611405) (lf 108860778528776) (lf 15906611405) (lf 15906611405)) (node (lf 140203907735727) (lf 9445804936808404729936) (lf 140203907735727) (lf 140203907735727)) (lf 3359063)) (node (node (lf 385039) (lf 9371846808334429126708) (lf 385039) (lf 385039)) (node (lf 12618104422856248573974) (lf 127552744915012) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16980549861) (lf 1135014318682636312)))) (node (node (node (node (lf 1335443) (lf 1116978478823964700) (lf 1335443) (lf 1335443)) (node (lf 417811) (lf 8265096218100487585864) (lf 417811) (lf 417811)) (node (lf 16846151899) (lf 15973056622) (lf 16846151899) (lf 16846151899)) (lf 13872496543863466164280)) (node (node (lf 14161207443) (lf 1008913531397734458) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998078618) (lf 1146931) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305041) (lf 7674737328758622568468) (lf 15101305041) (lf 15101305041)) (lf 9445881521099734106334)) (node (node (lf 10537361549) (lf 1135033563021803622) (lf 10537361549) (lf 10537361549)) (node (lf 8486466154191170060422) (lf 76974941306888) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789388457) (lf 1044943972181000260) (lf 132506789388457) (lf 132506789388457)) (lf 3359007)) (node (node (lf 99517145063557) (lf 1080962877890134056) (lf 99517145063557) (lf 99517145063557)) (node (lf 14966972559) (lf 9445804897225986129928) (lf 14966972559) (lf 14966972559)) (lf 141303419347153) (lf 3457383))) (node (node (node (lf 2617368583) (lf 783718703467708456) (lf 2617368583) (lf 2617368583)) (node (lf 9002857884217955877012) (lf 1135039060915486792) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709890928845) (lf 8117234003248553295886) (lf 123709890928845) (lf 123709890928845)) (lf 17114833147)) (node (node (lf 117110136316053) (lf 1116999922857476160) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362592315) (lf 12013649934) (lf 4362592315) (lf 4362592315)) (node (lf 130307766132963) (lf 108861986488346) (lf 130307766132963) (lf 130307766132963)) (lf 14167680482238421270592)) (node (node (lf 121508719730837) (lf 9150395792063801491480) (lf 121508719730837) (lf 121508719730837)) (node (lf 128107132035209) (lf 666607516205088776) (lf 128107132035209) (lf 128107132035209)) (node (lf 1007723) (lf 8781587036667273412678) (lf 1007723) (lf 1007723)) (lf 3522871)) (node (node (lf 11342766215) (lf 9150593959243499175976) (lf 11342766215) (lf 11342766215)) (node (lf 6107603027) (lf 990873291277959188) (lf 6107603027) (lf 6107603027)) (lf 2007267) (lf 3473785))) (node (node (node (lf 92919001325701) (lf 1144021519011135528) (lf 92919001325701) (lf 92919001325701)) (node (lf 2023615) (lf 1080990369707769956) (lf 2023615) (lf 2023615)) (node (lf 69825364451359) (lf 990869989521653774) (lf 69825364451359) (lf 69825364451359)) (lf 141304224768221)) (node (node (lf 14429642899) (lf 1008922877850550356) (lf 14429642899) (lf 14429642899)) (node (lf 17114325167) (lf 1540275) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777063) (lf 140748495257668) (lf 131407277777063) (lf 131407277777063)) (lf 141303956250849)) (node (node (lf 14966841503) (lf 7379562406379015110684) (lf 14966841503) (lf 14966841503)) (node (lf 1695939) (lf 129753379045384) (lf 1695939) (lf 1695939)) (node (lf 1135037413930598604) (lf 9445804931310846591046) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3227975)) (node (node (lf 128105521160357) (lf 1080973873409228846) (lf 128105521160357) (lf 128105521160357)) (node (lf 121510330785941) (lf 122056797683806) (lf 121510330785941) (lf 121510330785941)) (lf 8121131093) (lf 878287699444989976))) (node (node (node (lf 7600842271574514024582) (lf 878304193998700596) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416622761) (lf 1044933528968298504) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161129118) (lf 84672327663636) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9445872513900345000124)) (node (node (lf 1269787) (lf 1035951072684589152) (lf 1269787) (lf 1269787)) (node (lf 1859779) (lf 990906279244038224) (lf 1859779) (lf 1859779)) (node (lf 57731273269289) (lf 1071977668599988316) (lf 57731273269289) (lf 57731273269289)) (lf 3211529)) (node (node (lf 1843357) (lf 1080990364875931676) (lf 1843357) (lf 1843357)) (node (lf 6376005711) (lf 9445624753240890982408) (lf 6376005711) (lf 6376005711)) (node (lf 140203773452463) (lf 140752253354076) (lf 140203773452463) (lf 140203773452463)) (lf 3195229)) (node (node (lf 7449468943) (lf 8265042170506912530496) (lf 7449468943) (lf 7449468943)) (node (lf 122609976533143) (lf 13288702022) (lf 122609976533143) (lf 122609976533143)) (lf 16443547829) (lf 878294296783290396))))))
set_option maxRecDepth 524288 in
private def p27379 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d4c37f4eb587320dc26b7c4191add3a2e0358e8a9d670d541b0844a8f4f1e1c3d34eb18d1215aa757c0431d5d14ce26885329d5f011413347038e8e1c0a6e2c32b07551ce619683aa836309242dc8dc50e7106a60ef8266801b06c400681a89adf105c2eb4d3f9a7e0e141c38d6e8e7f09243a7873e8e371f1c38d4ead806607840d84eab85fa0dc26d4c2231b511e9645988c70d6222fa1a6c02d069e0d341ea843d060a1e0e3c187a50ead3a2e0a88e8a93ab192435149d393a6270435889d48537088c16c829a9d53172c2a484ed0b191e763de879c9d4f07546e447ad8f5a16e2752c01503553a8e00a81a68e471e34391477f8efe1db2082c09502091c6638c87c50ea11de63de87789d4306f4103429984460a6274fc5a1077539d620a8e749cc3184c7304e9d82ba39f26aac1ad0462099a69fc7751a7e0e2c69c477587020dfc6aa47138e261dd273ec49b1cf93a6e34e847e9d331fec0b888089d2f191414c4e9585fe175a749c48908753a4614282f29d1f03dc063477f8f8e1dfa202c61308093a3620a849308fd3a2e04c86849d13184c30784829d0f0d641aa8e858c26183c23c4e8384ae174c2754e818aa60af273fc0c70556032a73ec69508fd19b6330866d0bad39ee102858c85d30ba417882669cf30d5c1ae8227044a009273bc6f10aee1baa70ec01900160dec0384e0d85f636b4133831d063e06ec1b28397004a0f24201415782ae056c1334481836e364223ec48106c211f2701c36306d611ea2b7c5750ade0dc249bc0df080524be30782db1c191a8e30786a2918b0a2c0f448c1925e24dc46086ab118924de35986b9126d249e49389228e0b1c143e286fc917b22f470e8e03120939d624a844e8ed31da41a94e738ea61db2315c60d0c5537b63068dec8e031ed4380462f8c1a0a1c293862e9ce318343174e6f879e11226e3c60d1b8d39b61468dc69cd714a47334293843604041494e6984360a4a3e8c7d30fa122f670e88bc9ccf183414586289ccb104c0a381028ea71f1c3a94e638cf6113a6f6c52d1bd939861e084049cbf1d7c3da87088e9b1d343a787ce8e5f1ef43974e5d815a08b23a0c7d30e81396e16e82048a27144c72cc1c109d9395e1688e4a9cab12fc2eb4e539c3e08b2704c60d0516382270ace150459394630685230c51393e3068e089c9b08642f084fb0455392e0de820484571814137822a841f06f41074e498c1a0a2c2f785290c51391e2e6867e9c8b0b7c2c348b99202248c35e88b89c770a14714c2d505e537ae7148dea92572404358892a9c7318142ef8db10c3e1dde71d87769c6b17ec11e4e299c5238d243cc6b910f11cd616d8e388df31be439a422d843208b2721c60f0c7e1a7a720c7cb0ee938fe71580ee9c7b0884156827d0bf608ea39bc2490c3e1cdc71dc7d30f6d249e49386b911711c963d487249c7301b471bc2230c960a7a640c0af086204046404e35918a1af44864e338e961eee3de87ba9c6301ac7124e2f8bee19fa716c0f11c571bdc3e0423f844208fa714c6b10d6622c2713c3b70b5538962bb82089c47088413e823a9c4309e430282190bc208ae30f822b1c3f1cb43dc4e1d9c3a242435c88b09c3b1adc35e88c09c3717ec33f479f8df21d323bdc77b0f521e7a70cc60d0be2383c12786289c2f18342fa82830c51385670880ec8e271f2c38947ab8e2203b237dc6fb0f5616e2709ce010e21384639687129c1f12ac276472d8f961cb2706c64b0d45382e37d873704911e663e987989b8303b41248dc10e2113be0e4857309dd38262f786289c0f173c1334e058bfe08f253bc32514ed1c5607382668def1bdc38a4dab844636aa499c2230c1e192c2eb4239844208e211ec221047924be49789330d5e22f26d5c64b1b55380e35d892e9c031f4c3bb420b8c7e1a82104c20904b6082a6ffc19103991c3e3d2870e9bfb0f041f4468588360432340c6850b7a1a024cec27504de26726fdc61301b60f042014df98c1a17c46f34df78c1a37da6f0c60d1bc126b630881c5095e13aa4d5c9ad134e1ac44d54df7851617cc3164a69942629a43578a6a85130a240f447558f6a1d526fac28503d237ce12d82f287ef182c1fb4df1850e18ba18ec2fb063937be3068ded851618ba6f5c933120a1ad445e41eb83d6097435243ed8c2615bc1b883c708ea1924201825d0d450f961f285c107d937a62de85cd07c507ae30784030b9a1a7a0f3c1e7049e07aa6f3c28b0c59379605f83e89bc70a343174de1851a18b26efc1c9095613aa6eec5f10c4d37261978dc89bb71e943c14dd98a820dc26ebc0f70189375620e85d69ba719d42eb4dd18b2615042ad47298f8e1ca26e7c1ff00ed373621083709b970e542c34dc9807a01626e3c5ef0c5537163e587ac8eb71f143ad4dc384921cac6e0c7d30e6d36fe02080769b5f0b8431f8dae9b7b1f143824dbb81ea099a6dcc7c50e3136de38d87c70e0d36d6120824505c936ce21785e50cad1e2e3c6878a9b630ef41f94daf8c1e11cc36286a29b5b18440e082669b570b6c14f4da985b6192c14d4da7874201fa6d2c19b034600926d1c60f0afe36860e484f09b3f299427c89ce9b3b13dc51e49f584de09d44fa4d9b838213aa6ccc1c10a320c4c2764d9784d2365610c822a9b27036c2014d91894e135230cc6050c3124fe1348273127d) (q (ReplayFast.packedGroup 6 0x3e1e319868c9f0b17941398e5c9f071b0c16f857704153e062ef80ed1c5618727bfc6af1efb0b141724f7b8b7a1704236840304ba1a8a51cc5710d4928ce16182e4945f16ec2e383e8936b034c4d8c0ad01d90a6e083829a935f28bc4da89b109ea26ba517ca330a0613f45174a33947213e45194f79858638ce35c82750c3a38cc1724f7787060eac7a680769eeb15042ae4f738c7e1a8a7b8c59d1edf0dd41dd4e93881a3a4a7b6c4151ed70e741b84f6987020eaa7b3cf4d1b7d3d9624383a69ec700f47418f619e8e1ce27afc2e10d4d1e7624683a68b6b1e743bc84d50b6a0fca701c3631c0611e417086a0831b06340d547258e4a1cc279acf351cf916de2db83f29ebb0dac2ad4f5b8836112a7acc36b089504f601a813d00e13d5e38183a89d8f3b1c37e4f55823a055473e4f538c1a14c20c6c18d00093c162b0855b0c823c127a8c66f0942113c1b585569e9f3b1c3b54f4d8e1a1dca7a5c73b0ed51c0e38187729b9337241884f498cde11227a3c75f0edd3d1620883529d9b05747664dc989f237227a1c39706393d062a085889d17025c133473d9d161cf277ec3871df93cfe38180589e7b01041c480749e2b044478a810c9b9f0e3c6e74f3b84de186a79cc44f089617e432085d69e6f192c16d86a09e6b0b640884ee3805a3b8a799c7910ca93cc60e284af032d3cbe07184069e5b0e2c39d4f2b850208ea794c30111693c9e100820304cd05860b0816304cd3c961e484049e470fec1e64f2187f20f3278fc19d00493c76024804b04cd3a0e1c38e829e3700540d64f1987fa0f32787c2fb1e1d3c5e02882669b9b15040368dcc9e2b0b643ba47c987321f22789c37b1e2300dc0384f0f8a823ad277bc5f51ded3c361c6814700f13c2e0628601018d3c26250844e9e0f1514782c5430bad3c0e06280c70c0208e2780c31103ea13442c34dd386ee0dc422785451ba53bfe6b785d70a8a0dc277ec53d06a5254628089509df7073c02c4ef98a8237161cc858f1b893bde141862a9cbf007c0d540cf8622397c6df40c9819e002c0644ef582a201fa779c4230bad3bc63cd878709713bbe1bb85571d5719d43318d6f1d56175a776c0390356007c0634eeb9b7a3b5a774c6690bad3b9e1bb8ee58cde155a771c3d506093b8637886ef0c7e1a9a76fc16700fd3b7616d864b0d4d39562628e549db712ac2754ed989721e543b14ed783ee36fa76ac35506c6156a769c3c108053b461c78eb69d9f15042c7855a8dff075419a80590dfe0c12766c39f08fd36ee07e8dba9d970ffc0734ebf8bf219fa081cebf02053aa601a80cc8f7b16543de86951d51040e04a811702053b2613380e181ba03840124ec79b7a01d2762c15302220a643ba85cd0b7a3b0e1f484509d8317f41f54ebf8e320c2275ec4dd06313aee3a884110e7537361ce8dcc9d73011c01247658d1e1d943eb4eb78076373a754c36b0b0513060c984c09d3b047473e4769881a1da274dc191004905260a4873e86130f541844e978d2a1bb207cc03901f13a2e3d38568820b10440824e8389a60c423b0c7a70ec139f604c810c9bcb0e646e2c4dd0b0d36c601d80749b3b0e6418d44c1898213642594d918736013403f4d3f83c2019a3eec64b05b60a623e9c1ff1b7d000e0a38e65000601d23e5c01f01891f2626e831c87db15d41f647c78b8a3aa23e2c37d1b891ce61be87388457178411547bd873a39f23dac3a11d391ece1ce8e9a8903182424047b18c0237920f5c60f03d51ebe3048d9089af182426b44d58c121352182c2f706090c2617b830886070bdc181430785ee0c1a1f9c60b07e51ea63058db08c3b181430e46218c0a188230dc6050c35187e302861e87eb182c1fa468f8c0e1a3a345c6070d151a36303868c86230be4188479389ea3672187c2f9061d1e3608e8e8a8eeb088c74b474f9a7e0df43ba47278e9e1c9a38bc74f0e2d1d963de87648de71ef437947478f7a1e4a37ac7470de91c363a3870c86a71f1c1a940058f8e00123bec78d0ef91c763c6871c8f2b1ea43ca47ad8f961eb23c8c7cb0f911e1e3e587908e3f1f4c38f47858f0e1f723afc7b50ebd1cee3e2873a8ecf1f143c245b98f6616e23b2c7af0b711d8e3d885b886a71d941a9473d8ece0d4a39dc76306a5092639e82488de71cec12440058de6001237ac6f5000936fe1c48dbe9cdb1834736462f8dc218ba72cc6111cb1144e3088512926f0f2449b420b8c1e082a728c28b1ca113be30884ee9c33142c70c4e0f8c22383a71dc6d11c751a160368684933b09e44ce4de38c1a378a6eec60d1bb937c63068df09bcf18346f34ddf8c22377a087c06d021d042e036810a822301b4088411380da044a190c2fb06410c6617d83189b4f01ac6d3407f80d601fa34fc60f0d3d24fe13a893e853f088c14f429d84460a72353c60f0d4d1a8630786a0821b01b408643cd85fa0f32038c06900e118b6306862c8c53183431446278c1a189a352c60f0d49028e11380a28477088411d44ed8c2213b26d0c6111b4113c630884f089d318442744d978bd6365a6cdc6111b3513ae30884ea863f0bec18f431b85f60c6a259c2ff0965065e11281969b33184c6cc4d938c26364a200c6130801102630984088807184c20144078c26101a2e4c5c91d05392636a8e489bf3148c6fc40f984ce03e411880c48dff) (ReplayFast.packedGroup 6 0x162e1cb839d09d110fe21f83e48b0b162c1b185849c3f418c70f8f3aa0ff0dec0384e9b85f6014474d45818d4a24bc16a82b88af715ec2c08370a0fb18e432b507b88b2403a795c601017e3caa83cc5dd0a0641de13c861aa0eb09ec7f8507381c60592838c0d501d941be3a0872aa0db1eec30e506b8bce08b23a6c2750bb618e4172874d0ca93de62ed8f78a0d31f3c134879f05c941962948deea0c717846ca505784fa17ec11c4f998db20a1c6e34f5b8bc23d6a731c5ef0c4d38ce31c8e689c630b7c35248758d5e2096319868e903f0b5c2c448198036002477b8def035920060bf82b688bf1e443dc407980d201e460e4077871e01da03cd06520c601a45ed822f046a01e4316859b0c5501e6034806b175207dc8318e33177a01b45e780791c7a0ac4338867b1842305c08b8807103e20043598e31104901e60348bdb00d62ea40fb90631c662ef454f8aa306de0d742af9061098e130c60d8bf1005a117c40c82ab10ea308482b8591181a307c198853d00f1206640f88010ffa3e6427e881888bf01a45ed836f06ba157c5f884c7183601ac5d481f720c638cc5de806d179e2a94110836d022a045c60b845f1cc6113c6068c19090a0cc41d790679e9a3c32832c06920c638cc5de806d179e0dbc1ae855d056219ec40d8117182d418e0348be69c6701a45ed823317cd249e2ed8e3290f30f041f14875924e2304718886310f221d2495c673089d248e4958922a0c309fc2ff81a104791f2619c87c8a0bb17d482e505f850608ea82ec2830c59416e14185f504713c061c48f00a0af0dbc1ae859f20ad416630080c11c45415e338855ca0ab19ec2ae4e6386da0d7424a81391cc5414e08b8bcea0a30bec17e9000a09f1b046e34e29850e1b34714504d8be63782825c1c904193d9e187876a8f8b3d9c3e2504982823c4233cc6790bad411e227844b06e219e433383df1d293fce8188fdd9b7a3f721c6c38d1fe51c2e1b4858c8e0700f419687030e711196026877108ca1e9c1a8856680ef1c2c03b477f8efe10ea7a5c36900493a767a583a68d0b026474e84230d0a411678583e3018d410e35a8a029d4b001c752470b8e161e9c2b55041802a26b418e433b87220cec81fc047063940f625584e8a0770e0c01d83ab0e071c0c02c5039813a053c08650378466069a81ac13105de0af2819c1d90322069a818c1f700ed15b626484c30bad11961cd87710ed61e9c3b3846508c605141f7807f064207d4268856ca05f05cc03f502d890e0dfc1d6502b85de16a27aec3591eb940a6137822ca04f0d2c1c883468f3b0e047718e730f391cfe10d82c70e7d40960db84a709ad408e1d0804d09c60c726e4c02b0eda1dac3b787530eb61c046e48306a0430e041d64ebd82fe3c4a187c389061d1d9619c83bb08da3af222fc3750cf6127c09c855f089e13242618d6e80f30e0c17b83ab0eda1dc43b5875306a61e9c6de8305060e15a42b58079077e17a4253863b059a117c3b2501f898e0dec7674f01808236f43ad8f0100ed40760d5800d032608d42eb501b84520a4432882ba9f5f00ac1998304861f1d6c6de8041061e01d41f78faea0330ddc1b5854b08a1405e01e8310a02b0c143c18436a027131c2ac4ddf8a12377a1f3c5f907cd404633885589e9310542498f48936309b44d8500f81ae1ea2345c6330d153d6e137861c9e2f013c78b4f5782563d6a02bc03b07063d5c02b500d807a0ca402b500b8a02187a1edc3bd07b54026392822ca00f0a6408850039ace400c6974eb585f63ad20d8c4a703614016026839b06353af61cc8ebca0070ccc5c7500181b610127ffc61f0f0e1ee27fec33307513fee0038f1a9ff300e40658ff7803e06b27fac389061d3fce0a38db09fe3177c30e467d888217e433e4fef88e60b843524fed86f205040384f43880a3d0c20146f38c0a09ec06986f29d8f00ec76380589fd713742c38205009a100c1904fe99a9234bc1928d669fcf04e415c4fe59fca34d41998d1a9fcb0ca41968d229fc734bc6a48329171d3f861868d469f9f0ccc01580569d530e0c03b4e658442089c7544b6b9cca3f3c5b54fdf827219cc2264fdd8ed60eaa001cdb91b7a0e340014fdb8b223dd27ecc06503cd3f5e25f8d6e9fab037c0124fd38c22183c2c64fd188ae1ea23c4c7d10f113f3e19a832f1a313f3673983aa9f9700b41824fb5875600b47d04fb19f6a3ec27e4c36b06b216442ab4f3b8bc23cea37cc6f90f9d25fe27e897e9f8f0df41d54fc586d60d847e1c6110c1e160a7e0c32b064e348a7dfc03b00b13ef6027831c9f7700e406246ff80561bfa7dcc32d17193996195833716ed36de7868db71cc93a2e01c80c9018e08847454fb786620cac68d4fb59f6a273c2828a629f6b141c28089c69f673abc0334fb1936628c42818a3c8b330e542cc83ba88cf05141f784669f5f051423d4fad881a0dfc1a94fab86261632229c04106211136226835908a53ea60918684861f01041874fa78842055423d4fa586663b8a762cec502193e8e01e830e9f4339cc1824f9f834e06ac28d8e169f3b1a9434f824d0b7a18aa2b0c5dd0c3115662ac835b0ac13e6e192832917013e662b98f97839213aa7cac26109d93e4e06980f08c83190432183709f230b2c3464f8f800e00540d74f8d867a011c3e44f8b864a0ea27c4c5e10c3d))) (q (q (ReplayFast.packedGroup 6 0x3bfe2628efea1db0ccc87650e7a1ce2db28b6cd930641189637886ed0c4a1a6413344ad895a13aa8b5c5ff0bad44ce1708d90a1db0cdc6964303896a0c0a7ebc4c51fad1f2e3e587729e570c941968b6c85030a04795412d86ee04b2840c03d210135c614f82b89ab314f48764d3d9ab235c41938d3c9ab30c941988d58a15f0bfc1ab83690aba42bc2ad4b85a2660cc45c25169977a3b8c60b516787020dfc6174e478b82391a703c113021a048414c4679886232a2096c67b0259199e33386788b8b17147034af5864a2bd28b2c13104660aca8afc3df0136031a3d6c2330f5926ce51e8a3709fa26ca3d6c0390f5944d61ea8d7ca147003472f91348f5b0c1c18284b5079e1eb27c5c37d1f15409e81390a3068d0f6e1ed80d522bd458e38b80eca2c30dac2284c77870231da299c4b50a65457e38980eca2bb026408e80c4a2b710742415159867a0c6a739ce73060d455e33d83770abd45562e383e2a2a70fec23d4b098cf62c228a8cef70c5617c40d6514f85aa162273ec1271cf9453614f82b49aab088411281a6809300e487f801500923552895c22122551a3e3e8868e9bff012c6ff514b8dae3bda8a4c331064a0ccc5be50f1a1e235041948b86a1e30c941998b7e95f343c4198832515f1451e1928ca0a28b109c1b84a7b95e20ca453d514397160ca46a2514197120ca46a1513f9ac60c946a24f9b9f3644f67f28b76874f122c1d34d7b9af60c9c6a14b8da27a2e341938b76971b2e3489ec3350652351a89dc40101cd38d615c8e3505653aee023831e95033aec7714a7f950229fc13351399e2e0ffc1905137893e0dcc227513585520442501c6ab14052e165c291339aca0c9c69a51318c1a183c377512f9de6044a7d0cfa10755159e30386090acd04b620d812d089d43ae11990ea9d3f0dcc24e8e9e95ef406457b5121a242100a3dec15d0f791dd616782a50ee91136099844c8f130bfc0c98024891f1a3c3c4848ea25b04e4226512b84fa099a081c4110205435e1c590d6a253026c1f15127873e057403f51258aee15fc298512381063072890c3c1018d10e6771878308220f5408b8438846308c4064511f880a120a88ec6130c1e11f288dc4d312351e8e1a987a2a23312341d7477b807a1dea88bc79509711dee015877b00b1426606a87a88ef73e8c188909901aa1dea88ac08516453ea60a88fa89e573cac11d85fb0899444e49b8320a22306f40f2510f85a20bca556caad1556055a886c5fd07c5442e00f8fbaa2130b54352510789ce0c823bdc7a90ef61202882c1cf0e05440e0c984b29de31a6c32747ad819a007c0d744d5894e3bc426a479b8f5a1e6c24051018f321edc30f50f7839e06aa07dc0fb21ed027604e8024a1ff088411281aca1fb293c4de84fd14a543ee1a08066a1f307740ec82669327085c1098992a1ef08c47dd4303879e0c0a2b4c53d0ad143d600f81a6a1e7080c6c8501987364062878caf1064e2c0a877c1f90ad506a60ed81a8a1db435c3b54dff89be37fa875c099024e3eea874c41b021d15a60fc8568970b0c946a34b75970a0c9c19a8b74970b34ec1948b84a1430de485050d5a1aa0ccc873c331171943961988c1a9e3f069478f4e5f8016397a871c221044a06ba870c60f0c26057424150df86b20dac2ae50198c22184c026832096130ddc2ac90190abd2b2658483d51591437630883209dff0ddc77f50a786aa429a86dc3871f4543661bf90d788261cea86acd65066a2e02796c40d0a7a3cb2869c22104460aea06ec2270446044206cc0dd01b23eea868c3250755433e19883aa9f8f0c947e350cd8bfa0fa2779c4251de5432e1828e739ce60eba864c359218f0dac2af50c58eda40b2861c34b063943060078023034d42fe117800ca17b0d541b1855ea177048414f50b98b7a172c26650b786420d1a85ac61301c6099a859c6711ee53d4e3088f52a1630ddc33d81391ce93ac61c58eb094cf134c3448a66a15f17dc26650ad860e39cc7b250ab84660032342c11d0d091d961c88764820700b408145819c861602854c5e30ca91d3635c874c9ea30ddc7a84f8184f63e024dac26d13693d8e19b8f628f7b0e743de4e1f84de387a831c5e31b2920666ee8818a01717748054fb986563ee2765c04f1d950c26016830884570864115505984de418a819c033206521d6162887488a70e24229502589f24092814c5e120513f7e2508fde9f1309bc7c44105822e0412240c4f90901058e1cf816305be01fa09ec379027941261bc9048a0af0aac82c4e61855a415a2a3c6d71cd9036e06d8e608983151c26049378c2624da728c5f11ca1429e1b1855ca14b0cc484fd09f075541561bb9054a1470bec1b850a188363ad2741c3271d05427e7398306a13b106c091844ea12f170431550378cf6425a722ce450b0512ae255850d1b351dce01c90368deb12341d6421f87060bdc10f821d00760ccc01583ab0dea1dca84dc49d0775426601e8fcea02f0df41969016a12f106c0968450a12b048414a8153021505560aa842102420432849c4c703554246146862aa11f40e413340b381660092846c0df06413d961bf8f64a1170dc474ac2fd1d290d3e1a783a8a11317cc31350878b0e16141708549210b11cc3514f5588423d52841c4d1202d3d5e1bc8f569e7f00d403847599e7e1d62840c32f1d05) (ReplayFast.packedGroup 6 0x403a4b6c60d0c1e1b9a4b2c4c70a71258e4b1896d085e25924e4cb7516de347c1968d24936727244d984fb0a0e272a51bce9b09d525fe4c0897f129d273630782d5225527264d98a6509fe273a3c9c793234628da4e2cd9f124925264a4850312d526be4d789c509ee141428089cc938b271427d84ff139127164e2850714c128c65188a5f09f6298a8d1c50114c9367e2818858938f271c6cf8a62a34310d421988de96df2dd45b741bf970a2baa05ec4871b8902ce05e80b2837706fc0dd517b837a01f48bd519f9e8e3fd276cc0f71db146762a48370a33739147b940cf80820e2406751998c4e37742f78556a32f0e0c3a887551b7a1d6c3b78f3d1fea11641d441bb8376009234fc44107c9191e323869e9e5b0bdc79651958b263dba6ecc06b074237627acc35b1eb13cce79987b8a28b45245ad4f2f88de3cba258c5d10b96109a0cbc023032e17442e584b12289464e17d9192938f46544e384f51395465628184fd14bd464e1c883708a2f145c72c51918a0a33da32cc13b0cb13b1e0a38ec6a1173cf47a68f8a8a97198c2a586752115463e0ac815f21f1463604583429e7f0e4c1dd465b8406369a32cc37b1e7d16b632c85ad0cb5462e110827f04cd45de3608e429e7717847298f3a94d31acc4e74a15942a29a48bb8a16a31304dc7895187808e019a8a4c1d519ed28563438a14941f1acc5074f0986ee3c22876c2731465439e87690e69bff076c6ff4b75a2922dd2850c06d21411d3615f874c9dfb0be477e4de589863792803c287200d3cd604c8f34a1ff17b41e150e186f640a2792c39f21c13b4e0718ed281bf037c7924b0588ba2c127f5c3991fd5411e09f90469c1b3c5c7064465871611926e4c3351b91407687f901c9e730dac79c4ffd860a0c1c1e984d49b6f025408b8db69dff0e0c01d8f4f1ff91e0e0208695073a033e2c4858303ea134406744bf897e3bfa21dc3070f0610ea6f2c19309c637928c2ce450409460e2c18e4513a90d8e1b185569bbf15cc6ef4ed388de3b4a8c0c5d1014545fe77b80c49ec315dc16f86a08b7716ec7b090f8942b29a48bb8a14a2f70b7410651778d6645da50ac6ab142945de35c8a6ca2ab1ab45064a0f8d561ac45075105850a443a71ac24d05ce0b5c71a4ed980621a12254c4a91db13c263378f08a1d7448c0494e9789363a5a814c6711fb504a60948f109e930ddc7a444af838a12bc27650078dc2146c314479b815240a2371c2870be21b8c31547259b2a1c940eb43c384da397207dc609094e1e6a079c3e5013203ec03685bb1ec237a40198eaf078602fc079826721f206440d680250bfa3a521e1c3e5013237a478590eb07c60f0c80345bb8b7645527b0c5d50b860f8a78dc039046606ba75bcbe9176a045c5e34e659af235fc2438d6a9af312242458d609ac7361c6b1848d1af137962a184b29baf00f41be83331b92433a6e2cdcf1e9a0eba238c0331e36019a235c47108d60dc2568c033035609fc87c8eaf01392b0e1bb866f1fb52b061e480df01452afe2f9862a95733d8480b406f84ae092c53e806f098e07a2555c1351e25117622e8ae894eb170c2ea8221044e0f8c0664a738062375a037c22504423c4c03781ae94e319ec896445da3022c3c22e8a7314ea29c412b824b098e461253ac225044229cc01c81ae94e729d40158a7315192a260ae8d9094e729c412b8255025e39940418205079e45dc18287550ede0eac7b4838306fa2b0c5608ef915a129c612b824b09e607a45388a73151a29fe1bd812f1e7d29ce1128221007206b2538ca7104ae092c27981e90746174c2e184cd14fa024a538c257049613cc0f482250442020c5468039034d11768c08b0f08ba095c12584f303d229c453e833114e6020c53a8ab903aa40ea53ec2250442460a538c33114e629c455a8a6f1ec6075454b903b14fe2a0a538ca730662095c12584f303d2170c2ea8a6f150a075481d8a83151e45ec8bf8aa707d62a241ea8439091a26e42c88ab688bb46045388abf14ee29f48c08b0f14e22afc5398083151a095c12a820714ee0bdc1128221156a29bc5578a9707023da426381f90a7a1c0c3b687710ed60d4c0e787a70eb606b42b590db000e11748938aaa957f3714041917714fb29f455f8de515852afe1c08f690ed636f475b8abe9b8b29fc55a8a6f150635661998aad9ed23d347684a7f84ae095402682071b22449c53f833314dd29fe0a882f704ae092c55a9167155a2a246ac8f6894e346045398b0f14e229fc1998aa10a82095c12a8083040a37145608de5870600ec7f94a7f8a82095c12a824b04b229fc537858f1bca020c1024a73805600b45394a71a30244145468a7715a2158c8c0837d21a21dac6de91871dae020c538518786fa43443b68753060a0c1c2f4876b0eb61c0c80b81b709a944168c09105161d0f5e1eb84d4a20b08848c384c7203e00345379105152d461e12b824b230b089411081e9155e460e01b81a69edb15041bb8f6ca303022c550517f8446089c0a88121021545ee11182210cf604e415d405f83f245ea02ec05f00ba00928bec4ed0b1945ee0fb8ac2a2f300ec8184ead898e3ab23e2c1f70f8900be034802f1d712bd657a8ae894ef0ccc53b517795d20ccc53e517586ee3c3a75cc225044e0bec75c5173825645c620d80dca2df0ddc78286750ab1)) (q (ReplayFast.packedGroup 6 0x236413f81bb0332067c17290ed1b6a0b044c680f113c6290402981bd15aa45ec0f48595162106ee8f789f704fe28b450389431486030c3e1879f0f821bdc35e827505ca36d416080f113c6014c8dc40c3940e28b435e827511b623647f88a250c3a18842ee84f3146a272c4db906104fe068405b80c30375272e13a861d0bba28d431084fd148228ec6ef89caa3df290c50391ef145947c6519816b131947be2f086bd04ea3d6c3dc872d1b2941c606a8ab2939708544f143f381ae116435e89cb04ea1d2c3dd877907e5401e2f890069c67105422745b181aa41c438887171c021f0c1f9c3f30b62187208cce3302321c743a251ed9e2e0c828f5c60b04921df41fb51e98e3a046a715c27b1c551c8e08087229e3b3c7403f495180aa25428f3c26d20d5477608091dc9c231f7c74c88031046203c13689b5015a384483551e5815e02ac3f151e38bd61c928f0c0ab1951477e143862aa3bb034c39151db81a61cfa2d1c5a70b460edc29a4e2b9c5a187a076cf891c5603b28ecc6110392099a8ebc3b30a3a0d028eac583039216222d7c4af09da0bfc01245698a82163c2c144bd8b3e156a0f9c5e90ad2129c25c879503e512ee25d85af097936de0fb8db6a3a7419c81651d18a820ddc1d08fc31d2a35bc6ec51cf8c76376281ac671046640d28e6ca5314aa1ae450551cb85b60a7a495c4a112553f5e784859b1fad47260c28066a38f15c43754e9785de3a5a7ebcfd71ea13cee0a2908a9d8743242274a5d8c26184418c4a5b8b3a0e4419c8f6e9423296c52e86b914211d8e2e685bd0c9a3b0a394c0af045918ee20b836d06c212fa2b5c21d2255159e1378f3a877f19743348e94843b199433b8e9483e71ca429e81f90ace0d4c2b583bf0c761d8c10e821b03e547162fd823aa387050458451c184b609340f4443b8aba156c32884b5087546fe1bc80709cd306e42b287ae8e470b1c734814b0e461d1221bc2c1124d0d3e3ab87551bb61dbc1a784369e9f00047a751bd808e0cf40334c5b9a0a316c5f350238696408a62dcff30106316a7f9c03b07060ccc7f94fcd87060ccc7e64475878e11d421351bb8c720a4a8dcc1bd03c5389603e8e248e33075419b903a8613041438c8308a36f0f2419051b587f20c8282fc393083a0dc280bc3c70ad9261e80b89870d6a25da80bc6b30d7a25ea6e8c3751ba1139e02884e7063940267b484d5202d401601d8fbf0e0a373a7eac34b20093d0e33285d69d9308641618dc31579123e21786ad091d3a0e3608f72939709d451947778bbe272c3bb861c976309d42ef89b51c223972581c0ab0d72249c1228f8095f30a1c3144ad985aa275256ac2dd1d912af62f38d94956b17cc8484ab3a1fe38444d84a97883e11e2546c2b11c352a0e06a80f08fb3118416689cb104a1df43ec4a7d80aa03aa4edc5f520bd266e2fa8283047926662ee861e81cb03947ea40ef81aa03ba4cbc5f31bf9075e2f5900903ad1d861e08f428c8f191c721855c8ba70e0437a45cf801604321c3c38307022ec219dc5c30baa089622083e28277117457e402f953600bc5784087844a117409d808719ee1674569422595b204ee09d822500de117419d859d15350cee0438aae844b04ec19d82250442173c28f8387035d173e1128221034e0e1e01b8ab28677095c12581e90ba504ee0198d5503c2021c22e8b03011a2aba043c4f3010e095c1258b0515b22acc2e9808d03d1021e279813b0b2617244ed8ab51526173c19d8087152e2a0c1c384d300823a0c3b085688b9f13cc09d859313b62ad40fc8a8d0b3e2adc12585c30c5209542e786a104ae081c111822103d229bc00681d50a9e266c4cb86ab1331276e046806f15a904ee22e85c304ae09542ea8a9b15a601a401b8a7d1e2601bc6878eb91fda0204032813b15ca0fac57f8205157a2b1c57c83d513b5174e2e985c30442132c0065077809a0e6c86149d389f233da4d5c9ab13a61abc35c86bb14b525460db87248e4f176c4a886ab0e4e1f0c83b51b38d561ab44f551b1866640ea539c221044e29ca8d7c4fb12293a762098e9c957b07dc55e4a4988ee0b8407186a30b9a1022523d1af149210d452351af94aa46b63558a56930326044a7850712d146ae17f8369099a133c2cd8b74a3530bf41ab844f07d5260e4ba898313013d2e0d2819d0bfe088478f8f4b134a46a24aec95d03da25528d4c64f1d2946962d484c70b4d2dd61ab855d099d2dae16a86a2944719246ea4a1f806646924b1ca1f12c527264e48b7516d5287e50f8435086228aa50fca230866287a524ca590862292222fc45f20f9469e1cb83449e970dbc7a549a586da0d9c012499b934a07b44cd41e5970a34b20ddc1bb03c946960ec8a6298ff0f5463f51a39856045c5e2516186ba0dbc2af5053977a414c60b512b86ae0da42af50c7a17a358c863847ea20f0d741ab81ba891f18cc22d82cd091d0a4e1638292a01f116c166882492fb202c40680248e170d7c385495184f206d40eb494d9a1e2d8c1968d02929325244a6850512a125364be85071299259e27984ed135d25264a48966946325dc4b9850312951e4e3c98a309ccb0dec2ab4d9f8326175a6b1c35506b211fa692cd171a22122c6874b6f9cca358a532c0510732441a4c1c6b71305298e0c881aa94c30d5c1b3844a94bf0d6c8b049cb88c2) (ReplayFast.packedGroup 6 0x308c6148a671801162e01c8037177a10ec0e48323006600dc013865107aa11a4593894f1a2111a62068489202910ee01b8c20880f003c004854d0aaa26e21d3c37f074d0ec60e48033098e0d2c2a785f70aaa15342638959039207bc2038611007200dc007800907620dc4320856d0846414c2fb89590aaa003c00481c90762190433f854f0a9a0dc420584850646009c2e4843b0611101e0e48033001e002400384c70a9a155419783b106e2289485b432f839200cc263834a8393068c0078009000e130c263854d0aaa153c20385d50392126c197824b04ae393c4d9858b1c1e0dc4234831a865f153c0d184070baa072424d84c70a9a15545218a208393153c0d185d51312101c4ac8039006e002c0e486710cba1b5c251857d0ada0cbc0bf8980865f045475b84231e2907260e485d5006600dc51a897f163e2a4c19789a917d925fe2ea8033006e0cd41938a6f13522c820e4c1c9080e12144ac8037004e131c2a685f70a9e19444bf81ef14462fbc6078c1107aa103480a497f8baa058c01c8033006e009c263854d0a9e12d45dd8bb7162e2a1418389a90ea22ee44bf875b21022f0a51ac40712b21292511c54f034617540b184c3098e15342aa89a912fe13a4510d199136525fe1ca8315a3aa383c2c141c9880e2564510854f0346101c2ea8007006e00cc01c845d0746256432e86d713660724049902f07ca0d8418a41c98986131c7cb81c912fe383a510c3a30949272e0b9810c9373417c1c986410ad926a600480070a9a15548c983911445101e20385d49313184430689b292ff00242a685550a9e3ad47e280090a9a15544c48eb50c8615b236cc6d915f1101e4ac8039098e15342aa85f70a9e0f944bf860d0c5a4664128824b0ce219742b689a91a1e003c004800b0776417c1b08391080e0f324d4c54f006e00cc01c895907ca131c8738bf1182e26a45de497f807225641f280330346131c2aa854f136625fc4dc90e71442272c51a4a438c22003c00484c3098e15342aa858b06e2190451dc41d0ad928d601b8bf09447289418d49cb807200dc4e58bbc939f107c2b649cb87aa256401b8c1693730f944ca8d231ac2329c4d4c3d51441267e8738995a1aa348a4bfc3bb07220e5481e49598cf61a9e01b8be68bab00dc2bdc4c718350d365a3832919490c7e0fb8c62862b184401b800b0986131c18a83cd0afa15b218ac3151f2a101a0b1c4c70a9a17dc2a7816303df00cc01b85d514dd058e0b183230c7e183c0d280390066068c01b800f0012130c263854d0aaa17dc2a784b50ada0c7c2bd85990816108c0f78ad91ade24bc33f834d056517260198037098e30ac592894f18490d3608a8323006e009c2a685550a9e0c2460b8c191842122421d43098066131c6988b6d129e34b20f7c6510ce219bc5f18eb705ee2fa45e38bb5069a0c240f78a808b330dc475a8395068915ee31f860f007200dc00589591c863d7c3538edd0ce219bc89789cb02863adc4bf8bea863f183c511905f234e0dc20b1c1a3006e130c263854f02c60c7c33886c50d8e1b042bd8ee1139626cc5f5457b863e1b1401b85550b3215f418f86c50aaa16640b1863f0c1e069401981a30986131c2a685f70a9e15b42bd898913910c7e0b1863f0c1e069401981a30986131c2a685550bee153c35182550ada0c7c2bd41638c7e00dc0078009098615342aa85f708d6058c1ce869d0d2a465451d857d88ba2a6a0b1c54d0aaa003c004863f0c1e00cc0d18037000e130c26385f70a9e17244ac89b30afa082c12a81630ada417c04949598d82393c126820a8b93183c00780090b92162c51183708afb19c401b84c717d515ee31f860f007200dc005857b22ee390c7af86a71dba1aa4338866f225e272c0a18eb7136626e22bdc039006600dc0078009131226544cf86a90ce219bc360857b0afa0dc421181431d6e25ac4ac89811c3d15ee4d989a90af6108c0a18eb7137325ac70f89589353161c4d1c3a10125267e31f800714760b8432d8092932b003c0048395232a0dc436289d504b613b4722431f85be096c0078009000e0c8c18f8647131227242768dca93130024003839906360f1c787431f8646096c34e905f09d627241fc831e929f19942a6854f034607540d284c3098e15542fb85d5129e0abc4d482131372265416f8a3a929f267c0078009129e28d44d482a515f2268c4e790590e561d044c489d105aa28ee51d8f72931318f43588293137a05d44c44a3b801e002430786a114463daa51ac2e304260acc4ca82d713721a842bd8f73083a24ca4dcc9d10c4e29a22eac0530baa092c12b806f03d2355401c8aaf150a2a4c0ea8a8f20aa0fac55383d5137128963098643202d27de4d68edb0359272e12d869709d526de02381cb09d926c615686dd04fa443a341c5e30a0641e43df87b90f2a1e442f5c4b90b6642a2282c6450d05091e43d86b910ed09162ed89270c3a0914716409d8d86082a021c06d008602720ebc26d0bd6141411681d70e66091c37b8a7c8c3f177c30f498d81a60b0c7054713877a03bc38983dc9287176c35b861c91b309b405485e71c29041e083829e837703544d840c38376290c8f789f701861f0c3cf8a07145a1af413a91f08377281c0dd8217136d06ee5168a071286290c8f789f701861f0c3cf87c10dee088435e827511b6)))) (q (q (ReplayFast.packedGroup 6 0x1fbc276824f1ce123ce42e86af10bd1fbe279860d0c2a021c011800f0fde153c704821d0356332a3f7c4f3039a052448f87ef12421abc6f888b68fdf073448f861509e60da41ab87ef116e401c2af47ef9c2e223c2f3814905fa0bec13486bb11fe378c84487ef11c6397439986f7037623cc4e6c46d080118560a484f31516073417f82fb123639642768257049e096c54289c50c2a22ec179821d03db062451241cd839a2a0454a89cd09e607345458a81152a2a1c48988bb15622ba40f64ab186d20d5c2ae4a8b86d20d7c7e18a8a83db17dc10e8e95220a191443981ed11452a1e5438924952b13cc542828711752a060e684f306d20d5c8cc8a80952713e442c4a81839a18544e6c4f51249185649282e309e6052417e86150d6628d4489892d0c1e18fc8578ae90ad9079e307863f1d2907360e681e709e644ac70484f7076e2b52389c269157913de27b91af119d13de27b8a928c2f232427b88e083cf07340438023001e44ac0d581e710aa13d442d860d09fb087466541e789e613e427e89151c9e0a1c10b88b4839b079c2798aa70a9e052417f800f00420bec4e685a9039a133485c85d90bfe17f430b84fd09a6224c474834500c61fd406580ad190d185e26884f302920bec42e885b14de210c42686ab0d6e13ec30b885f10a62a0416a86a308da0d14031884f00a61f840568712939b0edc1dc84d310ba216c35b885289a713f427f88d4839b132426881e709e62a9c2a7808702920bfc01182fd002e134c38581cd0c1e24cc2b689cd14de091c27e81ed1149273634d82fd2182005c01082fb139a060c0b8913a94fb10bc40a44d38b26079c86084f3154e153c0a4801d002e008417d857714fa09f488782a11e96134c5714a7d94de13f44988a7d1269134e279801d002e008417d8f4b15ce07f41958a95155e02041a241e78a9e052472884d30b26079c26481a116722d1c2798ad505fe0bf44998b87056a2ac45334b879c762d860be82ba968f13cc0a48ad5155e13ec49889350d5e1ab445f8189120d2ce600782fb1a062fb4588c13520fd2b5617d80650689079e17d81e719a12ac61958d0e83cf13cc0f384d30b2639442a7814919a60cac03288d511ae1ae435b88ab03122332557c8d511ae1aac46d44d389e616a404784d2955307e418f4247848e2192537ca6f10b9134e17d8bed09a62fe2553c2ff0046003c7cf85f109992a4e27a88d495170bec17f84e915c62bb488d8aee950f13f442c4a8586d20d5c72786290be2155a2e1c24b0b8618a2534ca69123d2a0642588d511a213f467b4a7d8d5e22fa537c8490d72216a534c91d0d7222da533c8ab11aa1ae446b4a43925a249435988ba946b24a449286b91175289648189290d6e2492511cfe516d9288649686b3124926e649686af125126a601e8dc8929f1a6c2b6480d902a0ed4406477b86ce0d7c82884828d4f070427845c98bf606b2240c21711a6149442c421f9e5222b20fec36906be07ce308825f04c6183c73d414983e6020c17d85c91a6207f40a48c6718da022c59c8dd718f200ac38181cf18ae260463d41f385f6172469881fd02920bd460a8c0b17660df40429123165600ac6eb8c33043e163c1d58fa1213e30d43b681f30ee1087e2e48d3105f607f40a48bb322462f846058c15010a2cac6eb8c33098e087c0e8802b06fa0bd448983ab15723e842f4876d0ee213540f9c7a703e5087e2e48d3105f607f40a48bb3181630540428b2b00561c0a0fed0f1011630541928c0a829334c42e482fb029213cc0fe808b068a1a9c10f84808d4f13cc2e485ab11a512066788ce71bae2d8210fcf13026a345a0fec1490b920bec60a87c5181505266108d31129e1a9c1ab808b029207f40158fcd060e12d410f8d011d9e33da10fc02b0046003c87b91b083fb2e7c5b0901f173505260458b9d135234c44a786a7005640ec0e881d300563f34182830700820e0c39c821f15723ddc3b5876f0c1212040fe8dbd0eb61c043bd87a1029236c24d4c6a705f6356c6738d5f203e35724a7c6a70b9235cc6bb8cf10b92305480f8d748d4f01cc69885c90ac607fc4a7802b1da240146de81cf0ed63da43538cf11302169c10488729303008c0079092929f0e3c69885c9129e1f4c6de876b21a22e1c0458c1492ff18041f4495987aa3ed24a7c2fb1816022c5bf47cb85f60d02353c5a905f60bfc2748d411ae6446c6bb464383aa40122eac5df0c3117260478c208b3317dc265458b801e0bf401080f720890e7e1cf806b083e4672075c0d301d5153606a827b1c7e1872234c04722b110ee5e68bbb022e303a203c06d083645d21d8c0c9225203121c9c039046604c43e543919ca23e7a197c02b06130ccc85642278fa63d347b441ef844e02842b641c9849e08ec8194103820619c4353416380761bfa081c1c90646256401c8037004e131c3288103155e30945588bc117ee30cc1ea8469185a101c1974103865e0ec44ac8039006e003c00484c70a9a15542fb854f096a07bc0b18393080e0dc488e8aa9150e2a54210814502062a2a0b1c54f098e10ec1978163006e162c5fa8309072a0e4481e8bf914ce2fb2184c5f712b2003c00485550c820c2433f458b8bee25642cc86430cfe162c2e4459988760cbc0e4895902c600cc01b800f0012131c2a685550a9e16648c9903d0b16) (q (ReplayFast.packedGroup 6 0x5243c3827d05e6443c16a87ef155218523f0c36906ce0bf412f82d5059e193c72a4787813a073c0ab8cca8e8f0bec6688cd3065a2d4a27ec1ed010e02740e78981159e13f2105c1ed010e02740e7860d041608743c3420b83da0204803912a83db02041b483570416155c26291df041602040f681488417020404e81cf06ae003c4c0820b04a6092c10e8be305a705f4038420b810202741088873159a2b3c10e910e81031d1c105809d039e07340a4821110ca22ec043808115da087489588c3154e22fc35b86ab11660b4c46340819176021c10888650b1e16740e7898104120bec6688acf19a6087489586a117ae0cb40408b528e8f02740e787470f0f26046654747839a341a385c2ff05f615cc6d046a18d4228d429088d28d43147428d8a66897712ec49c86b5121512ee35d86af121d12de77b889488df2a1c49886bd12150b4e2bb83b90b51082e10b809c83b734145758ae90439055e011800f098e06b204ec1db013a17bc306836906ae0bfc00782fd003a0d7c0108dc71dee39b4125828b0fc20874755884307c6213406580ad1925027604e81db02ae07340a482fd04163e0c16f8f7308aa249413a86bd120636bc236883711ea035c71c822511cd082e0a481cd0e16027416986a105fe055c17d858f1b4212dc42d852b11aa2474237891504161c843a384ba88df0bec3098ae3061a23da105c149039a1c2c04e82d30d42076c17f815705f6163c6d084b7126a1ad4483885b0a56235416281bd123a1674043836706ae0bf400e835f0a960874252820b08aa0c3447b840508de034412e8839041a01cc0a644b784ea1acc48c89210bba129c7ff84b68d430da41ab855a85a702740ed81490a9e28840ed870b02ae0bf430782df0c7e395412b86a10112081204ec1db013a1c2c0e6884905a622fc17f82fd05f622ec2a7852b0a2622d445588b70bba129c25b87870f720c7c3f29001115e0c3468d431f84f62662112c5f90449076e385831f03b5210649a86af1261082e17d8d0283b7055c04e870b039a052417f82fb1092217453788f30d76368c42c885310ae163c293851b1fde38c442588551052115423685e3094e213c25b830d01ae1e3c70083f682af02743858149002e0d7c0ab88491082082c42e88f30d762164429858f1fde076a105c15710b20524385809d02ae082c3068023001e021c7cf84fc84172104424801706be29bc42d86bd0d66214c42f88591b5e163c0edc07f1551055e04e870b0292055c0ed886504160604123420b8292082c43e860f043a021c439420b8d6621cc294887683b7055c04e870b129a082c00b835f0c1e076c10e807f03ee2aea105c2ff05f6084c45d88c7010e163c289821d116e159457741db86d20d7c307820b043a163c2c3825703b61a82105c2e10415253604e870b0292005c1af8a8b03022aa403f894d152a24c435e86b312163fbc49c4a9582922a1c35c86af1fde24d24a6c149118622fc35586b7118e3fbc459418186d20d5c29485230aad055e665870b03be131c04e814906ae008c007818102ae01c40d785fb025e08ea0abc4c706d20d5c0ab855a83b70bfc1af82fb09e214647a08daf1ee1055e0ef81db03c2021c2ce8093002e0d7c03f8add02ad06060f084c706d20d5c17d85570b3a14ac294894d14cd0276385809d03020c7a545c36906ae0d7c2c785870a1a155a18fc36906ae157428f912a83030274142870b0046003c0c082f3055a0c7c043854f043a06bc567431f86d20d5c2ad84c7159e2b3410e42d386d20d5c29485230ab50606142801706be097c12a825b05a20b4c10e807f063e0602422ceb7103906061b483570ab6131c0c0431f8b3a0a140c081e102fa3c4c049418183c6022c5f1409d8e160bfc011800f05f6060404e8859010e163c2a781ab159e0874179825b09e20c7a350c45d15c902760c0870b02920934143885b10b2163c04e885f0d622a2a0c0c70b0292217442c858f152a216c35586b710be214c16a86a10d4a3fbc318864b08aa11b44148845109e035c0c087230ffd2a56385885906d20d5c28d855e951706244294a878d721aec4834a818fea1ae43f247ef802e0d7c0b8807e8e170734696461590f621f4355887689d30b7c750431f90ae005c1af82d105aa0b4c420885f0e1601fc2b2831e839b0bfc17d84f3039a18543f78a8109d22a1c54585030a02234472c884a89d30bfc17d891d09d239642b98a9510b52a2e30a8a810a9e021c0e684f306d20d5c17f8023001e00741af82fb150e140c545860f0c7e3aac10e8e1b035e2abc55ec57109d12abe7ec88569517153c0438149155e1acc3588a8b157a215c47f8ae707661c2c2d44ae7850a008c00789b1035e444255ec2ff05f61844276821d1563093c6f94aaf85fe0bec4908e5910bd2a2e17f82fb116e39644244a878a9e021c0a482ff05f6244430884e909da15c410e824f04b6246417986b311692a0630a82fb09e60bfc0e687ef15022a1c274857315162a56108887695170bec27982ff039a18543f78a81150e13a42c985710292141c1a08aae950f052417d891d123e140c28386b7122223448eb88fe95031fbc30a81cd09e60524540891d14d2247c35b818911fd2a0617f82fb150213a2542c2ff05f6244472c885495030bfc17d8e590ae2216c42e86ab10bd1fbe27982ff05f6) (ReplayFast.packedGroup 6 0xc04436821510a924664348215109915ae0408e511bda221c05785bd1cd6399c2b588d2910f236c48c830111d920d60a486bb1069110e046811902921aec2218835957a21ac8328acc8e4b1c9432988fc8e4b12d44298023001e385c27e81ad13a623fa221c08d0232110c832808d023220bc221865315160204392886d04222152392c72506021c7a417c2fd0be60f844a683e28e4b084c433471f842621a2329ce510a362a9a221c119029220744dc8873106e0f8444788e711ea182c06b844312263944274c21510b1110e040830111a637b442c8ef704e206d4764889087c30bf42218980846f0bec7cd41fb906a0c04417416f85fe0bec4688513109504660a486b9023220820a6c14d0ae215dc53481b9048d05360d9814905fe0bec2788a69037206dc12384e914dd04665728148811b052435c82e3001e008408a808d014a194c51a846f10822e740a680c51e16031c11b88a5057e046441c82e108e628e41f0411985fa040408c842907c5053608a81490ca611bc4208b9d05c628d405286b905f605bc41c8887058602fc06d88930e4a23dc10c826920d6229430580d70e56192c4978e0b0e3e3d8422a814d03f6091a443c0a5022a003c01080cd11d208dc21a88a5057e040408c4653822a003c0108653156a3bdc0664653822a003c010917e87c329a43298609029211bc42082e3146a029435c82ff05fa10a41f08933114a086c15f8725017e1fd41398119020220e454a8ed30aee23dc12380d503723702392c0a5022a003c0108893018a09a4835872b0e8246ec57346538c120524420846f05c628d435c82fd07c637a43008f7b1ec2224c47b8247043209a483582c103721cac70580d7107202be1709084811b02bc046865302921ae41f28725110e224a392c14908de21041718a350d720bfc17e82fb043209a4835872b15da2a0406d88f707d2182c2de8f61048e0b0410a8a6f0a2629a439281b91c152bb60a486b908de210417e83e91ef623dc06a88d88ca704540a486b906ce0d5c22888e9086a2efa046c0af022a008c0078b9f07ca3bdc04686530a42149c29681ad11ce10d4647465389e63bdc08a8b9f07ca05240408bb715da143c28d8bbf0ca610d444288e311c209a483584a70e63445c3984bbf801e2efc83f8cb095db0bec47388d3086a2bb46514bb7822a2e7c1f28bb7119210d40458bbe976f052435d800f002e15ac0338185168302040a48abd11be146c2e1c30111f915ae0408e510a520d36489830111cd02360578ef7022a2e7c1f28081001e0bec2b58bc7176e170c5e0834d20fe023469e45c3864e0cd41988bb91682023464f456b8b863bdc08a8b9f07ca0b8c8d08c970ad60ada5e3c2fb076a0d022b5c60d02920bfc17e84bb126617c42b58cb0976f052435d88cd1106232446d8de304d241ac44787e70e66232c37b81ba95db0ca45a240af815e3bdc0a486b905c6221c4bf88e901562a040c2846e92ff0bf430083ea910f04541b3835705fa25fa057c11502921ae4171836706ae0bfc17e82fb015e113c2288b9f146a2104449821904d202a454080db11ee0fa430585bd1ec2091c160821514de144c53481b90e4a382c39587128e4b035c57340af822a052435d8023001e0bec5768bc707ca2edc5dd828d015e2e744478a8b1bc61c9483291510a1e10d408b88dd1192238c1868cb8815f222c05788de8e4b2eec04082fb151642446f185d920ca13cc2878725015e221c6a1472585f62214464884d11c609a48a081b700a61c925e3c6b9112602bc5e1c3e511d12eee8f2888501521fa25dbc8e7015e2242576c3e515d92ece25d88c711861ab44594abb957622ea5cfc36706ae0bf422885f307d12af649486bb12051e9655e87a4846f0bfc17e8da9046e24ca5cec3670042044430a810c9083210435c86b3127125fe4bf8450968f17e459cc2fd07c52bbe41b810111452bb647680af112d2b9e0b7883895cb05fc2374add92061af44924acd842a214a55ecabd121e1acc4834abd8d7a1ad449a4abb925a1ad44814aaf91fa1af448a4a8b85f6149c1d98340950f008c007851b0a5206aa510c52d03592716186891a911f0bf417d89cc910f0bf417d888b112e223c441830d139a221a4ccc2df0aee3a824c0c5f307c525360a4836706ae003c17e80211046114435c8821156a3bdc2f9809c81db20dc3f9892511ce2244069826f015a03b2490c6b1124923ce1b385f3235121f60c180c490cb062422745c98046003c2fb85c890bf0b448a74857801e005c3f7c18300cd1f862fc80cc8f0f0b4410242d386ae003c16947479046208435b88148c2b11cc49744fd85fe0bec55e44c590ba235c8c889168417271448942079392234a040c0811a5d07360388c1c813b03141f44081839a020404e800f02fa41fc5fb409d89fa082c040814905fe0bf404e912b098a24cc103409d813a185427e8b610101081e0c481ed83da081c48786ab1215081e35886b7127107b649889350d5a241a04ec61509fa082c0f6859d0b1e021c040809d039e05241b4836706ae003c17e82a10556260489580710a3a1f843c387ef010a081c13181831caa18c4327910908aa39d40ae818910861d1c35b882108662f723a3c74711ad210e4198815113e47743f5478784122aa443d88770d6e0624435461589fa082c0f6858f0102))) (q (q (ReplayFast.packedGroup 6 0x46a0bcc2fd0be60faa0a6c0a90ca644ac1698c1c82370b4c1b483570aba3072078c33316f102a60a480a90d6e06ec0468179146a231c459811b0c9624bc79b86151ec2115423684990ae220ac12388af14d20b2406b81b9029a03c40c287e481e3181413d80f10e2238042db8e0a829b0bec0298fe50686299a08dc14901521adc0468179116605cc0468179029202a435b88b302fe023441588990c72202414981010e861d14397871d023610a421a88ad029a1f941d9888107ca09bc052906a829b0b1c10d81bb011a231c0a48a35029a1bca0bcc14901521adc1b3802107ee04540c481ed144a0b540b88183106604343f58179113e086c31c82c72376210c3a184550de6442451c857711fe06e443543f7831205f440a416d859e09f415082f2815306ec04688bf126a0b54054827d05e60b4c155882100420d9c1508111114a0d5c0c48171120e113c41c843302022f42054c08d117e224c0b683f70fea479c054817d10410fde0468183117d05e616a8e3682db023445f81bb126a0b541b380210e561d041fb87f502da05e441c810d104246ec71b88a487ef03a439986f7011a22fc449818906ce0d5c007802102e205f441c844f018a26d45e141bb811a052434381bb03da0fdc3558189117d0fde0a481bb0d0e07b4046818911850ece17e87b0837702040a48023001e0ecc0dd83f7013a239c77b84bb112a17b46f886e3122e0c0425b88d6897705240dd83f7013a239c2f283b30102008c0078df10dc60d3446984b79bda14540d689290c0e18cc448891310b2246c10c826b094e12dc82888f5077a1bec3958d94896f22441e7800f0042032c3f98443815a32321fbc9290d5a240a0ddc3b30c5e194c0dd891707660a1c04088d706022afc47541bb8ca60ecc0a486ad037623f477b81870ca6223454588cf013a2384007801700421fb406580ad1be214a4033885500aa2d0a0ddc3b30c5e052435683b3050e06ec1f083f7157e237a1fbc3b3030e027414387e90046003c00b906522a22134033805516b10f86466809d119106ee0a486ad07660a1c303808105fa0bec18088cd1be213cc287852911a2212c0db8ef71106086413581bb119610148288f2f01a21f9c41690ff059a370a0ddc1490d5a020418088cd0bc618cc1de83e10376061c3f343e1894e181c3d085b91cd2086410d88671106226c150910e83771c5c0dd43b38d0e023404081491766027445d88ad0ca62a2c45a8249860222aa046c08102920b8c04686870d5e2ecc42089b91516027432981b591ae04664758301122d02361718149011a24e408c8a351262092448b81b509e613d427e8a68836b023449c814902320b8c49882750492245c2ee81b522020f820dac08d1272052408c846f05c624c413a8249122e0fdc533888f11f228d41d985dd0c0a3fbc79b883b114e0b0c10d80d70e6e052451a81b514de14ac2d443f79262052417e82fb0a02402c3db87c30f3238041f08fef10763cdc45383f7139a23e21fbc60501ae1cfc0a482ff05f606cc2788a6903720c3412383f708aa38c21f0ca350ac615dc2b8824714d206e43d74249811a04644988275029211bc171893904920f84537844302920b8c08c808d127228d41fa8a6908de24c413a824907c229bc0da8a6705be15dc7b086a51fde192c22a846d1076229c47c82c304360c3406b91ea8887085412343f58a1213f20daca35036e06d4534870b048d0f860a48a3505fe0bec2898a6907c206e44cc824687c324c40a48a67146a0bfc17d851314d2147c1f084fb05f6414422143e1926205245338a3505fe0bec2898a6909f6147c30287f707c223ac30f87c307ea110e7f088f887eb0bec2368a49125e20ec8ed88a687c3147c17f85fd099a06841158894849304640a4846f05c628d417d91d68233023408c86531251046604681191251027600782fd00422ad42f98abf07c20a0c04e4119811a24e411e891f122e020412485290a4e217446b8301023223aa124c08d127208f448f8e170492235c6f689170046003c42e81ad13a5092670b89170102008c0078323060223ac2f98e6b035a131211ec50f09f906c6293908882332ad43fb827300aa12dc27c81b723c502be2f9823d1c2d02360a482ff05f61aec0468119015e06c440a84bb157a368c7b0865311fe16f447e8e6b10a61c9413881b709f2149c4668b41156a1fac02a91e3111608f614180c1150e08f20d8c0af011a0464040882f04920fd4545870b110e223c16f85771ec23fbc35285bd0c62192c22a90911cd606c40fd82c30ad6213447187e911ba110c44e456b8602215448887ed11e22284221c271036e0354186821b23d506c642588c9119e1f9c465889b11a209c40db85e501aa182c1de821b057e06c21fac2490292020417f82fb1372239c489834d1b461794469891b1bda2a4c2538ef711221cc4389424982920b8c17f82fd05f639442f88e192122194c4dc88e710b21fcc48d888f126617941388609036e23d445183bd01aa086c15f8e0b04921cac3be8e5d07ea224418686a11c2d02be0468119029202042218835105e15ac05789b91516194c44340af81020da41af82fb111e18547f780af0c6224644368e190ca6161a48cc35f178e2a2c28a908690db158c43688d31096232446788cb113615c42f283bd043603ec468486d9232) (ReplayFast.packedGroup 6 0x5ac22c88388173027404380c108aa183c2f9864b0c620d6c29485610172418410b885a8ac3229415f89070bfe0bf43fa856505ca1d243c88db309fe23a2294c60f0be618c404e808708aa09d42ed8f330c3913de0338f9a86b7027404380c108aa05243618931121609d416387b90f861cb43cf85610a5209d40a486c30c1e0bfc17e864b126617cc2ec85fd112a23ac1ad83c309ee208a2b0c09d010e11540a486c31262242c13a82c70f861e7c3dc872d05fe0bf448b830111d6365c44a8601126614a645382bf05c913de0bb87f68183021c04e80c1118618bc221821e818322cc04e88bf0bb61adc27b88b507e215843dc872d0f22030445a8301115a0bfc17e89330c022204137906289ef22cc35b85db0ca2183c1fa88b709f618643dc872d0f2214a432585f309ed14a646185db011a1aa4060c89909ee18e46d9907d115a10a4219897f0182202227fc0c107d113de82c888088df027417d8b8487e313cc28383f088ab11bc0f3862f0bee2abc18088df0d7a23a2221c5f703cd0fce30782ff05fa192c49985f30c021d0a1f8c4fd0a290b1e0a486c32016250c310891709f60fd448f4219810e0fc204ec8d3010e086404e80db058e0fc636486a101190b1e04e821911a6036c138c8cd11aa22ac35e81490d86235c7bc8437105a389443340db9156233446d86b5029209c446a86eb04ea0b1c46688db05f60fc446480db11960fcc0b5882c87e309d435a8ff10f861e7c7be42c78fce0b1c2fc88db119a0bf42dc83e91196029422b85b0858f1f9c46a88db119a232483a85b90f6e232c7008457213109c635a81490daa235c16387db0f3e1f543c886331b6623247bf827104e6212c3f3852920990b1e43a82c708aa115c41685971195086610c83f10306234c3f38023001e008404381e70bf217dc2fd88c9019606bc221888287e3086404e88cd11b6234c36e81490d623e6446a421991ae091c10c86cd11aa176c35483f103061f9c2b587b70e820d9c011800f002e00840b8817d105a25f408691bb1b52226a1f8c8d705de091a10cc8d7048e1aa404e88db07e2212c2dc88cb09ee234427f88d509a6176c30c87b70fa208640b8882c89ef16e446b824709ee13fe37088d289ef236c46688cb08ae235c31982470d52235437382790e16250c43387b705961a3a1f8c8d711b6091c04e88cd039e234c370816f048316e446a85db048e1aa4465845707e21f5c3dd8779128618647ad856b048213dc44187e71fa2418405f88c887e318cc12386a909fe08643458867105a158c8bd42cd8dae371a10cc2cd08c2209204ec8d3013a212c0b783f111aa086435486e50db61b3c45588d711b609d431982c587c213fc16288668433027442583f111aa05bc30480870292091c46b87650312233c27b88ab0bba09d435988db1b5e3e0c0f3882d10ce17ec7bd82c30372220c465821901ae1cda1f8c6df20c90f8612386a90bb641b43eb42c5858a18cc12386a905fa0bec43a868d08aa158c200917b11961184416409d813a23543be83f111ae1b6c0a483e10d66085446d8f8310cd0fc604e88d5119e140c2ee8605039e0bf417d82470d521b9436790791156236c3db82150c661e643e8886710ea1c2c22a853511a21004253902511960fc458686fa8efb1d9446b82470dca085c4554765810e1b6c2fb814903ce236c35983e1831222aa04ec1cf090a008c00780210dbe02743298ef707c2091c44181ad11ae151c06584430fcd1d0e474873f91aa0c0448a47318fce0c043f647298a9e147426547258bee17ec446471d8bde079c38bc24b209d1c4611085fb0bad1bce17f854f099d1b8e56e88ba8db3183430787a48d5b003c010880f018e3ada353c92112051a862f781e6844b0bf4112462f8bf2079a312c3291705187e70087a88c2b0bec2cd859f0681182e17e860107c5181e1f188dc8be70bfc17e822122d51796306860f0dd116de49288f50fe622442db88e689cf148c27345c385fe0bec35345bd84a209840f445b986ce0bf41af82fb08021014071847e8b6f02b42a6459785fa0bec07184088ad709ec30e456584f609cc45f45178bce176c44941e585f6079228ac4f7150a2344280891c89ff15947c8408d811a091c46141bb848e06ec49c44f59f823462273c36906ae0bfc2f8855d0995131622c88fa89770dac70141ed84b207b225bc02b20190ece09c892a86b717b4394431f86f6157a169c501063d0b1e356900e851b0e548ca4201840237fa136c5ef0db109261cc84e6848f194402a423d84422b4210dd1310c49012e1c487828093012c02441ed84a244e20ebc35b1e7105362cb876482370bfc17d8516815f018c1a140a98b86237a02ac08d06ce0d5c054811b029a22cc45d81d7015e113c77b8054815f023408d80a91176194c45a808103da385c0578527049222b20f6c08d0152046c0a688b31176075c44081ed00a9075e32988b501020a3455a88ad060222ac2938e7080ab220445d800f00421f9402a88ad019610bc0568ca880ab194c45a82fd0be606c41f58e6b11560294424805503ad07b6046811b0152053445d8653116a178c0dd88c7047a22dc1b3835708922ad42f981b10fca39ac455826d109213fc4a8414d82fe046c04680a9013a22b41b383571012114421a8185101222b400780210fca031c8f0411b829a)) (q (ReplayFast.packedGroup 6 0x2e321adc21f013a0bec2d08b8c8677087c04e810701720d6c19d835f043e0d5c25183ba86b70bec5c685a106772d1c0dd421f813a0bec10f8f9a84f7052413d82e58d4e24b213dc36705fe0bf41af82fb010e199c0b8847f0812094412e82f2843f11bc083821f0bf202e417e827b0c2214d403082e5044a184429a81e100c2094c00780210f4a2d1c5178149088e19cc781427b84f6041c10f85f901720bfc17e85d706760d6c3d281490cbe2d1a1adc183020e087c2fc82fd05cb0fa410f846f001e005c03381e11cc20084172433b820e089410f42f58dc61bbc0a442e582fa0312169d13f04eb09d448784c5107909d613a883308ae20c213ac45b08c223ba122c93911f2118441d421f817206ec083809d06ce0d5c10f86eb02fa113c0fdc2fb03f5087e17d817f094207ee1f2858b1f35041e05c809d05f61d0c14d81070376046435482d307721b940c2821f1fca07ec13a8244820f0a6c08381490db60b4e04e80a90172221c17e82fb05a6100416d845711e20c0446e42db85f644fc048914285a70d9c1af85b908f1041e05c88870e86027435986b1020e087a163c5390b8614ba161c6e703121ba20fdc7310fd102fe53b8a7a817302fc1b480b906ae07ec2ab809d06be0b0c1dd82c0858707ec15f809d017202fc0fd836906ae155c25182c185f63fa215fc189011907ee0fd82bf067618ba15fc0bf01720a6e1a6809c83f702fc05c809d03f60d7c05c8357077609ee04e824385f62bd457e423985fe0bf438841fb8c5e0d32083c189015102fe05f8443017218fc12a835706be117408383bb0d8a1264351410795fa110a060c2ff05f613cc28384fb03f6216205fc0b9020e062445d80b90182041c0c48929146a02fc492422b85fa4432114c4a31a1e0c9468441fb9cb2246a083c0b9125202e448180b9144a052437882ef01722494060826f12861f0437b8a2502921bc4083809d066602e40c187f31f2605c441b410781720d7c1ab83bb1a1d030605c88910172041c12380c10da60bbc13e85ff06be0d5c1dd809d001e005c17d82390342060c27b40c1820e030405c8890818302e406082470c1e17cc34882ff05f6368c2e1816d917613a44394107817224a2060c5ff06d20d5c17f855d16ea132c0d085368173183c04e808701721b440c18149048e03041fa8443123e1fdc49884fb020e22540b685f3114e18c40c4817102fa242c41d882301a6040414987230e8a12248f441078da2060c123808708861fdc17f82fd0bc23e243dc872d020e24cc2fe83c311d5041e11486d1048e2e1c710885c818302e43688247030602741b483570182157c3fb8931122e0b4c18087b911d61cb408388950f3605f4411410786ae003c82b81cc818302e40c18087013a079c31785d90bf61d0c1f880c106021cc43928f8904f602b472940c18456221205cc087013a02e4367808d1f06079c31784431b5e07ec3a1821f0e3e027418087251762061439840b986b6027404380c108aa02e414d8107111602fe05f8f5a820f030404e835b0172041c14d827506ce0d5c043845502921b0c227851705ea0bec16387b70f721f043cc87910f160afc4018433124e10dc2488657048621841988325074a16cc31a86371cee135c39e8d4e857f027404380c108aa0d6c05c829b04ea02fc163429b810e11544498269058628cc17288390582389443b410786b602e428b809d010e030422a829b112609a415f88a5020e0b94161c74b0e5e1c4a083c2db0c960304161810710710afe15f863920d2195214dc35b0172145c04e80870182115413a861d05360d6c05c8517013a021c06084550c1e0bfc17e87b90f861cb43c8879f07e617f449985d70c62195c214871307d621fc05d82bf0aca1f8a1f9c7b90f221efc3ca80c106b602e428b809d010e11541f880bf0bd6223214dc35b0172145c04e8087018211540a486c305fe0bf414d830107e6180c054873f13ea24cc21782c708be13fa1f9c0c106b602e414d809d010e11541f987cd0e5e1eec2b38f851eb615822b3c88b112609d416343f3813a021c060845506b602e414d83f507e616b22b0c1770fe90fce21783d5120e222c47f84fb0acd0a6e28b809d010e1154474888504ea187405fc7b90e5a1c4a05cc35b013a021c0608455017202fc1f980a90ad623a413a85db0c3a1ee43e187910f3e158427f864b053515ae04e873f0bbe09d430e87b90f861e443cf85611b6613fc318829b854e0a6c51981fa8ac318e432a44ff913a0c0445043f385fa180427f40bf81720d6c04e8087018211540a486c306ce0d5c2278561120e20841f988a50e7e245421982bf11d2178c83e80bf0f9e1fd43cf85658aca0b922b0c36706ae027404380c108aa0524361844f01720d6c13a85db07e2186c3e087c30f161e7c2cb85610c0215ac2944561810e183c17f82fd1266175c31885608ad70274007802105f6031c8d0856b19521fac05588de8b2f09d41b38357089e027405f8a3302d607ea2b5c4331a860c942484529901e0c0440b40b986b6027404380c108aa0524361860f06ce0d5c1fa85f30c621a4c32580b9089e158429440bf817e25fa2b0c5610e9a227a2b0c5db04ea0b1c3dc87910cae10cc3a688048a53241c41088a508660afc29487f50aca0b943a487910b5914a648e82fd05f6364c47b830d1a96) (ReplayFast.packedGroup 6 0x1b6c5458149042a08b40b98222845b08b445f888111321f942ef829320de0f0a116c93f045a1acc44b8bb10ff108b644988a50bda08b48378292844720e441586b3107908365dd88a3112222ec47385ed04d208b43958741052605cc41b41cd839a003c0108223041a021c0c280c50d3e0a745dd8ac502e62bba14ec0871039083602f82fb0686062405f8181041a0524521827b0446073402f836706ae003c00e835f0042018c03280c5053a01c415990c11d6e2b2c2a5429d8042003c02f8063018a062405f8181041a052413d867d0539085647688e90d6622b2106c1cd00be0da417f800f05fa0d7c01086db041a3f0c74a866d0bf219ac066821503f9083602f82ff001e0bf401082fb041a098c74a866d0bf219ac06683430db6073410ac08b1089083636d86a90302062405f805f05fe0bf417d84f102e6126c250840106862d1c15b8065010a17dc74a825f041a085215bc2fb06820d0c0328530844707341ab800f00e2088a14ecbbb1955088e111829f053a097c10e8c1c839b0d9c01089ca830318342f78e94817f02fc0c480bf0d8a18fc3078239056e06045ce82d2830305fc05fc71d056e0d3c0a48181017e0d5c00786e3055e07321a7c60f03020bfc17e833b960a19b215bc1811a2902fe0c080bf0c1e18fc11c805f06ce0d5c043852b0d8618bc86082b706761a04225813717a90cee15b8f830c1e18fc11c805f017e14ac36181492182021c29384f306460bfc17e8667067633a41b3801706be0bec246848b19fa33848938fc71ece313a19dc88b10a6388448342b78c1e18fc11c805f017e14ac36190c10646194415b817f090a05243438357001e01c45ce8bd9075e1dc43c286bf05c60b4e8e582b2856f1b0c0c0800f0d0211148df8c1c8303017c17d818100ca0d0a0c0c181027618ba11bc05f03fb0bec1a141fb85f602ba0c0c05f05f602bc010860f0c7e08e400780cb017e055c02f83230ca20da41ab82ff003a0d7c0c083bf043a3aac0a481e79a1e321466783d51dc612341a7418188ba2b4a05fc7cb00bf079c04e82fb1f36041c0078017017e019c145808b0bde183402f8e950c8a02741b380210c5618b46fc86610cbe06040f08f031bd204448298528817f041c04e836705fa0d7c17d854702d603d40fd405f820e02741b382fd06be0bec12c80bf010a017c2a3816b03f711fc20282d280bf021c12b825506d2003c00b835f00ce046c2c1820d00be21ca0f3c1070e3a05e20c0c10702f217bc04e800f002e0bec0be817702fe06040a481fb1ca2194c0338abb017e079a0fdc18102ee05e404e800f002e0bec27b8107013a0a2c7248abf069906060bf816702f2041c04e836706be0bec360847f0b720b4a0bcc107013a003c00b823702f205dc033846f03020b020bcc09d05f62e140bc81fb011a08dc083836706ae003c00b81fd00ce078482d899b0766162a0fec10703f605e42fa82ff05fa08dc04e836706be0bec07b816b030a41444ed847b227e09d449982b882f307ec04682370116041c04e836705fe0bf41af802105f605e407b816b030a2e148288b9f021a188c23d913f04ea24cc15b8eb703f905e604e82fb170a003c00b823700ce041c01080c5173e05e404e82fb0a4614a45dd833a83f7041c04e836706ae003c01082fb0312060c0be844f07e21b8417781fb018a3e6c0be8107031223cc1b3802102e204341ab844f013a215c04584e71d6e14a20fdc2ef02fa060c0838287013a003c01085f5047607ec06343f186ce00840be8171021a06240c18107048e06ec41d8ef71216208c1b38357089e041c17f800f05fa0084062889511e60fc447589331902229a1f8c107013a17bc2f8811887d70fac192833316f50fae3128d3886b7214c4278459105108a62f387130df219520fec811102a11643fd410786b607f40f181070452153c17f85f70996168428f86db01720274007801705f6019c0b585b90ef60b4a1adc1fd03c6041c114854f05fe17dc26585a1046f08dc04e433ba28e329a114c229030608a40f180b9030a1baa114c1fd03c6041c05c809d001e005c17d82290dd60ee45c28f9b0a3e019a114c1fd03c602e404e836706be0bec37285b908f208a416dc17104e908a689f8d450b420c9c6c041fd83fa078c05c809d06ce0d7c11482f50b720b6a114c2fb0451099656f8ae1077d085610a8925125a23d441b899d0eed085642688ad042a21a20fec1e301720b0c05c81e305de0bd408385f705fe19c426584cf094607f210fc2ff05fa0964132866c83fb0274007801705f6061469f8f9a83c702e40a481e31486062417241e3820e02e40dd85f702920d5c17f854f0de6132c28f81e303fa1a0410f87a506763c440078017239243aa19dc2b1218107f60f18107017206ec2fb82ff0a9e132c28f81fd013a003c00b82fb030a13da13dc82710421acc40441fd83c6041c05c81bb0bee153c37991a5224607f413d41e3820e02e40dd85f705fe153c265851f0de605241dc87a5043e09ec129825f03c60bca10fc68103c70ab48604107843e024410f810701720d5c1af833b03c60eec220849d0375078e19d821f0172008c00783b906b605240dd87a507d609ec308825304be098c29a82f303c60ab40d7427b817205243d281bb013a0d9c1af827b05b711e40b8827505b50fae04e83a585f6))))) (q (q (q (ReplayFast.packedGroup 6 0xbec1a180530b6d032e065805f00aa02340b281790a421bc44008d148197008402f817900aa02340b285210de206d400780cb090a1ba429283230bca12d417e82fb02ae07f4687845d1caa1a4c348874f07521db43a98307005a32120fec05f02ca05e402a808d0a42200437841bb9e5a1daa0b2c00f002e0bec0b2809d020e2e342f88de11bce019a0b2c0ef06d20d9c1ab801d0293024481340ef80be0bec1a08178817f176c2a6405580be062402a836706ae003c01080bf02fa113c43e83e4818b017c1ab835f077605e205fc36706ae415c227860a80ab0624077816500aa13cc062805f144a05f40f18149017e23ac47485db0c321ee43c8907d113a0a843ee40bf82ca017c1b383570892060c05f817d03c632a440e80ab0fe505260be8183017e03bc02f8165144a05241b3835708920b8c1778c971776384205fc00f004202fa075c8eb126220ec3fb882301a603aa0dac3b503f503be062805f0d9a091c4758e29057e060c0be912d01de06ea0b2c055018a017c368824702ca194c29381b482cb091c02f836906ae041c29585110a3a157c2d1857702c9079e0de858683c7078c47588230862242a0f1d1a114fa203a02ac05f06ce0d5c00780210312060c0be8449018e0154177824711d606ee3fb8823121602ac33c405582fa0d9c0108171021a003c0c180c700be0d5c0c48449018a015408381e31d6e1d1c0a486d1103901560be8367004205c40868da9001e060c06381890d9a276c02a81ba83c70bec047808b068906ee1b38021021a0d5c22488eb1046229c485883b19022252062c189018906c689a8caa82cb2174108887a81db0ed40fe40c580be06ec1ab835f018a041c0bc86e10775031607681fb01da017c1b383570892003c01082fb02fa031c1a181bb05c60d9c010808b05de05f40b8810d1d6e1ab41fb80c51d3103be00780211cfd03b602f836706ae112419181bb06ce003c010808f03060bbc0be8171018e043475b86ad0ff62034062c827091e208a05fc17d018d01c617f859880bf01c402f80b9811e3072056c023001e06b45ea407180be01c41da83b9020e02e4143828b015902e602f8071076a0b3408340ad9176085c42c407180e218fc0568717030102b6056814900e218fc307823900be02e41db86e305aa2dac05f862f08860874748818302e2082c07640bf86ce0bf41af82fb04b205c4202847a815b19c4132407180e2197433480ad0302092c3168071015a017c1ab835f0b3e0eec1b48521097902b602f835f00e2167c338866f06ce0bd42dc8479015a0efc16d8b0a815b2d1c02f800f0306023c0be822314ea2b24356407180be052403881e3076e0b92038c14900be008c007835f05f61834038809d1ede3dc40438e49043a3e7c666832719ed01c61db80c480bf19441b383570046003c00e835f00420bec02f8323017e01c40b280ad02921e9455d86d91c92149c32981b1010e0d1470b81ad00c6032c2d5854b043a079a056c16500e202b489880ef02760efa077cd1502ca01c4056913105fe0bf4338833a815b017c17f8023001e0bf404381cd01de02b40d5867115b619b2077c5f701dd02b603880bf06ce0d7c2dc84790476059c056416582fa02b2062cf99157502b602f82fb231a01c402f800f05fa00840568a610bf207ec0b2860d07d2031411c865f1ded0596056807114c208dc02f85f9017e08340b281490cbe2a9474a416582ca1e92106c2fd14e60fa20b2ca6103f617e41b4800f05fa0d7c01086a905ca021c0b28e270b4e14442c683e9136203120b2c36906ae0bfc00e835f1d5619ec057c25304be0bca056c05f05f602bc03880bf015a017c1b3835f00420bec1a1858b168e16e4042847916de237c40a87eb042a02ac0868ca719423cec61e40ad80be08340e680ad0b922f6a056c20d0dba01c402f861521d6018c0c59123039a021c1b382ff0046003c17e835f004202b410f866d04be3a140b281110552069c56b40ad80e202fc1b3802100be083430a85050222073400782fb168e031c75b80ad0685083603880bf06ce0d7c111820d0cba19c4334822505ea05c423f822d077e184c11dc2751a2108b60078a751d6e0a72112c00f0302117453a8b39158e2bfc75b83d5101d088e1b3802101ba0444086864502e2060417a420d80be02fc03890eb041a08562c59052841b018c03280ad80a61f7c3ff8277102a209c5a385b9101e204422b80d51506384c3d44071815a452c038410182fe031a038c05f017e02b40bf820d020200840fd800f044a031c71e835700e217ec1b38a430292085411d82530472191432f811110890856056802102fe017c0fd800f044a031c71e80bf041a040452181490bf6088419182ff05fa19c43368611056e12042654101804207ec0078225018e38f42fd836700461b6c54580ef029209ec10a81cd035608fc154811102e6088c11686b30fea0404452422d91521fe4080c101015631f2106c0ad004205fc02f81fb001e08940638e3d06ae01c440487e5115a02ac5de41cd8a562b52077c2ff0e5103ae0558f80815b05fc02f81fb001e008417d8189018a073434f880f100620243ef85ed04d20f0c05687330dee07f402980eb01de1fec7978810839b008400780c50d3e073432286310312083402f8021001e031434f8bbb039a19143188189017e) (q (ReplayFast.packedGroup 6 0x10bc6944055938a23d2011c01d00aa01d4469824315d6008c17e809d07d2029402f80550852007404086a9001e005c74a86310cbe02b449488f50176019c42c87b11122179c05440bb9252014c00e80810d52139c0308925017e1fca054c26b0cae1be4835402391a6015404e801d15d22bac74a80ad00be020432f807505f6346c691832b03ca005c17e80a90046003c47a830d1236046c03387b1035a3352056c01d01020bf41af82fb0802101407186931d1902a600e8081058e1a44161409d80aa01d400e808106d217f477382c111a5023600e82fb1445017e02a807505f6017c1034075803a02041ab835f2135017e02a801d01020d7c17d8e9f1446234a02ac35706d22d1c1158557004334bc00ec021003a01d4032805f00aa023406284a302f101d6065805f0042015404682fd00ea02740838179018a0e9424e8623023101d6076801d0042017c02a808d018a1bc4191852d015900760b280a9004202ec062833f00be015404680ef0c461bb40a4835706d2032c2ab85e506ce0bec6a48b0f171e3a5400e803d0d261a442248d831b1635f41c2840d00ea0224638407585f6352403a8efd0e0d059602a805f0042023405d86ed029202a4077862306ae0da406585570bca0d9c17d9123160a3a54349801d089235246be8d8318e2359c243908a803b017c02a808d015203bc31182fd004202ec1ab83690196155c2f28367003a0d7c0f140bb82da02ec0b2416d8042032c0b281b50535059602f835706d2032c0108557001e005c17d8165013a019c7f1416585f60d5c1b480cb00be00842ab8d49090a05241da91231ace422c63841498152017c02a808d01de188c1ab8369019600842ab85e506ce0bf400e835f05f605140a4816502da10040e6821706b6213458981e387c60fa48238d14839b07340b6816500be01541ab8369019600842ab88b308b2360a0e6c2fd05f605b4200802111e905b602a805f004202340b286ed028a02a407786230bca0d9c17e835f05f611ec349840504b23a520b2c05f00aa023407786cb02920514054862306ae0da406580210aae0d9c17e835f02ca0fbc2418d8308c223b425083e282cb1214054805f00aa0234077862305fa0bec0b68497093a1004303414980be015404680cb05fa0bec0a48165090a05b424b83b50802027418088f082db0bec1ab83690196017c01085571a920b048918d6718e2467c7c5416582920f3c02f836706ae112402a8021011a1bb405480ef0c460da406585570bca0bf417d8d7d161e3a54349840111f210bc4774149828a017c1ab8369019600842ab836706be0fbc0a4847b1b061164481414982920fbc0a2805f00aa0234077835706d2032c010855706ce0d7c36584831b061184122843502fe209a0a4c3cf029205fc02f835706d2032c010855706ce11246be4149879e017c1ab8369019600842ab836708a235f205dc0a900be015404680ef0c460d9c1ab82fd07c60fa405d844f036a12740bc411987c60d32077c2fb05fe008402f8055011a1ba405480cb0a62368c0b640eba24631c205ec37d1f163d1c18840a9815202b6077801d06d20d9c1ab8149013902a601080cb001e005c1918107074a019c826834c804302b405e805f00aa023401086df01960d9c1ab82ff05f6144c075844902ca027405481cd03c6351c07580cb00be059404e811900aa023401086df01520bec05e836706ae112417f8513039a35ec2178219061a16e446e41e38196017c04e811902f20bec19a83270c2e10bc0488b78839b032c4718301122105961db81cc81d702f46fb8020815b02b405ec02100be015404685a10a4e05e2056c05f00aa023401080cb0046003c077859f20ba06b467c402185f6041c1db8341020e0edc02f8055011a0bf417d80ad02ca02f43678401020e06d402f8055011a1aa40bf84a102e603ac0f1805f00aa023435480eb0042203c40887d90ff5008608382fb06860d9c010810d011608520f1c8c7126a23b44138b030ff102f602f8055011a165408383b702ca02b42cd805f06ce0d5c22482fb2246041c1918d7d18e235246c58d671b06010405e416580be01540468107076e166c891832306ce0d7c17d816518e235240f18d6682cb05fc056805f00aa023408383b70b3605920f1c30f0ed63f1a0b2c36700be0d5c228810700aa023417d849b03c60d0c0458c2682030eac7a78fa0815b041c1db81fb039a003c17e802105f60d0c08083e30c160f9478580cb011604c40564101820e017c02a808d020212843754101876e017c02a808d039a0d9c1ab82fd0d9e113c09983e90c02032c09c81370159032e0b280cb0a36147408340cb82ca017c02a808d05fa0d7c06585fd04560fa40fe80a50202148474f81788203017c4948055011a1aa417d81070de2040449281b5111e0d0c2ed87f311ea014c2a641fd82ca017c02a808d0dda1ba424e852102f1032e0b280cb0202017c02a808d0a42128c062410180be01540468107076a1bc2065c05f00aa02340b281790a421ba406582ff05fa17fc49986f1020205fc15c410180be0154046816502f2148437480cb0bca17cc34982fb0d221d3c37881b5090a0c8c25a800f0042343c1d4876d0ea60c1c01681011929055e0bf82bc81970bfc02f8055011a05940bc85210dd20bf406589330bb21bc40da888f0d52) (ReplayFast.packedGroup 6 0x25417c804120621c1c38d8f45020a07c40718b62836f04640418c428297052c3e280b1025e020c61d414b829606dc0978cab1e2604d40418c38836f02c4097804102c2326464e901f1935052e058812f190d000e0018f6481af150411b839d0abe05bc1588677083a367c0d740cb9e7a36fc2298ff5059206e406b814b0b6a1c82058c0b104ea032c89180c118e9032e13480b104ea06dc04180cb188a375c0838cc7203e3322065c02b006e025406541b7825e32c46eb8083195e06dc80f8cb284eb04bc05882750106022c59a8b4f012a001213ac08b168902c605f80b0831f030462040b184d204bc1be818f0162256464140b1882209d40168ee307aa025408b87510eae34546dc870f1bb604d408280b1203610f213ac12f01162d220c7c12f1e2604d4045837d12b22cf2002c02d020e01041be82f91dae1c1c3848dbd0ea600143af876b1f960c1c0c78453219e0f5a139c325065a022c5b6426f810631c2060cdd700563f3476b8faf060e1c246de85e90e021d7c3b580c11f7d074e015803d06fa1ce43818fa1213e1dac3b781d30bd21d6c3808fa307b63f3a097c13d025d09a60418119189909967e68ee284871d44771412f848604bc0458fb8825f09a41328119025e020c630426984ca0464134426b80ca26f2134c083189104be0978f1284cb022c132826904d6375c5cb426b848609a41328d8e84d309a4132826b1bae448c59b423184623a2a135c7c504d3099412180bf173109960a48243025e020c78982651bae2cba132c08318dd090e0458f2b04ca090c135826f04d202fc775876b1f163d942468b8b00962e4a134c26904dd09c670d80c884df09ac6be80bf171d09ae097803520fe34ba134c243203e33ca132c2650483020c120426584ca3f1c04182650486158c134858f06fa0e8c1858343042a2cca134c4f3018a2cda132c0830486318480f8c48848f0d641aa869d02be120a11bc39d046d091620f816e8487090c0458a7f171d090e12180831b160cb45568c70848704bc789808319f60cb45568c4c818b031455c4241864a0cb4598423f8422275a11ec32517e108ee1928d28847300ac81d4237883e15240b741b7820e30fa062c02b065a0df438181b7018908b658c822b8a7a3d120b6c3a10a82163c7e1816c844b01ac0ed40ad9a5e31740568d2c8447150477240bb805602ec38140ad8a82163c05683a11f85087e1bc867b028238ca10ec0e50905086629f8352842b1dbc380803d00563bec3b6876b0ea61d6c1838533062108361ce81c504170e747e182079baa05ba021c307060a17a41e884a8801f003c02141fd801e0e7a070c00f01c1039600780e480bb003c02e40b3801e02ca0fdc00f1bb107e60078dcc83cb003c23541e3801e08f20edc00f1ed9074600784be839b003c78f41c5801e19020dac00f1ba50636007856e8303003c1f64179801e36920b7c00f06e10096007802482db003c2c783771bb218ec7ae4165895e1632083c383020d05860ff8f7682933f1c08dceeb0ed5000e001876a82330df47ee8ed6809715042c8804a820f1f4c7a690d081df0f2c2b640ad801e15041bd8dd90b1e0e840348f6d015a18ec26c8e651dce03b68cd856881c700a400240db82c23c7205fc02b017d032e01e837d065a0be439c8703213e1db40e784b50319031684f8fa10bd21352060c1d1201102fe1be8fc713520df41968fc70e06427c7d08ab90ed61dbc2f483d5094e1d6c38084b91f4612dc3cb80d504ee458a05dc37d065a3f1c84f8fa115721dac3b785e9094e06dc3ad87010972135486d84b70f1e035430f40ad801e15041d0806b06ee473c77740a99e3602043b940a58cba3ba204ec193035d023629e81f90f463ac2040c1c10a1a383a03acc5b16cd01c61e383c91e1e28da02fc3312231015600781c503960092011c50b1c1d0086139898d0f5500767d88e0f1365005e8e386f0801f003c00e808106d20d5c0108023002e0082011c6150ab9005e00e81da801f0074040800f002e167c6974017801e0074040802300ea005c37086df01b5005e00782ff05f6015428981cf002e13cc28a805f0a9e01c202fc055001e073c00b84f305fe0bec28985150046235403a88db02de007404086a911ae017c319888304de023437282c5115502360118055039e003c46b807511b605bc12088cc80eb008c007801d01021b4436486cf04e1017e00e80810bfe06848d54055802e015403a801709e6003c00e80810d520bec42588d509a609e428188d1119e1c2c27e903d10ce236c2b18591059601c446b83e11f0d0156007801d01021b8410c86df01b6008e03a8017801e0074697801d0102166c696400f80be007404084a3014a0074011809d05f6346c469800f002e0234033811b00a902960c2805e8047017c0c2809d00be234c011801d01021aa4473892511ea1fcc06085df0baa0ef43dc8e4107ba02ac0bf881c813b0bec00e805f01020bf424d840080bf017c1ab835f0776234c121801d01020d9c691809d03021b0432f85b908f234a46958487120502761ab835f07760074469807505f63f9401180810d520bf449288e71206177c2ea87b70f723804720809d11ea101480080d11c561fca04ec01d077a41ec1ec88370862059c40e4075803a0bec7db84f480bf008c1b383570892007447389031252))) (q (q (ReplayFast.packedGroup 6 0xcdc0158125090e33d2092d0cb07aa321201ac04d17b601a41bd8f0f07320b1c2a08035024a065a185c30500560c2c7b2876d0e321d4c0c7430b8e323142182cc87189200a438c430180561c6211bc37b0a8201a41ce816f083a163c7e1823685ff0e642a0858f09ba460a0e3c06906f63c3c1cc85411df2163c0e3419580d20dec7878423084a0e642a0858f09ba3f0c8c18e55032a399214cc7dd103e0a620cac669032a3bca11ec06906f63c3c21184252032163c72a8f5c824b049411e42fd82be1a7423e42fb8d76345a028c05104310b3616689a6838f137417281c704310bd62b9907685cb0e6426e85690642192423a423da03201341cc82e508461094210823d006a3c2c4d28f3122d90b968118ef2832b0e6427184b3032a0862171c08317b50b6e1708f7285a73bcc78742cd93821abc4e1427b84f63efa112c37f07062d741128b2e859711dc190424b87de118a0e2c147090e3bfa0cbc24b0abe07140cb42c99f6e2e1468f42c781162f6a0cbc197084e0f1c53242c59a86319465f8ca11b6e3512161ca6504cd0b06707858484a3094420142bf808234d215bc541025e16443388315057a0ad434890ba81c3038413342a99d5e027c0124077824601da14ec2ef094908362c886711d2d02ce0e28e1a808302cc1068f13203e04dc02042719d7e09c211bc2371caa3b3a14dc08b18190a4e1e780ac84f71c141c64279898e03ec00f8f1a84ef057c3d9420b846e082a13ac489182902a625780a8808300146b080051aca010410640b3800a33a2020c0b3000a348c7e0804107120014687865920621c1c3a98ee3194d09ce25784ed03a63c6c0709180849742e4125426f842e28648aa8a1a832f109c0cb83cb004909a62c381bd0431092e25884270b82133211ec09b0132109a118c6c51ee508668c28586816b05244ea40b381660864047800518d102ce10c8ba88093064c01c806b00921e240d680b3016a02dc118421981060862113d14916ad088e012821f8796028a10cc089041908561ea8bbc841b001460641f18496095c0f48d54837307ec0fe8a3a829700ac3ac83068293096c7078e44827f0f5437f411b982604bc60a4107813e073207dc23302623eea05ec0bd1da9032e0988f1b046603dc88540c5930e258205ec1b9217902ee33d8558815b0ddc81b40a7803601e40d340958cf604fc11982bb057a0b3c14f403d8d361f1a002c0ad029202ec0028107007a029c05e83770a8211742b18095000a13cc26084c70b1e155c331867523a203145d240bf86ee1644111404b87be04cc747403d807a00140538c17183a2fc4192811b000a0df437a8f651842012c60c40439f9219a4106403d817a13cc00280a70ac60df417c8c1717522a7c5f88aa3010a0c94591803d0dea3d947c58c191842010c3de875d210502f60028c1b17522fc40428dd7164502ee00291151751016605f8bae807b00ac01e832d06fa0be43b6876f0ea6052c02187011f5e0c1c05e805907a60f4407d40a78196029c89180ba817f021459440a78196029c05dc005017e08f411340a7800a307c10f84f3014e07c400280bb17e107c610c805307460c2c1a1832d000a0df43b887a717e208542cd81f0848b002c7fb404380561d4c0a58faf008610ac1a942418a8a091211dc5432205087e0538005183600147b18c1e843300147e38bf083e33084344853d21dd029e04280a683a701542d7414b881e0862096c4a1025904be2c8901082570b8432d41199b761c52083d123175d03fe7d690c481c7197437440cb800a307a05fc005175102b60028bf0814f00145914095800a2f6a03bc41b1d8900160458f2b011601dc1bc8005025609a478980950232106c1be83a30616020c0568209017e12840c283430b4e25044b489df014e02ac7d08aa8817f112c1e78fb518c102c658881730b9d025603b800502560254789811904dd02b603b8429025e30ec0e98b2c812b022c041811900ee00148b98095165e375c62e40958ac601dc05680c5166501de04a80b100ee07c408f8f131af9025611d8077811601dc120807703e2052c041811f1e26318405f8b3680ef07c401b812f06fa01dc1968325167e2dc47898b11023e038c5a540778f8a07c40a5811f1e2604bc03b80ff0082058404a8d2e80ef326c5a4810700ee032a0f8c27304d106de20684870efe40b20c7cc491dc630da065c265196902567718751232e36f43ad80ca80ef158c0624005836e01dc0588137011600140608d2f1bae2d7a002c0b100ee04dc789818f000a375c0148ea70dfa020c6de8ed71891001603b818f012a02c409b8f130116020c597800516a5063e058808b026e3c4c0978b3b1bae321a03bc0b1026e01dc060c037237d01de0418077031e02540458cdb03e2030462941f1800a2cda03bc08301160df417c81f100ee2cbc6248c550a7a43443b590d7017501de0f8818f012a02c402081f71dae0014384875f1fea337429e8dc500ee332c2428457043e33620f8c18f016204dc04580690ac607c459780c5189107c60ed809508ba33dc76b80051b7a2b3c66c876b1fae0e9c66f418f816204dc045812f03e23c4c0418b49031e326a0f8c083025e30dc045812f190e030459d41b98ce216a2058c0b10296020c08c8c5e829709a40a580b1036e34bc01b8b110116020c1be8c5901c7) (ReplayFast.packedGroup 6 0x193c72f8ea50bae021c0c1809302e236441d38f26820b03642c881e7066e009c1178551010e03341cc81050c1e15c449782b90522067c8e081e923da441c0908ac085230e6475290c2820b03642c884a50209043684a908e820b009c19b80d90b22079c70b85410732021c11781bd0442154472f80cd06f60d6419282b90522024c4cf810502a20432145ca09042e26ea137c973129625dc3418978847b0b648794221862226ac1378217141e1adc50e41e781b21544013800d03ce0a1415f81e8837b47042de81e91b5a06f42c641e7866e009c15e80d90aa23e3c1bd8326832b0dec15e82b5125e04841488141020b046c08283ab06fe30c2082c76d0e3630ac5e981051789050618880dd869a08f206cc0cd06b20d740138337073215047e1855901b20884117819d034a037415082ab10be3c5c0128197158205c408740dd804e0cdc2ac80d9034a06741178221096a0e642a08fc306f60d7406e8141030f1a4434b856d1e2e009404f83c9058505061bd855901b2385c25284b5133e0504093cb6f2399037606e905d0dd1037670b80dc81f3468c5e940d9866e156425a83990a820dec2be80d9073e47040f382bd056a0a2c06e892f02fe1bc206ec6e901b90366013833700160dec2be854101b20b9c17582ef01f224bc5b040f987323f0c8ea826701f205d40c3832a81f3267c1a58b6f144d036619b82bd02420ad406c8dab02fe1bb206cc33706f6036206eca150749036615e817f0ab212d45b78ddd239a0e92066c3370262009c19b835d06b2036411980cd05760af416780dd0aa242ac78d829f0b7a0a140c885c481bb0374066c337004e08cc33b85551e36007c06640dd8732150419b80270466434c2ac82bd09920e7c0ca40d9846600e41cc8099024e39f479a8e9b0696037406c8a5d01f10cde5f3808b0615017e02f8d25066e15dc1be43bd8aee44cc4ea43b98d62410a077c399008e0c3c0198eb9004a03bc787421f839a087c78740e3814207bc34880e2876f230468b402f88ba00ba1dac399008e0c3c01980671b3a066c07290f8875300cc1d842d380ca069a144c399008e0c3c0368eb905a5088e035804d044607ea0cac00b019b00e4066834b1f76092414481a7002a06520a0c14118290e9e1fe80e6874b30540c78140817f02fc8e681408017002c87a439fa3820a140f343799a2e34941bc91ad14a50b4e03682d28303011c1cc857103020c82059c5530166003202fc05f1a1d0e16004801b03550df64ff821313b90d6e1be8a0514060d6a1bec21306b61acc4f042f582e20bd46c843799a4a29520c7c18f1a660ccc5cd43719a1e017c4b443699342269c4df874d13810d9e4f691b313dd0d7e4a5897912ee25ec518872712a90d6e4f18213140d0d5e1cc83f9083a0c842b88482869f01341cc82f5205d0d36245848d184508a6444822912110cee5b783378622345a196c41f1de10c961cc8093009a0c92195cecb09490c9e1cc8093064b0bd476f42cb873215c416543119422283c52c86af14190c3e30990dc861b0e6480c81f281c7038c77486e8828f33046378d81028e263a185c0751a1d0c2685a907308ee4752182d1d5040a162212bc2571a1d0c0637886911dd10bfe6878d1306623412172c199004a0d742ad42e387320964879809285bb099c15fc34b0491079e2de81e703d109d61cc82590d3a071a12cc2e105ba16220f3cdad03cd095e68886f11a2e122c8e6423d981e09d460842399de6043202fc23900be0cc45b1423980be2da211bc17f144d089652b8a530d66282a0e8cd111a2e122c4ba41c78732160c1898482832f0d2c18d419590f236720c7c33706622dca0a0cc3117f630ac595802b215902fe05f848b090e30aa05fcc23091a30c202fc333066e341a013c027057e2f6c02f806906f63c3c20c8541214202fc32c81410cf6455c09fc13f053e04fc12682cf1c0a0af209fc2bb057209f4702405f97b6017c034837b1e1e04fc172804d038d04fe2c783990a821374722806906f63c3c2108423032a096412b8fea80bf0b1c0138b81004e2f6c05f865919d633dc64582e3189600ec02f40bf804e343a02fc13f19a500d686a8d26804f01042a0803500be009c2c790551999009e02f8bdb00d200d40ed82c70082150467b8b5519c60cdc1bf80bf1fda455c01384b5213e334205fc041199a017e5ed8069006a076c22e837b0a820e64787841700be163c17f8fc303a202fa02fcbdb006a1504850806903b60b1c67b81971fda455c01384b5031e0cdc041914900be0dfc84f8cb71d8e31220c7c225214a2d4a02fccd90472314201ac45d17b60dec1638041006a196402f8ce116aa3224014818f19ee3b3c11b84b519c60c24668418fa1c2339c32c8c89066e44643b687531dc6334202fcbdb006a438422e837b00d23c3c02f823705fd017e5ed80350cb20b1c67b82e300be2d6c5978b3b07062d4c198895880bf0b8c67b8bdb006a438432c82c71622009c02f9145189e46c466b405f866e063c18287550ede017c1d5838318ad063e19b8719031d049633b855e806b0104666845d17b60dec01a81f9032e04940e34197858e2d4467b82e3188e0c046654035858e2d445ed845d006a06560928195038d0496034837b1e1e013411e82e4806b333c5ed8cf7066e00d453f830a806b33dc22e80351996)) (q (ReplayFast.packedGroup 6 0xcdc0709029094a061c013833701c240a40048b6f0992055c314854f041a06840cd82b5125e0c4412488b112122434319822884933c3c32680ee841b153c013833701c240a40048b6f0992055c314820d03020c44814808b18410836458821710a1071e1cc8047061e09246dd8066830f009c19b80e1205200245b785410aba19940c3819b120203ba0c3c33701c240a45b782be82af377414740e1804e00240238033066e0d741ac85510aaa39e40c380e1099237942a0820d1bba0a3c0c481c70342055a0e3c399008e0c3c019817f030a05cc15e82b900ce071c0e6893304ea11b404f82c2851f077411782eb01fa0a3a070c009030e009c0708336832315b414b90f881c300cc0238e7906b20d741cc830f041a09dc1678ddd0d3615b41fc8a6508f636ec070815921f2099c175828e830f0cdc0c3829d004e13240c88337001218b42a083990aa2061c42f8033008e39e42aa835d05de2dbc0c182f500ca0ed217ac39307ca0bbc0be81e7148a25144ba80ab1959079e1f28a45130629544a2843523c106461de8187804e002401980471cf215542a8835906ba13241cc830f066e079c31682f5094a1ba481a81870d221a5c1f2801f032215b478c826685eb009c26481e7001218b42a885550de22dbc1ae804707320afc0bc893705af019418d41e78aaa009c19b822f057a05fc01383370aaa08bc15e82b5049a15440f386ed0c9642ea15fca0b042e26f20f3c02700120cdc2aa822f03ba15441bd8b6f1bba47341478063182a289c0cbcd89066234c2004c027066e37942a0800905ae065c2ad855f010e19dc33281e7061a0fe420e8a651d6a07a41c241e78a82009c2af86650cee156c0438de504a6175c20e82be832f009c19b82d7032e0bf40f34197832e079e1cc80271bca0cdc16b837b0afa002417a81e7062e0d3c04943178a823f0c2ac86771e85079e1fc8a6503d242ac0f34197804e0cdc11781971d0205fc17a419785ae009c19b822f1f1e094c1bd857d001237941cc85590cee19942eb83f9032d0b5e0048027066e0b5c1c8857d074d0b5e17a8009073215041bd85510aaa15f47e1831710be0ef416b8326877b0bac19b4317873215042a88fc306f615f42aa835905ea002418b82d705ba0c9e78b819685bb096434e848285af0e642a08fc3004e11b41fc82dd0b1215b416b832c862f0cdc2aa8027045e0af415a855106b20d7426482f5001237941cc8541041a04840bd8169026237741a5828f07ca0c5c2418d9d1266004c1e64317873211b45608583062e05e217ac009004e0cdc6f2854105ea0c9c2ad855f010e19dc33282cb061b0c342eb42cb87320fe420e847b1d6a11e400882ca874f0ef404943919556009a193c337004e2aac17a80090a8215f41d38391061a009c1958277064d0ef680c81b88723009c1cc85411f860e421d3c02704a60e460dc8092865710744e742fd850a42fa17ac37b00120d6417a82fd01250c9e1cc8f1705ba11ec165847885bb0ffc16e43259c2e37bc00642fd9d9a15dc54442f5804e0cdc17a837b0afa002474383591bca0e642ac86770cca175c1fc8a6508f60bf40ac8267045e3e3c0cb40e1845e06740d280e085eb009c19b837b0afa0024743835907320b3c34e869b0ada0fe4532847b02b2099c1758337004e00241bd857d059e1a74743869b0ada0fe4532839906b211ec0ac8267045e3e9c2aa914c859f15441ac83990a8247546b185891d9a396a01ac02b005a2c5a004c027066e2aac0048027066e00d481483990a8215f4167855f0cca0ab45b5804f00190b3e01383370afa002401a90291bca0e642a084c9059e1994081854f055a2dac7e1839f034e160c2eb8015003601c40cb42cf806a00247ba812585ea024a027c2850379002619b80352052129401a8125004e0cdc2a080090ab6157c0438665009e0afa004c337004e2aac19b8035024a002481484b507490afe2a08eb503e307ec0d1c0690125049601383371bca150403681291e1e0c3421184250afa3bcc2b681248013009c19b8035205215040d1855b0abe021c33b8665019a0024787804f884e171c1e3834b1b3a001c7c7804f1d4a08bc8e08e0c8013002400d8deb035647047b941a3804e0cdc01a9029073215040d186650206153c0f88fc3059e15b478783c71faa0afa16cca4b148a27e48388944857f009c0818b110125088e85983048347009c19b82bf006a009c19b90291eea036478784c905b20ef417182210346066c2de822285c7385c31482b5049a193414f42d9804e2aac04942cf903222e215fc23302620af206cc00900360e4445e4035804e0cdc1cc854101b219942aa85530ce200d41568b6b001a475414281e8806b0cdc06c86710aa60dec2a0803505c63dca148c9eb0426283201ac0d9066e19c4252803483cf0d6472f843f0799033670b8e67001900d619b80d9073215042a9802706f603342be86710aaa0d6401a8e4f037a003415890a316de063e11280f912e900d606c8555004e0cdc1178f8f073215042a990bf0ce238246f2858316de089401a8a271b32065a01ac18f0069041621d834d01f1036601383370732150406c80870b2215440f3822f020a0c3415f857105aa2dac14891ed0b9a16f420142bf8a820364013833703ce0414150830d045e08d42a8808706f60d646f28399037a) (ReplayFast.packedGroup 6 0x175c00d804700660ddc0be81830312112c8af83c11c7a0b4c18d404b801200641bb804b014f05f4432404b8a8200241bb802708320e640378047061e031200cc39900de011c1878009023619d40138de50cc6175c072801b0032029c01980ab0a9e06bc0d5827f00964712055c06f0012046c01380a701ca19bc01988190032345c45c84450882061447287f11036031c0558c9482370024561800906ee15042af80e5014e009c264862700de00241bb8f75073201e4032903f0ae20eda03ccd17118215dc03c40e5804e01bc1cc8047061e00241bb85411bca3aac75a8419018b105c2b6855e814f0e640378047061e009c00483771bca15048ab867b20aa13246b791750732011c09c82bd08a208cc0d08dfd064215cc03cc079042e084c41f4079908e0844431406f80de009c004854100f20ddc6f283990ab6157c0438eab00d6068a03cc25f014d01be01384c900120ddc6f2806f04be09546b780c480df01e401384c90012379405380e500de35ba072c00906ee03160f89174814f0e642a08263203208147e9406f80de2a3a03cc027001215048249055024a009c0048139209219ec2038fe7057a08cc03c823d012501e609c867b06ee1d8c14f4071a1c60dec06b8f128013009c0048033066e029c871812f0732011c1878de5019601c41f28325051e03e403c83990d3a057c06285d707f2456a062c5410cca0a5c19640798066438c50f8399008e0c3c6dd826702b20ffc765831b00ca397a038c027066e0024053803321c60e64023830f1bca031403882e721f201e40d7811b003e04840a79039047219dc8644079808e00cc0cc807901ca0b5a08dc071018a009c00480330732011c18780a7066e032c50f90e305ce04bc5b784a521f20344045810d87ca36ec0be9053127625c4559895a80e30cdc053812f094a01c207cc2350cee180a038c0271bca0cdc0048399008e0c3c05380c501c2032c0978b6f00e1038601990e300da0484070823503323bcc0f1829502a6043a070c1210066438c0d782bd0566007c33b82950472053c87c4071818a009c00480330732011c04283370116029c09780e101f201c40cc811b004a2b04086831a823745841588812821b0c8c6c38d7f198a35ac0018c7280e3009c0048033014e0cdc0d7801b025e038406290e30732011c1878de500ca40fc6ce810d0cee19942eb80710aa6289c0cb8d6a821b0e6400480c500ca40fc0538337025e022c07085590ae60df408d8bfb066230ca070c0e1018a009c0538009021a01940cc804700660e642a0903f1b3a2b0401282e50ae237aa088c5411eba096418483cc821b00240138337014e287c0198399008e0c3c04280c501c204340d7801b03ba438c6f2854100ca40fc6ce81110cee19942eb83fd00e238342a9825905220df40a38501149904462ac8571062104361cc820505be01941128573207d03860628337014e04bc6f740c5804e002404283370116029c50f812f001a42ac72f84a516de03141738e3d05420aac10290c90222414c4a5821112a903160138009014e0cdc8558033025e2dbc25281ab0036003470b8235011637942a080e10ab6157c14481810562414c0628a311b11038601380a7066e397c85f80090066438c50f8399008e0c3c1ac80e102420432070c0a7066e04bc5b784a501c2154c15f40e181c20d640138009014e0cdc855803307ca04bc5b784a5001a385c11a8e5f0732011c18790e31bca15040ab892f05be04620abcb6f094a385c045822101f20a2c13782a706d2193c2eb83cd02ee011c03383131b1213e42818a5081c3009c00480a7066e0e640428a1f0a820814070855321661622070c009004e0cdc0538085143e08140978b6f094a003470b90ab217e022c070892f02330da4077c993047d0386023802700660e641878a1f21c6071c5b784a51cbe014c2a082210b1a03e4189835f02ce0462053c0270012132407083372052055c3148187014e0b9c077813b0732011c187854103060cac87c8eb502b2006476540ef8732011c18780330a8235540c1832b07263ad41f2818902e20064790894f08fd029e013808b1bca132401982890732011c1878041014e03bc01781d90732011c18780850a820cac75a801902d219942a7856d07f20b7408c8473060905a62a08399008e0c3c1958eb5003206847ba82bd056a05ec0b48ecb06ae0642077d0290a8235541958eb50032006c0d3877307ca3c842b68665065a1a6c15388c101f21ff410b8806814f009c6f284c900660e64023830f0a82029c0d081d901de021c2a782cb06560ad42b6827712662a5c1ff85c481df009c0198399008e0c3c6f284c90512022c053819b034240a42a0855d0cca03bc00c836d117209dc14f82b3182a0184032816708ba3b2c70640a78a82355419580a71d69061e013833701c240a4264800902ae18a40c384a5004e0e6404282e7041a153c814821f0342088c0c08735170d088e013902916de066c0d0839905ce021410681830a9e022c5b08de5099200cc1449029054609241d48909120a243440986ab01f1087e173802700660e640238085011637942648289205215040c1839316de05f40b8820d0a9e088c1508079043e0984102905312b9088e0198d55038e0e64023830f010a40cc00582bb023208144978faa841b1504111855c830f)))) (q (q (q (ReplayFast.packedGroup 6 0x3f6c1ae8541214e3f0c004814901461a442b6802301c60dec0208085180a046401786f10682050e019801d030a093c7d94119a066051a03cc027002a16442ac8fdb06ba15048538fc30012052405186910ada008c071807905da041e1a0803303063eca071c03303ba066c15490f880f3009c0118033002a16442a090a71f8615640048fdb01461a440a4837b06ba2b0c0208085016e0adc0ce822f1d5e00940f78003022a35c2001cc0317fa30045d380031795008e00480411a1200541778009002a16442ac8541004e429c0a4802303420ada011c0150b22008c01380410012156425a8ac30a8202ac1a28fdb01461a4485381491f860dec1ae84c300f200744d981a5039601542bf80e3020d008e00a80090b2215642a08fdb01461a44853814906f60d7403c8027045e15640d28541214e3f0c2b6800900fe161c01181cb00aa07bc083c29f05723b7c049407f812601ec0838f2680f300242c885590a82429c0a482b6805f276c141809b1d5e073200ac02f01160052037ce17068237bc6f18470802b00541bb8009004e01042a0855f0986132403f801500de009c1bb85410abe132426180a706c207cc6b7406f8a8200541bb855f00f2121469280270992130c1bb8009008204e4037844e80f315040208009002a0ddc013855f181613242618f750232050c0bf8341016e055c307892f1ade006415c818d034201e20abc541008200241bb80270abe302c26484c31eea23041ad857900de05ba0a1c8bd0622183c6b7818c823315041bb8ddd0abd0056017808b002903be07782cc818f09147dd4015805e021400a404598022ee408b8bca802b00542a090c90ab2009c017800900820114307892f0aee15c488180c702fa05c40c1810f023238ec06582c4823300cc75290fa818f031c68480cb01c3038416240c79a12003470b8c0b057205fc06e8118808b01040138009005e005460590bd143e458401980450312050c03281511c2e2dbc05b80c682a315040d78e5702c9050e2a08e5f1d4a074c3c3858c808b005402284a516de0c42022c325004d00560178085004e002400a892f0c1e00bc022817d05aa060c0a1814f868203120a3ce0f028d050e0d082bb1d2103160198fb300ce09f4751404580120d04013804100120054497802f0992050c0928019034201147ba8577094a0312022c027098600cc00480410aa20114033818516de47346054045808a26dc0a3c54106aa154410c41439c2e2be400c414180120d02025c3150b0a0e84102401580120d0409280270012377402080150342012c0c48b6f018e302a025cbe5057a05fc0258c0a802b01040048027024a2a640178ddd006600540a08189030609f47d982e71816343c688848b018d05060048ddd008204940a08c0a824b002402080b785922e1468c40158066069c00a8067030605dc15e80e4814715041aa8551062900be01780b706ee1504051855e816f462401340a3804e0024017804101261324261837700ff07ec037ca991add00be0048349005d017e601848b17f900be02f80270a8200bc18f809302e201bc03ec2d50c1e0e842ac857700fe3c741428ea480df017c0138541005e0c7c0b8809300de156403e8df5001a3a9413e865b05e501f60b880930742009c00480410a820bf40de8ea50236369a02fc07d125e183c0138541005e0c7c04983a100de00244e480410abe15642b88577024a017c0a191c10b7a09fc0f4819f0d463c7488385cd02e6059c0a880a3016e258c6a14143935e2faa02fc3a11f1e40bc02f4125856a08bc15c81671dbe3c748e08ea480fb1504017831f01260e840378009139201f409d812482831294025413b84fe06f2092c559004e0e842a0831f001201047528c0b009640bc08dc4ef135e301203ec07d00de0396252833a80fb1504017806f0012272415e81310abe05fc0ca406f804e00bc1924049804e150418f80930742183400485570b0647542c4835909da231403e82030092091408981431d6e0dc2017c027005e00dc588830a8097030c0638a0f208500be02585510082002425a80bf005e27241a2809303f601bc56c818901ba031e5168a2b0d5628a2037c009008201bc5f240bf9a8235445bf8d21065e355a037c5410012009c2618093009615440fd84c9008212d44e48a991de602fc0178345057205fc0378577018b2dbc1be40bf874224bc326829f04b6080c8be406f82fe05041d2404b8082002425a8027015600bc1a2854101260e840a483150d461734025839f003a01bc55840ab9a762df46a68d53065e347a037c345139212d40be818903060e4c76083a512c6079c6bc8d4a809700242a090a7062a24bc020802f13922f9425a82b902fe02fc69a402f8012009c25a8041005e00dc5888d0f1a163444681832f16c900be0178551004e132457c860d0012130c020809303f63bcc1718be4805f1504017837b0ab900be01384c915f2385c00480410a82429c18a892f00330ad45f24009804e002400c813b073213742b4863f0b1e15047228fc3098e379401781ed0d2a06a42988ef70bde3fec8da85d6805f163c1cc854109ba39142b48fc3098e3be46f28f7304623a0c36391250602077c0d483fd23d90066004858f2026009a004c04100de00bc1cc806f008e0c3c013800906ee37942a08019009619d43318eab1ade) (ReplayFast.packedGroup 6 0x242a081f301c1017601780030082002400a8011004e150476a80930066076402a805d0bf619fc2e5863f09da160a02ec02f0082002400a80110cca2a3425280931c12302c5b7822505b601840c540559daa15040d784af043100be02080270012005400886510006003470b802f006e298c72f8ea500d21e247898115011604dc1a289671a76354c0db8d4c805f01540018041001200bc68480270742010400480150022003470b8ea50a82455c85582b1010a0d1460289af129213bc77a804480ab009c00480410006024c1a080330356064c50f800d1c2e259c6a3402f80061504017837b0ab500be0018041001200bc0258085068a3ec4602404b800600240138093009300cc2a08ed50ab6397c752835d143e074c10c402f8082002400a8e630021000e0208009002a00440138541098613242a7855500060e74105806b005e0204134402f804e010400480150022040c2a0854f0aaa130c26480030416006c0d381f90276342400d867b0ee60ac4829881a80070024020804b0116000c5f24019818601ec11240038082002400a80110a9e155405180270096022c00c819b0a8219ec3328a99003a05241b28125005e017484a80fb000500be00a8a990ada07bc04d8002803b153c2a08f73003a0d9418a401d81c615b200cc00906820062001c045000500662a0800900820054008854f0092006403f80190a82009c0048041002a0044081854f0092012c2648d0d13120074127802f039100662a0800900820054008854f0092012c045801904b6055a00cc04100120054008854f0096022c01385410206012414786650cf63dcc18a8365180a2a6400e89b302863ecc054805502ee00640f7818e8097002402080150022153c2aa80a3009647040408f731c961612025c541004e002402080150022153c02485550146012c03e40a38a820e840fd80b5062901f61a2854f096a01f47b9807f84b6036203ec3451392024c7898ebd026e030c05f823700f71ad4500404b8a82009c0048041002a0044081854f00920d1425a867b162202ac00e825b1ee6268c18a40499c9e3864127824d1ee6012a00cc05f1815005622e8af0802300242a08015073a006400885910d2a217c18a8fc90f6a0c12008c541002201ec2af40118092021403d8049003200541ce85410116057c0f98011004e132426180330012150401e83410fdd00f61ce81d90102395c01e858d0d3a050203dc009068201ec0248027002a00642ac83591be20ddc03e839d0a8205c40c48e89218e09dc2b8869b1c76039c88180f90bad01f60198ea50fdd01ee1ae80270092006400a80090146183c34e869b0ada038c03cc183029d01262a080490abe012400489c9002a01ec0a34049804e006400a8359009201e40ae807d03123b32024c147004e005400480a30d36183c2b6839d00321544024869d06b20d246f8804100fe093c17580d9803a343203fc15d073a3c740c491531e4d01ee03581db0012009c02084b500fd01262a0839e803300541ce8009004e150400c85910d2a1bb4374831523aa160c249905d025e13b42df85cb068237846f3829908e2012200cc07b010a150400c855f004e046402080090032036403d811b0029050607385d682370c941bb83590a820e740f98d09231e03e408d87b3048e037c1ae803300b605fc74081990049046e1ce81f3231e07640ee8033040a099c073803d0236175a07cc0cb07ca03e208dc35906ba0e7488181930ae2087208cc141003204642a0855e8233009c004807b0032150418f80d900de00541ce803303e601041ae8a1f1cbe3a9408d81d300ce163434e8dba81b3156400cc00906820064042807a8033009c03d8009008204642a8808b1816057c06c8e510342230439a801881b304642a8802700f600240208c0b01b2057e0138015073a0024020854102de2a6419540d9806600448e480d882771504034837b041504660138015073a15047e18009062a1a6c2b6814900f6039c045811881cf07740ec90f9231e3abc6dd83fb013e039a08cc041001201ec0138015073a15047e183150d3615b419581491eea04641ae8e170276093c0abc01d180904ee0198eaf1f6607340c2816b079211ea03dc0090692057c0b2807b02ae00540ae91c1073a15048648f2502ce04ec13f85771e39059e2a0855f2192009c00480411f1e449c2bb8ecd02fe3a046844165802a057c0ab807b004e150418f8009008200347528e170236449a0afc07b0ab105660ae911e80f7009c00a815700d6076c00489c9008212d403d855100ff06e453c8ae315e62bdc57d802b091a39ca03dc0270992130c00a815700d6076c00489c9073a15047e1820b062a0524195837b0d3615b403f80810b0e06840ae806b00f605e41e481ef013611ec14f817f056a3adc4b4407f82ae150401384c300d60054264820b06f60e747e18009062a1a6c2b6832b029201040ae8159001215040a48fc3004e010403f822f17c901fe035807f1e3905660058e07053e0ad468441578a82051c18f8092828f051c2a88027002a0e742a0809300d205bc0f9832a828f3dd403cc37b012500be07b8fb28047096c16a82d10581005600a85910012009c2a085591fb6429c7e18149004601e4017835d01461a442b684c9010a0bc408c8eaf1c46026c0e6402f80f2009c00a85910ab2)) (q (ReplayFast.packedGroup 6 0x260c0228105148e00141b38c6b03fe35b200acaab0026000c2ac84c9002a09343148019142a16040bf8126802b2aac00980030d4a005450a80199816001460a40158ab2132431340139556429c0098a5d061e011c1a540138ab2132486f801306ee415409c8a5f06de3c1c2a2844f078a005417582e702ea381c78b829f039a0aea00ac2bd039a011c04940138ab2132426190a70006004c1b78f0700322be417582e71e2e00540c1818916de0bd200cc003002615642648f0706de130c8538b6f094a024c02382bf002b366c8db81788027156426484c3214e000c2ae835d00262be417582e71e2e2dbc252809303060bd46cd8179211a43e2009c55d06ba156426190a700062dbc2528093008e0afc6cd911302f100264d98d88800701040048003004e131c2c784c1002a00bc00880130d2a01ac2a0849b02ba1ed46b18042802700240208d09004e000c0388359098e13040048041002a163c01783a1062e404c00885411f860804042815d068600744b2852f03be004c34e857f01b5004e1d08f410906080c1fd91d88023004401780850006009c263812f06150046001858f0a8200bc1d0801110be009c004808500260bcc142828700f5004e0048041002a000c01384c7002200bc2c780850a820e8442f8fc302da080480f807120260bf4157835904ce40e40c18279227a2dbc02740118006009c0048041098e00f40178085001201046848049009600bc1d080030036009c0048041002a163c0b6901f098e19940088343227a129400c8c0a802319447b9892f025645940098ea51f1e425428c8a8d002201144b440118022011403e8bed07d63a4c3c08bb916422ff43aa8fa480ff131c00e407da1e2348203dc34312c901e608f80b080e3131c7674055898608ea025c0270006163c809402f808200240138003005e150426391571a1100be0208009004e000c263802f007b04bc684402f808200246848003004e131c01e81e10b1e012429884df0a720c8c0208009203e3d4c019801520263ab433290bf203a42ac1588f5d1daa397c1f290a30222414c025802f04ce1ecc242804f97da30045e584391771012e5b784a512e901260138003098e163c00e9012807b009c001901f012500be04f8f22803b3bdc6e381df0019006e2c7854101d9004669b80f11a39000e0208009002a004400186711a11000e0138003003605f4789401b8082002400a801100f6006c04280270082002400a8011003601ac00e802f00060e841368541068a301401e8553009207ec0fe809b0b7a4704054841d0101007600d80850012010400a8011003600740138003074201ac1368541068a301401e855303f62b640278049801a0ab4059403d873e3ec200ec54f0aaa028a00dc0030082002400a8011004e00741ce80930066006c01e81d900aa012c15681510c1e0122025d1051c761f1c70d8150809300cc33b8665055a0b9c04e8140807b006c01980490aa6012a00dc033073a150426184c90a9e0c540178fc30d36006c71782ad007a069a017c541098613242a785550415007602080091a1201040138009002a00440018093003a00bc0198171055a0b9c85982a5019606bc0a8801f06c2044c54c805d8312076487c80d116de043202ac2850a82015476a82ad10be0bca017c01d004e010400480150022000c00682ad1a11008e2e58e1a803b01040138009002a004400180930a9e008c54c802f050a007433282f2805f010400480150022153c00180231532009c03c8092804b060c0624003804a020c012808b004e009401b8003005e01a41ce854103e601c418540258082002400a801100f601740428009068204940208009002a00440138003005e017401980250aa6012c7048c0b0012010468480270066154c0fc8665019601fc03e801b20a606bc546880a80ff0e742a081f280fb154c2a080270082002400a80330096032c03081f9231e035c0c581e520a6257c4b586b312dd012e1ce8541001a06ac2fd81f30036064c1208206804b00241a08003024a009c004805d009607640198055005e009c0cc85410ab60d747ae839d1f8601040048033002a016c8c7802501be091c23d90f903c605fc04b905312d10176017839d0006010400480150022009c2a08345012601ac02e8c0500fa154c120816f083a01fc2de91c101360204054c6771a11026e129826303d102062eb910309ca13bc8c58f8f224d01fe1a289af1d4a13bc893407d804e010400480150022000c017805d073a15047e18fb10f2616f48e081c11cb2462c2e88f5d1f1e0e74893857f02b1017670b8e09001900be013805d1e2604dc013805d1e2604540208009002a0044017865100fe01f4045805c80fb3af401b8e09162247047b9807c80ff35046ab81b71aa101f61a289c91a4a01f202ec0410012017400a801100f719ec684405d80ba02140208009002a0044605802f1c1247047b984a5068a272406e807c80bb01040048d090082002400a801100f60ac402e8093181612940208009002a00440138553005e3824001854100ca01fc2ba80b716de01f203fc1d90066382402d80610316396c16d858d1bd6074c139810902dd01ee252802700ba024c0198003035e064c0208009002a00440178e090006302c03d857500ca02dc06183b900fb28a44ff86b3018501ee01380cb0082) (ReplayFast.packedGroup 6 0x2e00d803d001600647d4878d0142343c0919171015a28bc1f485fd22dd006e01182f70036002c00c8083179a104c01a403d8016006c00c8083181e2fbc20682f7006b0e2c04640239a46002e00c86a90006002c01186a52212390c718808502b636447ce83431f3628f451f86b91401008e005801b09161a2400c8a57006a02140114035891601341cd902f03ea4084012c39b009a122c1c586890ee21dac23287a70ece1344758832106a2092a005c6a90006002c1bb86470016006c00c8085004a020c58f402589161a2452b8053031205cc0c2817f1322251c4c280d3004a19ec18540258d121aa45368a151dee23644fd400b80321aa4001800b0d4a38c40ad8d91000a020c5f6400b8016006a011cf9b0686290200dc0030032020c60f40198032006c3548b01001233b200dc019003600d401181371e26009468740238d12343c35480031556008c2448cea806b00643548003160e0024677401b80321aa45ec8a9b00110066354845d0012006400d8035004a344201ac01b0d5211740048c5100061aa422e80090032006c6c28cd901160e0401a86f51ed20ccc5ca40358ed636f47688b5c804b04dc1bd867b0cb2415486f85590a8a113c03c813e8037006c344848b00321aa422e800900060094623802386f6008c3238a570312084c50b40258d120dfc24586a903fe008c1d6876b1b7a3b440458b5080470dec32c81350c8e295c4f981891c6a285c107821713a100760dd902c80371aa422e8009000633ea00cc6a908ba00245ed401386662c8a005c6a90916002a007c53d01fd002e34484a514ad00260058aab1a2e002c55580091e260dec00181371c8e05f475e8e43004618342f780131e09002e0058009001e19ec68b400f8016345c0048093000608240058019003a00cc3328ed5143e006c0f085311ea6003c80e85d109e1006e04980030412002c00d401d898e006e60a8b6f094a065c4f48a27042209aa00cc0130bde00740664013898e3772005c0930066002400583770cc619ec33a801b026603dc8af80350012002c049802503c2019400180131c860062012c00b003604cc049803301ee457c00486750cf6198c1bb8025006b02bc2b68f04804b002c00d80130266024c01980f722be002433d86630006390c01184411dda2a442b6401b8012002c33a867b0126000c721801300360784032806100b600643ba818902fa05c4057802506ee156c78280351eb100960018e43124643a433d81791582009200cc67b05fe006200dc00b0026002433a867b06ee024c001801b098e2594298833d0392156c2a184f08037002c00486750cf6198c1bb80930066000c721801b0eea06240be817103062ac40578e3d13ee01546b785d7089600d61e080259a4a292c4c78a57128a25d44fe846101aa18f4391401b8016004c00180091c86008c0c280090016004c049801b0006390c01184850cea19ec1bb80330392156c7528e5f0a7612b40338077138e0c8c5f182f71a1e0ebc3b58d1121b232f2011c22500461af435a8a6a8047089450b86b11425006e00580090cf6024c01984b5003612145f180230646461c5c2402397c6343c739802d1769006e004800b002619ec0018e431a4a0892009c00900fe19d4313400b812600240018013031205f40c1800b006a006c01181e100ca09c472185cb1b36343c012834d14a6293c27d8bea80472ac40018035006600f426391bd0a62031c01184f0807b2dbc5588003007a031c70d85cb09d6271c5f5403d80063b6c87e857a8037060c0be82330726006c17385bb019100d613682790069002e009818302e205f40c480090eea38f401e8e4700163a4412e83e716de100c16c400b9c7a002c0858d0f1d6e074201ec013001238f40b8817d03121dd400180930066390c17582e71d5a393c01e806516de010405e8f5d035e4104087805d037e0092020c4ab149e27e45298e4d004900f60018013031208245b789e9042226f201ac5ef0cfe371c3138ef703be131c6f48ff88027000c0048e430026002403f8e63001100be090810e804f00d47d04025947a29040c486b1144d00665008a3d0d662902009cb6f094a0892004d0130011003e19e804708d200cc0f0806712ca03f484b8d928013003c8c4800f06ee002400980af014e00561bb836b0832105c2b685568027004c0048d168027003c00983770006191c50a40138026377403780928027000c0098092801f003c0048014801f0024001800f06f63af43238018801f003c0048be5000a343a007c0090006003c1bd8f131d7a191c0be80198ab2082412b8e511a2e3494077401580060052007c0030012003c00acdf1221206241bc40139bba004c6f78e170066011c0d689ad0c4e39c419085c104a1004e1aa8362801f002400190a70ab2130c2648093008e003c6cd8e67064207ac072400f96de129415f4009802600245558a99000a2a72004c013155615642648003001e0ddc82a813914be191c1b78f0721120d0400482e70126038c01240098ab20d04001903d057a28540d08008801f004c5558093002a0b9c0c1802721f2006c00780188037025c07d400f802a0b9c55580130126009c87c8003041200cc2ac819b001e06842648af905ce000c884855902fa0aec14f85cd1d82062400d4027802a0bac555801301260b9c083401b8006))) (q (q (ReplayFast.packedGroup 6 0x306c0068091001f2fc419a8b22801b2ea40488bf1164607540159004801700046b0800b027a0012005c005026e03040008c4b0002022c4ca80010116089c00590050052322a005c00101162d5a004c0011ac10016606800180020e8c0044001800200140058d2f006e2c4403a400b80022fc2002ccd500030014000800c800b00040028b9080033fcc00080ea800b00045c780011ab203aa000c001000a003a000c00b000200440099049000a2d62009c001002204dc789800516a100460028b89002200740028b8a802300145c4801300022c4409a8e1d02aa001c55580830cb20e5c00283a300060f945a18b4d00222ccc1ea8117064607fc18e89531c6a412a009c00516cd00461c083ab0eda1d4c7718b4280030004005c0050015000600980050022005c8588b2707023da43b58dbd00322c540ff81611e1a000458c82931f4100667b480050022005c8588b2706ee0e0400d8b2b1fbe0ecc09683cf0832009c04a8b1a802f001458e4011800a2c94008801d164d0046009800505ee2c947b4876d07021d4c7718b171eaa08b2002c011002e00641d18003026e3c4c0028ce5026e3c4c002802b06660e040118fa1096a0f3c8e18ccc8033001401583330746000c17b8c0907023e841e78021015a3f7c8588019180500461d1800300660044018802f005a005c19981371e260eac3b58dbd22f23152008c02f002e11741d1800306ee01a41cb841502de150c1208137092a3c2425d8e85002100ce041802f8746000c60f802d8702008c25a8017066600ac7d083cf18b604e458440178746000c0168075005e005c588803719fe19641d18003006500be03a802d1ab200bc5d58b11006e313a019c33318aa0994648402d8106005c041802c805f0ccc7b483810eda00ac7d08075005a19641bd802f02520bdc1158c7e805f0ccc01583811f420f54646402d866600ac1c08fa11ed21db43a9807517b6007c09887ac802f0e8c00b401f977a0f5460b40198746302c02f8bcb0a7a3a7200bc003183d00565de8f55179d00461fc81d6801f00145bb400d8746000c5c7400b8746000c5c840098012022c5f84009810a0b1c019801f0012021c14d800b001a04e40078f8d00960cf407a8185030600bc308850f0a12138400c8dba801b0024006801480170a6c163801f01160024029800b094200b409c8fdf05de19cc00883cf0b4a010c00b90e5006a051402c8383020100d6031818a805b007c004800b09420a6c045802d070e16943378ba306ee022c0fb90e507561db43b587531b7a3aa400083071f4212d41e790c9089100b60018d148023000c016400d867a0784019804b030a03d40bb802f0a120044140800c80630dfc02740198062169c1bb8018806319cc0268fdf0dd611a434c8dfa805f011c81f8ebb0ec23aca016c3770cde128404390b120560ecc7f38edd0832105c86486eb0c1a15b200cc67b1d85005e1cc80471b3a40fc00b904d1bee00644cb401f811602145f88c17003e0a6c0048c1d00062f6c019802d0b36082401e804b030a0f945de8ba918420f540fb848d13c900b60018387177a00b41ea90e51f41007e5f3813101ee00c45ed80fb0466007c06483b10bfa3c6a010c0051a11004601880f72379002e2d580030b5100260088047008a000c004800b010a0e5c187829b0042022c1048ba9072e105424a90b106ee11743548c1f03fe21bc4f4824102de150c25d83f9036a3c1c0be867513b20bec4f840218116002414d8011008a02140018c1f07022f6c104802117e62aa42e9848d0a7a21c43b68be313d20d4c7a2817f08162f244ab802f01e610b44f340219752305c0ff8033091a174c4f4876b031205cc0c28dbd13b2262c025893d1b9e4394069803f0f3a2a8c54f8020802b00140458be480230a6c007c00501162ffa004c08b1842002414d8c1d00060214007801117e20e1c60f8f690eda1d4c00a8fcb1f4200d45d04015879e3d248b44011810a3d545f88387183e3da43b6875300ae0bdc5e7822b182d003e0048c1d05361174008800f21ca2fc2007c047072e0c3c24d800e802300f414d400f867a11a481f83ff07f2136c27082e9014a086a004c08b00120124606800f08ba004409c8be680232a947eb8c20801f2fc460c8049181a004417b8c17001e307a004cbf1010a303487280490022459c22e800900820ddc250866f12da01546178bad02c200045ef8fa1002a39ba02ac66f06ee128484e805480af19bc2508133089a0c0c7a84055a1ca2ea460f8bcf03fe419c7b4404198320124606801121ca459c6108ba9182e307c0ff816123a600045e78fa100820852027c38318ed010607b80311db204748ae905d02e205cc0204009956e00245f0404d86aa0d841d940499a5e03ac6c68049009a360c6b38045009e04dc060404f89422e3c1bf802b06660eac7d0876b079e36f47ab838d1975013602290ea809707848de40499a5e35f46c18d672246011460e8cf918e200dc24390031eca1db43a98b8f0056071477f8faf00ae330c0a281b101d21a12022c08b1839010e0028c06804b0c647de802480831bbc77082e1031500f60028bfe805f054c14a802e806b00040b04025926e4482011c02b0666427a00dc39b009a1a241bf848b0ed60094232876703ea13446c884670641006601880668017006400580831831) (ReplayFast.packedGroup 4 0x1d4c380875f0046305c22984d1043206cc0488b2300563a9c7fe4023802e000c0478bff1dae1c243af8701183a00842a08aa1154a2fc41ca8073026600b4048832316460d1c067845300563efc7eb84d117b6073c10c85870072131c0e180332249000e0018000803f0bdc3b44017802e00f401a8bf0802f00c401e802f004601040018375072a00840478037179e005c60b801f0822058c0128c1b06722ffa00bc03d0006023c00b402f805e00c601e8035177900be020803d000600842a08031006a000c1ca80210a8201cc60c8c17003e10340128bff02c600bc60d40318062023c5f34041807a000c0478003007f0244591403d81720002012c329004a090a01bc4991e7d00d6047800280673bdc5104031893e0dd4538867b027244dc2ab8417219900961c482f90e7614ec78040078f92001c26e8339072a06140bf8024805f0e5426e80510f9100b624f83730775006e00d8568803b007478740299ba2000a013c28d0005008e00e81f88043164c001401d86ea000a00dc3950005002e01583350c850026005801b011e002200dc00b182d00660488b2317e20ca45ff400b8016023c09b80c10019002e002800b17b630742ce84c701762f9a00bd0b117cd00060008d66802700046914011800235a2006c00119d1002e005808f0016)) (q (ReplayFast.packedGroup 3 0x52006c0010b3a0dd419180368017307c5f88001001600fa002c00101222c8c5f88c1f1da21c340074001800a0cdc0008aab0019003e1c7853d003d001e00880038006004c0478bf080070064001808f000e008c00d80910932009c1918b23183600ec0ea814b096a00a2003c0170032000c01180070122023c5918c191836003c00e8025179d007600b8003011e00640118aa106ea04745ed806d003a108c2128099073200842a08fc3007237942b68ef30aae17ec3f04007800e296a012c1d5005609ea011c0b90005006e1ba84dd029a006a00cc003011e2fc460e8019004215045ff83950ac601cc76b87070e12) (ReplayFast.packedGroup 2 0x8005011e000a002c0890001000e5d48003000a01cc00480068007023c00280730012000c60f4005800a023c0004005983a000c002800106ea30640058c1b0b3a003419c8036801b01cc0028c190016306c5f88c1f041214f45ff82f9000216740ff838f001a277c19f8b231da21c1c3a98f451dc6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27379 : (runProg 6 (evenMask 217) (s27379,get4 s27379 0) p27379).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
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
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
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
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h8 h21 h22 h24 h38 h44 h56 h72 h80 h85 h98 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u86 := (R u22 Z1095 22)
  have u18 := (R u24 (R u22 (R u21 Z1096 21) 22) 24)
  have u30 := (R u24 (R u22 (R u21 Z1097 21) 22) 24)
  have u6 := (R u24 (R u22 (R u21 Z1098 21) 22) 24)
  have u54 := (R u24 (R u22 (R u21 Z1099 21) 22) 24)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s27379 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4134,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1193,(R Z5713 u56 56),Z1193,Z1193⟩,⟨(R Z2217 u108 108),(R Z7003 u6 6),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u72 Z380 72),Z4428,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u91 Z1423 91),Z6016,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2433,Z7182,Z2433,Z2433⟩,Z3208⟩,⟨⟨Z621,(R Z4658 u56 56),Z621,Z621⟩,⟨Z1726,Z6610,Z1726,Z1726⟩,⟨Z2661,(R Z7566 u18 18),Z2661,Z2661⟩,Z3353⟩,⟨⟨(R u80 Z819 80),(R Z5187 u56 56),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u37 Z1961 37),(R (R Z6856 u44 44) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2852,(R (R Z7823 u44 44) u108 108),Z2852,Z2852⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4180,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5757 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2317 101),(R (R (R Z7021 u6 6) u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3077 u44 44)⟩,⟨⟨(R u65 Z450 65),Z4492,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1527,(R (R (R Z6074 u6 6) u44 44) u108 108),Z1527,Z1527⟩,⟨(R u80 Z2477 80),(R (R Z7258 u44 44) u108 108),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3259⟩,⟨⟨(R u80 Z700 80),Z4708,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1817,(R Z6722 u6 6),Z1817,Z1817⟩,⟨Z2687,(R Z7740 u98 98),Z2687,Z2687⟩,Z3463⟩,⟨⟨Z924,Z5356,Z924,Z924⟩,⟨(R u101 Z2000 101),(R Z6884 u6 6),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2902,Z3792⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4260,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1365 27),(R Z5785 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2367,(R Z7050 u54 54),Z2367,Z2367⟩,(R u121 Z3136 121)⟩,⟨⟨Z504,Z4546,Z504,Z504⟩,⟨(R u27 Z1558 27),Z6154,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2571,(R (R Z7379 u44 44) u108 108),Z2571,Z2571⟩,Z3291⟩,⟨⟨Z717,(R Z5017 u56 56),Z717,Z717⟩,⟨(R (R Z1865 u98 98) u108 108),Z6755,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u101 Z2729 101),Z7775,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3589⟩,⟨⟨(R u91 Z971 91),Z5401,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u121 Z2093 121),(R Z6913 u6 6),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2933 121),Z3863⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4372,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u91 Z1390 91),Z5854,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2401,(R (R Z7134 u54 54) u98 98),Z2401,Z2401⟩,Z3188⟩,⟨⟨(R u91 Z555 91),Z4600,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1598 91),(R (R (R Z6508 u30 30) u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2630,(R Z7533 u18 18),Z2630,Z2630⟩,Z3308⟩,⟨⟨Z768,Z5141,Z768,Z768⟩,⟨(R u101 Z1895 101),(R Z6805 u18 18),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2805 u86 86),(R (R Z7797 u44 44) u108 108),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3649⟩,⟨⟨Z1031,Z5548,Z1031,Z1031⟩,⟨Z2162,(R (R Z6958 u6 6) u18 18),Z2162,Z2162⟩,(R u57 Z2950 57),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4148,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5732,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2222,(R Z7007 u6 6),Z2222,Z2222⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4442,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z1428 91),(R Z6038 u6 6),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2438,(R Z7206 u18 18),Z2438,Z2438⟩,Z3219⟩,⟨⟨Z657,Z4666,Z657,Z657⟩,⟨(R Z1737 u38 38),(R (R Z6630 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2674,(R (R (R Z7698 u30 30) u44 44) u108 108),Z2674,Z2674⟩,Z3385⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5204 u56 56),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u37 Z1971 37),(R (R Z6863 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2856,(R (R Z7829 u44 44) u108 108),Z2856,Z2856⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4192,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1307,Z5771,Z1307,Z1307⟩,⟨Z2329,(R Z7025 u6 6),Z2329,Z2329⟩,Z3100⟩,⟨⟨Z471,Z4512,Z471,Z471⟩,⟨Z1533,(R Z6080 u6 6),Z1533,Z1533⟩,⟨(R u57 Z2493 57),(R (R Z7272 u44 44) u108 108),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3264⟩,⟨⟨Z705,(R Z4716 u56 56),Z705,Z705⟩,⟨Z1822,(R (R Z6728 u6 6) u54 54),Z1822,Z1822⟩,⟨Z2691,(R (R (R Z7748 u44 44) u98 98) u108 108),Z2691,Z2691⟩,Z3519⟩,⟨⟨(R Z931 u86 86),(R Z5369 u56 56),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R (R Z6894 u6 6) u44 44) u108 108),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R Z2910 u88 88),Z3830⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4272,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z1377 27),Z5814,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2376,(R (R Z7085 u18 18) u98 98),Z2376,Z2376⟩,(R u121 Z3143 121)⟩,⟨⟨Z508,Z4556,Z508,Z508⟩,⟨(R u27 Z1570 27),(R (R Z6206 u44 44) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2585,Z7386,Z2585,Z2585⟩,Z3295⟩,⟨⟨Z742,Z5078,Z742,Z742⟩,⟨(R Z1869 u108 108),(R Z6761 u54 54),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u101 Z2740 101),(R (R (R Z7779 u44 44) u54 54) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3615⟩,⟨⟨(R u91 Z980 91),Z5405,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2106 121),(R (R Z6922 u6 6) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2938 121),Z3874⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4388,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1395 27),(R Z5869 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2409,(R (R Z7145 u44 44) u108 108),Z2409,Z2409⟩,Z3195⟩,⟨⟨Z565,Z4612,Z565,Z565⟩,⟨(R u80 Z1642 80),(R (R (R Z6542 u44 44) u98 98) u108 108),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2641,(R (R (R Z7539 u18 18) u44 44) u108 108),Z2641,Z2641⟩,Z3312⟩,⟨⟨(R u80 Z807 80),(R Z5153 u56 56),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u101 Z1899 101),(R Z6835 u30 30),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2829 u56 56),(R (R Z7801 u44 44) u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3670⟩,⟨⟨(R Z1040 u88 88),(R Z5568 u56 56),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z6986 u6 6) u30 30),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R u57 Z2954 57),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4160,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 (R u22 Z1202 22) 24),Z5737,(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,⟨(R u37 Z2285 37),(R Z7011 u6 6),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4456 u56 56),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1447,(R (R Z6060 u6 6) u30 30),Z1447,Z1447⟩,⟨(R (R Z2461 u16 16) u44 44),(R Z7213 u18 18),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3239⟩,⟨⟨Z669,Z4676,Z669,Z669⟩,⟨Z1788,(R (R Z6652 u44 44) u108 108),Z1788,Z1788⟩,⟨Z2679,(R (R (R Z7713 u30 30) u44 44) u108 108),Z2679,Z2679⟩,Z3432⟩,⟨⟨(R u65 Z859 65),(R Z5309 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1985 101),(R (R Z6867 u44 44) u108 108),(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z2887,Z3776⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4224,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1347,(R Z5775 u56 56),Z1347,Z1347⟩,⟨Z2342,(R Z7030 u6 6),Z2342,Z2342⟩,Z3105⟩,⟨⟨Z484,Z4526,Z484,Z484⟩,⟨Z1545,(R Z6088 u6 6),Z1545,Z1545⟩,⟨(R u121 Z2532 121),(R Z7280 u54 54),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3270⟩,⟨⟨(R u80 Z709 80),Z4724,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1830,(R Z6738 u98 98),Z1830,Z1830⟩,⟨Z2695,(R (R (R Z7753 u44 44) u98 98) u108 108),Z2695,Z2695⟩,Z3568⟩,⟨⟨(R Z935 u86 86),Z5377,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z2042,(R Z6899 u6 6),Z2042,Z2042⟩,(R u57 Z2917 57),Z3839⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4286,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1381 91),Z5844,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2380,(R Z7090 u18 18),Z2380,Z2380⟩,Z3158⟩,⟨⟨Z512,Z4572,Z512,Z512⟩,⟨(R u91 Z1584 91),(R Z6366 u18 18),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2594,(R (R Z7522 u18 18) u98 98),Z2594,Z2594⟩,Z3299⟩,⟨⟨(R u80 Z752 80),Z5085,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u37 Z1885 37),(R (R Z6795 u18 18) u30 30),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2791,Z7786,Z2791,Z2791⟩,Z3632⟩,⟨⟨(R u24 Z995 24),(R Z5414 u56 56),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z2122,(R Z6926 u6 6),Z2122,Z2122⟩,(R u121 Z2942 121),Z3880⟩⟩,⟨⟨⟨(R Z298 u86 86),(R Z4407 u56 56),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u27 Z1399 27),Z5958,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2416,(R (R (R Z7155 u44 44) u54 54) u108 108),Z2416,Z2416⟩,Z3199⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4628,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u80 Z1651 80),Z6570,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2646,(R Z7545 u18 18),Z2646,Z2646⟩,Z3316⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5158,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u101 Z1904 101),(R (R Z6845 u54 54) u98 98),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2837,(R Z7812 u54 54),Z2837,Z2837⟩,Z3694⟩,⟨⟨(R u21 Z1060 21),(R Z5582 u56 56),(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨Z2181,(R (R (R (R Z6994 u6 6) u44 44) u98 98) u108 108),Z2181,Z2181⟩,(R u121 Z2974 121),(R Z4106 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4170,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5750,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2310 101),(R (R (R Z7017 u6 6) u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3073 u44 44)⟩,⟨⟨(R u65 Z437 65),Z4472,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1495 u85 85),(R Z6068 u6 6),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u80 Z2470 80),(R Z7253 u98 98),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3247⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4692,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1812,(R Z6715 u6 6),Z1812,Z1812⟩,⟨Z2683,(R Z7733 u98 98),Z2683,Z2683⟩,Z3441⟩,⟨⟨Z911,Z5338,Z911,Z911⟩,⟨(R u101 Z1996 101),(R Z6878 u54 54),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2893,Z3784⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4244,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1355,Z5780,Z1355,Z1355⟩,⟨(R Z2351 u38 38),(R Z7042 u30 30),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u57 Z3112 57)⟩,⟨⟨Z497,(R Z4538 u56 56),Z497,Z497⟩,⟨(R Z1550 u86 86),(R Z6114 u18 18),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R (R Z2563 u18 18) u54 54),(R Z7311 u18 18),(R (R Z2563 u18 18) u54 54),(R (R Z2563 u18 18) u54 54)⟩,Z3277⟩,⟨⟨(R u80 Z713 80),Z4732,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1850,Z6747,Z1850,Z1850⟩,⟨Z2699,Z7771,Z2699,Z2699⟩,Z3574⟩,⟨⟨(R u27 Z954 27),(R Z5386 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u72 Z2057 72),(R Z6908 u6 6),(R u72 Z2057 72),(R u72 Z2057 72)⟩,(R u57 Z2929 57),Z3859⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4300 u56 56),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z1385 91),Z5850,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2389,(R (R Z7118 u30 30) u98 98),Z2389,Z2389⟩,(R (R Z3182 u30 30) u54 54)⟩,⟨⟨(R u91 Z544 91),Z4586,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1591 91),(R (R Z6390 u18 18) u54 54),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2621,(R (R Z7526 u18 18) u98 98),Z2621,Z2621⟩,Z3303⟩,⟨⟨(R u80 Z757 80),Z5117,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u101 Z1891 101),(R (R (R Z6799 u18 18) u44 44) u108 108),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2801 u86 86),(R Z7791 u54 54),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3641⟩,⟨⟨Z1018,(R Z5538 u56 56),Z1018,Z1018⟩,⟨(R Z2138 u44 44),(R (R Z6951 u6 6) u18 18),(R Z2138 u44 44),(R Z2138 u44 44)⟩,Z2946,Z3885⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z4414,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1403 27),Z5996,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2429,Z7169,Z2429,Z2429⟩,Z3203⟩,⟨⟨(R u80 Z603 80),Z4644,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6586,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2651,(R (R (R (R Z7549 u18 18) u44 44) u54 54) u108 108),Z2651,Z2651⟩,Z3339⟩,⟨⟨(R u80 Z815 80),Z5176,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u101 Z1940 101),Z6850,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2842,(R (R Z7818 u44 44) u108 108),Z2842,Z2842⟩,Z3719⟩,⟨⟨(R u24 (R u21 Z1152 21) 24),(R Z5634 u56 56),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨Z2207,(R (R Z6999 u6 6) u98 98),Z2207,Z2207⟩,(R u121 Z2978 121),Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4140,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1194,Z5714,Z1194,Z1194⟩,⟨(R Z2219 u108 108),(R Z7004 u6 6),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z2998⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4432,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u91 Z1424 91),(R Z6030 u6 6),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2434,(R Z7185 u54 54),Z2434,Z2434⟩,Z3209⟩,⟨⟨(R Z640 u5 5),(R Z4660 u56 56),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1733 u38 38),Z6614,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2662,(R (R Z7688 u30 30) u98 98),Z2662,Z2662⟩,Z3359⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z5188 u56 56),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u37 Z1962 37),Z6858,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2853,(R (R (R Z7824 u44 44) u54 54) u108 108),Z2853,Z2853⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4184,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5759,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2320 101),(R Z7022 u6 6),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3089⟩,⟨⟨Z455,(R Z4500 u56 56),Z455,Z455⟩,⟨Z1529,(R (R (R Z6075 u6 6) u44 44) u108 108),Z1529,Z1529⟩,⟨(R u80 Z2481 80),Z7259,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3260⟩,⟨⟨(R u80 Z701 80),(R Z4710 u56 56),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1818,(R (R (R Z6724 u6 6) u44 44) u108 108),Z1818,Z1818⟩,⟨Z2688,(R (R (R Z7741 u44 44) u98 98) u108 108),Z2688,Z2688⟩,Z3465⟩,⟨⟨Z925,(R Z5359 u56 56),Z925,Z925⟩,⟨Z2011,(R (R Z6890 u6 6) u30 30),Z2011,Z2011⟩,(R Z2907 u88 88),Z3820⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4264,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z1371 27),Z5787,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2368,(R (R Z7061 u44 44) u108 108),Z2368,Z2368⟩,(R u121 Z3137 121)⟩,⟨⟨Z505,Z4548,Z505,Z505⟩,⟨(R u27 Z1559 27),Z6162,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2574,(R (R (R Z7380 u44 44) u54 54) u108 108),Z2574,Z2574⟩,Z3292⟩,⟨⟨Z722,Z5020,Z722,Z722⟩,⟨(R (R Z1866 u98 98) u108 108),(R (R Z6757 u44 44) u108 108),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u101 Z2732 101),(R (R Z7776 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3593⟩,⟨⟨(R u91 Z973 91),Z5402,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u121 Z2096 121),(R Z6915 u6 6),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2934 121),Z3864⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4378,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 Z1391 91),(R Z5857 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2403,(R Z7135 u98 98),Z2403,Z2403⟩,Z3192⟩,⟨⟨(R u91 Z557 91),Z4604,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1606,(R Z6536 u98 98),Z1606,Z1606⟩,⟨Z2632,(R Z7534 u18 18),Z2632,Z2632⟩,Z3309⟩,⟨⟨Z770,Z5148,Z770,Z770⟩,⟨(R u101 Z1896 101),(R (R Z6829 u30 30) u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2806,(R (R Z7798 u44 44) u108 108),Z2806,Z2806⟩,Z3661⟩,⟨⟨(R Z1036 u88 88),Z5550,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R (R Z6982 u6 6) u30 30) u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u57 Z2951 57),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4150,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z5734 u56 56),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2276,(R Z7008 u6 6),Z2276,Z2276⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4444,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u91 Z1429 91),(R Z6040 u6 6),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2443,(R Z7207 u18 18),Z2443,Z2443⟩,Z3232⟩,⟨⟨Z665,Z4668,Z665,Z665⟩,⟨Z1765,(R (R Z6636 u44 44) u108 108),Z1765,Z1765⟩,⟨Z2675,(R Z7699 u30 30),Z2675,Z2675⟩,Z3388⟩,⟨⟨(R u80 Z826 80),(R Z5231 u56 56),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u37 Z1972 37),(R (R Z6864 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2857,(R (R (R Z7830 u44 44) u54 54) u108 108),Z2857,Z2857⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4212,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1329 u18 18) u30 30),Z5772,(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,⟨Z2330,(R Z7026 u6 6),Z2330,Z2330⟩,(R Z3101 u108 108)⟩,⟨⟨Z472,Z4516,Z472,Z472⟩,⟨Z1538,(R Z6082 u6 6),Z1538,Z1538⟩,⟨(R u121 Z2516 121),(R (R (R Z7275 u44 44) u54 54) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3265⟩,⟨⟨Z706,(R Z4718 u56 56),Z706,Z706⟩,⟨Z1824,(R Z6730 u6 6),Z1824,Z1824⟩,⟨Z2692,(R (R (R Z7749 u44 44) u98 98) u108 108),Z2692,Z2692⟩,Z3563⟩,⟨⟨(R Z932 u86 86),Z5370,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z6895 u6 6),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R Z2911 u88 88),Z3833⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4276,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1378 91),(R Z5819 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2377,(R Z7087 u18 18),Z2377,Z2377⟩,(R u121 Z3144 121)⟩,⟨⟨Z509,Z4560,Z509,Z509⟩,⟨(R u27 Z1571 27),(R (R Z6360 u18 18) u30 30),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2588 u98 98),(R (R (R Z7512 u18 18) u30 30) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3296⟩,⟨⟨(R Z747 u16 16),Z5081,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z6769 u98 98),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2781,Z7782,Z2781,Z2781⟩,Z3616⟩,⟨⟨(R u91 Z982 91),(R Z5408 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u121 Z2109 121),(R Z6923 u6 6),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2939 121),Z3875⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4396,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1396 27),(R Z5870 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2411,Z7146,Z2411,Z2411⟩,Z3196⟩,⟨⟨(R Z586 u16 16),Z4616,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u80 Z1644 80),(R (R (R Z6544 u44 44) u98 98) u108 108),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2642,(R Z7540 u18 18),Z2642,Z2642⟩,Z3313⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z5154,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u101 Z1901 101),(R Z6840 u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2830 u56 56),(R (R Z7802 u44 44) u108 108),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3689⟩,⟨⟨(R Z1041 u88 88),Z5569,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z2168 u98 98),(R (R Z6988 u6 6) u30 30),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u57 Z2955 57),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4162,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 (R u22 Z1203 22) 24),(R Z5747 u56 56),(R u24 (R u22 Z1203 22) 24),(R u24 (R u22 Z1203 22) 24)⟩,⟨(R u37 Z2291 37),(R (R Z7013 u6 6) u54 54),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4460,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R Z1470 u30 30),(R (R Z6062 u6 6) u98 98),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2464,(R (R Z7238 u30 30) u98 98),Z2464,Z2464⟩,Z3240⟩,⟨⟨Z670,(R Z4680 u56 56),Z670,Z670⟩,⟨Z1799,(R Z6678 u54 54),Z1799,Z1799⟩,⟨Z2680,(R (R (R Z7714 u30 30) u44 44) u108 108),Z2680,Z2680⟩,Z3433⟩,⟨⟨(R u65 Z866 65),Z5333,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1986 101),(R (R Z6868 u44 44) u108 108),(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z2888,Z3778⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4228,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1350,Z5776,Z1350,Z1350⟩,⟨Z2345,(R Z7033 u6 6),Z2345,Z2345⟩,(R u57 Z3106 57)⟩,⟨⟨Z488,Z4528,Z488,Z488⟩,⟨(R Z1547 u86 86),(R (R Z6090 u6 6) u54 54),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2537,Z7281,Z2537,Z2537⟩,Z3271⟩,⟨⟨(R u80 Z710 80),Z4726,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1831,(R (R Z6741 u44 44) u108 108),Z1831,Z1831⟩,⟨Z2696,(R Z7765 u98 98),Z2696,Z2696⟩,Z3569⟩,⟨⟨Z936,(R Z5378 u56 56),Z936,Z936⟩,⟨Z2054,(R Z6900 u6 6),Z2054,Z2054⟩,(R u57 Z2923 57),Z3841⟩⟩,⟨⟨⟨Z141,Z4288,Z141,Z141⟩,⟨(R u91 Z1382 91),(R Z5847 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2381,(R (R Z7092 u18 18) u54 54),Z2381,Z2381⟩,Z3170⟩,⟨⟨(R u27 Z518 27),(R Z4576 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1585 91),(R Z6370 u18 18),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2600,(R (R Z7523 u18 18) u98 98),Z2600,Z2600⟩,Z3300⟩,⟨⟨(R u80 Z753 80),Z5106,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6796 u18 18) u98 98),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2793,Z7787,Z2793,Z2793⟩,Z3633⟩,⟨⟨(R u24 Z1006 24),Z5415,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z2134,(R Z6931 u6 6),Z2134,Z2134⟩,(R u121 Z2943 121),Z3881⟩⟩,⟨⟨⟨Z300,(R Z4408 u56 56),Z300,Z300⟩,⟨(R u27 Z1400 27),Z5962,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2418,(R (R Z7157 u44 44) u108 108),Z2418,Z2418⟩,Z3200⟩,⟨⟨Z593,Z4632,Z593,Z593⟩,⟨(R Z1654 u88 88),Z6572,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2647,(R (R (R Z7546 u18 18) u44 44) u108 108),Z2647,Z2647⟩,Z3319⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5172,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u101 Z1933 101),(R Z6847 u98 98),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2839,Z7814,Z2839,Z2839⟩,Z3696⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z5583 u56 56),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R Z2193 u44 44),(R (R Z6995 u6 6) u98 98),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2975 121),(R Z4108 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4174 u56 56),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5751,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2311 101),(R (R (R Z7018 u6 6) u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3074⟩,⟨⟨(R u65 Z441 65),Z4476,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1496,(R Z6070 u6 6),Z1496,Z1496⟩,⟨(R u80 Z2471 80),(R (R Z7254 u54 54) u98 98),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3251⟩,⟨⟨(R (R (R Z695 u6 6) u16 16) u30 30),(R Z4696 u56 56),(R (R (R Z695 u6 6) u16 16) u30 30),(R (R (R Z695 u6 6) u16 16) u30 30)⟩,⟨Z1813,(R (R Z6717 u6 6) u18 18),Z1813,Z1813⟩,⟨Z2684,(R (R (R Z7734 u44 44) u98 98) u108 108),Z2684,Z2684⟩,Z3443⟩,⟨⟨Z913,Z5339,Z913,Z913⟩,⟨(R u101 Z1997 101),Z6880,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2896,Z3786⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4248,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1356,Z5782,Z1356,Z1356⟩,⟨(R Z2353 u38 38),(R Z7043 u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u57 Z3117 57)⟩,⟨⟨Z498,(R Z4540 u56 56),Z498,Z498⟩,⟨(R Z1551 u86 86),(R Z6130 u98 98),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R (R Z2564 u18 18) u54 54),(R (R Z7317 u18 18) u54 54),(R (R Z2564 u18 18) u54 54),(R (R Z2564 u18 18) u54 54)⟩,Z3280⟩,⟨⟨Z714,Z4914,Z714,Z714⟩,⟨Z1851,(R Z6750 u18 18),Z1851,Z1851⟩,⟨Z2700,Z7772,Z2700,Z2700⟩,Z3575⟩,⟨⟨(R u91 Z964 91),Z5397,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z2058,(R Z6909 u6 6),Z2058,Z2058⟩,(R u121 Z2930 121),Z3860⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4304,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u91 Z1387 91),Z5851,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2392,(R (R (R Z7121 u30 30) u44 44) u108 108),Z2392,Z2392⟩,(R (R Z3184 u30 30) u54 54)⟩,⟨⟨(R u91 Z548 91),Z4588,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1592 91),(R (R Z6392 u18 18) u54 54),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2623,(R (R (R Z7528 u18 18) u54 54) u98 98),Z2623,Z2623⟩,Z3304⟩,⟨⟨(R u80 Z758 80),Z5120,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u101 Z1892 101),(R Z6800 u18 18),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2802 u86 86),Z7793,(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3642⟩,⟨⟨Z1019,Z5542,Z1019,Z1019⟩,⟨(R Z2140 u44 44),(R (R (R (R Z6952 u6 6) u18 18) u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u57 Z2947 57),Z3886⟩⟩,⟨⟨⟨(R u72 Z332 72),Z4416,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u27 Z1404 27),Z5998,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2430,(R Z7171 u54 54),Z2430,Z2430⟩,Z3204⟩,⟨⟨Z605,Z4648,Z605,Z605⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6600,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2655,(R (R (R Z7550 u18 18) u44 44) u108 108),Z2655,Z2655⟩,Z3341⟩,⟨⟨(R u80 Z816 80),Z5177,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u101 Z1941 101),Z6851,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2847,(R (R Z7819 u44 44) u108 108),Z2847,Z2847⟩,Z3721⟩,⟨⟨(R u24 Z1154 24),(R Z5649 u56 56),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2209,(R (R Z7000 u6 6) u98 98),Z2209,Z2209⟩,(R u121 Z2979 121),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4144,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5715,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R Z2220 u108 108),(R Z7005 u6 6),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4436,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u91 Z1425 91),(R Z6034 u6 6),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2435,(R (R Z7204 u18 18) u30 30),Z2435,Z2435⟩,Z3210⟩,⟨⟨(R Z643 u5 5),Z4662,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1734 u38 38),(R Z6618 u54 54),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2663,(R (R (R (R Z7690 u30 30) u44 44) u98 98) u108 108),Z2663,Z2663⟩,Z3382⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R Z5189 u56 56),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u37 Z1969 37),Z6859,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2854,(R (R Z7825 u44 44) u108 108),Z2854,Z2854⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4186,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5760,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2322 101),(R Z7023 u6 6),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3096⟩,⟨⟨Z459,Z4504,Z459,Z459⟩,⟨Z1530,(R (R (R Z6076 u6 6) u44 44) u108 108),Z1530,Z1530⟩,⟨(R Z2482 u108 108),Z7261,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3262⟩,⟨⟨Z702,(R Z4712 u56 56),Z702,Z702⟩,⟨Z1819,(R Z6725 u6 6),Z1819,Z1819⟩,⟨Z2689,(R Z7744 u98 98),Z2689,Z2689⟩,Z3512⟩,⟨⟨Z929,Z5362,Z929,Z929⟩,⟨Z2016,(R (R Z6891 u6 6) u98 98),Z2016,Z2016⟩,(R Z2908 u88 88),Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4268,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z1372 27),(R Z5798 u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2371,Z7062,Z2371,Z2371⟩,(R u121 Z3138 121)⟩,⟨⟨Z506,Z4550,Z506,Z506⟩,⟨(R u27 Z1560 27),Z6170,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2578,(R (R Z7382 u44 44) u108 108),Z2578,Z2578⟩,Z3293⟩,⟨⟨Z724,(R Z5038 u56 56),Z724,Z724⟩,⟨(R Z1867 u98 98),Z6758,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u101 Z2734 101),(R (R Z7777 u44 44) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3595⟩,⟨⟨(R u91 Z977 91),Z5403,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2100 121),(R Z6916 u6 6),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2935 121),Z3866⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4380,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u91 Z1392 91),(R Z5863 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2406,(R (R Z7138 u44 44) u108 108),Z2406,Z2406⟩,Z3193⟩,⟨⟨(R u91 Z558 91),(R Z4606 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1629 u16 16) u30 30),(R Z6538 u98 98),(R (R Z1629 u16 16) u30 30),(R (R Z1629 u16 16) u30 30)⟩,⟨Z2633,(R Z7537 u18 18),Z2633,Z2633⟩,Z3310⟩,⟨⟨Z776,Z5150,Z776,Z776⟩,⟨(R u101 Z1897 101),(R Z6830 u30 30),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2824,(R (R Z7799 u44 44) u108 108),Z2824,Z2824⟩,Z3663⟩,⟨⟨(R Z1037 u88 88),Z5552,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z6983 u6 6) u30 30),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R u57 Z2952 57),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4152,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1199 u88 88),Z5735,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u37 Z2278 37),(R (R (R Z7009 u6 6) u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u72 Z392 72),Z4448,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u91 Z1430 91),(R (R Z6046 u6 6) u18 18),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2449,(R (R (R Z7208 u18 18) u44 44) u108 108),Z2449,Z2449⟩,Z3233⟩,⟨⟨Z666,Z4670,Z666,Z666⟩,⟨Z1773,(R (R Z6637 u44 44) u108 108),Z1773,Z1773⟩,⟨Z2677,(R Z7701 u30 30),Z2677,Z2677⟩,Z3390⟩,⟨⟨Z830,Z5276,Z830,Z830⟩,⟨(R u37 Z1973 37),(R (R Z6865 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2858,(R (R (R Z7831 u44 44) u54 54) u108 108),Z2858,Z2858⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4216,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1330 u30 30),Z5773,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2336,(R Z7027 u6 6),Z2336,Z2336⟩,(R Z3102 u108 108)⟩,⟨⟨Z475,Z4520,Z475,Z475⟩,⟨Z1539,(R Z6084 u6 6),Z1539,Z1539⟩,⟨(R u121 Z2525 121),(R (R Z7277 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3267⟩,⟨⟨Z707,(R Z4720 u56 56),Z707,Z707⟩,⟨Z1825,Z6731,Z1825,Z1825⟩,⟨Z2693,(R (R (R Z7750 u44 44) u98 98) u108 108),Z2693,Z2693⟩,Z3564⟩,⟨⟨Z933,Z5372,Z933,Z933⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6896 u6 6),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u57 Z2915 57),Z3835⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4280,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1379 91),(R Z5839 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2378,(R (R (R Z7088 u18 18) u44 44) u108 108),Z2378,Z2378⟩,(R u121 Z3150 121)⟩,⟨⟨Z510,Z4564,Z510,Z510⟩,⟨(R u27 Z1572 27),(R (R Z6362 u18 18) u98 98),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2591 u98 98),(R (R Z7513 u18 18) u30 30),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3297⟩,⟨⟨(R Z749 u16 16),Z5082,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u37 Z1878 37),(R (R Z6772 u44 44) u108 108),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2784,Z7783,Z2784,Z2784⟩,Z3619⟩,⟨⟨Z985,Z5409,Z985,Z985⟩,⟨Z2112,(R Z6924 u6 6),Z2112,Z2112⟩,(R u121 Z2940 121),Z3876⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4400,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1397 27),(R Z5871 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2414,Z7151,Z2414,Z2414⟩,Z3197⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4620,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1645,(R Z6556 u98 98),Z1645,Z1645⟩,⟨Z2644,(R Z7541 u18 18),Z2644,Z2644⟩,Z3314⟩,⟨⟨(R u80 Z809 80),Z5155,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u101 Z1902 101),(R (R (R Z6841 u44 44) u98 98) u108 108),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2831 u56 56),Z7806,(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3690⟩,⟨⟨(R u22 (R u21 Z1044 21) 22),Z5570,(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6992 u6 6) u98 98),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,(R u57 Z2956 57),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4164,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1206 24),(R Z5748 u56 56),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u101 Z2304 101),(R Z7015 u6 6),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3052⟩,⟨⟨(R u1 Z411 1),Z4464,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1476,(R (R Z6064 u6 6) u98 98),Z1476,Z1476⟩,⟨(R u80 Z2465 80),(R (R (R Z7241 u30 30) u44 44) u108 108),(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3245⟩,⟨⟨Z671,Z4684,Z671,Z671⟩,⟨Z1808,(R Z6713 u6 6),Z1808,Z1808⟩,⟨Z2681,(R (R (R (R Z7715 u30 30) u44 44) u54 54) u108 108),Z2681,Z2681⟩,Z3437⟩,⟨⟨(R u65 Z872 65),(R Z5336 u56 56),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 Z1987 101),Z6869,(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z2890,Z3780⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4232,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1351,Z5778,Z1351,Z1351⟩,⟨Z2348,(R Z7036 u6 6),Z2348,Z2348⟩,(R u57 Z3110 57)⟩,⟨⟨Z491,Z4532,Z491,Z491⟩,⟨(R Z1548 u86 86),(R Z6094 u6 6),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2541,(R Z7290 u54 54),Z2541,Z2541⟩,Z3274⟩,⟨⟨(R u80 Z711 80),Z4728,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1834,Z6742,Z1834,Z1834⟩,⟨Z2697,(R (R Z7769 u44 44) u108 108),Z2697,Z2697⟩,Z3570⟩,⟨⟨(R u27 Z941 27),Z5379,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u72 Z2055 72),(R (R Z6906 u6 6) u30 30),(R u72 Z2055 72),(R u72 Z2055 72)⟩,(R u57 Z2926 57),Z3854⟩⟩,⟨⟨⟨Z161,Z4292,Z161,Z161⟩,⟨(R u91 Z1383 91),(R Z5848 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2382,(R Z7093 u18 18),Z2382,Z2382⟩,(R (R Z3180 u30 30) u54 54)⟩,⟨⟨(R u27 Z522 27),Z4580,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1586 91),(R (R (R Z6374 u18 18) u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2616,(R (R (R (R Z7524 u18 18) u44 44) u98 98) u108 108),Z2616,Z2616⟩,Z3301⟩,⟨⟨(R u80 Z754 80),Z5108,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u101 Z1889 101),(R Z6797 u18 18),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2796,Z7789,Z2796,Z2796⟩,Z3635⟩,⟨⟨(R u24 Z1008 24),Z5417,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2135,(R (R (R Z6948 u6 6) u18 18) u30 30),Z2135,Z2135⟩,(R u121 Z2944 121),Z3882⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z4410,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1401 27),(R Z5974 u18 18),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2420,(R Z7160 u54 54),Z2420,Z2420⟩,Z3201⟩,⟨⟨(R u80 Z596 80),(R Z4636 u56 56),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1659,(R (R Z6574 u44 44) u108 108),Z1659,Z1659⟩,⟨Z2649,(R (R (R Z7547 u18 18) u44 44) u108 108),Z2649,Z2649⟩,Z3327⟩,⟨⟨(R u80 Z813 80),(R Z5174 u56 56),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u101 Z1934 101),Z6848,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2840,(R Z7816 u54 54),Z2840,Z2840⟩,Z3708⟩,⟨⟨Z1148,Z5602,Z1148,Z1148⟩,⟨(R Z2194 u44 44),(R (R Z6996 u6 6) u98 98),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z2976 121),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4176 u56 56),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5752,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2313 101),(R (R (R (R Z7019 u6 6) u44 44) u54 54) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3075 u44 44)⟩,⟨⟨(R u65 Z443 65),Z4480,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1498 u85 85),(R Z6072 u6 6),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2475,(R Z7255 u98 98),Z2475,Z2475⟩,Z3257⟩,⟨⟨(R u80 Z698 80),Z4700,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1814,(R (R Z6720 u6 6) u30 30),Z1814,Z1814⟩,⟨Z2685,(R Z7735 u98 98),Z2685,Z2685⟩,Z3456⟩,⟨⟨Z918,Z5341,Z918,Z918⟩,⟨(R u101 Z1998 101),(R Z6882 u54 54),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2897,Z3787⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4252,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1357,(R Z5783 u56 56),Z1357,Z1357⟩,⟨(R Z2354 u38 38),(R (R Z7046 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u57 Z3118 57)⟩,⟨⟨Z499,Z4542,Z499,Z499⟩,⟨(R Z1552 u86 86),Z6138,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R (R Z2567 u18 18) u54 54),(R Z7349 u30 30),(R (R Z2567 u18 18) u54 54),(R (R Z2567 u18 18) u54 54)⟩,Z3283⟩,⟨⟨Z715,(R Z4975 u56 56),Z715,Z715⟩,⟨Z1854,(R Z6753 u30 30),Z1854,Z1854⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7773 u54 54),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3578⟩,⟨⟨(R u91 Z967 91),(R Z5399 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u57 Z2067 57),(R (R (R Z6910 u6 6) u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2931 121),Z3861⟩⟩,⟨⟨⟨Z175,Z4308,Z175,Z175⟩,⟨(R u91 Z1388 91),Z5852,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2394,(R (R (R Z7130 u44 44) u98 98) u108 108),Z2394,Z2394⟩,Z3186⟩,⟨⟨(R u91 Z550 91),Z4592,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1596 91),(R (R Z6496 u30 30) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2626,(R (R Z7529 u18 18) u98 98),Z2626,Z2626⟩,Z3305⟩,⟨⟨(R u80 Z759 80),Z5131,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u101 Z1893 101),(R Z6801 u18 18),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2803 u86 86),(R Z7795 u54 54),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3644⟩,⟨⟨Z1029,Z5544,Z1029,Z1029⟩,⟨(R Z2141 u44 44),(R (R Z6953 u6 6) u18 18),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u57 Z2948 57),Z3891⟩⟩,⟨⟨⟨(R u72 Z334 72),Z4420,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1421 91),(R (R Z6002 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2431,(R Z7174 u18 18),Z2431,Z2431⟩,Z3205⟩,⟨⟨(R u80 Z608 80),Z4652,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6602 u44 44) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2656,(R Z7552 u18 18),Z2656,Z2656⟩,Z3351⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5180,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u37 Z1959 37),Z6852,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2849,(R (R (R Z7820 u44 44) u54 54) u108 108),Z2849,Z2849⟩,Z3722⟩,⟨⟨(R u24 Z1156 24),(R Z5689 u56 56),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2211,(R Z7001 u6 6),Z2211,Z2211⟩,(R u121 Z2980 121),Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4146,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5716,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R Z2221 u108 108),(R (R Z7006 u6 6) u54 54),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u72 Z386 72),Z4440,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u91 Z1427 91),(R Z6036 u6 6),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2437,(R (R Z7205 u18 18) u98 98),Z2437,Z2437⟩,Z3211⟩,⟨⟨Z647,Z4664,Z647,Z647⟩,⟨(R Z1735 u38 38),Z6622,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2667,(R (R Z7693 u30 30) u98 98),Z2667,Z2667⟩,Z3384⟩,⟨⟨(R u80 Z822 80),Z5191,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u37 Z1970 37),Z6862,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2855,(R (R Z7826 u44 44) u108 108),Z2855,Z2855⟩,Z3756⟩⟩,⟨⟨⟨Z35,Z4188,Z35,Z35⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5770 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2325,(R (R Z7024 u6 6) u54 54),Z2325,Z2325⟩,(R Z3099 u108 108)⟩,⟨⟨Z470,Z4508,Z470,Z470⟩,⟨Z1532,(R Z6078 u6 6),Z1532,Z1532⟩,⟨(R u57 Z2490 57),(R (R Z7265 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3263⟩,⟨⟨Z703,(R Z4714 u56 56),Z703,Z703⟩,⟨Z1821,(R Z6726 u6 6),Z1821,Z1821⟩,⟨Z2690,(R Z7747 u98 98),Z2690,Z2690⟩,Z3515⟩,⟨⟨(R Z930 u86 86),Z5366,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z6892 u6 6),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R Z2909 u88 88),Z3824⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4270,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1374 27),Z5799,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2374,(R (R Z7084 u18 18) u30 30),Z2374,Z2374⟩,(R u121 Z3142 121)⟩,⟨⟨Z507,Z4552,Z507,Z507⟩,⟨(R u27 Z1565 27),Z6202,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2580,Z7384,Z2580,Z2580⟩,Z3294⟩,⟨⟨Z739,(R Z5053 u56 56),Z739,Z739⟩,⟨(R (R Z1868 u98 98) u108 108),Z6760,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u101 Z2738 101),(R (R Z7778 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3613⟩,⟨⟨(R u91 Z979 91),(R Z5404 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u121 Z2102 121),(R (R Z6921 u6 6) u30 30),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2937 121),Z3868⟩⟩,⟨⟨⟨Z191,Z4384,Z191,Z191⟩,⟨(R u91 Z1393 91),(R Z5865 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2407,Z7144,Z2407,Z2407⟩,Z3194⟩,⟨⟨Z560,(R Z4608 u56 56),Z560,Z560⟩,⟨(R u80 Z1635 80),(R Z6540 u98 98),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2639,(R Z7538 u18 18),Z2639,Z2639⟩,Z3311⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5151,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u101 Z1898 101),(R (R (R Z6832 u30 30) u44 44) u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2827 u56 56),(R (R (R Z7800 u44 44) u54 54) u108 108),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3668⟩,⟨⟨(R Z1038 u88 88),(R Z5555 u56 56),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2166 u108 108),(R (R (R (R Z6985 u6 6) u30 30) u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u57 Z2953 57),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4156,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1200 u85 85),Z5736,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z2284 37),(R Z7010 u6 6),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4452,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1446,(R (R Z6058 u6 6) u30 30),Z1446,Z1446⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z7209 u18 18),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3234⟩,⟨⟨Z668,Z4672,Z668,Z668⟩,⟨Z1787,(R (R (R Z6642 u44 44) u54 54) u108 108),Z1787,Z1787⟩,⟨Z2678,(R (R (R Z7705 u30 30) u44 44) u108 108),Z2678,Z2678⟩,Z3417⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z5294 u56 56),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u37 Z1974 37),(R (R (R Z6866 u44 44) u54 54) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2886,(R Z7837 u54 54),Z2886,Z2886⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4220,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1344,Z5774,Z1344,Z1344⟩,⟨Z2341,(R Z7029 u6 6),Z2341,Z2341⟩,(R Z3103 u108 108)⟩,⟨⟨Z478,Z4524,Z478,Z478⟩,⟨Z1542,(R Z6086 u6 6),Z1542,Z1542⟩,⟨(R u121 Z2529 121),Z7279,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3268⟩,⟨⟨(R u80 Z708 80),Z4722,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1828,(R Z6734 u18 18),Z1828,Z1828⟩,⟨Z2694,(R (R (R (R Z7751 u44 44) u54 54) u98 98) u108 108),Z2694,Z2694⟩,Z3566⟩,⟨⟨(R Z934 u86 86),Z5376,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z6898 u6 6) u54 54),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u57 Z2916 57),Z3837⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4284,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1380 91),(R Z5843 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2379,(R Z7089 u18 18),Z2379,Z2379⟩,Z3155⟩,⟨⟨Z511,Z4568,Z511,Z511⟩,⟨(R u91 Z1580 91),(R (R Z6364 u18 18) u98 98),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2592 u98 98),(R (R Z7516 u18 18) u30 30),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3298⟩,⟨⟨(R u80 Z751 80),(R Z5084 u56 56),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u37 Z1879 37),Z6773,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2790,Z7785,Z2790,Z2790⟩,Z3620⟩,⟨⟨Z989,(R Z5412 u56 56),Z989,Z989⟩,⟨Z2117,(R (R (R Z6925 u6 6) u44 44) u108 108),Z2117,Z2117⟩,(R u121 Z2941 121),Z3879⟩⟩,⟨⟨⟨(R u72 Z284 72),(R Z4406 u56 56),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u27 Z1398 27),(R Z5954 u6 6),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2415,(R (R Z7154 u44 44) u108 108),Z2415,Z2415⟩,Z3198⟩,⟨⟨(R Z589 u44 44),Z4624,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u80 Z1648 80),(R Z6564 u98 98),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2645,(R Z7544 u18 18),Z2645,Z2645⟩,Z3315⟩,⟨⟨(R u80 Z810 80),Z5156,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u101 Z1903 101),(R Z6844 u98 98),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2834,Z7810,Z2834,Z2834⟩,Z3691⟩,⟨⟨(R u22 (R u21 Z1051 21) 22),Z5571,(R u22 (R u21 Z1051 21) 22),(R u22 (R u21 Z1051 21) 22)⟩,⟨Z2170,(R (R Z6993 u6 6) u98 98),Z2170,Z2170⟩,(R u121 Z2973 121),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4168,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 (R u22 Z1212 22) 24),(R Z5749 u56 56),(R u24 (R u22 Z1212 22) 24),(R u24 (R u22 Z1212 22) 24)⟩,⟨(R u101 Z2307 101),(R (R (R Z7016 u6 6) u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3070⟩,⟨⟨(R u65 Z434 65),Z4468,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1477,(R Z6066 u6 6),Z1477,Z1477⟩,⟨Z2469,(R Z7242 u30 30),Z2469,Z2469⟩,Z3246⟩,⟨⟨Z678,Z4688,Z678,Z678⟩,⟨Z1811,(R Z6714 u6 6),Z1811,Z1811⟩,⟨Z2682,(R (R (R Z7717 u30 30) u44 44) u108 108),Z2682,Z2682⟩,Z3439⟩,⟨⟨(R Z878 u85 85),Z5337,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1995 101),(R Z6871 u54 54),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2891,Z3783⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4240 u56 56),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1352,(R Z5779 u56 56),Z1352,Z1352⟩,⟨(R Z2350 u38 38),(R Z7039 u18 18),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u57 Z3111 57)⟩,⟨⟨Z495,Z4536,Z495,Z495⟩,⟨Z1549,(R Z6098 u6 6),Z1549,Z1549⟩,⟨(R Z2562 u54 54),(R (R Z7310 u18 18) u98 98),(R Z2562 u54 54),(R Z2562 u54 54)⟩,Z3276⟩,⟨⟨(R u80 Z712 80),Z4730,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1837,(R Z6745 u54 54),Z1837,Z1837⟩,⟨Z2698,Z7770,Z2698,Z2698⟩,Z3572⟩,⟨⟨(R u27 Z945 27),Z5381,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u72 Z2056 72),(R (R Z6907 u6 6) u98 98),(R u72 Z2056 72),(R u72 Z2056 72)⟩,(R u57 Z2928 57),Z3858⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4296,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z1384 91),(R Z5849 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2388,(R Z7094 u18 18),Z2388,Z2388⟩,(R Z3181 u30 30)⟩,⟨⟨(R u27 Z531 27),Z4584,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1590 91),(R (R (R Z6376 u18 18) u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2618,(R (R Z7525 u18 18) u98 98),Z2618,Z2618⟩,Z3302⟩,⟨⟨(R u80 Z755 80),(R Z5111 u56 56),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u101 Z1890 101),(R Z6798 u18 18),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2800,Z7790,Z2800,Z2800⟩,Z3637⟩,⟨⟨(R Z1013 u18 18),Z5535,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z2137,(R (R (R Z6949 u6 6) u18 18) u98 98),Z2137,Z2137⟩,(R u121 Z2945 121),Z3883⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z4412,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1402 27),Z5994,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2427,Z7165,Z2427,Z2427⟩,Z3202⟩,⟨⟨(R u80 Z602 80),Z4640,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6580,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2650,(R (R (R Z7548 u18 18) u44 44) u108 108),Z2650,Z2650⟩,Z3337⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z5175,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u101 Z1939 101),(R (R Z6849 u44 44) u108 108),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2841,Z7817,Z2841,Z2841⟩,Z3716⟩,⟨⟨(R u24 (R u21 Z1151 21) 24),Z5616,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R Z2195 u44 44),(R (R Z6997 u6 6) u98 98),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z2977 121),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4178,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5754,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2316 101),(R (R (R Z7020 u6 6) u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3076 u44 44)⟩,⟨⟨(R u65 Z447 65),Z4488,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1499 u85 85),(R (R (R Z6073 u6 6) u44 44) u108 108),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u80 Z2476 80),Z7257,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3258⟩,⟨⟨(R u80 Z699 80),Z4704,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1815,(R (R Z6721 u6 6) u98 98),Z1815,Z1815⟩,⟨Z2686,(R Z7737 u98 98),Z2686,Z2686⟩,Z3460⟩,⟨⟨Z923,(R Z5348 u56 56),Z923,Z923⟩,⟨(R u101 Z1999 101),Z6883,(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2899,Z3789⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4258,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1358,(R Z5784 u56 56),Z1358,Z1358⟩,⟨Z2366,Z7047,Z2366,Z2366⟩,(R u121 Z3132 121)⟩,⟨⟨Z501,Z4544,Z501,Z501⟩,⟨(R u27 Z1554 27),(R (R Z6142 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2568,(R (R Z7363 u44 44) u108 108),Z2568,Z2568⟩,(R Z3288 u56 56)⟩,⟨⟨Z716,Z4988,Z716,Z716⟩,⟨Z1863,(R Z6754 u98 98),Z1863,Z1863⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7774,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3579⟩,⟨⟨(R u91 Z970 91),Z5400,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u57 Z2070 57),(R Z6911 u6 6),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2932 121),Z3862⟩⟩,⟨⟨⟨Z181,Z4312,Z181,Z181⟩,⟨(R u91 Z1389 91),(R Z5853 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2398,(R Z7131 u98 98),Z2398,Z2398⟩,Z3187⟩,⟨⟨(R u91 Z554 91),Z4596,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1597 91),(R (R (R Z6506 u30 30) u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2627,(R (R Z7530 u18 18) u98 98),Z2627,Z2627⟩,Z3307⟩,⟨⟨(R u80 Z760 80),Z5138,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u101 Z1894 101),(R (R Z6803 u18 18) u54 54),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2804 u86 86),Z7796,(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3645⟩,⟨⟨Z1030,(R Z5547 u56 56),Z1030,Z1030⟩,⟨Z2150,(R (R Z6954 u6 6) u18 18),Z2150,Z2150⟩,(R u57 Z2949 57),Z4052⟩⟩,⟨⟨⟨Z352,Z4424,Z352,Z352⟩,⟨(R u91 Z1422 91),Z6014,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2432,(R (R Z7181 u44 44) u108 108),Z2432,Z2432⟩,Z3207⟩,⟨⟨Z618,Z4656,Z618,Z618⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6606,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2657,(R Z7555 u18 18),Z2657,Z2657⟩,Z3352⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z5183 u56 56),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u37 Z1960 37),Z6855,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2850,(R (R Z7822 u44 44) u108 108),Z2850,Z2850⟩,Z3743⟩,⟨⟨(R u24 Z1158 24),Z5710,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2214,(R (R (R Z7002 u6 6) u44 44) u108 108),Z2214,Z2214⟩,(R u121 Z2981 121),Z4128⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27379 ok27379)
