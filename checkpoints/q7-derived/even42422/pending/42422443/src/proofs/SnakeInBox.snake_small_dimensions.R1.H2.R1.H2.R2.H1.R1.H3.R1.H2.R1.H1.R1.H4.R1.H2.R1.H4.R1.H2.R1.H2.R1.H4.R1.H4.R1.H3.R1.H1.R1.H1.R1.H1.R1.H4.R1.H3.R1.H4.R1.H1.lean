import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s35996 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023611969) (lf 7305703371390492999706) (lf 57349)) (node (lf 53328528777241) (lf 1080987063388209219) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592315) (lf 135805524606988) (lf 4362592315) (lf 4362592315)) (node (lf 141302345474209) (lf 9445795890026731372552) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 352267) (lf 3244315) (lf 8191291205416773091360) (lf 352267)) (node (lf 1384489) (lf 9371648634557661675544) (lf 1384489) (lf 1384489)) (node (lf 126458200121478) (lf 936847139521822752) (lf 126458200121478) (lf 126458200121478)) (node (lf 16846282987) (lf 129749620178956) (lf 16846282987) (lf 16846282987))) (node (node (lf 7822230220957885309060) (lf 3424613) (lf 990895278289027114) (lf 7822230220957885309060)) (node (lf 1071961176731410598) (lf 9372080982320913285148) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6241820693) (lf 1062963873282097232) (lf 6241820693) (lf 6241820693)) (node (lf 132507057660081) (lf 8781370833098833657870) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 33537319477269) (lf 963853892469833752) (lf 9445795924111591833670) (lf 33537319477269)) (node (lf 1515577) (lf 9150593984532266614870) (lf 1515577) (lf 1515577)) (node (lf 139103053766869) (lf 7305604282303086018568) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846250171) (lf 8781370836397368541204) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1204363) (lf 141304359002305) (lf 8117504225823265783834) (lf 1204363)) (node (lf 106113677893785) (lf 1008889889079164952) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819226783) (lf 1112497969141694478) (lf 12819226783) (lf 12819226783)) (node (lf 1603340847750594596) (lf 738671705165299724) (lf 1603340847750594596) (lf 1603340847750594596))) (node (node (lf 7600842263877932630150) (lf 3309867) (lf 1062939679261016100) (lf 7600842263877932630150)) (node (lf 101716705222793) (lf 8855301930079440338968) (lf 101716705222793) (lf 101716705222793)) (node (lf 1695883) (lf 936847139790258212) (lf 1695883) (lf 1695883)) (node (lf 69826572574823) (lf 1071960072789655564) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 18143619751945) (lf 3252619) (lf 1062970465587003434) (lf 18143619751945)) (node (lf 132503030849681) (lf 8855446054063609479208) (lf 132503030849681) (lf 132503030849681)) (node (lf 1108003719927611542) (lf 1071986465699643500) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023603) (lf 990869989521440782) (lf 2023603) (lf 2023603))) (node (node (lf 121506840682645) (lf 1080949681804935196) (lf 8781713150650979549278) (lf 121506840682645)) (node (lf 12953526425) (lf 9372081028500401651824) (lf 12953526425) (lf 12953526425)) (node (lf 69825364451359) (lf 8781370829800298774536) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224719069) (lf 1062930883167993876) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1351813) (lf 9482770506747171700928) (lf 7305649331493499338784) (lf 1351813)) (node (lf 2886000675) (lf 1008901983707070510) (lf 2886000675) (lf 2886000675)) (node (lf 141300197744817) (lf 990890334245060628) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007367) (lf 990876586591076364) (lf 15504007367) (lf 15504007367))) (node (node (lf 936845490254913678) (lf 3375425) (lf 9445579732637779984420) (lf 936845490254913678)) (node (lf 7315218469) (lf 9298239960631389061144) (lf 7315218469) (lf 7315218469)) (node (lf 14027448519) (lf 129754385449002) (lf 14027448519) (lf 14027448519)) (node (lf 9372026984762366017710) (lf 1153042459476590604) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 828746454143238280) (lf 3277185) (lf 8117504237917893689392) (lf 828746454143238280)) (node (lf 1482805) (lf 9371954894725486215220) (lf 1482805) (lf 1482805)) (node (lf 991317) (lf 999873890375270408) (lf 991317) (lf 991317)) (node (lf 16712114405) (lf 8781541969884674048014) (lf 16712114405) (lf 16712114405))) (node (node (lf 52228882915343) (lf 1144001176099864606) (lf 52228882915343) (lf 52228882915343)) (node (lf 1126004372998078618) (lf 891811141637423112) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918371161129118) (lf 990866690986557448) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023824991) (lf 9445624759837960749076) (lf 70927023824991) (lf 70927023824991)))) (node (node (node (lf 7305658333200028598407) (lf 3293453) (lf 7305703374689027883040) (lf 7305658333200028598407)) (node (lf 8412526037914533249156) (lf 1117024658647875696) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 1112497969947000858) (lf 581699) (lf 581699)) (node (lf 16712081577) (lf 90162772344844) (lf 16712081577) (lf 16712081577))) (node (node (lf 83418980840616371656237074) (lf 3342673) (lf 8707863092075386617892) (lf 83418980840616371656237074)) (node (lf 61026184060943) (lf 7896071240443822080028) (lf 61026184060943) (lf 61026184060943)) (node (lf 132505178595473) (lf 1153018270220443696) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577380161132323012656) (lf 8707529813608332689422) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 8043492070650799079562) (lf 116557897359444) (lf 8781541995173441486908) (lf 8043492070650799079562)) (node (lf 93696104730989123072213014) (lf 9371954901322555981888) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853147) (lf 5903624711100845686792) (lf 14832853147) (lf 14832853147)) (node (lf 8658034805) (lf 693635709294297108) (lf 8658034805) (lf 8658034805))) (node (node (lf 122606218043535) (lf 1008911878976176192) (lf 122606218043535) (lf 122606218043535)) (node (lf 8389107765) (lf 98417296834572) (lf 8389107765) (lf 8389107765)) (node (lf 6510321697) (lf 8117459179931387346952) (lf 6510321697) (lf 6510321697)) (node (lf 140203773386943) (lf 738675004102967322) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 155655) (lf 70926889525345) (lf 8707655920994969059354) (lf 155655)) (node (lf 10625756950164884652056) (lf 1117024658312331376) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4228341807) (lf 135805658841100) (lf 4228341807) (lf 4228341807)) (node (lf 1153045214564941984) (lf 78068144259084) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1171471) (lf 3440927) (lf 8191345248612301635616) (lf 1171471)) (node (lf 97318121824421) (lf 8855148807692109463576) (lf 97318121824421) (lf 97318121824421)) (node (lf 581641) (lf 999897534305124384) (lf 581641) (lf 581641)) (node (lf 8389501035) (lf 891809487940616204) (lf 8389501035) (lf 8389501035))) (node (node (lf 5838725143) (lf 3162479) (lf 1153024867290284074) (lf 5838725143)) (node (lf 1071961176664227982) (lf 8486466131094915432478) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443482325) (lf 1112519963803762768) (lf 16443482325) (lf 16443482325)) (node (lf 141303419117745) (lf 6936714440123032567822) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 51131384602653) (lf 1080947482781679640) (lf 8781641085360360095824) (lf 51131384602653)) (node (lf 8120639541) (lf 9372026971011221946454) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218653) (lf 8707556831907562078216) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727732019293) (lf 6936714443421567451156) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1089541) (lf 141304358904033) (lf 9445669799132769419290) (lf 1089541)) (node (lf 123708011454621) (lf 954848892573876252) (lf 123708011454621) (lf 123708011454621)) (node (lf 70922862583841) (lf 1112510063769780238) (lf 70922862583841) (lf 70922862583841)) (node (lf 15906676963) (lf 891794094777597964) (lf 15906676963) (lf 15906676963))) (node (node (lf 97316511015049) (lf 3375413) (lf 7305703376888051138596) (lf 97316511015049)) (node (lf 6789194545579406164104) (lf 8855392002071987912728) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128657491869834) (lf 1112510065246175268) (lf 128657491869834) (lf 128657491869834)) (node (lf 110621361578709332567834702) (lf 999907975236206604) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 3825410057) (lf 3449251) (lf 1153051255569743914) (lf 3825410057)) (node (lf 1080969475564880016) (lf 8265105211006091182126) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 712789) (lf 1153052355081388083) (lf 712789) (lf 712789)) (node (lf 1859763) (lf 7305703364793423233038) (lf 1859763) (lf 1859763))) (node (node (lf 990879889489084564) (lf 756691608145297438) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 16711622809) (lf 135798812934152) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424664121374) (lf 6936714436824497684488) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224522429) (lf 7674638249566820237332) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1543626759) (lf 3162371) (lf 8707601881097975398432) (lf 1543626759)) (node (lf 1351717) (lf 1008908580776837178) (lf 1351717) (lf 1351717)) (node (lf 141300197728433) (lf 1112518860265586708) (lf 141300197728433) (lf 141300197728433)) (node (lf 131407143526599) (lf 1153006175592333324) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1812111379) (lf 3506497) (lf 8707755005684329529380) (lf 1812111379)) (node (lf 4094042149) (lf 9372080980121890029592) (lf 4094042149) (lf 4094042149)) (node (lf 14966972615) (lf 891811144321777712) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 1071986461069115404) (lf 1974385) (lf 1974385))) (node (node (lf 32437673631771) (lf 85771235647516) (lf 9445669811227397324848) (lf 32437673631771)) (node (lf 93091568025198314593337364) (lf 9371954898024021098554) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 794649) (lf 5460875831733246869512) (lf 794649) (lf 794649)) (node (lf 16980549845) (lf 8707800029585975410702) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521357615255) (lf 837765197531136046) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311931) (lf 999897532694511624) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510338141) (lf 1152996279987814408) (lf 6510338141) (lf 6510338141)) (node (lf 115457138711704186634616894) (lf 8781587009179482718228) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 92919001325703) (lf 3244303) (lf 8707655924293503942688) (lf 92919001325703)) (node (lf 3154452519) (lf 5829873772398985314328) (lf 3154452519) (lf 3154452519)) (node (lf 1867988) (lf 999897533902471194) (lf 1867988) (lf 1867988)) (node (lf 136354878750888) (lf 936838887815544844) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 117108257235091) (lf 3195229) (lf 9445795905419894161444) (lf 117108257235091)) (node (lf 61026049777679) (lf 8265105201110486532124) (lf 61026049777679) (lf 61026049777679)) (node (lf 131955422773392) (lf 1062952878165819452) (lf 131955422773392) (lf 131955422773392)) (node (lf 132507192107185) (lf 6493947546356924235790) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1286173) (lf 126453502009446) (lf 9445795918614033694780) (lf 1286173)) (node (lf 1515671) (lf 9298276011418640646208) (lf 1515671) (lf 1515671)) (node (lf 14698569883) (lf 6936642379230459625480) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315284664) (lf 7674539170375017906196) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8191210140627843104918) (lf 1135012668542779456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100906021021) (lf 98418102239244) (lf 139100906021021) (lf 139100906021021)) (node (lf 8657838161) (lf 9445624753240890982408) (lf 8657838161) (lf 8657838161)) (node (lf 9445881518900173848766) (lf 8707601877799440515098) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926621089857) (lf 8117414153830718210074) (lf 77978150488493595035746308)) (node (lf 88521357631641) (lf 1144046256076603504) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523341855) (lf 1112470481350590478) (lf 8523341855) (lf 8523341855)) (node (lf 15504023779) (lf 936826793187459084) (lf 15504023779) (lf 15504023779))) (node (node (lf 9961593105863866925062) (lf 3211553) (lf 9445732852826087604256) (lf 9961593105863866925062)) (node (lf 11879653543) (lf 8264898033328603856920) (lf 11879653543) (lf 11879653543)) (node (lf 876623) (lf 1071955128343183392) (lf 876623) (lf 876623)) (node (lf 1135039063399416036) (lf 1062946276330831884) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14429659287) (lf 3309935) (lf 1062958370958917674) (lf 14429659287)) (node (lf 35737416622121) (lf 9371954882630858309662) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098999269653364884) (lf 1112518865097424988) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023669) (lf 8191093037137563779086) (lf 2023669) (lf 2023669))) (node (node (lf 51131384569869) (lf 1143997877564981272) (lf 9445732879214366670928) (lf 51131384569869)) (node (lf 3825541145) (lf 9298240000213807661152) (lf 3825541145) (lf 3825541145)) (node (lf 1135030266232520860) (lf 720650709988802568) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727329366109) (lf 8707601874500905631764) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1409392645) (lf 141304224751841) (lf 8707863086577828479002) (lf 1409392645)) (node (lf 123708011454609) (lf 1116978479159509020) (lf 123708011454609) (lf 123708011454609)) (node (lf 70922862567457) (lf 1071934784022142990) (lf 70922862567457) (lf 70922862567457)) (node (lf 15906676901) (lf 1071938082556772364) (lf 15906676901) (lf 15906676901))) (node (node (lf 114910844559503) (lf 3359031) (lf 8707655926492527198244) (lf 114910844559503)) (node (lf 58827831894059) (lf 8855401009271242670104) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449747535) (lf 1071946878650048548) (lf 7449747535) (lf 7449747535)) (node (lf 110621361574202983892762670) (lf 990906273405468684) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 88520954929289) (lf 3391869) (lf 8781496952580097933360) (lf 88520954929289)) (node (lf 434227) (lf 9372026949020989390894) (lf 434227) (lf 434227)) (node (lf 8120967255) (lf 720650709317550088) (lf 8120967255) (lf 8120967255)) (node (lf 8389599349) (lf 8707655914397899292686) (lf 8389599349) (lf 8389599349))) (node (node (lf 1302559) (lf 837756396606275614) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665770) (lf 806229004821676040) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202833862871) (lf 8191093033839028895752) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104127525053) (lf 9445525680646158417940) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 846764694902751264) (lf 10134560903)) (node (lf 55528894308389) (lf 963886878154211412) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197695649) (lf 1153019920830693396) (lf 141300197695649) (lf 141300197695649)) (node (lf 16711999717) (lf 846764694902669324) (lf 16711999717) (lf 16711999717))) (node (node (lf 10403111059) (lf 3162443) (lf 8191291207615796346916) (lf 10403111059)) (node (lf 7315365937) (lf 8264852999531353325596) (lf 7315365937) (lf 7315365937)) (node (lf 14966972559) (lf 936845487502917680) (lf 14966972559) (lf 14966972559)) (node (lf 70926084202577) (lf 5903624714399380570126) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 85232590831888008332066826) (lf 85771571781660) (lf 9445723854422925869104) (lf 85232590831888008332066826)) (node (lf 101716973625493) (lf 8265105220901695832128) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 639585916695986184) (lf 1794139) (lf 1794139)) (node (lf 16443416757) (lf 8781641049076476379150) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521357582479) (lf 1135002772938129454) (lf 88521357582479) (lf 88521357582479)) (node (lf 8389107771) (lf 1071931485487259656) (lf 8389107771) (lf 8389107771)) (node (lf 6510338129) (lf 8117360100739585015816) (lf 6510338129) (lf 6510338129)) (node (lf 141304358985951) (lf 8781650059574266019860) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 756683911430455428) (lf 3178773) (lf 8707709967489032486944) (lf 756683911430455428)) (node (lf 11745435815) (lf 7084252369413516525592) (lf 11745435815) (lf 11745435815)) (node (lf 15302557828) (lf 1071955127940530202) (lf 15302557828) (lf 15302557828)) (node (lf 7449976939) (lf 1071946878649925644) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108257235077) (lf 3342685) (lf 936845484885409834) (lf 117108257235077)) (node (lf 97318524477583) (lf 9150593952646429409308) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430150867) (lf 999907980940656710) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363537) (lf 9445426598155821203470) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 51129505521691) (lf 138548129915004) (lf 8781587036667273412678) (lf 51129505521691)) (node (lf 1466519) (lf 9150548947436481200212) (lf 1466519) (lf 1466519)) (node (lf 68725987057749) (lf 8707529810309797806088) (lf 68725987057749) (lf 68725987057749)) (node (lf 8523833403) (lf 6051252713483388846100) (lf 8523833403) (lf 8523833403))) (node (node (lf 1318945) (lf 1135023663659057236) (lf 1318945) (lf 1318945)) (node (lf 139100905971869) (lf 135802974158860) (lf 139100905971869) (lf 139100905971869)) (node (lf 123710025212113) (lf 8781587002582412951560) (lf 123710025212113) (lf 123710025212113)) (node (lf 70927023841393) (lf 891797393312661530) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 1335429) (lf 116061638510497148122693696) (lf 8191246166121964421146) (lf 1335429)) (node (lf 123705863954585) (lf 1144052853146370172) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114341567) (lf 98415820488718) (lf 17114341567) (lf 17114341567)) (node (lf 15504007331) (lf 1071934784021839884) (lf 15504007331) (lf 15504007331))) (node (node (lf 96217938927759) (lf 3375401) (lf 891802890870800420) (lf 96217938927759)) (node (lf 11879653541) (lf 8264952076524132401176) (lf 11879653541) (lf 11879653541)) (node (lf 876635) (lf 1112485875990003748) (lf 876635) (lf 876635)) (node (lf 138554573168868) (lf 936852081955274764) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 14429642887) (lf 3482023) (lf 1062963868517138474) (lf 14429642887)) (node (lf 97318524493969) (lf 8265096200508301541416) (lf 97318524493969) (lf 97318524493969)) (node (lf 118211661586583) (lf 1062971569863491678) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007219) (lf 792711602964348942) (lf 2007219) (lf 2007219))) (node (node (lf 103914386186389) (lf 837755301926486044) (lf 8781650099156684619868) (lf 103914386186389)) (node (lf 12416622761) (lf 9372081019704308629600) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701911) (lf 7674566185375712411656) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224768189) (lf 891794094777778196) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 11074084997) (lf 141303956250849) (lf 9445804907121590779930) (lf 11074084997)) (node (lf 8265006124671624741008) (lf 837756401773658142) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 96718788228421268288176160) (lf 806232304161914900) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15906676901) (lf 792718200033984524) (lf 15906676901) (lf 15906676901))) (node (node (lf 114910844690577) (lf 3359035) (lf 8117414159328276348964) (lf 114910844690577)) (node (lf 3288686605) (lf 9150593950447406153752) (lf 3288686605) (lf 3288686605)) (node (lf 5302181903) (lf 135803645329450) (lf 5302181903) (lf 5302181903)) (node (lf 140203773485231) (lf 1153035862406725644) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 101715631349897) (lf 3408255) (lf 8191246178216592326704) (lf 101715631349897)) (node (lf 1482931) (lf 8265006135112823734324) (lf 1482931) (lf 1482931)) (node (lf 8120885273) (lf 846751500762972168) (lf 8120885273) (lf 8120885273)) (node (lf 8389566517) (lf 8117414147233648443406) (lf 8389566517) (lf 8389566517))) (node (node (lf 34636831121423) (lf 1008893187278503966) (lf 34636831121423) (lf 34636831121423)) (node (lf 138001394393243) (lf 98415417835528) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699579551) (lf 792708304429465608) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872513899808129212) (lf 7674737328758622568468) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11208351879) (lf 3178765) (lf 999887084515049504) (lf 11208351879)) (node (lf 125906229469349) (lf 1080987065535823968) (lf 125906229469349) (lf 125906229469349)) (node (lf 9445602264933595545760) (lf 135800021139482) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16711999657) (lf 999887084514967564) (lf 16711999657) (lf 16711999657))) (node (node (lf 29139004497941) (lf 3178833) (lf 8191345250811324891172) (lf 29139004497941)) (node (lf 7315169293) (lf 7084360458003596869660) (lf 7315169293) (lf 7315169293)) (node (lf 7584096337) (lf 1062947930162167856) (lf 7584096337) (lf 7584096337)) (node (lf 70926084186161) (lf 6936642382528994508814) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 120407194837147) (lf 95667176431662) (lf 8781713125362212110384) (lf 120407194837147)) (node (lf 9002857885867424759956) (lf 8412724209487914467392) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6376087579) (lf 8117206978352254140424) (lf 6376087579) (lf 6376087579)) (node (lf 2040055) (lf 9445732842930482954254) (lf 2040055) (lf 2040055))) (node (node (lf 122608365609119) (lf 1008908580441292858) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362575901) (lf 98416222961676) (lf 4362575901) (lf 4362575901)) (node (lf 53332689952801) (lf 9445525674049088651272) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304358756543) (lf 720660605593452570) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1138699) (lf 3326229) (lf 8191246169420499304480) (lf 1138699)) (node (lf 15503515811) (lf 8412417942723020161048) (lf 15503515811) (lf 15503515811)) (node (lf 127008023044231) (lf 1112479278651703328) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040960235) (lf 108856349114380) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822122132367603810436) (lf 3293535) (lf 1071953475719790634) (lf 7822122132367603810436)) (node (lf 131403519221903) (lf 9298239962830412316700) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 1112519963132674118) (lf 14430134419) (lf 14430134419)) (node (lf 16175177937) (lf 7305631307199385174030) (lf 16175177937) (lf 16175177937))) (node (node (lf 33537051025421) (lf 711652313336627224) (lf 8707863110767084290118) (lf 33537051025421)) (node (lf 1368215) (lf 9298239993616737894484) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441861148) (lf 6051225685288554807304) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980598971) (lf 7305631310497920057364) (lf 16980598971) (lf 16980598971))) (node (node (lf 35736342749209) (lf 1135024763170685014) (lf 35736342749209) (lf 35736342749209)) (node (lf 1135012671898730652) (lf 135804450734092) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 123710025113761) (lf 9445723832432693313544) (lf 123710025113761) (lf 123710025113761)) (node (lf 70927023808609) (lf 1062934181702877210) (lf 70927023808609) (lf 70927023808609)))))) (node (node (node (node (node (lf 90117) (lf 70926889590897) (lf 7674638252865355120666) (lf 90117)) (node (lf 53330676293661) (lf 1117015862219309152) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592303) (lf 130849266098188) (lf 4362592303) (lf 4362592303)) (node (lf 141302345375905) (lf 693632409685573644) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1171595) (lf 3277083) (lf 8707800039481580060704) (lf 1171595)) (node (lf 26940786647049) (lf 7822131139562495524888) (lf 26940786647049) (lf 26940786647049)) (node (lf 1035945575865442438) (lf 936836691409895456) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1126030764565946594) (lf 130849266024460) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1237015) (lf 3457381) (lf 999902477677985834) (lf 1237015)) (node (lf 1071953480082833550) (lf 8264925058224903012382) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14832804051) (lf 1112518864292118608) (lf 14832804051) (lf 14832804051)) (node (lf 17248952529) (lf 9445453619753585475598) (lf 17248952529) (lf 17248952529))) (node (node (lf 51129505521685) (lf 1008889885857349643) (lf 9445804931310846591046) (lf 51129505521685)) (node (lf 4362543157) (lf 9298167937122211463254) (lf 4362543157) (lf 4362543157)) (node (lf 121510733455517) (lf 7674539163777948139528) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846119099) (lf 9445453623052120358932) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1335435) (lf 141304358969585) (lf 8191291202118238208026) (lf 1335435)) (node (lf 123705863938201) (lf 1080947483117223960) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114325167) (lf 936847138313863182) (lf 17114325167) (lf 17114325167)) (node (lf 1603345246266892324) (lf 81366679191564) (lf 1603345246266892324) (lf 1603345246266892324))) (node (node (lf 7600842271574581174410) (lf 3359023) (lf 1071946878649974820) (lf 7600842271574581174410)) (node (lf 12416589993) (lf 9371810764144247308312) (lf 12416589993) (lf 12416589993)) (node (lf 1925339) (lf 936838890433151012) (lf 1925339) (lf 1925339)) (node (lf 69826572574767) (lf 1153024867290284044) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2214797333) (lf 3375481) (lf 1062971565098647594) (lf 2214797333)) (node (lf 106114751733905) (lf 9150593959243499175976) (lf 106114751733905) (lf 106114751733905)) (node (lf 1108007568553853078) (lf 1112519965682810988) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056403) (lf 1062927584633110542) (lf 2056403) (lf 2056403))) (node (node (lf 121508719763613) (lf 1116978478823964700) (lf 9445795937305731367006) (lf 121508719763613)) (node (lf 16711688377) (lf 9372081032898448162936) (lf 16711688377) (lf 16711688377)) (node (lf 69825364418591) (lf 9445453616455050592264) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224719037) (lf 1071938082556952596) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1105927) (lf 9482770506746634698944) (lf 7674584212968361459744) (lf 1105927)) (node (lf 11208532131) (lf 1116988374764159022) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744801) (lf 1112510064172433428) (lf 141300197744801) (lf 141300197744801)) (node (lf 16040911047) (lf 999883785980035084) (lf 16040911047) (lf 16040911047))) (node (node (lf 936845490254913672) (lf 3408193) (lf 7674737337554715590692) (lf 936845490254913672)) (node (lf 4093992973) (lf 9372026936926361485336) (lf 4093992973) (lf 4093992973)) (node (lf 14966989007) (lf 130849266098218) (lf 14966989007) (lf 14966989007)) (node (lf 8855513644349823500462) (lf 1062971565098647564) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 828750302635278472) (lf 3309953) (lf 8191291214212866113584) (lf 828750302635278472)) (node (lf 31339638464533) (lf 9150666023434607001652) (lf 31339638464533) (lf 31339638464533)) (node (lf 696345) (lf 1062924286097981448) (lf 696345) (lf 696345)) (node (lf 16712114389) (lf 9445624756539425865742) (lf 16712114389) (lf 16712114389))) (node (node (lf 86440483642843358226989070) (lf 783718703467708456) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1548349) (lf 936847137911209992) (lf 1548349) (lf 1548349)) (node (lf 9371954918370892693662) (lf 999873890375516168) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023726687) (lf 8117504222524730900500) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1122313) (lf 3326221) (lf 7674638256163890004000) (lf 1122313)) (node (lf 1026919682161262724) (lf 1144046256412147824) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 680003) (lf 936847139119169562) (lf 680003) (lf 680003)) (node (lf 136355549855972) (lf 792723697592205324) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 83418980840614172431630340) (lf 3162451) (lf 8781650068370359042084) (lf 83418980840614172431630340)) (node (lf 25841409253391) (lf 8265006121918684200988) (lf 25841409253391) (lf 25841409253391)) (node (lf 132506252353681) (lf 1153019922709741616) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577380161132188794928) (lf 8781316789903305113614) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 8043618172539944263818) (lf 117657408987222) (lf 8707800054874742849596) (lf 8043618172539944263818)) (node (lf 1515699) (lf 9150666030031676768320) (lf 1515699) (lf 1515699)) (node (lf 14967070931) (lf 6051198663690790535176) (lf 14967070931) (lf 14967070931)) (node (lf 13872528070710259515448) (lf 6493947549655459119124) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 122608365592719) (lf 1080969473014235200) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557187741) (lf 135800692178956) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010313297) (lf 8191246156226359771144) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445881521099734106334) (lf 6493992588950267789338) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 548871) (lf 70926889525313) (lf 8781442897289941483546) (lf 548871)) (node (lf 10625756967207516225564) (lf 1117024657037197379) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4228341791) (lf 140749501890572) (lf 4228341791) (lf 4228341791)) (node (lf 9445746397716005126304) (lf 792711602964119564) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 43433863667727) (lf 3490079) (lf 8707854082677108604960) (lf 43433863667727)) (node (lf 92919941079177) (lf 9150296712871999160344) (lf 92919941079177) (lf 92919941079177)) (node (lf 663561) (lf 1062947929088426016) (lf 663561) (lf 663561)) (node (lf 8389533805) (lf 936845484885409804) (lf 8389533805) (lf 8389533805))) (node (node (lf 10268893331) (lf 3211631) (lf 936857579513495594) (lf 10268893331)) (node (lf 1450033) (lf 8855401012569777553438) (lf 1450033) (lf 1450033)) (node (lf 14832803989) (lf 1153057308252569680) (lf 14832803989) (lf 14832803989)) (node (lf 9445818464107209818288) (lf 7305649321597894688782) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 33537050976269) (lf 1080947480969371672) (lf 9445723872015111913552) (lf 33537050976269)) (node (lf 4362543145) (lf 9371972933313251541088) (lf 4362543145) (lf 4362543145)) (node (lf 139103053717661) (lf 8781343808202534502408) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889492573) (lf 7305649324896429572116) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 872488965) (lf 141304358904001) (lf 8707854079378573721626) (lf 872488965)) (node (lf 106113677861009) (lf 963856091828633628) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738222010401) (lf 999897533097164814) (lf 35738222010401) (lf 35738222010401)) (node (lf 15369789605) (lf 936830091722391564) (lf 15369789605) (lf 15369789605))) (node (node (lf 114908697059465) (lf 3391797) (lf 7674638258362913259556) (lf 114908697059465)) (node (lf 3959808043) (lf 9150539907251877609496) (lf 3959808043) (lf 3959808043)) (node (lf 1695823) (lf 999897534573559844) (lf 1695823) (lf 1695823)) (node (lf 110620845065368920025317422) (lf 1062958370958917644) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 84626873552489231146975240) (lf 3187075) (lf 7305757426680649449520) (lf 84626873552489231146975240)) (node (lf 8855301943827497287824) (lf 8855446057362144362542) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8120885333) (lf 639585914816921608) (lf 8120885333) (lf 8120885333)) (node (lf 1728691) (lf 7674638246268285353998) (lf 1728691) (lf 1728691))) (node (node (lf 990895282853224602) (lf 783713205909569566) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9150449853405299277976) (lf 806222407751811080) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105785658228184424395685918) (lf 7305649318299359805448) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 139104664527069) (lf 8117360107336654782484) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2617368583) (lf 3195139) (lf 8781388857392947822624) (lf 2617368583)) (node (lf 6778298403) (lf 1008911879311720512) (lf 6778298403) (lf 6778298403)) (node (lf 141300197728417) (lf 1071938082557026324) (lf 141300197728417) (lf 141300197728417)) (node (lf 131407143297191) (lf 738678302235164684) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10134659219) (lf 3522881) (lf 8781541981979301953572) (lf 10134659219)) (node (lf 3288637453) (lf 6862900449926877265948) (lf 3288637453) (lf 3288637453)) (node (lf 16040714439) (lf 1112497971423395888) (lf 16040714439) (lf 16040714439)) (node (lf 70926084202605) (lf 1153051255569743884) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 50031738724379) (lf 105562444947520) (lf 8191345257408394657840) (lf 50031738724379)) (node (lf 93091568007182266614972436) (lf 8855392024062220468288) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8120967193) (lf 5682236760618164142088) (lf 8120967193) (lf 8120967193)) (node (lf 16980549813) (lf 8781587005880947834894) (lf 16980549813) (lf 16980549813))) (node (node (lf 88521357615247) (lf 864786795295408174) (lf 88521357615247) (lf 88521357615247)) (node (lf 4094124085) (lf 1112511162878771208) (lf 4094124085) (lf 4094124085)) (node (lf 53332690051153) (lf 6936768480020026228744) (lf 53332690051153) (lf 53332690051153)) (node (lf 115457138711701987074490430) (lf 8707854076080038838292) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 92919001325701) (lf 3260687) (lf 8781442900588476366880) (lf 92919001325701)) (node (lf 6912548903) (lf 6420169582758764707864) (lf 6912548903) (lf 6912548903)) (node (lf 1736836) (lf 1112511164086730778) (lf 1736836) (lf 1736836)) (node (lf 136355549855912) (lf 990882084149297164) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 117108525670547) (lf 3244381) (lf 9445804912619148918820) (lf 117108525670547)) (node (lf 61027123585039) (lf 8855401011470265925660) (lf 61027123585039) (lf 61027123585039)) (node (lf 1080987069898670224) (lf 1071960072789655603) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17248952559) (lf 7305604285601620901902) (lf 17248952559) (lf 17248952559))) (node (node (lf 18143888236565) (lf 131951060148336) (lf 8117504250012521594950) (lf 18143888236565)) (node (lf 2023609) (lf 9372062987713613070400) (lf 2023609) (lf 2023609)) (node (lf 16846119067) (lf 7305577260705321746440) (lf 16846119067) (lf 16846119067)) (node (lf 2056315) (lf 8117261028144852451348) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843104910) (lf 1144019867797536832) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557138589) (lf 135801497583628) (lf 106115557138589) (lf 106115557138589)) (node (lf 6510223393) (lf 8117504215927661133832) (lf 6510223393) (lf 6510223393)) (node (lf 9408965512754617893054) (lf 8781388854094412939290) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1106053) (lf 70926620958785) (lf 8781496940485470027802) (lf 1106053)) (node (lf 88521357631633) (lf 1144046255204073539) (lf 88521357631633) (lf 88521357631633)) (node (lf 12953575611) (lf 806229005224329230) (lf 12953575611) (lf 12953575611)) (node (lf 15772459235) (lf 990869989521211404) (lf 15772459235) (lf 15772459235))) (node (node (lf 9961593105864873598986) (lf 3244321) (lf 8781713116566119088160) (lf 9961593105864873598986)) (node (lf 11342766217) (lf 8855193843688383250456) (lf 11342766217) (lf 11342766217)) (node (lf 647179) (lf 1153019921635999776) (lf 647179) (lf 647179)) (node (lf 131957302051044) (lf 1071953475719790604) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 14429642899) (lf 3375473) (lf 1071965570347876394) (lf 14429642899)) (node (lf 62126769446959) (lf 9150666011339979096094) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 1071977664975962163) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 8707601871202370748430) (lf 2056437) (lf 2056437))) (node (node (lf 88521223397525) (lf 711654512359882780) (lf 8781713142954398154832) (lf 88521223397525)) (node (lf 8120639529) (lf 9372026976508780085344) (lf 8120639529) (lf 8120639529)) (node (lf 1135028616763703452) (lf 6493974564656153624584) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68726792364093) (lf 8781388850795878055956) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2483134469) (lf 141304224751809) (lf 8781650062872800903194) (lf 2483134469)) (node (lf 7084274890716363292816) (lf 1134992877669023772) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 70922862534689) (lf 1071955127135223822) (lf 70922862534689) (lf 70922862534689)) (node (lf 2007269) (lf 720660604922314764) (lf 2007269) (lf 2007269))) (node (node (lf 97317584773257) (lf 3408183) (lf 8781442902787499622436) (lf 97317584773257)) (node (lf 90068884532267569981440010) (lf 9150548914451132366872) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465167) (lf 1153019921904435236) (lf 5436465167) (lf 5436465167)) (node (lf 132507192090799) (lf 999913472794427404) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 88520954912905) (lf 3416479) (lf 9445579739234849751088) (lf 88520954912905)) (node (lf 483379) (lf 7084387492795500675124) (lf 483379) (lf 483379)) (node (lf 6510272537) (lf 738665108095467528) (lf 6510272537) (lf 6510272537)) (node (lf 8121131093) (lf 8781442890692871716878) (lf 8121131093) (lf 8121131093))) (node (node (lf 18144022454287) (lf 864777999202385950) (lf 18144022454287) (lf 18144022454287)) (node (lf 94905178124558541550665754) (lf 1112473779482869768) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025162911) (lf 8707601867903835865096) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445872513900345131228) (lf 8117414150532183326740) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11208302727) (lf 3178761) (lf 891800691847544864) (lf 11208302727)) (node (lf 6778429477) (lf 1117009265485086804) (lf 6778429477) (lf 6778429477)) (node (lf 141300197630113) (lf 806232304564568090) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504023721) (lf 891800691847462924) (lf 15504023721) (lf 15504023721))) (node (node (lf 14161240211) (lf 3195211) (lf 8707800041680603316260) (lf 14161240211)) (node (lf 7315267597) (lf 8855148809891132719132) (lf 7315267597) (lf 7315267597)) (node (lf 16040714383) (lf 1112503468981616688) (lf 16040714383) (lf 16040714383)) (node (lf 70926084202545) (lf 6051198666989325418510) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 85232590957989897477251082) (lf 86871083409438) (lf 8707863098672456384560) (lf 85232590957989897477251082)) (node (lf 134702591025317) (lf 8855401031261475225664) (lf 134702591025317) (lf 134702591025317)) (node (lf 6376104027) (lf 6493893499862860808200) (lf 6376104027) (lf 6376104027)) (node (lf 991351) (lf 9445723835731228196878) (lf 991351) (lf 991351))) (node (node (lf 122606352326807) (lf 1144009972192886830) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570860061) (lf 1071955126732570632) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838175) (lf 8191147077034557440008) (lf 8657838175) (lf 8657838175)) (node (lf 141304358985919) (lf 8781713109969049321492) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 756688309476966532) (lf 3195157) (lf 8781496943784004911136) (lf 756688309476966532)) (node (lf 11342766215) (lf 7822122132363240767512) (lf 11342766215) (lf 11342766215)) (node (lf 1630279) (lf 1112519960179884058) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 1153011673150554124) (lf 8255283307) (lf 8255283307))) (node (node (lf 117110136316053) (lf 3162463) (lf 990888681219162154) (lf 117110136316053)) (node (lf 131403519221927) (lf 9298167905236374257692) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698586323) (lf 1062958375723958342) (lf 14698586323) (lf 14698586323)) (node (lf 141303419363505) (lf 6051252710184853962766) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 15944730714125) (lf 139647641542782) (lf 9445669823322025230406) (lf 15944730714125)) (node (lf 1564839) (lf 9371909876321398472788) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441861204) (lf 8781316786604770230280) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114833147) (lf 720657307058569236) (lf 17114833147) (lf 17114833147))) (node (node (lf 18144022470681) (lf 1008923973604081750) (lf 18144022470681) (lf 18144022470681)) (node (lf 864795044787683484) (lf 114361222430732) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 141302345490653) (lf 8191345235418162102280) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023841377) (lf 936833390257455130) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1138823) (lf 141304359002361) (lf 8707755000186771390490) (lf 1138823)) (node (lf 106113677910161) (lf 702645114417414168) (lf 106113677910161) (lf 106113677910161)) (node (lf 12819325103) (lf 1112485874513608718) (lf 12819325103) (lf 12819325103)) (node (lf 15772442787) (lf 1152999578522468364) (lf 15772442787) (lf 15772442787))) (node (node (lf 113810124972175) (lf 3408169) (lf 936838887815594020) (lf 113810124972175)) (node (lf 101716168319113) (lf 8412526029114077249560) (lf 101716168319113) (lf 101716168319113)) (node (lf 12175328519692063621130) (lf 846775147242684452) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1957999) (lf 990895278289027084) (lf 1957999) (lf 1957999))) (node (node (lf 7895918115861830975622) (lf 3539313) (lf 1071971067906097194) (lf 7895918115861830975622)) (node (lf 132503030849705) (lf 9150539916047970631720) (lf 132503030849705) (lf 132503030849705)) (node (lf 122609976533143) (lf 1071978764487606323) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056439) (lf 846754799298101262) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230805) (lf 864776899690758172) (lf 9445732885811436437596) (lf 121506572230805)) (node (lf 12416622745) (lf 9150666049822886068324) (lf 12416622745) (lf 12416622745)) (node (lf 53332690001951) (lf 8117288043145546956808) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105067180253) (lf 936830091722571796) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1122437) (lf 141303956250817) (lf 738678302637850656) (lf 1122437)) (node (lf 8265006124671490523280) (lf 963857191340261406) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 96718788228421268019740704) (lf 806234503185203220) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16443547813) (lf 846761396367736844) (lf 16443547813) (lf 16443547813))) (node (node (lf 792721505079378056) (lf 3391803) (lf 8191201135623248773156) (lf 792721505079378056)) (node (lf 7315267627) (lf 9298167903037351002136) (lf 7315267627) (lf 7315267627)) (node (lf 7449862223) (lf 120958292295722) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 999920069864292364) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6789122479188201341064) (lf 3441023) (lf 8707755012281399296048) (lf 6789122479188201341064)) (node (lf 1532083) (lf 9298023803242437673012) (lf 1532083) (lf 1532083)) (node (lf 794709) (lf 891787497707765768) (lf 794709) (lf 794709)) (node (lf 7852564533) (lf 8117459183229922230286) (lf 7852564533) (lf 7852564533))) (node (node (lf 52229017165839) (lf 1080950781316562974) (lf 52229017165839) (lf 52229017165839)) (node (lf 855787295844221082) (lf 806241099449761800) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918371161194702) (lf 846751500763217928) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9335178535360133824700) (lf 8117459186528457113620) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355835527) (lf 3195149) (lf 1062937480237760544) (lf 13355835527)) (node (lf 810740302977712260) (lf 1117015862554853472) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 9445602264933595480224) (lf 1112485875318915098) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16712081637) (lf 1062937480237678604) (lf 16712081637) (lf 16712081637))) (node (node (lf 46732801155093) (lf 3211601) (lf 8707854084876131860516) (lf 46732801155093)) (node (lf 7315365901) (lf 8264952078723155656732) (lf 7315365901) (lf 7315365901)) (node (lf 1513271053890756686) (lf 1112518862144634928) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129722499121) (lf 7305577264003856629774) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 102814874558611) (lf 98965711314996) (lf 9445795912016963928112) (lf 102814874558611)) (node (lf 9002839869819446395028) (lf 8855446067257749012544) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967087323) (lf 8190993954647226564616) (lf 14967087323) (lf 14967087323)) (node (lf 2089207) (lf 8781713106670514438158) (lf 2089207) (lf 2089207))) (node (node (lf 87421577519247) (lf 1135009370007896122) (lf 87421577519247) (lf 87421577519247)) (node (lf 8389140541) (lf 98416625664012) (lf 8389140541) (lf 8389140541)) (node (lf 70925010329633) (lf 7305757404690416893960) (lf 70925010329633) (lf 70925010329633)) (node (lf 140204578824415) (lf 6936696432321592819738) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 106507) (lf 3424537) (lf 8707755003485306273824) (lf 106507)) (node (lf 11745419399) (lf 8855139800492854706200) (lf 11745419399) (lf 11745419399)) (node (lf 126458200178887) (lf 806241101060374560) (lf 126458200178887) (lf 126458200178887)) (node (lf 15906726115) (lf 114354578341900) (lf 15906726115) (lf 15906726115))) (node (node (lf 7822230220957885309074) (lf 3318163) (lf 1153018270220419114) (lf 7822230220957885309074)) (node (lf 131403384938639) (lf 9372026939125384740892) (lf 131403384938639) (lf 131403384938639)) (node (lf 981902380739747986) (lf 990906279244038224) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16175177905) (lf 7674566188674247294990) (lf 16175177905) (lf 16175177905))) (node (node (lf 51129237069837) (lf 783709907374686232) (lf 8781650087062056714310) (lf 51129237069837)) (node (lf 2023591) (lf 9372026969911710318676) (lf 2023591) (lf 2023591)) (node (lf 12839492372788973043740) (lf 693629112224530440) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114816747) (lf 7674566191972782178324) (lf 17114816747) (lf 17114816747))) (node (node (lf 53328528793625) (lf 1035951068926492768) (lf 53328528793625) (lf 53328528793625)) (node (lf 1135011022429913244) (lf 122057803939852) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 141302345490593) (lf 8707863076682223829000) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023808577) (lf 1071941381091835930) (lf 70927023808577) (lf 70927023808577)))))) (node (node (node (node (node (lf 155653) (lf 70926889590881) (lf 8117360110635189665818) (lf 155653)) (node (lf 53330676293657) (lf 1135030260728823904) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592287) (lf 130853897093132) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942032) (lf 720654007852449804) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1269899) (lf 3326235) (lf 8781587015776552484896) (lf 1269899)) (node (lf 10920724719606218145828) (lf 7895918115857467949080) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 663623) (lf 1112503467907874848) (lf 663623) (lf 663623)) (node (lf 1941613) (lf 140746078633996) (lf 1941613) (lf 1941613))) (node (node (lf 2080579607) (lf 3195245) (lf 1062952873400696874) (lf 2080579607)) (node (lf 1071961176731410574) (lf 8265006123018195828766) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 121510330785941) (lf 1071971067906097203) (lf 121510330785941) (lf 121510330785941)) (node (lf 17248952497) (lf 738668407033200654) (lf 17248952497) (lf 17248952497))) (node (node (lf 33537319477261) (lf 1008889888743620632) (lf 8191345275000580702288) (lf 33537319477261)) (node (lf 3825639465) (lf 9371954913417183887446) (lf 3825639465) (lf 3825639465)) (node (lf 139103322218709) (lf 8117261021547782684680) (lf 139103322218709) (lf 139103322218709)) (node (lf 9372081034554964132026) (lf 738671705568083988) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1335443) (lf 141304358969569) (lf 8707800036183045177370) (lf 1335443)) (node (lf 106113677893777) (lf 1143997877900525592) (lf 106113677893777) (lf 106113677893777)) (node (lf 17114325151) (lf 1112503466699915278) (lf 17114325151) (lf 17114325151)) (node (lf 15906676963) (lf 792714901499052044) (lf 15906676963) (lf 15906676963))) (node (node (lf 7600842271574514024582) (lf 3440943) (lf 1153011673150603300) (lf 7600842271574514024582)) (node (lf 11879653513) (lf 7896161310237346398232) (lf 11879653513) (lf 11879653513)) (node (lf 1794187) (lf 1112503468176310308) (lf 1794187) (lf 1794187)) (node (lf 69826438324327) (lf 936857579513495564) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1677893641) (lf 3408249) (lf 1153043558988234794) (lf 1677893641)) (node (lf 864788446912512144) (lf 9298167911833444024360) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 9076798001593970114710) (lf 1153051258992459884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056371) (lf 1071934784022069262) (lf 2056371) (lf 2056371))) (node (node (lf 121508719730837) (lf 1134992877333479452) (lf 9445804952201567518828) (lf 121508719730837)) (node (lf 12416524441) (lf 135805658841139) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424664186958) (lf 738665108498317320) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224653533) (lf 6936768486617095995412) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1006706695) (lf 9482770504547611443392) (lf 8117306070738196004896) (lf 1006706695)) (node (lf 15235063971) (lf 1144009972528431150) (lf 15235063971) (lf 15235063971)) (node (lf 106115557171377) (lf 999897533499818004) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911015) (lf 1062934181702746124) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 3440961) (lf 8117459195324550135844) (lf 1204243)) (node (lf 7315365931) (lf 9298275989428408090648) (lf 7315365931) (lf 7315365931)) (node (lf 16040730831) (lf 846775148047990832) (lf 16040730831) (lf 16040730831)) (node (lf 9372026984762365821102) (lf 1071978764487606284) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 828750302635262088) (lf 9664815171) (lf 8707800048277673082928) (lf 828750302635262088)) (node (lf 33538661720085) (lf 9298023806540972556346) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120868889) (lf 1071931485486940168) (lf 8120868889) (lf 8120868889)) (node (lf 16712114357) (lf 8117504219226196017166) (lf 16712114357) (lf 16712114357))) (node (node (lf 86441664369572614550765582) (lf 864783496760524840) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 35738222026805) (lf 1112503466297262088) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371950412022486253726) (lf 1062924286098227208) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 115457138711704186634747998) (lf 8191291198819703324692) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 2751668233) (lf 3162383) (lf 8117360113933724549152) (lf 2751668233)) (node (lf 1026919682362613892) (lf 1144050654458658936) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 811075) (lf 1112503467505221658) (lf 811075) (lf 811075)) (node (lf 1117024664420122792) (lf 846766893925957644) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 83418980840616371454885892) (lf 3227993) (lf 9445732855025110859812) (lf 83418980840616371454885892)) (node (lf 34637770743823) (lf 8855301932278463594524) (lf 34637770743823) (lf 34637770743823)) (node (lf 131956429430990) (lf 1153018270221000752) (lf 131956429430990) (lf 131956429430990)) (node (lf 16175194349) (lf 9445399576558056931342) (lf 16175194349) (lf 16175194349))) (node (node (lf 8043618171440365453450) (lf 123154967126112) (lf 8781641074365243818044) (lf 8043618171440365453450)) (node (lf 1564857) (lf 9298239982621621616704) (lf 1564857) (lf 1564857)) (node (lf 16846151899) (lf 666607514460258312) (lf 16846151899) (lf 16846151899)) (node (lf 17249018101) (lf 6936669407425293664276) (lf 17249018101) (lf 17249018101))) (node (node (lf 7010483411371519295630) (lf 1080969471201927232) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472891) (lf 12012830732) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332555735073) (lf 8707754990291166740488) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445881521099734106302) (lf 7674584209669826576410) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 286739) (lf 70926889394241) (lf 9445525683944693301274) (lf 286739)) (node (lf 10625756967207516225560) (lf 1135039056821846128) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4228243487) (lf 140754065293324) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564843680) (lf 846754799297871884) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 9961448981879698046982) (lf 3522847) (lf 8781641058972081029152) (lf 9961448981879698046982)) (node (lf 11342766245) (lf 9297870665461944008728) (lf 11342766245) (lf 11342766245)) (node (lf 647235) (lf 1112518861070893088) (lf 647235) (lf 647235)) (node (lf 13429788193594314408036) (lf 990888681219162124) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10671562903) (lf 3260783) (lf 990900775847247914) (lf 10671562903)) (node (lf 3288719401) (lf 9371909846634584522782) (lf 3288719401) (lf 3288719401)) (node (lf 134705007206549) (lf 999920075568562268) (lf 134705007206549) (lf 134705007206549)) (node (lf 958563) (lf 7674584203072756809742) (lf 958563) (lf 958563))) (node (node (lf 51129237020685) (lf 1116976279800709144) (lf 8707863116264642429008) (lf 51129237020685)) (node (lf 4362543129) (lf 9298194964217533874272) (lf 4362543129) (lf 4362543129)) (node (lf 1135030266232520916) (lf 9445426594857286320136) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70926889492541) (lf 7674584206371291693076) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1409359877) (lf 141304358772929) (lf 8781641055673546145818) (lf 1409359877)) (node (lf 123705863905425) (lf 1008892088102420508) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738221944865) (lf 1112511163281424398) (lf 35738221944865) (lf 35738221944865)) (node (lf 16443613413) (lf 990873288056143884) (lf 16443613413) (lf 16443613413))) (node (node (lf 97317584773263) (lf 3424565) (lf 8117360116132747804708) (lf 97317584773263)) (node (lf 7181033515) (lf 9371900836136794882072) (lf 7181033515) (lf 7181033515)) (node (lf 5436465223) (lf 1062947929356861476) (lf 5436465223) (lf 5436465223)) (node (lf 110621361578709332567638062) (lf 1071965570347876364) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 88520954929301) (lf 3219847) (lf 8117414165925346115632) (lf 88520954929301)) (node (lf 1080969475564830864) (lf 9150593962542034059310) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 5839167513) (lf 666607512983797768) (lf 5839167513) (lf 5839167513)) (node (lf 9224480056518695862450) (lf 8117360104038119899150) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 990895282651873428) (lf 810734803673841694) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1531963) (lf 1112467182413004808) (lf 1531963) (lf 1531963)) (node (lf 123710025195735) (lf 7674584199774221926408) (lf 123710025195735) (lf 123710025195735)) (node (lf 139104664527037) (lf 8707655917696434176020) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 9445471644047699640352) (lf 4764852231)) (node (lf 3557105701) (lf 1116998270368809024) (lf 3557105701) (lf 3557105701)) (node (lf 106115288670369) (lf 1071955127537877012) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870067985174806694) (lf 87963749056524) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403094675) (lf 3547567) (lf 9445624768634053771300) (lf 10403094675)) (node (lf 7315267621) (lf 7084261378811794538524) (lf 7315267621) (lf 7315267621)) (node (lf 13893165199) (lf 936845484885434416) (lf 13893165199) (lf 13893165199)) (node (lf 62129856946257) (lf 1153052355081388044) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 50031738740763) (lf 83572548526104) (lf 8707854091473201627184) (lf 50031738740763)) (node (lf 103916265447589) (lf 9298113881832055013440) (lf 103916265447589) (lf 103916265447589)) (node (lf 991257) (lf 5903597689503081414664) (lf 991257) (lf 991257)) (node (lf 16443547861) (lf 9445669792535699652622) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014166282395) (lf 1008901983371526190) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570860085) (lf 1062947927477813256) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329693) (lf 7305703361494888349704) (lf 70925010329693) (lf 70925010329693)) (node (lf 115457101795695841518534718) (lf 8781641052375011262484) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 92919001391241) (lf 3293455) (lf 9445525687243228184608) (lf 92919001391241)) (node (lf 6912598055) (lf 6641530511643681980440) (lf 6912598055) (lf 6912598055)) (node (lf 1867908) (lf 1062947928685772826) (lf 1867908) (lf 1867908)) (node (lf 136355549839528) (lf 999889283538255884) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 99516339658901) (lf 3277149) (lf 846773490995822634) (lf 99516339658901)) (node (lf 91277957943850287122169870) (lf 9371909845535072895004) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131956429430928) (lf 1112503470458011718) (lf 131956429430928) (lf 131956429430928)) (node (lf 16175194321) (lf 7674539167076483022862) (lf 16175194321) (lf 16175194321))) (node (node (lf 18143888236557) (lf 131951059927107) (lf 8191291226307494019142) (lf 18143888236557)) (node (lf 1564851) (lf 9372081002112122585152) (lf 1564851) (lf 1564851)) (node (lf 9224371956933029675162) (lf 7674512142180183867400) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523849851) (lf 8707556838504631844884) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191210140627843072142) (lf 1008922874092453972) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139101174472885) (lf 103366105989132) (lf 139101174472885) (lf 139101174472885)) (node (lf 8657838113) (lf 8191291192222633558024) (lf 8657838113) (lf 8657838113)) (node (lf 2105473) (lf 792718200034115610) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1138821) (lf 70926084087873) (lf 7674737332057157451802) (lf 1138821)) (node (lf 123705863954589) (lf 1135043454868357240) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575599) (lf 806232303759261710) (lf 12953575599) (lf 12953575599)) (node (lf 15369789603) (lf 999877188910170124) (lf 15369789603) (lf 15369789603))) (node (node (lf 81605370723245044522893318) (lf 3277089) (lf 792723697592254500) (lf 81605370723245044522893318)) (node (lf 101716705222821) (lf 8264925054926368129048) (lf 101716705222821) (lf 101716705222821)) (node (lf 745539) (lf 98417296883748) (lf 745539) (lf 745539)) (node (lf 138554573168874) (lf 1153018270220419084) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 10671546503) (lf 3441009) (lf 990906273405468714) (lf 10671546503)) (node (lf 4362477609) (lf 9372026940224896368670) (lf 4362477609) (lf 4362477609)) (node (lf 6376054855) (lf 1071977669606621276) (lf 6376054855) (lf 6376054855)) (node (lf 2007267) (lf 8781388847497343172622) (lf 2007267) (lf 2007267))) (node (node (lf 103914654638235) (lf 783712106397941788) (lf 9445795929609149972560) (lf 103914654638235)) (node (lf 8120639513) (lf 9298276029010826690656) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232471708) (lf 6936696422425988169736) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 114852675792889672658419772) (lf 792714901499232276) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2483200005) (lf 141304224686273) (lf 8781713113267584204826) (lf 2483200005)) (node (lf 8265006124671624773784) (lf 1144000076923781148) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862469153) (lf 1153019920428040206) (lf 70922862469153) (lf 70922862469153)) (node (lf 1876133) (lf 738675003700232204) (lf 1876133) (lf 1876133))) (node (node (lf 114909770817673) (lf 3424567) (lf 9445525689442251440164) (lf 114909770817673)) (node (lf 3288686629) (lf 9298122867041077215256) (lf 3288686629) (lf 3288686629)) (node (lf 6375989319) (lf 98418102239274) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735783) (lf 1062963868517138444) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 101715631349909) (lf 3359103) (lf 7674737344151785357360) (lf 101715631349909)) (node (lf 417827) (lf 8264979113515059462196) (lf 417827) (lf 417827)) (node (lf 991319) (lf 74769609359368) (lf 991319) (lf 991319)) (node (lf 8121131061) (lf 9445525677347623534606) (lf 8121131061) (lf 8121131061))) (node (node (lf 52229017165851) (lf 954849991749959710) (lf 52229017165851) (lf 52229017165851)) (node (lf 105016045559963) (lf 806232303356608520) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862815) (lf 8781388844198808289288) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345131196) (lf 8707709960891962720276) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13355786375) (lf 3227913) (lf 936836688792338464) (lf 13355786375)) (node (lf 99517145063587) (lf 1008923973939626070) (lf 99517145063587) (lf 99517145063587)) (node (lf 7121298999747529801888) (lf 806234503587856410) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16712081639) (lf 936836688792256524) (lf 16712081639) (lf 16712081639))) (node (node (lf 7748434236364146507923) (lf 3260747) (lf 8781587017975575740452) (lf 7748434236364146507923)) (node (lf 4093943821) (lf 9150296715071022415900) (lf 4093943821) (lf 4093943821)) (node (lf 8781650092566125265038) (lf 1112510066051481648) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856716849) (lf 666610812995141646) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85232590957988797898440714) (lf 86871082819614) (lf 8781650074967428808752) (lf 85232590957988797898440714)) (node (lf 103915996881045) (lf 9150548936441364922432) (lf 103915996881045) (lf 103915996881045)) (node (lf 8255152219) (lf 6936615357632695353352) (lf 8255152219) (lf 8255152219)) (node (lf 1040503) (lf 8707863079980758712334) (lf 1040503) (lf 1040503))) (node (node (lf 105014166282383) (lf 1008905281906409524) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362575925) (lf 1153019920025387016) (lf 4362575925) (lf 4362575925)) (node (lf 6510338081) (lf 8707655911099364409352) (lf 6510338081) (lf 6510338081)) (node (lf 141304358887647) (lf 9445804903823055896596) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 756688309946753158) (lf 3227925) (lf 7674737335355692335136) (lf 756688309946753158)) (node (lf 15503532199) (lf 7895909108658213191704) (lf 15503532199) (lf 15503532199)) (node (lf 6912925767) (lf 1153057304628690970) (lf 6912925767) (lf 6912925767)) (node (lf 7315742763) (lf 96760244813836) (lf 7315742763) (lf 7315742763))) (node (node (lf 117110136348821) (lf 3211615) (lf 999895880608120874) (lf 117110136348821)) (node (lf 105015240155279) (lf 9371954881531346681884) (lf 105015240155279) (lf 105015240155279)) (node (lf 14295916691) (lf 1112518863621029958) (lf 14295916691) (lf 14295916691)) (node (lf 132507191877809) (lf 720654008523685902) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 33537051025429) (lf 702645114081869848) (lf 8707854103567829532742) (lf 33537051025429)) (node (lf 1564823) (lf 9150593983432754987092) (lf 1564823) (lf 1564823)) (node (lf 12839366271999406669852) (lf 9445399573259522048008) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980599019) (lf 6493974571253223391252) (lf 16980599019) (lf 16980599019))) (node (node (lf 35736342749213) (lf 1080981567642140758) (lf 35736342749213) (lf 35736342749213)) (node (lf 1135012671898730676) (lf 135803645329420) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 123710025212065) (lf 8707854069482969071624) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023841345) (lf 990876586591207450) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1204359) (lf 141304359002353) (lf 8781541976481743814682) (lf 1204359)) (node (lf 123705863954577) (lf 711652313672171544) (lf 123705863954577) (lf 123705863954577)) (node (lf 12819325087) (lf 846775145766289422) (lf 12819325087) (lf 12819325087)) (node (lf 1053968771944571042) (lf 693635708220506124) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 6420178585566483398790) (lf 3457321) (lf 990882084149346340) (lf 6420178585566483398790)) (node (lf 12416524453) (lf 8855247886883911794712) (lf 12416524453) (lf 12416524453)) (node (lf 1794255) (lf 891811143516471332) (lf 1794255) (lf 1794255)) (node (lf 69826572574827) (lf 999902477677985804) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1253401) (lf 3391859) (lf 1153035862406725674) (lf 1253401)) (node (lf 106114751783057) (lf 8265105207707556298792) (lf 106114751783057) (lf 106114751783057)) (node (lf 1108007568553951430) (lf 1071978769118249054) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023651) (lf 891790796242894862) (lf 2023651) (lf 2023651))) (node (node (lf 121508719730843) (lf 963856091493089308) (lf 8781713149551467921500) (lf 121508719730843)) (node (lf 16711622837) (lf 9298276037806919712880) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701903) (lf 8191075019440519381000) (lf 69825498701903) (lf 69825498701903)) (node (lf 139105067049149) (lf 990873288056324116) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 11074183301) (lf 141303956119745) (lf 6493992592248802672672) (lf 11074183301)) (node (lf 1335331) (lf 1008893187614048286) (lf 1335331) (lf 1335331)) (node (lf 106115691421873) (lf 98416223141908) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892455) (lf 891797393312530444) (lf 1892455) (lf 1892455))) (node (node (lf 936836693155233928) (lf 3522875) (lf 8707709969688055742500) (lf 936836693155233928)) (node (lf 4093992997) (lf 9371954879332323426328) (lf 4093992997) (lf 4093992997)) (node (lf 6375989263) (lf 135804450734122) (lf 6375989263) (lf 6375989263)) (node (lf 140203773255855) (lf 1062970465587003404) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 720660063086346376) (lf 3473791) (lf 8781541988576371720240) (lf 720660063086346376)) (node (lf 1466531) (lf 8265105214304626065460) (lf 1466531) (lf 1466531)) (node (lf 8120967253) (lf 936823494652559368) (lf 8120967253) (lf 8120967253)) (node (lf 7852433461) (lf 8191246159524894654478) (lf 7852433461) (lf 7852433461))) (node (node (lf 17044242358287) (lf 1116979578335592478) (lf 17044242358287) (lf 17044242358287)) (node (lf 1126004373065261234) (lf 1112485874110955528) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8265145767599913156766) (lf 891787497708011528) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445872510601273245884) (lf 8707754996888236507156) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13355901063) (lf 3244301) (lf 1153009474127347744) (lf 13355901063)) (node (lf 1026919682362613922) (lf 1135030261064368224) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 9445602264933327044768) (lf 1112492472388780058) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16175112361) (lf 1071944679626637324) (lf 16175112361) (lf 16175112361))) (node (node (lf 83417800140907063963435012) (lf 3260753) (lf 8781641061171104284708) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 7084387479601361141788) (lf 1433647) (lf 1433647)) (node (lf 132506252353743) (lf 1071953475719815216) (lf 132506252353743) (lf 132506252353743)) (node (lf 70926083956785) (lf 7674512145478718750734) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 102815008776339) (lf 102264246198330) (lf 9445804919216218685488) (lf 102815008776339)) (node (lf 9002857884217955877012) (lf 9150593972437638709312) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832853203) (lf 8707502788712033533960) (lf 14832853203) (lf 14832853203)) (node (lf 2023655) (lf 9445795893325266255886) (lf 2023655) (lf 2023655))) (node (node (lf 105014032031887) (lf 954868683447631936) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311901) (lf 135800021008396) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510321745) (lf 8781496930589865377800) (lf 6510321745) (lf 6510321745)) (node (lf 140204578824383) (lf 7305631313796454940698) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 122891) (lf 3162395) (lf 8781541979780278698016) (lf 122891)) (node (lf 15503581351) (lf 9150287705672744402968) (lf 15503581351) (lf 15503581351)) (node (lf 117661570228358) (lf 891811143248035872) (lf 117661570228358) (lf 117661570228358)) (node (lf 16846266603) (lf 120952453414924) (lf 16846266603) (lf 16846266603))) (node (node (lf 7822230218758660702340) (lf 3342687) (lf 891816085010481194) (lf 7822230218758660702340)) (node (lf 131404458745999) (lf 9298275991627431346204) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 999913478498795600) (lf 1744981) (lf 1744981)) (node (lf 141303419347153) (lf 8191075022739054264334) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 51131384569883) (lf 837753102903230488) (lf 9445732873716808532038) (lf 51131384569883)) (node (lf 2023575) (lf 9372081013107238862932) (lf 2023575) (lf 2023575)) (node (lf 12839492374438441811996) (lf 6493947543058389352456) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17114816731) (lf 8117288049742616723476) (lf 17114816731) (lf 17114816731))) (node (node (lf 53330676293663) (lf 1080987063388209163) (lf 53330676293663) (lf 53330676293663)) (node (lf 1135012671898681500) (lf 135804584968204) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 141302345474257) (lf 8781650052977196253192) (lf 141302345474257) (lf 141302345474257)) (node (lf 70927023743073) (lf 1153006175592464410) (lf 70927023743073) (lf 70927023743073)))))) (node (node (node (node (node (lf 548869) (lf 70926889590849) (lf 8191147086930162090010) (lf 548869)) (node (lf 10625612834976808796184) (lf 1144037459983581280) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523358271) (lf 130849870561292) (lf 8523358271) (lf 8523358271)) (node (lf 1013431976714698912) (lf 738668406630367244) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1206980094170578948) (lf 3359007) (lf 9445669802431304302624) (lf 1206980094170578948)) (node (lf 10920724719606218145800) (lf 8264852997332330070040) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 5436399625) (lf 990890335050367008) (lf 5436399625) (lf 5436399625)) (node (lf 68727060930667) (lf 846773490995822604) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5838675991) (lf 3309933) (lf 1071960072789655594) (lf 5838675991)) (node (lf 8781505959783715618958) (lf 8855301933377975222302) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916693) (lf 1071971072536854608) (lf 14295916693) (lf 14295916693)) (node (lf 16174948529) (lf 6493992582353198022670) (lf 16174948529) (lf 16174948529))) (node (node (lf 51129505521677) (lf 1008889885857701912) (lf 8707854109065387671632) (lf 51129505521677)) (node (lf 3825639449) (lf 9150666042126304673878) (lf 3825639449) (lf 3825639449)) (node (lf 123709890928797) (lf 8191047997842755108872) (lf 123709890928797) (lf 123709890928797)) (node (lf 2072701) (lf 6493992585651732906004) (lf 2072701) (lf 2072701)))) (node (node (node (lf 729663413244969092) (lf 141304358969537) (lf 8781587012478017601562) (lf 729663413244969092)) (node (lf 123705863938193) (lf 711654512695427100) (lf 123705863938193) (lf 123705863938193)) (node (lf 1581121) (lf 990890333842407438) (lf 1581121) (lf 1581121)) (node (lf 1876195) (lf 846758097832804364) (lf 1876195) (lf 1876195))) (node (node (lf 88520417992841) (lf 3506479) (lf 6936768495413189017636) (lf 88520417992841)) (node (lf 12416524425) (lf 8265096191712208519192) (lf 12416524425) (lf 12416524425)) (node (lf 1925259) (lf 990890335318802468) (lf 1925259) (lf 1925259)) (node (lf 69826438324271) (lf 990900775847247884) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 2214797321) (lf 3424633) (lf 1071986461069115434) (lf 2214797321)) (node (lf 1080969475564880040) (lf 8265006131814288850990) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6510272597) (lf 1153057310131617900) (lf 6510272597) (lf 6510272597)) (node (lf 1859795) (lf 6936768483318561112078) (lf 1859795) (lf 1859795))) (node (node (lf 846764701413228692) (lf 1144000076588236828) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 16711622825) (lf 98415417589768) (lf 16711622825) (lf 16711622825)) (node (lf 105784551419033653416149022) (lf 6493992579054663139336) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224653501) (lf 7305703368091958116372) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4764803079) (lf 9482761497348356702400) (lf 8191093047033168429088) (lf 4764803079)) (node (lf 1017911383462019235) (lf 1008905282241953844) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 106115557105825) (lf 1062947928283119636) (lf 106115557105825) (lf 106115557105825)) (node (lf 15503777959) (lf 1071941381091704844) (lf 15503777959) (lf 15503777959))) (node (node (lf 1543675923) (lf 3473729) (lf 8191246171619522560036) (lf 1543675923)) (node (lf 7315218445) (lf 9372062965723380514840) (lf 7315218445) (lf 7315218445)) (node (lf 14027448463) (lf 1112492473865175088) (lf 14027448463) (lf 14027448463)) (node (lf 9372026984762097385646) (lf 1153043558988234764) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1269787) (lf 83572212391960) (lf 8781587024572645507120) (lf 1269787)) (node (lf 93091568025198314593337380) (lf 8855446063959214129210) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 991329) (lf 1152996279987568648) (lf 991329) (lf 991329)) (node (lf 16980549861) (lf 8191291195521168441358) (lf 16980549861) (lf 16980549861))) (node (node (lf 86441664369572064459407374) (lf 1008898684836642856) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575931) (lf 990890333439754248) (lf 4362575931) (lf 4362575931)) (node (lf 1843297) (lf 1071931485487185928) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186634747966) (lf 8707800032884510294036) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 9740061028098481635332) (lf 3211535) (lf 8191147090228696973344) (lf 9740061028098481635332)) (node (lf 1368103) (lf 1144052853481914492) (lf 1368103) (lf 1368103)) (node (lf 15369674885) (lf 990890334647713818) (lf 15369674885) (lf 15369674885)) (node (lf 131956832239784) (lf 891802890870751244) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 83418980840616371656237060) (lf 3178845) (lf 8781713118765142343716) (lf 83418980840616371656237060)) (node (lf 61026049810447) (lf 9150449837458353291292) (lf 61026049810447) (lf 61026049810447)) (node (lf 123159329751184) (lf 1153057306105086000) (lf 123159329751184) (lf 123159329751184)) (node (lf 132507192107217) (lf 6051225688587089690638) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 8043618172539877081226) (lf 125353990381668) (lf 8707863105269526151228) (lf 8043618172539877081226)) (node (lf 1515687) (lf 9372026958916594040896) (lf 1515687) (lf 1515687)) (node (lf 14967070875) (lf 6493920521460625080328) (lf 14967070875) (lf 14967070875)) (node (lf 17249018041) (lf 7305604288900155785236) (lf 17249018041) (lf 17249018041))) (node (node (lf 8191075032088930599054) (lf 1116998270033264704) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139100906021045) (lf 16576233484) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010313249) (lf 8781541966586139164680) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445881521099733975230) (lf 8117306067439661121562) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 548883) (lf 70926621089889) (lf 7305757414586021543962) (lf 548883)) (node (lf 10625756967207516209176) (lf 1135039055815114819) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523341871) (lf 806225706689396750) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214430625952) (lf 891790796242665484) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 9961593097067773902854) (lf 3178785) (lf 9445723845626832846880) (lf 9961593097067773902854)) (node (lf 97318121824393) (lf 9371657641756916432920) (lf 97318121824393) (lf 97318121824393)) (node (lf 745551) (lf 1071944679626792992) (lf 745551) (lf 745551)) (node (lf 139104127639781) (lf 999895880608120844) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10268893319) (lf 3285391) (lf 999907975236206634) (lf 10268893319)) (node (lf 4362477615) (lf 8855446048566051340318) (lf 4362477615) (lf 4362477615)) (node (lf 16443416725) (lf 1062970470351863900) (lf 16443416725) (lf 16443416725)) (node (lf 111830139851395718072385586) (lf 8117306060842591354894) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51131384569877) (lf 1134990678310223896) (lf 8781650092559614853200) (lf 51131384569877)) (node (lf 8120705081) (lf 9150666047623862812768) (lf 8120705081) (lf 8120705081)) (node (lf 1008927827197329564) (lf 6051252706886319079432) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 70926889361469) (lf 8117306064141126238228) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 2483101701) (lf 141304224751857) (lf 9445723842328297963546) (lf 2483101701)) (node (lf 123708011454617) (lf 1080949682140479516) (lf 123708011454617) (lf 123708011454617)) (node (lf 70922862567473) (lf 1062947927880466446) (lf 70922862567473) (lf 70922862567473)) (node (lf 1941733) (lf 1062930883167813644) (lf 1941733) (lf 1941733))) (node (node (lf 114909770817679) (lf 3473717) (lf 8191147092427720228900) (lf 114909770817679)) (node (lf 7181131819) (lf 8265105198911463276568) (lf 7181131819) (lf 7181131819)) (node (lf 6376005711) (lf 1112518861339328548) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332299202606) (lf 1153030364848504844) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 84122774184073) (lf 3375485) (lf 8707709976285125509168) (lf 84122774184073)) (node (lf 1466419) (lf 9298167915131978907694) (lf 1466419) (lf 1466419)) (node (lf 794711) (lf 693629111150673928) (lf 794711) (lf 794711)) (node (lf 2007157) (lf 8191147080333092323342) (lf 2007157) (lf 2007157))) (node (node (lf 990895282853224596) (lf 837756401438113822) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 33539064422427) (lf 806225706286743560) (lf 33539064422427) (lf 33539064422427)) (node (lf 123710025162959) (lf 8117306057544056471560) (lf 123710025162959) (lf 123710025162959)) (node (lf 139104664395965) (lf 8781442893991406600212) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 9597689991) (lf 3326211) (lf 792721498568998944) (lf 9597689991)) (node (lf 6778331173) (lf 1144019868133081152) (lf 6778331173) (lf 6778331173)) (node (lf 141300197695665) (lf 1112519959777230868) (lf 141300197695665) (lf 141300197695665)) (node (lf 16175128805) (lf 792721498568917004) (lf 16175128805) (lf 16175128805))) (node (node (lf 14161191059) (lf 3162439) (lf 8117504231320823922724) (lf 14161191059)) (node (lf 4094042125) (lf 7822131141761518780444) (lf 4094042125) (lf 4094042125)) (node (lf 16040845519) (lf 936847140595564592) (lf 16040845519) (lf 16040845519)) (node (lf 62129856946225) (lf 5682263785514463297550) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 85231410240267290920763402) (lf 83572547936280) (lf 8781641067768174051376) (lf 85231410240267290920763402)) (node (lf 103916265447573) (lf 9371900858127027437632) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691900407449786155032) (lf 6051171642093026263048) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16443547829) (lf 8707854072781503954958) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606352326811) (lf 1080959577409585198) (lf 122606352326811) (lf 122606352326811)) (node (lf 4094124061) (lf 1112518859460280328) (lf 4094124061) (lf 4094124061)) (node (lf 53332690051105) (lf 7674638242969750470664) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358985967) (lf 8707863083279293595668) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 684626317392527492) (lf 3326223) (lf 8117414157129253093408) (lf 684626317392527492)) (node (lf 11342766243) (lf 6862891440528599253016) (lf 11342766243) (lf 11342766243)) (node (lf 15302557828) (lf 1071941381091909658) (lf 15302557828) (lf 15302557828)) (node (lf 1925227) (lf 1062939679260966924) (lf 1925227) (lf 1925227))) (node (node (lf 117108525703317) (lf 3293533) (lf 891809487940616234) (lf 117108525703317)) (node (lf 91277957943850287122137102) (lf 8855446047466539712540) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102157552558725185994768402) (lf 990900781685899334) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194289) (lf 8707556835206096961550) (lf 16175194289) (lf 16175194289))) (node (node (lf 33537319477275) (lf 136349106659448) (lf 8707800060372300988486) (lf 33537319477275)) (node (lf 1466535) (lf 8265105231896812109908) (lf 1466535) (lf 1466535)) (node (lf 1810525) (lf 8191020976244990836744) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 8781343814799604269076) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191210140077751713934) (lf 1117009265149542484) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139101174472861) (lf 108863664209932) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010214945) (lf 8707800026287440527368) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023841401) (lf 846761396367867930) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1204357) (lf 116061638510497148659695712) (lf 8117459189826991996954) (lf 1204357)) (node (lf 88521357598865) (lf 1144050654123114616) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953575583) (lf 806234502782550030) (lf 12953575583) (lf 12953575583)) (node (lf 15772475619) (lf 1062927584632881164) (lf 15772475619) (lf 15772475619))) (node (node (lf 87420906365063) (lf 3326241) (lf 846766893926006820) (lf 87420906365063)) (node (lf 97318121808009) (lf 8855220865286147522584) (lf 97318121808009) (lf 97318121808009)) (node (lf 876611) (lf 806241101328810020) (lf 876611) (lf 876611)) (node (lf 138554371817700) (lf 891816085010481164) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 14429708439) (lf 3457393) (lf 999913472794427434) (lf 14429708439)) (node (lf 7583834161) (lf 7896161319033439420456) (lf 7583834161) (lf 7583834161)) (node (lf 122609976631495) (lf 1153042462899437660) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007251) (lf 9445471634152094990350) (lf 2007251) (lf 2007251))) (node (node (lf 121506840682651) (lf 810733704162213916) (lf 8707863122861712195676) (lf 121506840682651)) (node (lf 12953526453) (lf 9372063005305799114848) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 7305631303900850290696) (lf 1826911) (lf 1826911)) (node (lf 141304224768221) (lf 846758097832984596) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 10000343173) (lf 141304224555201) (lf 9445795899922336022554) (lf 10000343173)) (node (lf 8265006124671624773776) (lf 783713206245113886) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96718788228421268288241712) (lf 806229005626982420) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443613413) (lf 84665214124044) (lf 16443613413) (lf 16443613413))) (node (node (lf 114910844559497) (lf 3473719) (lf 7674692301558441803812) (lf 114910844559497)) (node (lf 4094042155) (lf 8855446045267516456984) (lf 4094042155) (lf 4094042155)) (node (lf 7449731143) (lf 114361222430762) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735727) (lf 1071971067906097164) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 101715094446217) (lf 3383707) (lf 8117459201921619902512) (lf 101715094446217)) (node (lf 417811) (lf 9297996781644673400884) (lf 417811) (lf 417811)) (node (lf 712729) (lf 792708304429219848) (lf 712729) (lf 712729)) (node (lf 8389566565) (lf 7305757407988951777294) (lf 8389566565) (lf 8389566565))) (node (node (lf 18144022421519) (lf 963857191004717086) (lf 18144022421519) (lf 18144022421519)) (node (lf 138001528627387) (lf 806234502379896840) (lf 138001528627387) (lf 138001528627387)) (node (lf 122610245099679) (lf 9445471630853560107016) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445872513900345000124) (lf 8781496937186935144468) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10134610055) (lf 3260681) (lf 990879885126090784) (lf 10134610055)) (node (lf 125905424130211) (lf 1144031962760986710) (lf 125905424130211) (lf 125905424130211)) (node (lf 9445602264933595545776) (lf 98416625795098) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16175128745) (lf 990879885126008844) (lf 16175128745) (lf 16175128745))) (node (node (lf 1220629) (lf 3342667) (lf 9445669804630327558180) (lf 1220629)) (node (lf 7315365925) (lf 6862999529118679597084) (lf 7315365925) (lf 7315365925)) (node (lf 1712209) (lf 1112511165563125808) (lf 1712209) (lf 1712209)) (node (lf 70926084186193) (lf 6493920524759159963662) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 87421711769747) (lf 92368641548328) (lf 9445732861622180626480) (lf 87421711769747)) (node (lf 9002857885867424759972) (lf 9371909865326282195008) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241869851) (lf 7674485120582419595272) (lf 6241869851) (lf 6241869851)) (node (lf 974951) (lf 8781650056275731136526) (lf 974951) (lf 974951))) (node (node (lf 122606352326799) (lf 864793392365174842) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723839311925) (lf 98415820259340) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010329681) (lf 8781442887394336833544) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358887615) (lf 6051252716781923729434) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 756688309946753156) (lf 3277077) (lf 8117459193125526880288) (lf 756688309946753156)) (node (lf 11745419427) (lf 8264843990133075312664) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821735768159698950) (lf 806234503990509600) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960491) (lf 103358119886860) (lf 7449960491) (lf 7449960491))) (node (node (lf 6641530511650192507012) (lf 3277151) (lf 1062946276330831914) (lf 6641530511650192507012)) (node (lf 131404458762415) (lf 9150666010240467468316) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698602707) (lf 1071965570347876403) (lf 14698602707) (lf 14698602707)) (node (lf 17248952557) (lf 6493974567954688507918) (lf 17248952557) (lf 17248952557))) (node (node (lf 51129237069845) (lf 702645109250031640) (lf 8781641079862801956934) (lf 51129237069845)) (node (lf 2023615) (lf 9150666041026793046100) (lf 2023615) (lf 2023615)) (node (lf 105181121531399715726983196) (lf 5903651732698609958920) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16980599003) (lf 6936696429023057936404) (lf 16980599003) (lf 16980599003))) (node (node (lf 53328528793629) (lf 1117010364661170262) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808194401697948) (lf 120958292295692) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 141302345490641) (lf 8781641045777941495816) (lf 141302345490641) (lf 141302345490641)) (node (lf 70927023808625) (lf 999883785980166170) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 1335431) (lf 141304359002337) (lf 9445624763136495632410) (lf 1335431)) (node (lf 88521223381137) (lf 783709907710230552) (lf 88521223381137) (lf 88521223381137)) (node (lf 17114325179) (lf 891811142040076302) (lf 17114325179) (lf 17114325179)) (node (lf 1876069) (lf 720657306387382284) (lf 1876069) (lf 1876069))) (node (node (lf 7600770206283894702214) (lf 3195179) (lf 999889283538305060) (lf 7600770206283894702214)) (node (lf 11342749833) (lf 8265006119719660945432) (lf 11342749833) (lf 11342749833)) (node (lf 1925327) (lf 936838887815667748) (lf 1925327) (lf 1925327)) (node (lf 62129856929839) (lf 1062952873400696844) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1677910025) (lf 3539315) (lf 999920069864292394) (lf 1677910025)) (node (lf 132504104607919) (lf 9150548923247225389096) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568553951382) (lf 1071986461069115443) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023635) (lf 936826793187688462) (lf 2023635) (lf 2023635))) (node (node (lf 103914654638229) (lf 1008892087766876188) (lf 9445795936206219739228) (lf 103914654638229)) (node (lf 12953526441) (lf 9372063014101892137072) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701855) (lf 8707583853505326350344) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224719085) (lf 999880487445282836) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1220741) (lf 141303419248833) (lf 6936714450018637217824) (lf 1220741)) (node (lf 2885984291) (lf 1144001176435408926) (lf 2885984291) (lf 2885984291)) (node (lf 106115691323553) (lf 1112503467102568468) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040911075) (lf 936833390257324044) (lf 16040911075) (lf 16040911075))) (node (node (lf 936845489248256136) (lf 3350935) (lf 8781496945983028166692) (lf 936845489248256136)) (node (lf 2885984269) (lf 9150666008041444212760) (lf 2885984269) (lf 2885984269)) (node (lf 7449731087) (lf 135804584968234) (lf 7449731087) (lf 7449731087)) (node (lf 9372026984762366017742) (lf 1071977664975962124) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 828750302635278484) (lf 3539327) (lf 9445624775231123537968) (lf 828750302635278484)) (node (lf 1466515) (lf 8855446060660679245876) (lf 1466515) (lf 1466515)) (node (lf 6510256153) (lf 990866690986311688) (lf 6510256153) (lf 6510256153)) (node (lf 16980582645) (lf 8707754993589701623822) (lf 16980582645) (lf 16980582645))) (node (node (lf 34636696870927) (lf 1134993976845107230) (lf 34636696870927) (lf 34636696870927)) (node (lf 1126003273486450842) (lf 846775145363636232) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371954918371161194654) (lf 936823494652805128) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 2089087) (lf 8781541973183208931348) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13356032135) (lf 3260685) (lf 6936768493214165762080) (lf 13356032135)) (node (lf 1026913085091496068) (lf 1144037460319125600) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 9445602263833815416992) (lf 891811142845382682) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16711983273) (lf 1153009474127265804) (lf 16711983273) (lf 16711983273))) (node (node (lf 83418980732527781374738436) (lf 3293521) (lf 9445723847825856102436) (lf 83418980732527781374738436)) (node (lf 61026184060971) (lf 8264979100320919928860) (lf 61026184060971) (lf 61026184060971)) (node (lf 123709085573265) (lf 1112519961656279088) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510795824) (lf 8191020979543525720078) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6862900449933387776138) (lf 105562781081664) (lf 8707755018878469062716) (lf 6862900449933387776138)) (node (lf 466983) (lf 9298167925027583557696) (lf 466983) (lf 466983)) (node (lf 16846135515) (lf 5682263782215928414216) (lf 16846135515) (lf 16846135515)) (node (lf 2023639) (lf 5903651739295679725588) (lf 2023639) (lf 2023639))) (node (node (lf 122606218076303) (lf 963875882702389312) (lf 122606218076303) (lf 122606218076303)) (node (lf 4094074909) (lf 98417028366348) (lf 4094074909) (lf 4094074909)) (node (lf 8657838173) (lf 7674737322161552801800) (lf 8657838173) (lf 8657838173)) (node (lf 140204578693311) (lf 8117288053041151606810) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 221195) (lf 3195163) (lf 8117504229121800667168) (lf 221195)) (node (lf 8486285992611741450374) (lf 9297861658262689251352) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 126457663250566) (lf 936836688792412192) (lf 126457663250566) (lf 126457663250566)) (node (lf 16040943843) (lf 122052099260428) (lf 16040943843) (lf 16040943843))) (node (node (lf 7822230220957683957892) (lf 3514795) (lf 936852081955274794) (lf 7822230220957683957892)) (node (lf 855780697969049742) (lf 9372062967922403770396) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7852499029) (lf 1112511167710609488) (lf 7852499029) (lf 7852499029)) (node (lf 141303419347121) (lf 8707583856803861233678) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 18143888187405) (lf 864774700667502616) (lf 8781713137456840015942) (lf 18143888187405)) (node (lf 9076653869361316282518) (lf 8855446079352376918102) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123709890978005) (lf 6936669400828223897608) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114816699) (lf 8707583860102396117012) (lf 17114816699) (lf 17114816699))) (node (node (lf 35736342732825) (lf 1080987065200279648) (lf 35736342732825) (lf 35736342732825)) (node (lf 1564735) (lf 129754385448972) (lf 1564735) (lf 1564735)) (node (lf 123709890896033) (lf 8781713103371979554824) (lf 123709890896033) (lf 123709890896033)) (node (lf 70927023743041) (lf 6936768489915630878746) (lf 70927023743041) (lf 70927023743041)))))))
set_option maxRecDepth 524288 in
private def p35996 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43ec74a8023002a1a6c1738303139a265415f82c3216a44cc1f783f11396096c102806d12f507ae0418f3519ca43ec042900d094a128494481eb0776084c83681e7018202ec2cb85bb022e07941ff841d082e108421c915d05ce274c4e489d1139a272c3b687c9075e081449a897b126e01b446089c3071610da21cd0fb1d2a129c25084388b3b020c79a90fb1d2a129c25084bf22ba10e637386c487774a240f580831e6a339425289a70b22267c4d2876d22a24a4408b859d0b2e0eec25f87c5126a24dc2f088c120da086c10b899b12ea101c1c6843a87774a240f589a72522045c2ce8597010a4034252859122a2155c4d2876d129206c40418f3519ca43ec6718079251e126c33b87c5126a24dc460928b1332054c20e88830776079448783c303e2086c435899b0126100c21c528ba512252403c8085201a43ec0418f35251e0eb4946459d810a4034252859122a2155c944899f129206c40418f3521f601e48ab81ef0b3a1074210928f13324a2c158c2b109354a464cf89a7094a12842dd899d0b32455a944c085201a3a542528169251107ae90780831e6a006c25081eb09724a420f5d20f03623a5403c9293125621640f58007010d4a4e0418f3500f2006c2508865011e0134948c47d227d07ae03c8e95010a403487d80831e6a06c49478425241e49242538023002a006c250928d042607ac0f280bb06d22c5c22e82c7057e0b0c8ad90b522661a5c1fa825900e54a3e46988d5125a243c43388830126023c00482ab029d4a3687d8085201a3a5425280790b2245440bd855713320abc24d528b810a403474a84a5132a4a262c8928782f64542942c8f312562362941ce95010607c487d80c10dcf1b9c940c2c722b548ee041923aa4ff07c40428023002a006c250808324fa079c2dc842503ca2c5c4b28205129949f64a981fd12c949ee4a981f9129922b649488ac917324dc45c5279810607c406080bb09c601b45018205131949de0fe8978a4eb07e410289b8a4e72814102898ea4e3100420189c8a4df108417f526d8b12496e4a8925b12a535de0bd8d76a4d7257c4b787fb12e549a64d187f7134d499e718926582da3dba312c6250e59498e91b925ea48b09c4184523d8e461eda8fdc4230d85475691e91fa93f718bc23646b5850a0d848ea889884d7020c133826b04d227ec35a89cca47b48f49225261831e3902924c41f2491497e1988348a4bb1d6c3b987e2a4b707d44af525989c6030290dc5890452486a92bc33907da0e5c3a58358a437021490d5255810a008400a80f901fa0fc40d55253936620444dd4923926e248a928d251100e200c4f15251941a20444f4524f83e207e492589be8d6b1ad42118308913b246444e524d88ba0d9c17f524b810a020c2da81e6a493021419d877f0781491e7268e7d02e238da922c9eb1026281a921c8c5248324a4493523f83f626ca1aec33906b948f63fc87fb13c148ee35b8302a447021419d9222a4730ce41cb83589ecb05b47b25237a43e249291ad235140a201c4f05235900a204c4f45233821a10940f25231821a105c0f241e783ce0dd40f5522f82ee38ca916c2092457216c914c92d1121483e212920ea44f3d940bd8fb291971d2c3db485190a2232a912c41908b9488e20983baa41f02140418117241d48863da81a30b1d230e461921f926622aa90ec77f0fcd245e48c89169ebf061c7af521b87de06aa90cc74f06b5485e0428021002a0fac07e81a885e71d6c21187e70fd21c94179837ea42b485440587f113d548564f487ff1431484e08d837ea42305ec0b68f7ca41f16e40f7435786720d5a1adc33906b5482e905920d21ee0b6473a520d857e0b04748476f85b643b21d8c76f06660ec2905d0b11cc60b1c84a43058ee61f92181c30306e60c1213fc24304fd21de48788768f7b15840b047b98f7a1c4c3dc52098ebe0444278851ea40f0cec1dd52058e921eea22fc40308760d848ea88c0828b1c4c3918510827b05141b4813c88b7117c1b2845aa407473c468520196c22e4c4088b96a3ff2d8c5ce87f5173d47f60d0850b0b1d1106227844106fd22961778361114a24a445a51fb942e280c40089e696332c641ba87e8963f0e7c1d28238963704440a14b198eb6147c39187e2962f043408585bd094a009a555d1fb15562acc2938ab88a7b14f458f8b230a4e2c6a29ec53d163a14ac58c453d8a6214f458b51fb954a2abc2958aa6954b14c429e8aa4a3f3020c05051f7822e16e4212851f0e461f9a8fac083013e0284038806f022e10841d291b6a3e7217c476c90f11d922863a3872c909b213445051f18cf212a28f7c13301ed47b638084ea913f24b444f51eb85c202428ded1bd113d47a626384e8a3cf159c25451e5898a1bb427451e38df21a4a8f0c3a723bf1cfc3b4409180fa02428eec01f0032476e1528070a3b30e9c15451d78742117248ec9331239233e49588cea3ab24dc45851d38c8611fa8e8c1210411473e4958858a39b013404851cb853e01c28e4c4c509d1471e42c91c5925621928e1c13106fd4706495887ca37f21fc8dec92d10cd46ee26380a0a373127c27351b78eba09d41bf51b589a602928d9c05508fd08861d08221027d46c61d0822b028546be13e864ca35b0e0c198825307aa0d1a8d5c1110a3d46a6151829106fd469e1c183c5086d) (ReplayFast.packedGroup 6 0x24cc45d83b308eb05b40b88e8c88bf0214041810d03ca0ffc0f3859712e625143aa876d0f92230449b893485cb094421381f1010a020c0d8840508760b943f685f7018249ec92d81ab03520f0c06b80ed01de256c4b083830e7a497c1ddc8c3086d0b960fa81f904a2109c3c381f1010a022c40587f505ca0eec27189a1131228440d581a9249203b41fa43bb887606c421381f1010a49ec92d8973035216c4077845f12c50b960f8860e84a307c401180150036128404182e5077617c42f980c1011649ec40587f5100e25ac4b9896f0eb616c41d489630ed2198432d86550e8a255c130896708fe25a44ad825108ea42a21ddc2e508760e442fe83ba872307c40418390887702140418439200e06cc7974439810a020c0da81bb1dd10eee0f8808b10161fd440389bb138226f43ad860d09c649ec1d487690dda1c4c3f143918182254a172c1f1010a020c92581e70be217cc060808b0fea25ca158c427246a020c4b28a0301761d643a187690752099e00a801b0e861da41d38072848315640e081508443068c0d280830be203044af894d07420884108c37508b907ae15589cc820f1da48ea408b9d2a43ec04582110482041c0d182c32265041e0458241094a021480690fb1d2a1644083817904cd041e04584a503d61284042900d01063cd408381c122ae09042e08591249243ec74a8999075e099e21c91328483022c042900d1d2a45440bd82b0825703240a841078f8a022e0458085201a3a5400a8021020e4544095816902da05cc8368fb1045a099a095c085201a020c79a810722a204ac0458ce7029a03042f881e71326161c4da85430a5215044bc89b7137a46ac1d487170ed1053610e8227132504ae0d981c120da17d48ab41078116020c79a8ce521f602148068e9519c201e40bd810703e208741168231044e25d44cd8993129204141c68405038210ec8ab88c50bf224a405f88b510f6018c1b0812b0096090406480310022021c8e78848820f021480685571d2a05ec04580831e6a01e483680c10366041c4968867029a00040049290829b020c79a807900361284047808d097212f416e913f22ae16742d8847c820f155c0bd885b10fe021c00281508117020c79a8ce521f6338425380850942022c4a981eb029a256417282e305ce45741dd8951042a492c0f389730d8a165c2d987cb12c624d449d89371252230445a84d9035225144a6810706c20e541c8896f0cc2255a4a2c0850106043407681e512b6107420b895d234e257a26cc08b12a607ac04280830776254410a81e70b66258c2c3845f8a5225821ddc08b12a607ac042900d1d2a0054010816902da05cc0bd906d1f62454410c82678a1603e20a6c08b12a607ac042900d1d2a020c21082ff06f207940f782150bea4a1c4a8408b810a40340418f350382455c0d9906d037a06fc67290fb1d2a338404585f522a205ec4a88223045225344af838d087623144608929126e22d449a836104ce0b8c4ac830305fe1a6c21187cb12e5022e4a28085201a020c79a81c122ae06cc83681b121f63a54252807909420eec94085c112ca49244ae83af2266068c0cf91511f6200c40438863117e235c0458959247613ac941408b81160532158c1eb01063cd487d8085201a129425082b112a6259427381c12292455c26c85c112d6492491d9292856308440f580831e6a021480684a5002a006c25082b106064a643e2899f0382087c8ab85c10fc248ec17f84e504e201cc05f42b1842207ac0418f3521f6021480684a509421f140e091570b824924158821f13290ac60f584a1094a021480680831e6a1f140e091570b8249240de821119ca43ec6709295132a0894158854912f50ac60418f35010a40340de81f119ca43ec74a8ce100f20b8c04582b1075e44cc0cf8fb10062117c04392030299117e4a5845f128d0ac64be845f13ad05360a682b0932b26541558998a53308440f580831e6a021480684a5002a006c25083030f8a07048ab85c10fc248ec17f84e504e2452405f84d900e6087c4d0529583e2267c4c289cd044a0b8c4f0845f871a117a941c5dd22911f160f589b9002a11ac236874d19ce151c2a489bd12f20ea43b4421183d6020c79a90fb010a4034250906d0366254c06084e504221f144d582e722b908460419283060507ae041808503d6084494a895f252f105c22e836903c94a560f58083042241b404281e721f61294250927f0b76045c0f2841d08424a4e4ae82ab12b14a2e46091a6842307ac940821125154a46043928f82a24a368e08858a51707ac4b2854912994a2608b89d2a5030eec4a849d389e214821ddc085201a3a54252816d02e605ec944906c83d743ec042900d1d2a07ac1dd817902f644cc8a884398f624a021ddc1b101063cd467290fb19c201e41dd81f10436084c10b897513360e344e9892d10ce4a3425f84b322ba45249458439132a483c171899d020e117a946c08f0126012c024845e93a702148068e95094a01e442d887f010e001401881511f62155c4e9528b842e06c4041801500360b7421082ff04e24a2c0398dd8a517020c79a8085201a3a542528079005601140468867125a216c043817302f64a267d889d3a3fa45421ddc1eb010641b406083bb0f8a45724e4c42105fe0de40f247c5a5061b9e25084e48777020c05d906d1e6a)) (q (ReplayFast.packedGroup 6 0x48ec924875b00f207c400d84a1010628144f089d90ee649fc938843308620ccc05d806d00c6271c13580db14061d4c1438899126e22c41b081030ec2041c29a8541027e27cc4f6836306ca1d24278872d060a14840f5c64908fd041e06b8287113624cc45583490a82275407989ec81b70ea48ef407983e20054041878700f2036c08381eb0dce09444f0880d249249fc91d80bb00da49c44e383c901160ac423543c9871649244ec83c90fda208c21b8a03118a1d4c3988406901b07ac03c825113c2036c3738a070fea1c0c045425183e201e406d81070dce02140418251105648c40f58079094a12844dc85c10875094608383a103e2117420c825083d70fac08380db00f21e1c0f88085010607ac0f3810d03ca1f6420b859c83d707ac06d8079094a1284041880d0b8213943788303135617548aa90f505ce3cba406c1eb01b601e425084e51046151c4de41eb81b601e425284a103fa10ec2e088bb0a8e279c41184e4820f036c03c84a1020e203490784d9107e07ac1f5c5ed011507ae0838079101a483c26c84192492036c0f88023002a26144ec89b9087607cc4cf83eb0faa116c3e581ea87d7020c92489d90832008c00a83031176116c0f5c45d07d60e7c12d81eb13aa271c12690949177128441fc82b09c9203603c880d104f27cc29b8984901b203429789808a6314c44c6480d820e08142f6854b0a66022c4fb882713bd041e03c81f1094a02142508083020e16ec0f3843b136e26e42998978820f041c12880db00f207c425284a10caa170421d89b912f2139441d854b137919560428083082e045c0f2410781b601e43c381f1094a0214250808309b2079c1ee85bb022e041c2cec7031085041e3af801b0942022c8ea81070e2e148423f865509c9136626c89e124ea261226cc4d924ee25fa26cc205247d117e93f895e84a301e40f884a50942022c17285c1087626e43f989c084431064415845c81b701e40f880830182259406d822109b22532110c57108be036c03c81f104a208822b8c1f1010a020c0f3843b0721136604181f1018202140fd8391082e079408b853312c509461d0825101de04fa22fc08303e2030403c8787094a25441d9c591087109460118015003612840888b16844301e404181f1018225943c384a50b1a25842b885eb2281036e03c808303e203044b2895f101a49fc93e820504060f744a68951021a117c09f407983e2020c12880790b3a01e426c843b0766022c128878703e202142f88439133606a44af84e313c648542d889df0a6e14a44bf80ef13b901e626c843b0766022c128878703e2020c22d883f08ba0ddc20c841300f222ec06d860f044202ec271892f124e1da41338745242e0fea497c7ef10062842493ca170fe22822110c97312a21fbc90b896f0e861da206dc7cb08b6020c2f88221018225644ae895107d606942c3895b12c20aac06d8f94917710ec0f8808303e610e44a685f1018101e625284d908760ecc0f8883f08ba10641bb837501161e1c041813f00f205a421c85930be21434060876912de1fbc4b94079907e136421d83b303e2117420c8375027e047422d808b04a2171c042820f112224b442d82210c1e22ec0d980792009088604185f1044203044a84079810a38e43c384a700f21e2c804808700663f8c31c86969177022c0418f2d0f163cc445d89a70fe21be44d048bb802a21ee077846a907f0ecc04583a3074207c43e5845b09b210ec041882d018225bc4a687ef12e616c441cc53912c520b61cf8397074207c401180150be210e4412895712b2256c4a883e304b6257412682ab2129209600a801b010601cc05d44d98766022c26c825103e226cc1c8895309c626ec3f88803138226f420c83a308b91f2e041841524990ece26c825103e2020c1d9873d92be26cc23ac0c10bee10ea1d9c4d903e20214041883f076617dc2fe843b12a602ec21c899303561e1c2538023002a0fac34a920b053e096a21cc08508ea38e41e9c18720090ece41e883f105a1fb426c81f1010a020c060839112e625ac4b7843908761d54208876d0e6217cc3e48935127224dc499892f11761cf40d5922312a225741e98149866605241d9473d87861a2c3ca44d984a207c4042808303ce16cc26c85f70182258c4af8417107a07944b7810d0a72253226cc1f1249609443c3808b05ca27ac90a87ef13c613644f3459d8182257a26cc0150cb611b21eec08501060da41b281e485cb0214041929684a307c404182510116202c3fa82e5249628441ee80c112e50f760f8924b09c625ca172c2510116202c17283911376138c4a9425185ca09440f8808501061fb426c85f703ce10042ce89c10e7a1f1421b83c307ba06ac4c947c5810a020c2fb81e709420e2c1c7838d135226f44bc883909d201b405d473d8eda1d5404281f1010617dc0f384010fda109c4608937126a1f1c34d830313561a8c4dd883909c626f493d925b0352150407789b48b3b10043f69249104a26bc4de83c90ea60e3c3988437118a101e49489270ec510062008407135e49244e044d98fda0b9412881f1010a020c06083912496079c2cb89730eaa1db426c84070f92253449a81ff071a24dc4a888c103560f0c21b44d992e61db43aa808503e2020c0f38597021a07941b283ff083a04fc4ae845f0f920ccc1e489511272) (q (ReplayFast.packedGroup 6 0x117e2e1849d0b7d10ee24f84a30b7910e6089851e880f1d6c20f921c88031d6c3f343ff819a009a076c33901da0e6c1ac43eb8de213aa1f1c5070e590f76317869087931c0c27243b390ca24ac42943919c9e05ec832434986d20d940f742e58bea1642135c8d70935099e43188bf11c108863ac8768820f09ac4d5407992422152036c079020e25c4110806d03e20fbc133845a84430884083806d03e20e4417282678692041c03681f10942208441a826709d615c21c8c34900f212941d989a48693041c03c89710442041c03681f1106e0b96172895284d70aac4d74221820e01b403c81f1002a008421d826b044207dc0f9843912e225944a685f30b0a0e8422d845d07da0dd407f813e84d710ec083806d00f209ac0f8826712e20fbc410845a84d7041c0368079243625c2110c951020f01b40f880830182041c110921b04d620dc045845b0f960d2421d85f1105a10e422e82b1134210649344349820e01b40f88221106e116c1f287cb05ca486c0428993135626bc1558e7502da3fb2110c10700da07c404280830442079c21d89b9069220d41f5434983e20e42110c0830182128411084e484cf129425085c10caa16ea110c0830176129400a801b094220d417282210b81041e083834904ce020c0f880c100da129c250826b0bee116c3e5882d244a1b121a4c267010607c4060806d00f20c0c4e8810704d617dc2f88a0d08b610e441689a508ba0f8c20c89db14320aac35190f8844308841d0839f00e5099e03c81f1010a020c0f383c8820f01e4502808303e2030403685ed01161b9c41d8547142901b603c81f1010601b4133810713d2281450c880112e2022c2ce80c0850f248c49a4251925a2412083c06d03e2041c1ee8267050e021404184a503ce12842dd811703ca10741ff859704a20d24200854713cd100608384a5010a07c404181e700da128413385bb022e0f7410182050802151c4c64401827e151c4d180ef0a7627ba1a4c9e113b2280c50387710ea615342a087c9130a27b449a813f01e624dc94589d484a301b40f8810707ba099c143808b09420944253882f0d8a0d241c884eb12ca25cc4ac86a30bd6451a1c8c4a101061394060434983e2020c4b586e701810a1e3f682b123a9099e0f8810707ba021404181e700da01e41338287018209ac2fb808b06920ac41c88a110ff628221c8c7ff07210d2690a8a0c850f01e44b88287020e02140f8808303ce16cc1ee806d0692022c418896f107225321a4c7ed24d60ac63ac91de850f01b44b9810703e20214041810d03ca10744ae87710eaa01e44b883ff06ee079c2cb83dd027e0a1c04587c90be624d421c893712a223044a242878fda036c935426783e2041c1ee80850106079c036807913d227ac143897f021a07941bb895f010603042fb85f10116099c09f428783e2041c042808303ce16cc2034251810a020c4e4410780da01e40f884a5010a1284083808b050e0ac44f489b313d610ec12885c50be21d7c21c899b0352257c133c083017609ac4f187f713ce036c13342b1811601e40f884a509420ac40fc843b0b8a1d7c1a48a19132225cc13580db14220e464088a1686931d7c0f887fb0ffe0d241358989141a036c50443498ebe49ec4b780db12e10ac60f889c1137e1fec3ff89bd13761d6406d826b24f50a1e083808b00da129425085c1087626e44d988011381041e03684a50942041c2e085710e061b9a083c1f101061cf403c8287020e07e44df88310a9a26f2143c7ed00f207c40428083056203042b8839124b625c42f98405035206ac1f4883101ae03bc07683c312ba25bc4b0895b071e1ccc14391a685631fb403c81f1010a17dc2fe843b08721f144df8401132620c40d481ab137a035c07780ed078626d44d684370e660a1e461925e820f07c4041927b08ea25e2036c079050e01b408384d9103e1d844f4410780da0a1c03c81f12496483c083881b06920ac44f0854b13cd0d264c2853113010ac61028348820f49cc4f4406d856201b40f884a1020e492c2724107850e041c14384d900f2117c3248761a49e263a324c2b1050e136422f81f1104a020c05d808b00da1d6c324925323c226f2324c08b03e202140fc81f5087626244ba85f1102206a44c6826784ce495222fc28709b225fc4d9843b0b62101e29b89de85630a1c0f880830182117c4af924b24f50a1e03c81f101060a1c92582b1018225c440f8250856307c4143924b00f20ac440f85f7079310ec4df42b183e20a1c925806d0eb601e404582b1137e494421d8a150b620ea43b489f90e8614a44f842b1811607c4143924b00da1d6c06d82b124a626f2158c2b1050e01b40fa843b0b6217c41e489f7102227d21e4c1f1010a14d44d181a901de14a44f742b183e20a1c925875b00f202144f489b3103e10ec2d8825101b6277c2f889e70a5610e44ee899b01de06a2143c06d03e2020c37380c108bd01b603c81f1010a020c036881d105227a450281fd24e648cc4df406d83e2005400d8083011601b414384d908be483c05d80730562198493c8813104d0d2629b89f2856317b44f0428783e2492c1358107a4f6257a036c1f100da09ac925875b00f2254c4b8843b0b62041a135c08324b1041e06d825109c6041c4b7425183e2020c060926d0c1d041e271853512c501b604585ed0116) (ReplayFast.packedGroup 6 0x457e1478074a26700ec02a8070963347042ab8b1902a1425e425893aa12b05ec7edd1c10aae055458cc00f11692c5e064815495c303340b04aa58056021a526c0a713dd286605682f923f11b0e26586430d8526de8d4832c92970114047412d825a04d41bf4949899611f231fc63f0c39251605682f909a6028a4a1c04501212506266805b014924de06680f892671dfc20f83bc92630b8450b492d83820904495c009011d24a602d88cc854318f423f428f851e0a841bf4927899a016c04f48ab89a222aa490c04f23e9206e03f881a87d7133c1f548bb8d0222ea3f3c4cf0fcd247e2678944848301fc1204919856a4832487c17324211d8e3ad8b188a97152c55242b381020aca3a9c7530ec51f263aa87c88f9b1d543e647c78eaa1f1a23bc46108ed053e03f814e82ab01fc0aa415380fe054a0a8c07f02a1024e03e8092868f0cc41a3434b86620d2a046c07d0119025603e8094811f01f4047408780f6021a415c1931055242619d8926920324044a5490389a226da480c4ad1291233626591d29077133c41d48bd919a22f2446c8cd1119212e494884a917f24a4480484f917e213a442c8bf110921e645f887890df22fc43748b7925a22da008c92d002123ee48c890291e724cc49848a3926e228a443c937110d239647d894291c7243c4a048d592422392277c92b09dd22d649588b4909324ac42448d392562422468c92b11e51c3e48f870e89df238c277449b91aa126a45bc8d3093522d6468849a86c322dc1b0484b916a0d82008c84b0021213e4278010909321240084a17897201f48e640db8eb2036a21cc4f908710c163ad83048f7b02143de4a158eb647da0b1c08502c5057e042815e82cb02140b24167810a059a04ec0830139284604191b4814b020c05247e38eb61f8a1e0c33b07810efe19d83be8fd71d6c3f547e58eb61f920b0c08502c11fa63ad87e881ab0cfc06a435986720d62506c75d235d19363ae864c940f1cec8d64247867a091a051c0830145027e041809e940b020c8dd451d8ebe1472292c75f0a49147e3af851e8a471d7c29140a189a602824afc4c712bd280e35685a9121a23de48788f693f302cc02a89f78076476a417c041105d27ce02085090c7611c24e9c55f13a527c60e4837e93df04cc01b806e93b327648b149ed8c4e1cb2415c083105527ae24e858e93d30bc413f49e785e20dfa488c8fb1221278e31386330e5927863e186ac8e7b13442ad85f50e79277e26982f90d85276e02889da93bb10fc17b832a93b7014c1bf49d9858e43fa4ebc2d9058e425a03bc2a500eb01d40098076923b1e4c2bc48b3824e17841074655806e1952132c3610e1e2474459425d84ca006412e40a18106016417d80a08adb13cc2b649d583b60dfa4e9c55d0e59252e4a584b5096e463a153c2a706fd24be421892f108921fe496887e91d348a447449d18cda19ac308864c939b004c23849c98eca211a4dbc0830ace077c4db49c7938e05b40c39010938f41bc0bd8fda90b724b442d49c18be2139a4dfc2d3057244124dec5f70791209e04288269377156c2c749b782c2007404f482b839620aa4dac77d080126ce1b2830087d702bc1f549af8bf213b222ac41708aa07b24d6c9ad030a05bc0c48e40935b26b40c8817d1c6526b672b81791fbd0fae2fb83ea9357293c52587f9149926a62f3857888ab0da422a49a786ce0c0243ec87d01be24ac43849a589e21cb24cdc839095a266c8b182bb21fd23fe3b3837e911723fc44549a18a722b824cdc839095a0b4415b9118933313f42f08574932b04342df4993836a17544c8c1270411263e091802d01bd26362ba89859162236a439c92d10e526061ba845492d725ac2c6497f8a12140c4ab497d8a1625ba4bdc04108d925e642f8895041d25ce057893492e31bc4272496f807e11c24b5c50912d3140c4ad49678ebe4a224b2c12301bd258e37684e48a4316ec3af81170a4121d6490887492c309c418048ab810620942de809f09e222aa1dec33b0779257e041804f0156027a4aec87d1256223a172c55b05c9225e45f889692b7255c25449598ebe274a4abc6810cfe1cb24a8c013003e097a4a5c94922e212ec8b64949896212bc8bd4947810a12a23f3c5fb0fcd25163f085c0926b17fc273492f8e7e1eea493c7790779248e2e384e4920f17342bc4493873e115a095c493091e04aa482c5f909cd218e45f886291af17d42ad91fc91871e0425448bb8dd61f3c3624895921e2252458c92d11d122ae02b85209107117c432c56310ab1d7c29048538ab6170241dc55b0faa20ea41fc55b107717cc2e048399072457c15d90fc90730b4415b9110906f1d243da4835831215e2417c63508d920b6042882b819a1ef2414c083009e029c04f4827819a159c0b048258ebe1d6c2e248238ebe1d6c2dd481f834608ea40dc16d0b860324947480d921e220a3f3c7d50b811f2e01d80728f471e643d1872c8f8b09f418044518a6223ba221c44308a20dfa3b8c33f067a009a3b4c5dd0bd642223b0c13900dd1cf60eb85bc8e67123c2ba46e78dce1ccc2e885dd23351cce373918b0b924642373c5d30bd2177c8c24655854e04dc0394649807e142c23545c380f600c40bf80868b7f01c403783a5027d16760e881d506fd15c601d846c8a6323ec48344d9808211ba23ac3a50285)))) (q (q (ReplayFast.packedGroup 6 0x4eac0434115822a043403753bf898e139a9dec7c30b514eee2238328919f065c3de46a58ace073c2de44778a2a01ec90885c90aa6239c46788d1116a11dc35285a4924300ec49048f3807623ca914c55724514ee626084e6a76f140490853b5910a23c29d9c1cb013d4ec613384daa75f04dc9d6c34f01ed4eae000808ea75300c40c68086a62704840b580c901be21c48e291c126254e9e26991f8a74b261426d47138fd21f8c1b2871304414e8e2b3816284ef009c3b8827706fd1dde3ba877709514e861d48142a73f103c3e3539d8026007c131539b8bfe13aa9ccc05b099a47e240ec81d08461adc18240ed87e203b29cbc77308014e56260846908d6193c9c9c01308fd4e4637c84e4920f154c483538f8ab64e3626784a8a71700040435389884a1faa9c3c89d115d480e9018ae0a4ff1bbc93f53858ab64d729c1c4a30d254e060cb937f8ac2163a9bec4a30b1d0f8e28783e2a6f700ac9bcc187010d4dde2b08164a463133c918537582f64dce2ab8574a6e3126c4768572a6df064c0e78ae08ccb1d64332529d8d321a4c3ba929c92fb18bc4be524f8c5e493a9b6c4d103ae027a9b5d2110aa64c6a9b4c7a50c0216442518690a6cf19f433d85090a061cb29b2c23f0021486e09280de9f2f032490d4f899f2e0afc7c453638f4a16329b0c63904b94d7e4c2857ca6b34d6450c535d89a216f29acc05926b14d6e0eb8944a49b075c9265359815a251417c859d089a0a5419253578c2a1844013848108fe132421c53558c8e0dfa9a9c4c908fd4d4600e8072a69f159c0f6534d88d611f49a5c5030a3d209e0ef8826a69314542d35291896e4a429a3c1e1013d4d160048066a68715942b18624a6831594254533f8cea22d299dc04d26754cf625f808ea67712e4047530d824e4c3299cc675116d4cde2d3851308f94cd6265895aa667059495f81609243133402a847f124211f28f5c4bf23d54cc63c585e70af94cbe1c48752942f0b9c50b532d86f20c02995c7c315014ca62c8858f0e921dd439653018f024c02993c0c925d5107e3bf841f0fc94c960f69203883a0592479c04f099a480a3cac8f30f294c8e2788510a6430514341531f8376173c96c531d8ad615a4312531b91da126a98cd23f25924c5e43788f0a62b1aac488886ca6270114095527990fe49e24cac99500dd4c460d9894aa61f4b54049530d808a4b6a90dc07f08c201340d98011243509e613c8619048d4c2e08b8522854f0a4c1535309897622d24f3c09f13ce47e2983c39b06b14c1606f930390f223c2980c41b07791416282929ea5ff14b410452fd814a4bee0f081e306fd279e21089e6a5f318d426c52f789f2215291fc5cf247d4bd60cd80cd02c94bce39183bca5e3134425452ef895205943c083bc917b156c2c640cf819e145c27d470f917a1c3a976c36503d14bae0da92e98ab20542973c05700b20dfa4eac1dd13a94b9694f84a8a5c724cc2e252e18aae06cc0a8895d04114b7e2ab81b32446054296ec13713b542de00f82609d331f5430749658a0225924ecc9d9216e3a6296dc1bb0baa4b6696492d784124b5644a886aa5a700e40378073052e0302968c05f06fd4b2625e92c8a59f02f4966c13d143504ae0d9812b011d4b2e06480de93b3276474c52c98376023a963c04d097206cc0b692c5811e471c043450d8f5614342c952c38cf2483e042920ea583132425452bf883a242295ec12114354aee31c897ca57317342b952b7810e4ad643b885ea56721d444052b18f4a0ac2943c745250d4abe0598076a55b12f40e08092a557021406680f704aa009a954c0f70ea203e2953c1d709a220a2952c0a709a602842ce8828a54718042c852a187320d5a50cc4d314314a7e33e929d8cf61cb2120c0c902e6090294dc025018a096c1a080e2a53315ac5705297899a016c23f8641252b18bc23485030a124a4e4e9872d0cfa12a2948c677116d4a3e01f846ca51722dc47a50b7a49642da1d9d1e10766019a944c72d0c821872943c39d04410406012825e81f7040400b80faa50713f490852818ad21cb293fc0ad128a0be405081d503a216748d4844d065549f620d8908a4f705cc90e527991ea169a8fbc03b23ed49de3d28690a4eb18e42b852738c5e15c2938d1c300e949b61cc875106b149ae020863908e149a6423884524b71dcc3f5462d883e1dfc3f546258c5a189292cc4bf05ce250a92ac49f0d25494e04f805706fd492e020924aa4a313c428f51e1897e4782927c6790dca1a4a926c4d10b81492e31c846ca493155c0aa523f8aa615d28e1c139238548462a99210a477218c04350ff8c621a4a3dbc7490f6d42de85b82bf21fd48d627e80dea4671bec3178692a3ef015403751df91ce47da3f3c6eb0fce1f548ef52318faa16ea914c0c902ee0542912d1c5011d488e406886b011d48760648150a437219c0475217803a01ba90ac64308f548462e48574a41f133c8f3520d80aa009a901c46b00de482423e51fd823a037a8fbc0df0a9215d28fac6350ae1478602291eaa3bf128c35f49cd939a23328eac0551199474e0c98ae0a39f02cc152813300e947364f1846ca37702cc152832a949b013c52651b585ea0ef28d7c4cd00b60b740524937832624da31dc62b0c761cb28d6c5670fcd087e10f87caa3571f5442151a782620a3a8b1c5010ae9) (ReplayFast.packedGroup 6 0xe8c1585485857e416aa41c2c11cb53c161638f04a9030b1c81d547f85b20b1c84d547d834651caa3dce851d960b04739547988461fa23e4c76d0f9148961fb89b988360f024cfc4b3244a2a920a6c14d133e084c4dc54778ca211b2a3ac5f5046951ce3d4859084b30e643a7825906b551c620b8458a8df0e741ac539b8dea4e6aa36c6ff0f4e1a52a35c7b10d2951a60058090826f4adc06e4115884201bc0388115132a04dc138837ea8cf01c408a82a6a78b13049e2546584fa0c1aa31c7d903b21702a1fd43f0b4d518643788fca8bf174c52a4819874a0dfa217c42f0f1e20629a4c553269151762e385c0a8b71ebc39654558ab6130ca2a545980b6009aa2bc34d053a096aa2ac5f10b81514e05793be920b130c48253f9897a4fe2a28c957271d513e2f284daa3a3060c8e8544d80b20c02a25c1230411512612380268d5f016c46f86af122212643545447930a15e2a22c2f92731012602481b7011d4e9e17c93a6a88713048d95441898224d2a1fc8fd10de023a0a9c5570366054a452c403114950f60278a04a877219c42d93a8903f111c40f5439875e05f40aa408d8366082c448888f10fe4714049808d091e00240a8543781a207240b0543586aa096aa19c199104d03f6065812f01f941c633b90709407027c8fc81b105ba280aa18c4d1013d508e9d893a88d5f133446f88d9122223442d485a50362144c052848305ba18f435754198b964cde25784da83d7134c02d81eaa52b12c436684da9fab1be42744fd18156013c4ca895e9f47155c0b88150989f06242e78553123931362a988d1238a173c96481bb00864cda55ac7870d19078655a8c4d03c23f242558935189a508c7d14c4d83c23f2455a84ab189a35cc01d846d1fa23efc62784e509d217c4a184fd183c23f246268d73156a12ac25c84b51dc63f4405589c0989f0154327847e989b07847e48ab509563f542f88fd1096a12f47df8ee300b611f462684e3124e045c28f8503272931360f08fc9156a3f542f88fd1097a3b8c25a8fbf095613a40588faf1c62016c23f8083189a313c320929505a63f4a7eace3103c23f2425584e500563e04a0c808710be22540f08fc9024e1c1c3818faf1faa501e21a9406a8333e0455a816902da06147b78fb70ac216443d89418a86302ac7e884bd1dc52ad60f08fc9156a3efc25c8ee3286202ac2448d72a8632ad47df84b51fa212e477181e11f9250c46b9804f12be4a9c01d8994a8632ad4a17c4891f7d3e4e04f823900ae01642214ab583c23f246268ab51fa212f47718f93015624827c9cf931c6150b6278941d822e147a7c9cf931ae62ad47e884bd1dc63f340f08fc90056507491d84fd156a3f449088fcca85718c434c4f939f263f4ca13c62f08d13e4e7c9846aa83b061c0bd8f811ede02bc0e58926956b507455a942708d550a62bc923ba47623c2a13cf931fa5509605c84ec956b50747e984ab156a11f428b85110e9a11b47c9c0411c622b1616c8f92956b07847e48145283a3f4c7e684ab002601542368d730e9a144428b847b0c9e194427285f90bee3e0409e8fd50b6a049c3c58ab50a6a2b12a11c1e11f9202e47d782b91c61508606984faa83f17dc37e84e4a83b3e8c9258f93057e38c2a0ac7490a2107860f08faf1c620ae47d1541183ae249a0f0ce3103c25072a07d28d010d0786a0c84ad1f7e12cc771805b09ae12bca0784ab189a313c7d182c31f6e504449391f903c250544f3831b069a4d82a08c4b31dc6135c054848b282150767c982bf1f45506e2228326a8333f4c1638fa2a82f1e9c34c5415989a313c4f38fa305860afc7db8f93088a0a5419654138ab617cc9b154119ada12c46b9540f9f8a12c47e852d180ba4b42a06c4c109861492a05c1df02cd41c63e186a895bf1c1c3364adb831605fc83844938646124a1e2cadf15c60f1456d5409804a006407e54078bda083a536c34514d9501602d84cd08f948562659214a8070dd41b28142a80311f426f84c90c1928a65188a290a5628aa9ffc013216d4ff60128260a7f700ec23853f98382252a9fbc53514a94d4e263809e8b6b16143a487b287bf16d41ecc4250fd103c642a93530a3d03a607880e9004d0f3e1ec83df079e2cca9f7c2db27dd4fd65ed8bfb03822f5a9f9c2c3059e1dbc87b53e586760ce49f253d7a7ae3a224e4c7a113914fc60d183f8a7df0b0c16a90a08edf0b1c3b753ed821a07ba9efc0f327bd042e087810b004d06860d0850b007e03fa9f5c4b301214fa660b8045176d4f9e0d187a90b294f960d1844b0f520fda496d1c1238a12f449653e3808a013469d53e18226009a9efc75106b54f7629f8e86a7b70b6c9ecc2d9214d2e065c0912f05aa42c25c0c2cf059642f2559d3d917022abc2a38ab2970315342a48b80a7b314bc29a853715714cbe259809296eb0b4c16682d11cc92dc639a932e96df490448a4aab894612742a5c75d0eb61afa29fc2d71cc514e602e847e8a6700f407b452d955614e429f85330a5a2dd229fcb710a7e2e0229cc5450a9614e45b753d78a2a3a3a4b8c4c512e14f5628093c6a7a719c425888b4a7a31b6c26d53cf8d0e22d2912c045244a21629e6c1b10a2616aa9e5c1df12bd4f260d88238a78f06349d491f30ae94f1602a847ca787154c25788b6a673020499c53c188420c029d5c85b238a)) (q (ReplayFast.packedGroup 6 0x4a062b59280a66f176499b469789461a5a9efc8db28314f6e05c84e8a75f4ec4043471b89a2075c05143c18e360f029d6c4d101494dbe1a6825ca6af03340b35313893e1a5a929c59d24a54b8602d84cd08fd4b7e3af811706fd19963ae8664a557110419352998f62068c17248d391a623624f0c4bb13c14a462638fd4a50b043409f52498f0e1a62248c35504b9099e133944e86631244198515f8166457a91bc71d26ad3e5e25c8f96825705ac095522382e24b7a8fdc03d255547b60b892e09fb701fc7ed4b1980fe2c62455c9271155476e92e9492a0e312ec83851ad81024a423f3c4cf0fcd22e61c492368e6f1cdc45c50958aae50e20a9c17102a534a62fd94629a3f00b49894d1b87864fca689c2d327b53416169876e99ef00dc9d749d785b6275a277c46309dd33ae05b949881fb00dc07e4cdd8986507a661c60127cd32c60e791ac991f13440f18423014931be055943c989720c406d4c3187364f7a076c74b01d9300e088895888731d7c21c4011802230c25e8c49f0d292e960cc949494cf1f0c527ca65149e201c53349ed81662666223832c932f13047ea4937817247b2461c4c30bf247b243bc7a50b21215e10c88ce8d4f02d4a2046a3853e01d224bc5530b4d12363c0868286671a8c2d443318aa6172c34f86a728324a142d4432f8f1619c49b841c9816e476a0aac037026624da09bc33706664922071d1fb0d7d0046a708d05180600445e8803b08d6038c09b8d130c92140c625815502d205fc0c58173191e33ac63780b50bfe158448289350b2250dc68d84c1281a1ea467b8d290a2a517a0aacc0329c234140088bd101c604dc6898649189600c404341378ae200ec9d48c4b026e021ca72803319ba32c416986391a3d04de5d2832f02d205ec0c8818718de33ac64780cd234e02d409993af13b601ba071c01117a200eca708d0508d613f42b88c0300fa0cdc19a885910ba217c43a88ed026e038c689815518960724424803329c632c20e4c03b08d6141c60184fd0ae21d345d2832f0086013467b84c12886184439686530f9603bc09980f3191e061c19983312422346c2b2899711862b5a0aac337066200c40c680e481c700ec23584fd066e0cd41988649189600c40718849023a048c021806f016a323a09bc85d10ea21648e2801117a200eca708d0508d613f42b8874d18062e9403e8337065e0cc42468007092e1184005808f19ee06c4260944300aa184423e84f10e5a04dc68986491896038c08e86530f9504de199856f212a14446378085019a15ac06ec4a90f02059a008cc03066e0cc401581371a26004462593a9031a217443a812501b9004660181371a2600ac022807d066e0cd401f8011191e4dec0c3885910be21244768495133211aa008c03f180604dc689802b008a01f419b83350022123425e88491a36216423580870a0e143c236817b02aa31bc2b2936e802300fc09b8d13180600ac022807d066e0ccc19a801110b22124a698497036211ac283850f08da055484a8c6f03264a620aacba5065e27b2008c03f180604dc689802b29c234145d2832f010e05a40bd819118de33ac06694cf234e346c2a9801108c233dc260846b0a0e11b40aa81c90a3e11f402f92d1109f04b49d64155819a2e941978ae102be1e0c31d94e68023300c015804500fa0cdc19a8011109e09ac4338943055a330a09bd4d7008a300c19b833310ae323c09b85510ac2156c6378d1b02e6055425e81c12445215e015817f29ba21dc42f85c2826f300c42b8169024a04da42bd4e11a0a17fc601802b008a01f419b83350662163c27e812501c621c443b91c51092215c246846129b2250c67b830d098224d405c8cdca9d7156c2fa858ea86b00f4a1a54e98bc6136aa72d3a918965394a73ccb1057e330aa72c29729ca33ac1aa825d29c718e4a7154e58586330aa70cc0329c2538e68f82c719855386245927317a1537e43a8892a9bb0cdc198812101b920b60cd882ca9b717f427254d98056019c09294d78c92312aa6ac55f0c49534e03e8337066a4714424848d011d04de19b8331006204daa68c561033a164a8d3c195076a07340af515fa2be01bc8d38070a2bf014c02891c322bd533e0e78567032a0582a66c553278d532e478886327515326004889110e6037aa63c5d50a2a12d42d354c58be213aaa61c70109d1519e055804f12be50f4210803b28cd530611087150e82193433354bf87520882054c0a9009e27daa5ec5eb289552ee088847ca973011499e54b7808a4b22a5ac5530af1258e2628962a64f05ac99352cb824245a60b592caa2131c1c860c4c109d1256e281857f12b53a8e7519109105e4302884d10905b245a2a59c56726dd52c60569410a213492c88490c0a95f18bc34c5109a2120afc75154ad897a3132a55c48b13b152a601d846aa87f06ec25e85cf0aa650faa53c7070175529625e808ea94705fc98654a18be21392a4fc4f10a39527610c806ea937154c98454998dea4722a4bc0b512694b660dd92d8a91301c4363c65d0ae11b06363849f0d8148dea44923716e15256066815ea9271fa4203841907f11af635c86bd095152460b981771d794c1e3a880f3260d22e61f08253068d22a645c88a8a91f0f0420d83268e631cc43a9548d84d20a12a45c5f709c9522639a8346a90f1d2c1ab48339066) (q (ReplayFast.packedGroup 6 0xe8409f4d779aee061c0b68d84a9e331dc0c38ca6a7df53c46bf81731ad13ed614481009f474d3c0b24adba7de42f214acadb1efe06147da4289852a0a241bf492b836624ac7d1560186f20d9c09f55ffaa06276213dc27704f60dfa7c4cf8905860b547c255fd8f4a1804a6e55fb9b360b0c16a8da4abeb0d9cafa559784ba04049c19596abf30b0c6e255f782f624b2afac365061157ce066819302c903fe01b80cb01fe0cfc1bf55f1854a1bec4f655ef8bfe5092af6c6990f5a4a72af5c19f088e08eaaf4d4e7077a242433e8690abcf14545c2c5d30f862e12af2cc1f18421cb2af1c7a50c02210aaf0c4a30b253d5e2588f56a98313b4ae685fd23ca53044e849bb8be226eaaefc0cd032603da461c0b9118542f685e82bf2209577605c899887cf0f9c07f55dba2220afc8644dbba90a41226d4d0d3057e44626cdcda9057e36ea6bbcd771b35576637d9254abaf0b741408326a77b12fc2ac81c12779575637d94e6aba71f0c2d252dd806e01c496e8074aba30ea409f4ed982fe061476c55cf83322b82ae6c75d0eb219aa196c4490659572e19c833d04b5572626881df013d568e16d95a2ab8f55e4110866cab8b185c25455c3856208843a18592ab83110419552bf905a3f7c95f9514ab7f061c0bf8f8ea943130ca5049e980b60a2432589e8ab731c14adc55bda456021a13fc05904fd56ee4189286ab731124193558f858e0b6cac755b78f7e26ac3fd880114b546ee2298705237556d60ca8232ab6743ac36690d6ab631a0c25455af832205e481055ad8aa2059aad5c78707e9428e16c82c7214556a62238324ab4f0dcc32655a58c86485429c86bf01c6147c3918400ab470b1c6dd55a180aa1202acfc7230f654e6e05c939aab3b19c4365868cab3717fc2c855998eb61b029cdc4c52735565e1f38164ab2b0b1c7cd5593893a13a2ac8c1cd23a5563e2488dbaab1b1d643ad8844ab1708ec0868236ab131c24ac455818e0a132c32195810a720bdc8d4558981725612abfc8450cd61efcabf55818e0a5602ac3d28102cd561630184ecab07242449988429e0b0b6478255818996190c466866b0a72017c3b3837f05ef0bdc3eb86c0aaff18f4358557d8bfa25c24d4c05b08f91d5e3c589a88eab1d543ab86a8aaf715840ce8590aa1f0d54a874115809e02ac637811512bd55e62fe83c8aa2b066ca8a48bd8be222f297fc173010d4a6e00b929a81fb147438b84f1019603f40cf83568a4f149c97f557782da0822a5ac5cf296955d602780a7239553f62b394fc904f066c4135573832e5432ab8c44b032a08d2ab7c41307ca24227bec1970ac23df2ab6c9d51281503e0b6940f25d555ae21a820eaad3091401355678ac2059a975c16d25d5559615c9118aac71a742d253cfa79e15e2ab0c4f10a49554e2589552a1f30b1c87c555f858e36e22cac1a30b29557616590c8aab712bc8d05559858e43ba8e5c0392395555e16582b921412aae5558824a783016c266847f273209f49e05555824a05dc06f55538ce21aaaaa8c1b1124d553e28981b1092d553642a85c4aa971d7c3ad845ea4e30a9c938533f81024cfaaa4c79302fa15e2410c8210609551e0e588ceaa8b0aec69a40ed893a4c1c076858caa871ea442355418872120aa9fc671096e22d245bc671096e22daa9ec2b52231544e0919512aa7710643f4553989521e041df4b1b836a15642d440f9887203fc07c839b16354c260409308aa6b01fca9a4d9d8b963672a9bc5f30b1954d62ab93d2a65b0dd4996553386ce26ca45cc3d7117154c62f2914aaa5f00147d1552d8cee1aaa065c037025e032c07c429b85360a2c1bf552b875a0acaa94c19902c9549e2ec8768a6ab19549aa847eaa4b106c18052f58cee4bd28d7c1b1235d41be266906ea83f13440ef941f02cd48760b5921caa3f155ca8f5523857639e2474c20f11d215f2a90c35507e9547e0b88574aa3b043406887bcaa370d04073551980fe155ca2793d311b15176a278b1911b11ab633888db12164a54a2e86acaa2f03440b3545d8f7e5172a8ac5610b25544e0c0820e84ff191413f487d82424c9c0b580c910f954460da85590b4d543e06681990a6554362b08162a6af159c9ab550ba65212a29e0c92727824e62a84c19d02c54bd616f86aa9fbf158497a4f5f8bce10c4105441785ea028c20b8328921f243c7af817f031a3f7a7afc90f1ebe3daa080c0170201541e14a835104b9271ea3189c702c93d960c2817f1ec954160b3833f138f034c94f49ad935a271aa81c2c305aa426aa80c1af26ae06aa9a3c057268d53fe2ab817b0af153f60ef94fb942253e600e8166a9ef111c1fe54f589461a524f3c05913cd53ce056805b124e07444f3506f8eba1d7c02d84829efb072c0b14f779efa06440c68f769efb41bc0c58f7ca9e305e40c58d5ea20f441c85f82c32145075605682f503aa0272a77c5570aa6361a883c2d5057e441aa76c44d05460cb2a73c7b10d3153966d185e31b3542462e585e32121538e3ae8482a9c3061c91f54dd8d22128c2c654d9895e156445a53098aa619dc98454d78df650aaa69c29526dd52562ab85532045524e19c833b07f5518e19f833b02c9517e822817b1fad466e2ec85ef233550f604f81db13cd50e626380b12985507e00e809ea7e703340cc803d06aa03fa9f3c0ab2521) (ReplayFast.packedGroup 6 0x595241fceb11d72183c3c58aa7282a2aea2d0ceb1015258f475284cd00b6020c4d486b10ce23acc25d85531cf6020409e8607130e4c6c9db448d815258f475284cd00b6020c4d486b108fe19043238bf317ea1a14246851b0a2e04f441f8eb90e0a17cc2d0483f899a020c2ad84a900b611fc32089a90d0a1a6c365883f124e2504190831d0d062a843bb877b15821fd4561483f8362077c2d982091c7e2adc44880c90c9e21cc91a448d81521a6cb1e8ea5099a016c04189a90d6211fc320851317e62fd475984bb027a10e441f88c904122244447887f11a24c9c2d385ab1c7e15443df84a9089e12340b3444f8e0a016c266847f0c8e26a40ee89d5022e46a43b3844f0a3e4d341d588410e2e01043d4835c9193133404181b1036a38fc2b08167091a12a241fceb30d363ae430687630f862af2358c6b10bc23ac2358c5c708fe19043238bf317ea1754759851b0a2e17b475c87050b4311044e4872d0eee5902103c1c7086e222c4644101820258f4103427785b2430a103c2c7221504062e1885f112a05fc09086850d3641bc266805b1352081c25d883f0b4208240d880a5063225dc6d482db0a36010431a810113b2534c13b45a180b6133423f86410c8e26a42e1885f112a217443a807902fe00b409086850b4217b4054813d02421ac4b2c870514f606bc0d4844903be2a840fe8a888b4317b42d08705232120fe090817f0b86217c44a82070976123c02d84cd08fe190434d80830d921b2c67e8209036225dc41f93d519f520fe342855b107e47a42544cfd815204f402d84cd08fe190432389a90b86217c44a885d10ea01e40bf802d02421a142d086b10bc233ee16391148d63171c041855b095214ec016812101ce037c1a080c500120324033965f05024b7c2e087d10d0516862e384cd1352170c42e887502fe10e467e91910bc246142d09023019214ec06f45a180b6133423f86410c8e26a483780832879081e02d84cd08fe191c31e89a920de170c42f889510ba21d403c8861122205fc090867101521ac435486ab05ba25040d881170412081c400813d0b4233ecb3087052cb317848c545a182421682abfd18b0b9e4642358c05b099a11fc32086470c7a26a4837817f0b86217443a885f112a01e44308911024219c405486c90d9604f42d0851b0a2e33ec1078209084e06c4052831905ba0bd435887bf2afe59541638cb6acab0dfc3b3866d10820eac31a86330f460d7241fc83f2aff0b1c88e4cfb815204f401681210b8e59842f0853b19f6462c06f96550882077cb2c80a506321d9c16e957eacc3171c01681210d36156c29d80e701be0d0406280090192019c140965f25be029441f82dd0f7e1ac296fc1b103be078c1038c6325be109c3b383aaacbf40a40ef8167083e17022d0c5a112ef445c160882f21a1168602d84cd08fe18f42e1885f112a2164430891110c605fc03d867112ee181c2ea8209130e06c445a80a50b420b74358497780b6133423f863d00f619c434285d5041206c405282dd0d621684135898712ee36a42c392f8a87b1584254965f06d20dd428c81db287a4ca40528167033a560e18e9582acbf016c266906f088259643b39269108a0bd42128940acbb1104b2dc36524d159664ea837f05ea02928f9d1f30af9595e05482d91b5a563e31a82992b1d4bc62a892f0aa0f00fc4fd52fd807e18bc37d84710a0e57b2248c2990c6a124201ec4d1007a541c12f89510202090c13b92fcacab0324810551ba4d6546c9b05653891234f2b28c1df014958f6417963caa3713f4a8d535d8ace077c9ae48dd91ba513ab27c3b92b0d59362f29422ac970b1c6b256498f0e15f2aa1c4492a8558f6054963d090a12246d64ab58c3e2ad2b23c2c71f0953562ae94d4ac8b1c143179416aa6f156ca9b4319814a0c6404f561d836a4c9c2ac961cac7b1224b1e564389fa11a2b20c9d30be6163442185030fa21cb2b1fc6ff0c1d58f6242963ca81f1764a07563d815234f415f8dbeabab18bcaea54f9a9f2029291ad23508d158ee2f786d109b558e62b381df02c14d5e0ef9356ab3b1e2cace5637a936239ab1ac18f2c671e4c2be56318c261a0a8f4c77b0d05425e05891e8885710ac84b562f8f52534247ec8fd264d49e62ac927924f558b615f911aac4b589442f562b80761dc2a6cc4b70f86174c28a85aaa81f15640da816d00f612eca078087001e216442d88d129b2236c2d4869d266d578e37f95e2aa2300ec8af43f387ea0fcc3d881a891fb5444442c88511f958a658c88e6ac4f044429153b18bd64a52624c5eb276109de04182f504ed311e6248c4706fd589647693b6a68f13449a35623858239ea5eecbdd17b60dfa5f3cbe717ca0dfab10c7c31711587e01c95caac3b21fc47a85a8ac372f9415e8becac3312642d45617835e0582b0ac5e50b963962b09c7c31ce556d625884af1d8940460b99010a8bf061ca2f523d839656d2913c717247908ee229860104753dae913817903223daab08c7c314bd3db60b6817f1ed9583e66082bf195932366458c8d06fd58360b681872041582e0b38161032a0ef2196c6ff065958262d9851eac0f1ea4abd53b1a762170aa2dc79d28b55816aed909985b20b1c84c4da9a8fe36a28cdc5e523353f762f391849ef33de40bf816d1ecd3de67ee81731ef12b6e4eb8adaac07))))) (q (q (q (ReplayFast.packedGroup 6 0x30743c39492a57b322c4f284d72636035c9b9938d287a507c0d492bca8bb13f4a54541f8b86216c46d885f11da05fc0d8833b067e059c2b3945d184e30aca5a941f283151762a8817f096606ec68685e52c9a507c2bc543d83620cec19f8bd717b606ec0b3856717f54e3698d938d17ae2f6c5fb84b3010a4ec40c1943ca83f1e1c36494f4a763252c0478ba7008658aa9c6d31b02fe507a9a7c36d06e20cec19f815f269e518a9b9c5a713ca322c98d836d06e20cec19f9373010a12342b0816902ce06c40f6938d27622f5ca0fc5c3283e217a9d8c36d06de0d8c1b884b327622f9c60282e7012650f6435941f912a52f29d8c4b30b86267c42c91c50126023c021962b17a60b9c5dc538d8ac2021433c938ca6e74c6c06b84d706de0db41b1837117ba304c2e18859238a4dcc63886790dd251ac0d392bda4e60db41b7837106c62f740bf80d7017a04ec95e8bb0a6e7315c92c82bf17624d368d78c54a637541c5ec8c3d24960afc61d52dfaa0e303a91ac33d067218e4131520da592023c4bb8bc89b530cec19f8c67107e3432645c5a717be36a401d9273054a322cae582d918ed47a60e08c52a35f0a5cb0f502982d206340b98c87091a314a6d4c48b176927962d380a901060cf419f89e500b6009c020848b1b032e9c5db82bf1771279624589e499fb1ec4a494cfb97762e9a2dcc6ef0c8611f42dc86c09993179444788e70412150c2ba4c7b89162ec25ddc48917dd2ad601f802693cb02a42428bc09393122c5d349a9867a0cfc90649878ace507a4c1c04f2c5525de0d8883f8ace059a3d5c5870919169e63d806d0b4e122c5dd45a7ac5601542428cc8891b1584a314277a3824252133c2990c62535c1f8825c82034a743d5869880cb016c2668083135211fc21c8647289100f6b1e810104ee00f4032848d0152099a246c6cd096202a424586491bc2061c16d944f1bb6236c46c943310b636044c3808680cb00f413b81012c7a02a40328267891634ea032c6cd0ce202a403d80651bc64cdc46d885b0c9237840c389832785019636684b104ce1924163910c807b016c2668277020202a4324847f0c7a169c032803d0bd6122c69f8d2f02e21b34258867101f254642d081b103f2249c4a081e3063a279207cc17128b9019608082770b4e1924054848d00ca20fc6a0406580b6133423f863d1352192401f86cd01524a5446f89112aa60b744a081170c0e147c283846f01f2193c3298169164201942d045a78c9202a42d3803d09164ec46bb88db11b2216c16c80872b1e001c6d787a3aa6a35e22d3c64901521e8c9d882d92b1e36c46d785d90aa6169a3d1c05b099a11fc31e89a90c9200fc36680a92a4e4a5446d88df10b62444552955302d20b7407c89410a0e5072150d6131cd909deb1e82a11d4a0404b1e82db13b2124413b42a1820202a415096571a791ac6447820885431ac415081010922588c73446b18d6227623a7c62b0d051ac615082c51cf5113e06683b92a510c860c4963285430404227802b0c92020c02d803f0ee213348378671135211fc28d8647007a583404388610a621ac4150860f0b6616c4382844112820c6417a837f0ece19b455a8840854300ac01e960d010e217c476805b099a11fc32086471352145c28d8083007e1dc4190849105421c14327874f08de13f44bb918b26e640a2150c02b2c1a021c42f88ed20de0a843d1897785b23f9486785570ead1e8e16c90d68e9f17b4b2c46b18c92016c266847f0c82191c4d485170a36020c01f877120de1a1434d86c90d961ac430785b30b6211044a0831905ea0dfc3b3866d108218d43d18ada8d631b2402d84cd08fe190432389a90a2e146c041803f0ee241bc1908491054256cc160911c854311243d182a0807b016c266847f0c82191c4d4851b010600fc3b8906f019a077c0138319048e18d401e444f820200fc02d84cd010626a423f84390c8e190401383210922091a190c2db13b10a8642388430ece1f641bf41e38642249a080d63d015204040f186b11ad6113c69d426784ce4dea0f1c1010d9a02a435881e3027a25dc69681230e9e17ac150474f815205ac3a781df1a5d261e0039534889f170c42d88db2761078e35881010ce202a409e89771a5a17ac6a08123089e34fc303818303c5113e05486b1020225dc09e80a91a5a35049d888db10fe4c9c69788df1222048c2f58ba700b6133483786cd096219c423f863d0d5216843df87c30e9e113c6a34983800e021a4bbc0a92762236c42d85c32c95232616c8d62907f34fc2a992950b4f016c266847f0c7a26a428986cd0962237c46c891111a2554c8d785a686430c844a0474f924e2504190831d151207d455042a180b6133415085a08d63122c08045a18d9a4a5446f88e1112e244410491af2aa512362f285d91d75078e9db8987130658da080c0a9020234f4054882f05b236b2080c1012b2a38aa080c6852c7a1a6c041810117ea2fcc75284cd00b626a423f864103c605a40c1816b1d6238fc2b084a90d061c8c3bb87812652164c0b281630b66034492841e3820200b409081e287571c8c34141e3815258f475284cd00b6020c4d486b108fe19043238bf317ea123475885a10a36145c09e8501107e1c1422081e312820c6417a837f2caa1d9c1d587d10cda1d3c39641e388821c140f185b92352) (ReplayFast.packedGroup 6 0x77c2e04bed802611aa5f3c61f2c852efe2fd91aa92ff25fc9c749718bee25c25cbc0af28212b76312869095b302d448243bf877e1e0ca9c4ad7809e4eb2524c1b326750f9e0d280cd07ce3f7a07ec0fd0a4520f63a193228e830e8c3a0883d044122e640388b8879f0f3c5248ad7078e2b62524c3d507962b7240aca49102a2d743ff8b9695970b5415f90ec902b1ff440a8b6a9493204440787f716c1043e086810f013d291e74d8e2702ee38ea51cd5b714bd28de33d861c92cf18942b8483b8ab648c44b3883a93cb47e4210809e936300e485b8072933f0c5421b4983899a53ca4aac17b010d254e2f3956a907f13e408980d4901b0114a52449b8e86088209dc0410275123643f8150879b00dc8f7433d85324d82157c083067a0cfca2c41a1832e12320a5c83f02960abc66c414b907e2034046836f06da0d8c1b88339067e254c4aa8c6d1306052c0d08c4717fe03240188173010e217443a846b09fa037c08e812523ee2f320a5c83f06de0db41b183711a1e052c6238501107e343c1b7837106da0d8c0a58c4712aa31b45ff93a910ba21d40188177019247f424d883f12a6260c8fb8bcd008a0dbc1b8836d06c6052c623895518da343c2ab84b3011a4ea49e388590b8e178c8e28d25011e114c9e4414b907e20340468339067e0f3407b813302950f3641f8d0f0bba260c4a9808d0e4a1c640cf8ce90f760f3411191f702950f3619d83391492291c1e68a5c930720fc04680b3029525564a9883f101a02144d4814a92a7254c41f8cf3011a02cc2438bcc92a7126c044880d06de0cf41b8833f12a6009c030883f235e583c5ff4953907e33cc41f801b090e27dc5e6483f901a27ea24dc80d107e20344fd880d067a0cfc041802700b607ec24d8bcc907f27ec617480d891600ec0208d808dd30afc65a46c385960ae464a45a78b96533224dc48719e505be5eb81b3287902360b7808d07e70dbc1b6836306e20abc16982bb17cd0abe5ff82b9198101ae04184d10ab612a2034c06b00d2009a0fdc083130505be046836f06da0d8c1b881fb17ce0ad40b78be083f7023415c82cb192a05be0209234829f05aca5e40ff81fe07ec0f98ae281ff2a7c0fb8a70811b169c4f28c8b011a03fc6178bd7058e306207fc4b301fe053c0d9816d133e0abc0b785c3010e2ebc00080050c92488c5e342afa35e0abc6568309858e3252157c2d92c1d079646d93ab11b105be0a781b301fe05b442c84b3238a023c021885f112a267c1b68371028e079426b833d067e02f44a98027297a00fc5d7414f890a053c63d814f01fe12cc03e833b269e05a40b7885910be216c8e2889511da236c157830917820fcc021800b093606c43618bc71fbe52f45d746c38bca4a544668bd289370cec19f815302ce2f1c2a885e5279e513a1f9c33b067e4832184c4b306760cfc022899f12864b240d882dd02a6059c6d484a30ace1794a278cf1252a1b243618d1c855f2f34022899f259206c4156416f82d2170c5528baf179a066416d8bbe829f03fc0a7885902de02149a78169010e00a401989a9235e32720b7cc6d05b24d320a9c33b067e559a0a7d1c509660cec19f816f011e024496481b1029e054c62b82e723aa31c20a9c05502a50ab619d833f18da20fc68c416f808605bc0a98c6c82df010c07f962b010a0b1c62b4153810a58aa0a7cc5f107e33c207fc0ff09660cec5ed943d010a4d3c0b4814f1fbe0abc5ec888f2979053e0428bff17ee053c8e289c911b2179494a8c0523aa0ab20a7c4b3276103fe25981b301fe2fdc0b88557263633220a5c48b179904ee14c95ca81ff0db41b8814703ca06cc1b7836317fe03fc0b78be6820f236494a40ff86da0dc41b7836317ce0db41b8814703ca06cc25984d7067604ec08380ff017a2e9c4aa8a391296052c99c886681ff05ac5ec836f06da0d8c39083390a1603fa083c13b06da0dc40a381e50366135c5138107017904ee1b68371028e07940d984d706c606945ec8107017a2e9c09d81211439041e8d782c117c1023664589e50b4e0dbc1b6836306e20cec19c92bd028e07940a78bd717ce12cc0d9830902a605bc3d883fb07ea05a42138449181617bc046820b05ba223c08382afa38a4ec20b7c14706762fb41d7816f159619240d34153a35e2f842598bf70bca054a156c48517dd054e2ab81b306da0d8c1b8836f17ce01fc19d961b055e054c4d8880d10d6126c1568092855f155c0b881b306760ce415782ab1632023447384272b5615e2184c14f17ae06cc259836d06c60dc41b78be7028e079403f84d7067602f45d389551472252c1d7886f17da0abc1558a37061219e4374946b17ee155c135414f829e49cc2458baa829f30741f981b302da46bc0a78c950066021c42f8895297a192461e414fa35e06cc259816d19fa21648e291c10126023c00482ab029d33f62e1808700660b0c61d8c9b1977069467e43f382da06cc4cf8c1d06da0dc40a381e509ae0cec19c80bd1772289c51c83af177e06941f9842708920aac5ea85ef011930760b68c1d096606cc4cf92df010e32ec42c8bc7263747148e0892aa5bf000400280290066488c91a8ca6997706cc259816d258e021c42c91c5238224ac0498cbb19de0b9c8ea8d14983b309c2f292df184e30640a380d70192170c0d4885910be4704476909529fe)) (q (ReplayFast.packedGroup 6 0x514407395130c1a0f5c516858b14b90b8e425906d1d2a05fc07480d722a206bc2f08a2d05c6183a462cdd9118a452406b80e920da3a540bf884b024243ec8ab8ce522a204f42ea930d0912286c5108f35227e161c97090c10c9e11a287dc9c1035e4b32425d06d1d2a05fc074884b22a243ec8a485c310b247048ad91570bb24c9c806819d0c1a28b28add0fb2292231487d91491d2a41b4425915119c6022c673803b0ae211ac3a6850319c251448ae50fb9096454407489c122ae28dc425915120da3a540bf80e901ae376409085c310b24704993900d033a4b3251bd15720da3a540bf80e919c6339c01d857128ce11aca088f35024644fc02692da909728dc8ad884b24e63762425c84b01d233948ab84c31fa9339674a906d26f6217c476817f276d0b8e74a906d19c6339c01d946705c611aa425c48b229103a6074914920da212c8ae88c51d2a33862e1885b11b617ac94a927322b528468a488c589163762425c0e92292212c4628dd9090e24a489f48c5890a475489f484b818203a683680e9109637648a880bb0bc21404090802d0306022474a93a9216e4f5442e885f0aae21d444a88ed12ca039c45991d10afa031c1eb8383040f1014103484b807602ac2358e9505c73cd48a893a910be23b444a885d10ea21648e2803109fa060c6728ce112ca048c2f08009018e039c9ea857d0412083c24781b907ae0e0c0488437118a43ec171884a81d341b45088e95006205fc0748dd9007602ac93194a11e6a21d48ab8893037646ba074ca3722b6284403180bb2486122489f940501d2509a931c0ab08d63cd409184fd01be002496d94a122ad46e626184e4946f498c74a4a11905e1be4a2490b488f3190451b42fd85fa28421a1c56b0ad2278a074c82f09e2022c23c85f1068637642b8944300aa00ec9aa86270c8e194c039824701d111e65bd84c1011646e421c925108f20de4a2584672715512e8ab846d0ae23a5401f8dd91f62512c2ff90b722a1512e8ab84fd20da182443e85870f7a40321a1c82f216a00bc278851309fa171c26085f90b5a17c48369151024e512c2368e95007e061c9bd8fb110ba217c43a88d5112a039c2a7820f04120d0c1a2840507a9512e04584a9216a338c673874d253e51268ad82c121f550fe8ad9263858e43ea92dc7230ac61adc2e045bd8b7a117c2b286b696df2dbc3704b338846496a1e8c3e107a22cca921c4c709c947fe2ff84e48f0b127424f8784966f1cd49318b7087ab10dc9218b70878f0f1c1ed83d5166d2e8656591ff17422d9a73bce9f15b639941608e76a87b1b6c3669130a82f505c74f541f9d3e02dca0bcb7517023a1aa08c055007647dc03892090ca65682314c629252507ae04181eb2952274c2819334a42f00ec882c05500e53ece0c3817f1f6523ce95388f29a37346c8824b658076485a565c7bf16c90a361658aca84ff0a3413f487d805a21f2848c5e52121260e8378982a35b11848d65203819a480a814c17f20514fb60fd9466819f158c06753cf89865312490c1fb12414bde37f94169557133c5554b7b822e2dea089c11325ed32060468c809a03052c6804a038976280a23bc4bb08ed4bbe04292ee8d5f12ec357532989464ca29e4c77b09514ec6595947917254eb62fc80ba987b30f42b853ab8a0e278a9c6c0b922114e2e3089448a2c717748b1446f807618d414f846f04ba4c1c3e54c4d989a50fc42c938aa6e7072c0568926a6ab52a42b8934d8e9a144210fc4c908fe15c43b98c470ca6087c17250bd816627da74fce9f105e42f29a5c1b1119d4ce68e3937aa64712f403e91c5116a002c964531b8d9a554a98cc5f71d394bfe02a9354a54b06c40e085c11d3944be230953e800305ec25f81b3163221649bc8001000a488a882cd05220a0ae48974761809e4a94053876091e7029c4794c6d91b631b446c52178ae2130461e5167802646e42355103886a3a8a85dc49f0d213a7685d91671d3a492c90b50bba20620bc85d51038582440a96fc7270e2a1442960c03f08d54a862e384e680bb004c02e934b08d5485e85d82bf220546e623d85398a7249425bec4c1095216442c791b909ca1d243bb850326ce1cb43da86170e12510c97080ba84ab015401387cb04aa4a825bdc5b324a12de605a87032b092dde554854d16ed2d3e169955c969b005c90b4b4b96962d345a7880b16f92d363f887ff16992d2e5bc8b4b0fea2dea95ec2d32aad4a8e5b28ba316d614d45ab528d816a257c027949c8d6f1adc91ac4230fc9344e00b801d00e12e066898b80a46310849f6522d803e0064038520d85960b4c86d51fd93ca0c028f7c72b10a92e8e5d091ff16d32e845d14b6596d247fc5d08b6496d31fdc3ff87f116d12e8e4058ba2974320443fd8ba096cb1fdc3f78b649743201c5d051bd86e21cac28f51af8baa512a8d5c183263d42de9d4818d2c4936062a993d492e7131c4b94d25816213aa687d4e1030e4c64478800119fb218c9bc444f8ad6113a679c03124f64a3497f495d92ba4c9a674c123199305fc91685c287cf0f9ca684cc18f4a4a8a13bc27711cd259e33e849f00aa52a44b38c9589e211f2645d501274531ee2b38085258131c68de82b298db21fc8e2892a98af4d9c2544c47899230f602a847f0ca601c260ec72d0a0e13ea4e0c4c31381306622488429817) (q (ReplayFast.packedGroup 6 0x24846e5813d0916286c4ec90c109ce161c9ca45a1988e504226cc4891b960e9641783a48427470444791ae821f043c4ec82131d3a121e261814d1faa22aa109c4871b96043c4ec814d04262d948954213890e372c1098f270376154c03e810f13b2053423094c724e623d474f91e5116e44c2243c2131e4e52dc433885b26f63a1a109c10f13b2053426382131d3a154c7438187090e372c9bd885f11da136474f87571d461c0c27444d9821e2764263814d1fa9121e08789d9198e3314a33421384263a1a21dc4a30b8a10ec35c84230bee1f92199c6810951084e08789d9098e01b40a682130aa2155c2548fff03be261c98080a284c333f44784213830e043c4ec8cc727da372c9bd85e110be23b45be8574821f084c793814d1d0e043c6e5804f24e6472c199410f821e3e9401f8e87030e084c79385e5154a121c42d912b11b627ec4948260821f3a1c1098f270bca05342e1885f10b6225446d810f1b96121c8e895512255043e0a68cc7198a00ec939810f04c33a7c94a9130842741b40a6821300ea0a7c1d24213829a084c01f83a5239618d414f84d9003e4c1c13043a59d0e49cc199d3d91d3d084e109833300aa41b2199d06d1f4a07c40a6803b23ee01c408e83a506663a7426494bb027d0cce2f281bb19923a1a12ac1bb0aa612cc2f2886711b623d40498333289d055647888970411053668d89d9042625e446d885b1d0e05340438fb1006613f4806414da14e16840a6912d12f2236c42d8e8727523e94099803b02d205ec7ff808502aa0334287825501ed3ec60a6912d12f2236c42d90a71d0e4ea47d28d1b13b217747d88f27096622c40f28575036215442ab91d31ffd429e68d8fb10181346e2d080b51d0e417c68d90a692f33ec479385a1216a417c05a89d90966053489685dd09b612144bc912aa16b20bc853c1f11f62168401d80c113f6507c2d04fb18b4202ac4ec8fb104251a1e34394b49f63168474380a720be05348968fb111b6216c9bc8033214e346e93a8d1a9f63168405589d9009e3ec425888cd22613ec62d080ab13b2029c82f814d225a513c4bcd1d524e63ec22d0cdcb2956372c743802b029a44b42d081f126f2061c05d885d10be131c46a889511da25e489594050a26178409388b316fa53842be854f1d3a201c4de8ea296fb13f4280846b007e3e922d0c5a11f4a241e01f89fb1157346c74346b78c060f22314c5df0f1653fa2d0d05f1d0e053489690b71d3a130c2fc882f2722505a0f5c78b120d053674381eb029a00ec05a80ab0ae211ac82f8f270c9213f4284850300da3e94018817f0246168474e861183764b6ca6491ae8b43331c66284c3110a3a7c16390ec83d7372c455814d03d6130405d85ff21da0b1c9c88e9e83d705346e58cc7198a020c05784c703d63a742ad85f109521224895864916fa52840d381df28aa25043bd95790d6d07ae6e588ab0b2e0534057905f098e372c02d864925c250147d2817f024204f42ea88cd2af244c43b18ea308b61f0c5518a81157a161c271858908d219445d1414d9d0e27646638cc50c923e9485a803b03d6029c0a68f271d3a12cc24285d1225615c4a5480550a12140c10f816902e63ffc0428561286e48dc28f872d2b42194c90b822d042e16443bc9572843f00ec018808710b6236c26d89fb23aa3ec20f5ce8713b2192485a8fa520be03040bf812303d6084e242912a83d717ac0368cc7198a15c4a5484cd25c21424281863d03d618a489885a11d3d05363248fa5090a44ac2648055014e3c9c2fa855b0076331c662857108d6142428190fb095211fc308872d18f6087c7ff85c102e6085c10989750bea156c25492a50a92053287dc5f50ab6127c30993290e5a084c3bd85c0a16b2764836c48b1b954036853926b1a3533ce0e08cf2989b12f462648bda38e4b22455c489225520762f8855b015e075c9e7871b28aa22ac40e88bc9f6350f474f49798912372a40cd37b030e25e2087c4d3009e0284037807113ca043c40c426f84de009a79ac707284937663bd87e299cf020c26991f099cb18f49704ce38fb210842e04b71924e027c02b8522924b0e8cae147958e6a2dc43ca892499c300bc0334b6f891241ea51bc48920ed185630a82469423131c254493d96de1d4a148c4c50cda198c148864c918b130425447c78f8e1b8448b893c86e70dcc1b282a8910b4d0c97245bd83a6076414d408b81163a52275c4c30bf2075c0579347014613ac2de925b10a9212e0b889928e8f072c414408b811650fa347c0af2765041e01f862508d9022e04595071f6103a69e981068117022c74a9273287d022e74a884b22a21a3c28180e9142217fca298f351bb2338c0458ce70e8e455c2448241227e40342608561032e50dc25493290a3e185c23d47479422212c8a8868f19c6022c67384c30ab612a49b3943e8d1f03a4508884b22a217fca298f351bb2022c23493811d2a403412091570986156c45e84a90d1e1d1c3bb9220848309048df93f890973a542808dd9024a00b4074818d10964ea442e887501ce037c06280c9201a20bca6790b5068a3a8a425d0b722ad0b8e9148885092d03a68368123118a00ec07482e30ae211ac3a6884b138228da425c2e30a0613f44258ea320da3a540bf803101d2338c0458ce72292170c2f58ce110ba217c8ae8875112a) (ReplayFast.packedGroup 6 0xab66158d0d0366054c634415f86e20db40af81ed055a049c19c818726f6178442f889511da082435084fd08d600fc2808c0f03763112350c18706760cfca7085750aa2155c0b38c6886730dc41b1814306da07b419c833f12ba2a0c01f864901ee05a43504a83981e3114620930d02a605b461b495d824e46f41b8836302860db40f690290d42054c4ae8c69185606cc68f8529150925769868c1312ba264a156c37106da07b460a8c89055a321c32481531872090462942ad86de0db41b18371216e30e401f89fb05b232320afc3090e320d8c1b884c3294213942e385f7028608840af82ad091231f2156c2ad0912307a156c127055a1224677415f8e320d8c11085c700660dbc1b6836306e22a0c60a8c87192601140af8c5302f6155ca1493d50f1630e4a838c8c82bf30541b6837106760cfc0af856702d2059c04381b10b66216490a91c5267a3242541c5c700660c2419d833f024e2a0c6138c35030e4dec40c885f112a23b410481b1151653fca1495ad18252a2e4058807157d2a0e09385c7055a2a0c0b4816d269e319a541c1270b8e165c54181b10b66082490a888f1a2a4714a5c4a839a2e0c243928da9028e06cc5458a69151215040d488031506541c2da8a8c855b01142cb8309030e4dec42e885f00f222546708209050206c40d9866d0c5e0b641564bdb8612425a5ecc33b067e159ca054bb98dd22f6437480770916052c1638bb897b301dc09d8ca1057e32da5ddcfb11a012c360158b0992aa21744e4c875029b03240a64733805600cc5db46a1984e321c5e3930d1a1905be0308cce811f1454686407793922fcc184836f06da0d8c1b8909717ae01dca50864917f62f6404780b701722e9c5ef81ed296e05bc0a9886717ba21fc2ac921c811f27241848bf3212e01dca508bfb0e521c941b7836d0e560dc4860949909da2fbc2928c050c9a1fac2ff8bdf03da05bc350407793922fcc184833b067e01dc0d8816f17be02e4482959302ce4fd203bc9c917e601dc235803b174e0c2404790c11775023e4e48bf300ee11ac01d8ba717ae011401f8bd900262fdc184833b067e02e45ef8cfb0306048458484c1263e2244272847d17f621fc2d685b32452059c5ed407793922fdc5f983090e321cac27e8077016e02c405c8bd717be05bc67d84c109ca171c2888ba7008a2f7c1b1837106720cfc01f8143024e03dc0b482091122223c45891c50e66023a584c0450612060c09091d1263e171c8dc8bfa80ef27245f983090e521c941b7836d0e560dc4860949909d2564c5f78c050c9a503426184c717f61fac03b946303de4fd4350c51501df2c2c58686a1161101de4e48bf3061213a426383710e561284860836f0e321444077803f0ee201dc03049c9890a2fbc4e489f901192f862ff84ec9747131c05784e88dd31ba44178c9696db02d44d74a5395962e8c5b646e98dd22fa21f9c62f0ccd0c2618483f314a6336465a82c717d1294e18483f30d0a1be452943f387e61a140a586f917e60ae465b43098e0e1bec09d8d0117ca0c245f04be59a020b0416c8be49f63328416c8bf299370b6416d8c9a9f4b13442fa81d710a53e8e32792e09ed70c0438d4a458b9e125a521c64f0ae129065208a430ff22912667c4a10ee10f3619c833f0799294e0a58cce920f241c5294f61919a004c90a868108d611b427889e2910b18dc4424995a0ce26548324f279e4e05b40b98f729e4f3f640bf8f609c3b38749238a3b02e238d41608e449d2b5784a354e87882a0c7422e4e41857e43ca70ed45f030e05ec6e5c2bf1fb1349620c84009a374354b168eb6988f243c6238e411c5a05ac72b4cfd89a2289a663ce950f163a42121c71f0a2100e601c8242998b47144384c47988e48bc70f4c47830605c470e4b7da4160b345234b65857639f2580d53d21a5102e018840a95e736ec552c2d92901295e7e59491205529469068ebd059a39aa523c2bb1cc1129e2538026947f19b48db86629477520c7254a35a57a482a145c37308b9090e145824293cf0dec4f34a33856a39f2518c5df0b923b1a513c059013d102e0c693a9256a039a0a4c40b029120165198a350fde28c23f9c8050fe62bfa4cac5cf0b96418a3b4c5610b191d5e2e887688b371d5c2cd8a3f0b3228ea2cdc59b0b3e295a4bcc7f9160124b65788af30fde2bd2490c7091a49090e121825e890f121c4908f6b031a4042490c487148d241e2a0853514a122ae3ac875d0cd10a4626082908eaf297c52a85a314791ae6318866c89b306bcab381a6890f121c26c8e1d02fa38b226cc17524c1121e0c58f6a82bf3e8c0af43a580b24d4a139c05905e20272137c27304dd053601685012aa9043e1d28dcb2956043c82f814d090e44b4a2084d92255121e74384871d3a241c85b8fa48d63174cb084487874a372c24394aa8b7f197c2b8421f836624b4358410f9d0e043c896814d0c923e940bf86b91e4e16fc10f94a91b964c342458e9d138227622dfce870d723c9c087912d0c923e940bf812309b244ac0f8814d143604f401d8055132a16fc513951d03663ffa10fc10f225a140c28486b91e4e1364895806d029a331c66285830b0e4cd489884bf043e4ee44ec421f9d0e043c89686491f4a05fc26c912b0bd6122c10f8dca8d733a1c087912d0c923e940bf812309b244ac0f8814d099a)))) (q (q (ReplayFast.packedGroup 6 0x5cc9398bb92011295e16c8fe293a700ec2b8846b0c4e18cc28189d328b616424f5d4d526d11ac60b9818d13d61ac480249eb831a05cc0bf84b701ae121c2ca8d852be22edc52b46b1831a1ac21a4c18d069205cc4f5900502fe12dc06b85951b0a121c05a8707054a26624f5c18d06921ac60b98bb486931ac40bf8173096e165406b816913d64fbc1a489731a950d2606b808917a60b941a48bb297b7471433888b5001647aa1a4c5ff0172111c40f82372b160d240a04bd3811217fc3d4879d17a60b4c6be80b9088e207c11b958b028251041b283490fca156c26189bb180616ea5e9d39b17670b4c6be49eb8d6205fc0b984b70bfe062c0b480b5126a12744f5959b09da1c1c18485710a06189c169810f18b6516a5d8c49d09cd1ac62ca817f02e612dc06b81690d622ec49f78bb31b121ec437c959b09462f1a358c5ff016a2de48f2890509ce13b424e86f92b3640dc81a903124ba1ac25e4c6f909d92ee61638fec8b2b2ee4245817f02e612dc0c58bc9105e2f6c2ca8bd297b717fc260944101724e4451a4bd397b62f4a5f4c50317cb274ca854bdd8ebe1d7423d4697a9aa1a5a2cac5ff0912317c8078c610df216525edc2d30912406a5e9c5ff09123cd48004bc99fe620bc15f8fe4978f15742af8adc97830b4c8124bbb8df207ba5dcc173031a2ee45da900497730634245817320421c1c0bf8173096e06342459021017243042449016976f0b1c7fa45958f6216549b383dc8c3b15742af89e308d2142424e84a313a6190430e801f08fd0966a3594e70cfa0964a47496993a625a25dac2b91fe92ebe3d386f70d312dce1b4836503d90f9e01f850b07cd2cde1c48b36951b1264346474b8aa61e2c95c43598e960d6241bc777106d16de2db941c9517140c2344a8584d20c44142409d815a551c0e5801d01392a0e2a984bb26e128ee2ad947c9453159c0b049dd8dde0a9405989dd034127b63839096933f159cb0b498d83361584416920303d9168601d85a092ef00fc8e9834308d9233e01d8571119e11ac27a89e292bb0e2c4cf495b95e6241e51d8e4c910b26349e8448d891a219a3b8c19d26ed1cce15c82d30e66416a3a2c4c30ac612a2399c2b90596492c81d450d8a1a2bfc4008af08a1b1fec4098af48a0b128c28685048c9727940f4405f80be192c23f46a189a61a82394c10b027d1c9622488408d43161c2c1858b12d51a56284895a896f38cc4178dcb1fad11de009847c88cf24444f040cf807e11c4067888488b31e4ca14433baad21cb219cc0d11f690ab620c89b485271164a38841302c50a4639c83d7068d09be3a194be838700ec13787ca820b07e408281c284d71d14a37415b82324f82078c4f101e103ae27a80eb02b60352114cdd924ba1a5210ac4b10da253a20f7c4c109c906860d0805300a249c20d0c06f00e20a4c8e1416f88a62efa0a9c787285104ee0408677096e09aa095c0c923d903be3658ac2811f19c425f826a80c31ba4184807700c202a401d812b02be02dc67590c109d2192423584c309fa473c047813b01de30cc68e8d0f192104ee60f8cf11a1e31f2077c0a902be33ac0958309016e430432484e9098601dc01d846b09fa12843b88043239e023c19f833b2b260dc41b681ed02ce13b42e380ef02760ce435088e7238a05bc6158a4918d104ee28a8c8881df0cfc19d815f061202dcac984e909860dc4054836d025633ac86091cf03da059c39287eb0e5621541b787290c9a03bc09d8c1523d2322209dc15f061202dc860812b19d613a426180a900ee192401d846b09fa12843b88043239e1184047833908ee04ec9398cab05b23462047c37106da07b439287eb0e5621541b787290c9a0c246438d1519de023c0a980ee82df118423b412b8256057e0af813b24e62eea0afc309011a0a944f68077029604ec64d412b80760c2405b90c108d60c2405b871906de0d8c39582a529821442030c6e900ee0c245dc806102be04ec3998bb71876425c9f4812b09123272095c0770612425c60b833b067e130486084e50172171c8148c77010e048442c885f25b247148e08895195604ac104897718a9057e3748bb900c200fc03b8309027627ec5db90970c9211ac0b78cad182e329c27e80b918ee53c49bd8d0f10be32ac47684c3266213942fb8cb280c32ee4374807717b601840af803f13f60b645e6416f86120dbc1b890c102de13a20afcbaf00ee0c2438c872b02be130ca5084e909ca2f1c28880b90bee063428093a908d22ed45ea885f0c5e23b49988bcc82bf0dc41b18141175e2eac03b836d179246f425e81a1178214540af81ef1762070493c85491509068603b830909824304272847d0172171c0218bb52052048c96c415f97922ebc5d58077009a14540af8bb52052048c96d415fa37a2f245d787250e320db439580b92b1206848f28bd508022f1c2888bd30a021f0c5b9406197721ba45ed807706121ca4392871906de0d8c1b8833b067e057c05c9589284a43044d784e92b2608842ff806109420a443b8862f08ce00fc3d9822902ca08540b342298e320d8c110872506da10048de82ad120e08a4280817b186d08a618489071452140411492a318a1057e5dc86e917b6057c03b433982d2061c814816d269e319c3248c36855b34346138c410482319a0a9c2ad037606d461381531825) (q (ReplayFast.packedGroup 6 0x3b0c9398d40906b08f4a9546e58f262a3441a454b89a619e4372854b19651f3e4e9945b077218343e7878499e333c40458431021d2a1636d8a849b5303144b24d97856a3a026bed5d113a135ee3b387289a3b141c22789e29a33051496f95b0906b1e4c41a4d17827a048c53d4d15802e4d4267dc3450a0233ea686c34501c133ee09180e099e310b48814cef856a34d264bc4851ca6325c55a907a99cf19442b8446f92a211ba66cc73320c1333e152803b0c6a097a662c2c720ad33061608e4c8d4700ec31a829f23961a8c9fd922d00364ffc079839b0e5132de848908e996b4e0c9994cb38dca339ca6a9382992f49cc64b4cab8582413a653c2150f1e178ca234c9d91da30d264dd2732125325e24584851b2d2fa637b92768d4327cc269808308da11ac31586a10d2a2fa2649c75d2b313246b0a8e56991b3a642e2455d8aba140ca10491d83222472644c2bf20a52ad616390529093097c12e82450ea21cb235dc0cd15690cde35d8b32866b0cd419b8848990f1d441cc835a98fb0b9c9974c75838212f40bd92c498e71d4491c41fd89e211b401f851081ff03fc0fe81f903ea29da4d2c74d134931b69e294430ae252a43299209242d31ae2ab881a80cb4b84320806498d3122489c4b55a846123c9e3452f98d22d742978b5498d3151c29a8b508e1b161c2c283fc81cf19c4367870c81c3039c00280e098cf013425c9223000a4b1a4dad2bf0f625452200c5030b1d09ee211827a87a726d49e4840087230e440b683d287230e4425b49818896211a1cfc187073d09560dd825491530da44c04149a4be22a40a44c638332079a189c31317692da68838e71057a3a0a542c6cd1d2528ee3ac875b108126f64de82e105be3c7a4decf2b05ce43c23b2c855022e17023a9c7650e590a1e1438752822b26f408a477f937a3f42398c6dd0efd0ede0d183b687170e2c542439387261cc20b7c6f302dd17ce2f98a3a820b1014082413b88c204ea1f9c6f907e524862638920937b4a34a2943d187b60f42347c7ff16d116de26189bc85f7131c347427f85f609fa27bc4f70b6d017e265805e9043106441046ad8d9a1ab2630c4cb2b492746ae689d096d31b245b449658306259241dc5f31075317e258963a807b07c401e48b788c222da62ec4a32a09271e25189c698ab06247af4b7d870a2df2629c1c1096d1176118845c860b1094182429187060a421cfc1bb258909d613a864c85170e7c1454c518ea20d721eac38307a927ae2f289ea988b134404183338aca0cca147c28f2555310602a805110a908461b48210987723648e2932f18730b9c73e4c378076158c2b8934d08d5233e71f8e2b02ee3ac23bfc6d70da2456219fc133067e17d461b433f867e04cc098803b187213242358c37022613d406a81cf2ae6552c22f877f119d30e619f8021026604c401d857108d630dc28484f50ab612a406a88230c26065c5f24c37807615c4235874d09ea144261ac55702ee458a619c195039e4e8a60fd3b524f5304e2ab94288d3b304c34e8185031206047164c17a99615ea60ac7a7035d044602a95a100760444078846a917b22f42e14c139eee1a7470f818f1cad1de63bc87ba981741942ee906297f7393415d8e4e97a756547e34bc7a0aa0b1c841469d978e3ecc34e8e9a978f3ddc7284bc18ace13446054b7d8e7209341a3938716f92ede08b9608976b100c21b4bb38cbe1a625bec30d2919299e2ad859094bb4b9c0524a4f8746126a524c22b23ad28d65248cc522d11a760c181891c4d09562a984b300fa179412a93c30d3e1a7404994610b5127ae2598c6d09b51c368f082e1097e4c52310c6210e1a188a48cc6b1146a3a0448c8e6e8d6328d45be45958b2657845e345058eee1eca210c701284909663d8946b0a0a3a5211dc42102e6541c6af417382d2035c0bf8173096e1654358823b27de09646be82b91af5096612c87b10841096612c842093532e3c5c8880716b510866c482c71af5096622386fb29ee09649f843b78c0251ca1a4ccc10dee27aa11dc349047605cc1db900324e62f021dbc18b069208ec4ec86b102fe05cc25b844718ca318c0b4803b0ae2293c957882f22be11ac31386331862140c3968325876e0fda11dc17302fe12dc4d480b3047647dc5338a5c8477062c0b99273084208ec0c5817302fe12dc35889a902d20c2c030832501b602cc2238a5d0eb631d42f48a390b0a52a2533c48518c129764d4817f02e612dc18580612a2205a40c581730d6226a4185806124e608ec1bb8421149f00ec4e9858508d510865338e9e864b02cc30087a908a608dc52e8421237508ee0b4818b02e605fc25b86b113520c2c0308bb3064a02cc3008237047602a4172923123750c960b9817f096e26a4192848513f2407a192c18b02e605fc25b86b113520c2c0308bb3149e0c925d9c447087e297662e9510949f05cc0bf84b713524abc13794a8864b293c5d980b30bd229742fa947901660a941924bb381660a94377832b0d7619aa52eca5d14b6201c5254a67858e3fba527c0b3149e2b2c37780b3149e56dc2fa8bb31d3a299c8094bb38166293cadb85f5054a2ecc9f8841b06492ece0598bb314ce31aca884bb398e654424d4cbb324e605cc41782d305963fa2252d4a90a0614242b8805500761274252855f17ba26a491b872c9767) (ReplayFast.packedGroup 6 0x1fb411489790c5e1a641f788330a8a541c62349798da21fb411485d714a625e45af82b1250e18bc1b4836529a62ce45ac81e904a62c140da8fea94cb1b4492781f114c6293e9278a4f24e6122c6d04a4f8fda493c1148a6510161ffc30284470bae1fb45298a4f17312d2605687f494cb1fb42eb8605088e1fb4927822914a625e45af8a4f8fea111c0568a4a8feb0ac4afa921c8b1b1ec4a7a87ed0b1a299452787f487972d241e58b4096c7144c31e8480934f1fb45788b93084e4974a3c880317660c9a3bed06f19f110567438415134d1abe6ec87e30efa12a224cc45b19e22d6a241c4cd00b61f0c25785d711b2126435788d105ba18f44a093cd09052bfe05694ed13051266266805b0da2175c25d87c311be2364357891111a218f44f084830932484a578cb932a762d6a531c7ed0f6251ac0d1844729ee3764943868e94c312fc0e093bd28c2025252fd3f9102f51849de4815a53e4a22295c8170a5616923bad26b21fe1dd43db481397262c3c2d18b7e901f19ec32648018b0a49aa3fcc81514a61fe44098801173d1fe6529881516ce1fe45b147fd832a058a1acc36b168a0d649ce45458a8a203c3fe8afe928f48bc4a392068fef1fdc5788a610ff2298a3fbca5f14b61fdc52c4ae7a0de55b251cc56f24590ab625182ac8ac715942b140818102389a4f3c3c316d1087e0b6821e9397156c61b41a599760692187c017061d25e64058978938b13446594069aaea01a24d2c75f13490f861f08b7c89d70dbc27542f78de60bda256c4ad18691aee04286ba938728ecb2046ad89621ab2358c07d17b509662b78e1c834b069412c45ef8d0a1ac20e1c0530385023e03e808e89d70de44f3443b893e10ea1e7cb9709d50bfe1bd82fe8447089c111807485ff0ddc17f8c92853b4a1c158829d04b905de0bb817b02e63d9a0d5c1ab079d169e64b90748a67075caa64525a01e14ca0bbcea71c5205dc71e44f9a26a3a242d39136862b0c540878e97057243f218ac3151d120b0c8774315856e0b3c73c430f89f2056c292430d861a0c5418789c2861b271418689ca8b9b28e42f785cd1fba4202532cb8f15ce2e4251cccb72afe421a4d5c9ab2b6e28e44098a648b9b176c2e6907e8bdf17bc84885d721112bf62898c4c932b26542ec95308feb2e4c5c887f516b5292e5258a590ffe297a578c80f0ffa2992573c7ef172526a657889d8934322a4b01480994e2268457348039352200c5ca881116bd200e405880910062d724bcc7f110122d821e9c42507a524b6391851e8fe724b43f9897915f90bf60ee82fc968b1d7ca714b3b819a4a040b24ad595aa27620becea3167605f47604b3b832205e48174af195e23ac40c78e2a95e306440c58fc295ab56bc8db8eb0959f4a040b04a53902a48045c787fb16b505f60be8e488a8b2bc43fb8af487a329a4567854515a90f1e1e383d116760f2c5a2468f9596294c5d0868f10062daa65accb50d3132de8cd8cb6a4630fec1fc8397243148be3c183bca45b1794a724d9d8bca3672914c425272d48863f68604909f067c427513f8f1e44fa50cc05b1431210e3d38842a43b0e9ca0d52138a2616926e6c48b1b994836022839ea41700c47c5464b8c96027a8fec4af05c7172c17151f9868a1404091840a948b217c476889510b223440c381bb097a2914a7051f3830a42e21ffc03707fd47c69bc94ad10b1197e01b91f0865b0cb432f8840a3e309e41ff51eda25a15c28f4c181235d04ae2f081230255149e2938496948b149c52245a7a272169c7d34277819209da61ac4af09663cf213bc277186926d61dc83f68a17142c4da51d78ac211b423480170b164cca8dfc03300623e328ddc2bd1cf546de0be8e3ea2c722548d7515d890a4572629c1bb18a50ab624e82ad0d89456e242915aa2bf52cc801515d891236fa8adc4891b9d455e2429652a2a300cc963514992aa4de425b513f8bbe53fa898d1f32751426e0c3904285370b2c15c909a8073076c0ee803913aa0a6c9b743ff810a0ffa896c085263a12a2895c2db058e4402881d3a9211f0b1c6e0462b810a0334185806100820d5484795690c564e7287dc63929cd43ce0bd823aa1db0b1c1698db8a16b181c516507b830a41ea853c18702fe3f32237c635053e11ba847c44f07c64fca83dc17f1f6d41b68fe91f8a0cf04cca87506185723c821edc68d07b6544a1f3c50b07ce4afa350c0410d41417e2ab9548999f42f400f8ccea09f06541dc8162a057140c935502989163512808c55b18ad403e00b93fca01b19f49a04fff8bd22cfa7f6cd450152386273ac2c11ce93f661618e9c9d2b3a546d94fd79b6a02a478a4697857236922c9c6970b251236246933a905318044144fd18abe12a27e5c6cd0da23b2a7dad1c324253ece6b192731f2129366d8927321c11d86377876093bb1bbc1858061054a00ecae689dc905318bc37d830b00c2114cafe8be92b1a4d9a3b0c2f9192649fa3a3c48b1a6d1c7e9e193de8e3b0b1c87940d58bca061c9d7406989a6020c01d804f0e8e20a405381fb0ec229340e880a100de01c438e871f01aa091c0344fb1836a31aa7bbd4231f21158e2b189e30ae13d7e06981669d33154c2e5944728313a560548f129c67156c267882312fd389e01a93648667133c1994dcb89a25942659d43326ae159c0ef92e2951b))) (q (ReplayFast.packedGroup 6 0x4f4a4f8c07b095e154c2e5942315a63eba4edc485226e13e42808fa68383029c2258133033e070c8fa91d50dba292c10e868b03820f4616c90ac838312bc2e58a5702f607047838f3300661b349d741c182f657dc0e088e725060f42345c133033e112c525821d00aa0ffcae78279093a46ca0e1c485226e332c79485cb03864004afb88d911ce506434594fe8387067c099808520ce033407e91a719ee070c4ed89f11f692d6624a8b5896d305345b0d2b324f52d667458b49858e43c25a3c6010346274a5a0c2d921550ede24e83b68a7f125429f4b39890a3732240c75d090114fe5888d050e8e043c8fa853e962334147454a85a3aa2a12569ca0101d1167e2cf8ad295c3121473c4a6d98620ff20f6c29f2209032e5709203019607b2532c05313a1023e047893094c7347480d4a59969e3aaa4a8d2f909fa0a7c31a848522ea3aac2e58553278e3ef409989510f95294e6b881231b3d293e0928f7e8e230b5474f44958e2247d424a8a4f1b2e39ba527d1f52aad292e4229269084a08d2505c02b24191c4645784950e220b2c15c882f21411c7e7bb90da8e23122c6a142438e22090a001c003000e1c7a24ac8af05a612543fb49a7859a399a24ac495134e0a7403289a6892b040445789a7092a281e16987f7890a548a24ac2d30db612bc47991f50ba20b345ba8e731c0e01f48ea86dd27a239c43fb88d90ce21ac452884950e3d27fe55b854d171d27f615d8e84934f22bc16989a693cf192409e49a7891655124c5cd31027a34b40918a229303176464849799ec2318247dd4052a9e2502465d30b16e10cde4238337108922be29c95651d6921be31683f681fb148c1b480fc8fef18043d489808feb07341da87fc8f8314d455f47ad829a4c0c9db477d830229b23bac3a9028109d633182750cd91d5e24485a68e77537c070473580ca0a72373c6530ae101be02780a700dd1b762df92172952482467395a08c47262c2a68a0a8baf2ac42a68b868a8b00eca4f846a8a730b4c15d8e7a892730c4643807288af1f4c422430f804a0c3a1f7c2cd05a639a214ec0c1029107e690493fa820307e408091531d1e0a748fa82d9215d0fb69f283b70896563430e43e585a638521e5c643099614e490a422b8c4e05144d241f982020f2c115810107960b4c0fc43cb87963b0c112d1f504490f2e8fa82cd05a639b21e2c48522710e86170931a8623181c3ab8a58853b122c6e9422b891637ea114c82f044b0b2c87041f98916350202ec8cd00ba4852032c03b23ea01920a5c53b0af504068c6914305a63aca047c86f011d036e185806113e6052a06cc0d90fda493c9398229044a07e44be81010f8608ac3d880db0ba62e4c55e86d31b9e04947d440db8fda036c3fc83a108ae0dd40a0422b8f86174c5c986d300c2334c115410183f2493c31780d91a0e342411587b1249e341c080422b8c5e0f749b394dc83f31fb437381f901b2089492787ed04521f0c5c986d321e220bc74582bf215507e606c81f8844b174c11280d9295e57544ec897d0616018492787ed045218bc34281010f862e2c11587f92ade495c1e54101a49e342408042258fda1b9c06c862f249e1fb4114869903f21f0c919867d044a18bc5c587ed053a232caff8b4104a639a214ec62f17162e4c3f6868504561fe41f783ed088e15145a082531cd2426c867422b90664a1c5b08b41140e1cec12988af11f6188a112c62f0fda0cf43ba829d07da1fe20fcd24f105e346a0a5c63920564a7206cd4af01b2124c3f6860501b30f142eb927303f2296406185d7078a296492787ed295e49745c987c313fe07e406c848524e61a140a5924f017e1df494b848b1bcd036692785d717261f0c1128a590f821fb406c92270437541ca0a942681b31fb406c883305622d6c1b38365074e2c841888301165505262b885a1295103661e18b8f0ff20fbc1f683e5043608ac5778b3f168e2c3c55b80d9070e1cd40a4458d8936509a1e2c1f9249e1b743688225a4e6122c6eb41f98bae1a140a587ed249e07e411292730c5e08a430683c517261f0c2428a590d321fd405e877d02030404815858c878b1fb4112860d249e08a40fc94af0da2175c3fa83c50ff21fdc19187ad0b190f163f6928707891fd63f687750b191eb631c926b257631cc12e46658c6e1a422c6c9e7220e3a82249c585284d0f163cd927310664ac41b283bd205225f4939848b1bba35cca13818b0b160f12112c225244210fe31786990b0a11a2112c7ed249e08a40fc868502961634919862f0f5a1fe43fb843f044a124c9be866526cd1eb6342814b0eb24d9ca13458d8fda48cc317867d0d321edca1341f98bae1fb492781f90f5a16343e1860d134d16363d681f90fda493c11485d70fea18342c647f58f5a07e43f6924f0bae182c4fe8a0124e648cc337871f091637da3d6c1f90bae493c53187ed045218143178699088e1fb45298b4914b107e6aea8a650fda182c368924f0452175c3d6842710161ffc5298b991496293c15880db074e2af419381f90fea026458847ad94ca1fb4305924f045225e436885d7149e48cc31786990f5a2ce475f81832a0e38c259cd507214d1eb63d683ef106615123d6c7ad0fda294c5258ae30fea1d6411083e9074e317404c8326949f39748469507216e3e024bcca650fda182c368924f149e) (q (ReplayFast.packedGroup 6 0xc561699174854f1214132c2cb218908d616482d121a5089e40b92ac81cb49cc07241bf905e2462072c0e50fda06fc48c41d38f3a516c4d2875d2b4106fe14f863525f219b4943826f136106f66188193834600ec23585030ae2189c4e989e328b608b41178325034105f62eb85370f8105de1aa852481cb49cc072819302fa05dc04586e9037e336c24281bd227506fe0bb817d01ca064c04586e9090a06fc5f581bd1d1106fe374808b037e1a220bbc17d01ca064c0bb8d01090a074c7558c011d9606f602a84c9236611f44e5851b0379074e02181bf057244a20dfc4c900aa11f428d91b313962d140decd290379010e242803b254e46047de8cf51e7e17ec01884b3037e1b548bf84cf0faa32c42b18d290b8205cc0d081b103a6085c96282a700861f2a0dfc48503b245d42f983ec82ef03940be819305a605dc4fe84c900aa11f428d89cb168a46cc9538d2923aa089c26491b3254e519402a86db037e3014b1582e1139d089e5eb81bc82ef12149538e0f1d5e12cc0bb8ead044e3a9c2f982d11d2d089e2fd8485254e383c03e85dd13e2155c1688e3d067e3a5a0bbc4851c5232c471e81771d4e17cc18a4177890a15bc2ee850102ee155c44241d98a0217745aa41bf8992015423e851b168a46cc0dec647054e470c90b417d81ca064c099817d11ae06f42428399226d06f6072819302fa022c2fd86e9026606fc0cf844b046a56340e981d9090a089c0de913a844f04cc2fd844b033e08d40ec81d32b1a1ba40de84852ab23a220dfc17d032604cc07281bf090a0e6489d41bf82fa064c072808b296617ec95384851a0a382c71c8e8923aa01f42ab85dd150a28020bec0e5032605f40df8485044e3b2c8c08133006e0b2c0f690e8844f0b4c4fe41bf91ae067c1e681330bf6112cac6823503a6076424281bf044e06f48ba4227890a04cc2fd819f089608d40ec81d32b1a235c1e681bd05a63a9a0dfc1330bf6067c225823503b2074cac683cd296606fc0de84851d56406c0bd85dd15de0c5c57141bf826617ec0cf844b046a07640e9958d079a281c0dec4c925fd05f60c994b3026603940de8ea3090a235c3dc817d044e06fc8fb82d12301089e168919e837f06fc1678eca837f1b6c3c98af9044e17745c841bd8326235c0de81bf1d3e0b3c75e41bf837a064c46b82d305a23a6a0dec0e5090a064c2fd8133037e0fb47559217037a09921f6c2cf1d3d0e66264842a837f039424281930bf652cc95382d3037e3a5c7068e3b23aa01f42ab8ea10bba27c20dfc6db0bf652cc09981bf242e09962ee85bf13fd06fe36d84851c7a266c2ee93a520bd06f636a91d51d9105e6320875281cb49cc0c988af01163a2c07281bf228205e42f989d882f305e40c581bc837f06340bd81bda2be3ea2072c193115e022c7459145073203942f98d0481cb4a9c7959147228a17ec6668cd122820fb402a84c9091a112c24a8fa90a020cfc23e90030a2603242ab8031097e19c403d93a910b2217442f91c5163222d4277887511da06fc0de84650016039406f857b01220e1c39c878905d2099224accd30dd204cc0cf8235242e0b642de90aa891b34148a2442ba3661b9c90b43eda2824a9c7959147097e19c403d85fb226a1184682844b07da3ea40188501067e400c2ab80c9116a21c48ef433f8bf60cfa1f6d2a71e5652cc801855707d90e668ea839922823a2c8a2883b198634121ccd1d51962400c2ab8e8b0bf64a9c79591350732112c5df878707da3ea42808c1687db12e40268133033e08d40d8848d000a4b121cccb1122890cfea6781cf067e55c21abc5391d690c460e78195046d082e1699564832749cc037410189663d5a037c49500de45140808311228a121439a913a820301bc24a808b020207048a283111d220fb408782d5041504060378495228a022c080914d03823a440c98311891637520c9c5cb0aa64f547d688f31e62064c804817b2bee21640438033041747d4858419380aa00fc099807313de064c06695df255247ec1cc835723aa1b7434541c1a28a012e242913a809312f42e78553189e01244738671264501260dd8553189e062447388f1238a234499188972592012404985a90ce6082c025939f081e10aa037c49516b201bc0e08747090a1cd474441c180de04045ac84950382030c2e88b390a7e28ec49381b10622192409e8a3d024e332451186cd12523eba188c3110d9a122c4948dd6947728ec24585d11aa606ec3248a3d99d2359a51dc3110d9a122c6e88d531bae061c2658afd242914fe2458d928383040424a853f16b201bc0e080650d1127c63668ad28d131214aac41c18182052424285d1192e3ca40dd81c10c9233a47d341c19e5206ec89b86070aa64f540c38a3d1f4e318c5164003830e176425793af1d321a24001406f96b2125403781c10e8d0fb630083ec838301bc5ac84950381188e60f93b68383122caaf406f82022d6429f849500c2022c03789f1150a07044798e8d1c16154c2e5807d0292475436e8e9301d22b4c1168622940328040748e9293e3040424a808b0a7e2d6403783d1890a3a22037c06100de070622587a914762d1a037c1c1029200ec03089db026601bc0e141c180c207044ed89f123ea0f424f8d1d50dba27c436690b71f5d27c62e5855300f612bc4f89419284608b446c8faf0c46) (ReplayFast.packedGroup 6 0x16f42d440078962066426d8007006623643d18db28b7f51b497b8637253d16f625894230d9a16fa2d4d64b1ae108560e0856f0bba0fb441782150af3357429cc2d91a9d08562588533058e4a5410a8dc28a67371418ac2bf1b65085646c82151b4a099e16c8dc48333136c46d885b12aa08ec9d740e99a5601f403081c104ee350c0cc8d2f0aae177494a80e911b2002c8e293eb05ce34d20ccc4d700c2070469582771a861b341338d410962066418a80bd1a62513c46d88b11a5a34c40c1898b0a021c149988d46862b09dc6a186cd04ce350426483151a6a08d61608d3283332ea40cc80cd0c5634cc69a823f046909de2b783ec84cf12c4a0c88d91a6a08568e282e728d24c220eccd2f04ee34d20e0c533042a07040ec86c90d9a099c29c8d892752327442f42678ade099c26489fb0c5e004c23e85170a7f086c34c4267a9de15e41338d551afe33cc6b445399ae20b6c6b441d983b213e62d48d6884cf1a142bc8e9c838315bc2998215090e34e469784f90aae350c6538d470dfe070429c42158a6615bc26b8215017a1a740d785bd0b961b341338d9f0a7e35c2133c533042a15bc0d785cf0992159c4fd801704cd173e29984d7017a15bc34e81af0b9d172e25885cb0ba20b6c6ca964d1ad117466cf964d1ae1173e2b784d71b3a42d22e5ca2f0ade135c37f8a392c7e28b22dec5330ade1a7426b80bd035e34c4696853f827a048c50d42158a6614fc10a86cd05b6172a10ac5bf0b7a35a49d4885b11b6085475186ff0382366a2e5c1d91ad116fe5e78d712752216c46d82151c0205e485b8dfa8b7b15e42de86d10ace13240e7882502f220bc6db82bd1b9116f60ec85a9858635922bcc563105e370c15e8a4c8ac742dc4178f888a7f14cc69c8d2d031e14fc6a187930bba14049af92948a7f34e492585399a660af469a45338a66568c25641e5896206ec8f881e5000e0954a0c45339a72541c6a182c51a69149603d86cd096203a400393ae89f334bc265c5dd252a261482f44adaa0e0cc66a195f91d3d041e198932e81fb1e0407e40cfa01a033c283810688cb016c837862b08ca1aea1a8c127149d091e1b3836900b641bc0419405025a00fc21c851f004e1c9c283824706a250221e2c6370789125ea02811725c2191c83794270df6125427882a325f6147a24ad4270c5e20f4336448d8f3e1a62237c9fb0c5e005c65a43bd877a1e044a3446584f24b82231d3032a3d0c8694a89850641107694091d287df427c925912282f3073c0bc43ed8df6509c4fd95070c5e090c00983d1abb23254af643cd83ae50c400e934709a2159c4c3960b12661c8c29943c5a53e44b21a7c4fd258104d63c586d71d3103ee09a834f033e57ac07d83b196f650121abc4891d590cfe37d8afe867312bc2e58496864b122475541798bf6132438285670d4a34a42e0851b0a2e46a43e889e30cda05e433342a7864a132c5ee82a6864b1bbc26792150c862f7428d85171ec21afc07187db2352278c3334315839e159ca67882505cb413c069863b0ace1fd419c94ce854f1bbcac0897884d7547c981916884cf0594514841d25dd08d617386770ace28a40b281b1075a31c463e42259632223a105c6710aae12c494a80e911b62364232846311623f6c2bc83b10f221e2438741c38aa64c8a0e0c2990d7209ac19e417784ce535c37d86310532565a07ec783095103de26491b300aa197a072c5671915012e93983ed105e039402581c081cb20bc93980f7090a2d3c3fb8eaa80d3068c2ad82e50bea133c411945a80870fb4021806907a23a2a034c04307da49cc0e1804324e60d5a021c069008649cc0bb406980860fb493984850d1244ea021c06907da49cc11a80e5061203dc105829f0c6a03f4112870b0fda0b4c0214225a4e64a9c14f8635054e03f436486eb04490a9e2428314844b121411281d91db5089624284b305a646042f483cc841703dc242927307da2d3a07bd1f501ed01a61f69273038201a41e881c395c2121415d8eaa80d3070411a8069053e18d407e92f909fa0fb4246927303860b4c11241c3838201a41f6927305a625420e0d273092a49cc10581779692451207ec19f02ed01a61f680fd03820f440e0927301fa0fb403480e5054e1b2424283248383070493983ed01fa0cfc4ed41c1a4e60fb411a80e5054e03f419f81c10612070a19fc485169d03f61f6806901ca0a9c93980fd1d163ad47528eb11d66384475b84610aa6023a153c03b07dd03de939833e80d30fb427c806907a201a427c83ed24e60f12034c06907da13e42569273046a03943758605007603dc23781c081ef1b2407b82a689f349cc24a80fda4e60cfc5a0914481ef04cc0cf80fd156619849438d1501ed13be24d8ab2864b3aa47538e0f1d560c9475643c5890a269c75542a7854e0f1424285e30b9645f224ac3571d15123624284f8878b121424682648387070c1e2448d890a0b2ca118f8a87df029c0279488846b0fb411a810f091a49cc1f7448d9d1649cc16d91448097012c237c4851d1210ae16c90a887df07042428d051d1108d611a83ed81ca1b1c90b8131148603c602a95a101e252a211ac235090a49cc41c4235a4e611bc11a89d8879b508c7de4101895e04021ccc2cf137d05de099817686ab01d46898856867f0fbc5804325896650642a986b111b1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a52374d2e10c7a1b6cb0a93d111be236448888d10d2e19c497a86ab0dd239fa34bc2bb1d0517762ee869687430e8425882bb05a63a0a1d0c001099246cc31e86db00aa0aec1698e7d1c9a3a0ca27867111be24441d086ab1c120b7456b8dcb036203e471b46978bd6395a245c03f10f50006000848b05a61a5a245c48b0002551434b44018a3e13dc200470f828a144434184f3095118fe313863e8d2f20bc245870f2496122c34b47319a7e0ae46e046978d2e0002387cdc51b660ad400046978d2e1c2e6778d328d2f0b2c34b46f7988e06a450d46d5824e1b52374c2dd11f5123637b848c8d4b133c352439d873a0dfa373c8d325e908ee0b6823a8dab04947c046c7856a3822356c8d10d5912b60ef8926865b12b43d386ff065a4bda358c07d0ce24a2c9de43218bca0c82356c5532ac6526a0bad3ef1a5e05d469646a58faa1bac35f44af896212bc8aa469f815a1c6a13dc75b04f51a2637d89b68b73134c17c805b0b722502000c82f0002122c69b8da7057e36e224bc33100dd0f6e46692150026006c3af846b12fe0f2a067c1a329d500062458001019d0d7633886cd0bd64a5446d88e104a2225c1ed414f8366053a000c061054e00020ecc061054d00060308001091619cc1ae849703b220bc2bcd5d52bf5125e0ec8497105e3a5429cc2bf1b89125e24b81d9105e15e429c85d785b23f5a29cc82f09ae00f42d48d8e892f125c2eb8d5c892f07642eb882f0a71076669580831752076494b8d4283b3351426b86850bae07621aec06109160004339868906ba125c0448d430c92135c05e8d311a5a04f42f58123144211bea1386fb0b0a11ba1aec35d092f20bc299862f284e27ec37d8a8b0a12004c00c846f0902125a1aec6491a8635146968ba9105e575431794270df620a46998d390a124d9c3488d47068a0d742c286d11ffd1a2624586888d170b646c74689846a20bc343c2c705b2369211acd35105e08d2339cd3f0ce637d46e082bf249636ba339d08f1a7d19860d992d726210f061bb83c08cbf12c4aad45938f62068c2c945e9833a3a7a2f1ce6d058239fa2ebd2e10c821334041906f0c3a12a4a0294b113060da449686828ba356fc82245cf93f6509c00a8c568b7b0afc886456385b20b6c85f44f985b20b6c85c44818ebe1202265cfcb1d910d6695d863901b650ac92a8358895b18b48ed83f98f4e0fe224bc79b102911be317942707ba42ec5ee936688cb314c40643cd93023aea000c00109160f3469b43ed9b720afc9258da6879b36e415f882f1b4d0ce6a6783cc8663317c3688482862b3a4c2418e8e85c7193c23642778ade135c2f28c0a848f284c92e8a0e842b0afc87a41c389ae1b24398806e826b0afc7ca4001891600040674049831204d40244007a38a001a0bcc2d91b55033e0bc8485019e12149258dab057e36f20bcc4851a75033e6f282c71b7900062458001019d041e42d887f2a5e4de2000c9290001033e245800100c2070c08380cf0bba05e410a85dd0ade311c26b81d9062a155c29293d51ae105e613b8178819f01840008179019e35142b7806107da37fc24885bc819f070c266906f010615bc26b82470bba033c0ec8d77062a155c1714315896e00f46c442e3810641bc26680cf0a4a0c52123c179038602242b784d707da07642b78d7729de36742928dfb1b12367ca07803309223a520eccd43007a34c20bcc1c30bba05e40ec82159a8a362c0e08d7283b3177419c81d9048e36240e08d7083b307642ee821505c6155c6af8d7f23f2492c6bc42e3a7aa13e210ac4b71ac207062ab93d482f3070c0e08179099a41bc04184d7019e0852123cd2f1a72132c6a141c1838607041238d451b1636846fe8fb11ae5091e19c833103b2492c2b18db11d3a0af46e141d99a72076469641c1848e070210ac2150661041e030848b0002070c2b782e308ca041c0ef856707da11bc2e78d4488df250416e84cd0ade135c19f803d0d5a34c46b0885b22050cfe6a183159b8a20bc18a410780020184232833f1a8a041c6fe433f8386119413b8d9d09ae0cfc6fd8d711b02350a19fc03d1a620b1c6c842e3838615bc1718d451b4207040d78d730062170c42e8875067e077c6d48a28867f351485b8dfc83833774a8381c085c7070c171833989ae0852171c331038615bc17181af0ade125c0f1846e85c7070c123c4d7095a085601e8d9505b634c20e1c0ad29624dcc49381b10386501428982151ae637f48fe8d8a842b52c49b980ad124e06c40e19399280a144c258833f042a0b74970863d263620bc48688f7067235046e182bf1b6108566fd8d8905c635c20e1c05b03aa260ca58824683331a1c0e1400180c200041538199042a173e6ff85cb905e16f616c8db4842b0a9c6a241c19a8a0b6c6ff41998ade0fb492781799bba35141618dc6820f42dc6b940e987ea0d941ad40078376041c0e1400180c203a40e0856f042a05e40cc83ed105e177400385790d9a367c6c48db303660004019869f2292471c99741998bba15bc41783ed0b9612c40cc94230b7a358a2e5c4910332159c26495cf0362172c5ee862a8b9712c426d88d9238a15e42de8c7d1b4916f601980d50b530afc6c84179842a07042ee81790ade20bc1f6800703331b34299417989922f742b7869b07da159ca598c33039e05e420f85c10b8e) (ReplayFast.packedGroup 6 0x405492731eb64684a2e8d0e800f0004939800681e3411c15f9058800f001c00580278072000c00091f51b75001e00092730016061c00080a9008600e4001806323ea001c7aa8e9500664de442f88ed28ba48fa003c0010086015415287cb0ae204748fa85e5001602a408080390006023424084d701ee04bc30386dd01e2191c00386d1004e03e48d1821f206d03e63278441066e0c9a013c001015204048fa800700aa195424082a50f9604bc078864706fe009c2b84007a89e035446c8033000e4382013c0850ca21b24000803b02ae09e4220802708ae034c4f140f78072000c00080a90086040400591f501ee1b443648055054a1f2c240803b09ae181c36e866b0c8e4d5408584a101f1042e0c3808d00020154240847d03ca14648d184412cb604fa07cc6c9011a055c13c810b2cba1ca207bc5e501aa00cc38f400b800200e400181ab000200e400180f90086000401c961501520404001808d24e60004054805509023b0c70b80070376223c46c941904aa002c00782a524461f2c722811d0ae208248d581891c5e52a468e8e9e8087000401c8003008603dc939919c81ef010c00080390006326c0009273007200040548137000202a401c800300863d6c2598277030e179402a84c908fa145c289808d09020444873803326f2216442e885f02ba47148e088d5112a23b415289e312561f2c3b59035023a03dc1078fd323f21404205854f0afa20443ca4277800206ae9398ec8808706ac0214259857e415a0d5c001015200e409b4043808603ac01c8003000249cc0ccd0db057e4482075c0010072000c9398ebc808700040548039026e00e4001804301d600049398dba81d7000402a84c9236612c4021811102ba194c3e5847d0a2e00e404684810c5e18cc4f18651000213248d986470d92015423e851b015200e4001808d090203ac0abc6d122520afc8744111800202a401c80032c9a035401985710002018c3178fb301ee3c4c4f58fe88087000401c8003008603e69398e5a808700e400085dd099202a4001808d0086000402a84c9236600e4001815d0ca61f2c364847d0a2e146c054808d090218bc319864713c619447e580eb88821f4407c8841027e1e643bc80f71d3e521c0d54043896200048d9863d00aa120426d88db11be22c4488804312ce52a48f684fd2a3e38dc13b952c80873a0470b867705ce1aaa01cc00100aa135c85e8042800700e426b800301970304008c1490001000e00080030022032c8fa90dc8197000c00882d91d7d0046001800101d600e402a848109ae032c969811d0022331436681110bb24cdc46d82c72256216c79085c3043e3e743158ff482230b1c88f40118d9a0042065c0cb00060b640ab40cb8d9a000c075803900233aec72b8e13037630ec99b4003800200e4075800323ea428c0088e5c800700048fa80eb02222a94366800300930b64163909e802317940088101011a000402a848100c60a943e58ec51fda301c08e85710376012475080cb0412224444788951162066446e40cb8c66189c0b4818302e238c47238d1d2502032a088c1110d0a256a088c03901d60404366944f11be244446d82511162179436686850002015415287cb0ae2187cace86e528f639dcadc82dd263618f408840eb81d6000402a803909ae096406091ca841718d40ae40eb841603ac851420b81d6082c075829d1d26096601c813684173a0c1608e7081f313248d9864700aa11f428d848106ca57d414740eb81f203ac01c829d0e3a0b6409b815682bb15c40004157858e427207cc0eb0d9a12c43388001099246cc31e80390bba384c94a88df122230e435540eb82ae03ac07c80390d0a04dc57941578d9a03ac07c84b10002015426491b30072061c2f2964d01aa149401982c70aae04dc13c8fe107fe3e12075c0f900721a1409b895b007203e407581378002015404684d7052e4b4c31a80f380aa132423e8517090200ec9fd884904ba03cc0a240eb896219c43668001099246cc31e85dd252a237c48886a90f7e1aac20788e1112e236c128805508fa145c01c86850076135c13c8137010a159c1ff80eb004e51ec307959d0b82187c0d8815702ba4fec62a941509260fec73b41378ce212c4366929511be24443aa88db10fe22c446c868504b209dc03f813720be3f6c155820a84ef380c1738e3681d7000426491b304f218f433886cd0962177494a88df12221aac16e88db04a222c407c805508fa145c28d8685007602141ff802701d64fec30f86530dca56e473b40eb8d0a000427e941509260c8473b844907ea03ac1fe40f98002132401c803b09ae030461e4039853a1a1400080550902135c05492e10c7a03e40e184af03f2265426d806f062a00e48aa914f000641aa01cc0010152135c4ca84db11b60b6403d868500de1fb430588df12220944046867109060b6c3558ad3229642bc08782dd0aae56744a090070c3e00e207cc00101520a7407c84b1074103e600080a9053a0f3407c871d1d1903e6366867100024b8431e80a900aa09dc94a88df11b2244435582dd15ae372c0d880f907222c645dc40f99c9e03e471c43cd800202a414e83a1a1f23a4a14ec00109ae0c2c1d0829c83f30004970940500aa195c32781f90f950e861d083cd05a656d21e6c3a105a64b8431e86db0dd23afc73e83cd0dce)) (q (ReplayFast.packedGroup 6 0x475946db8002464236bc00121011b460008dec8d9b00047cd46b180023f12355c0011f9119ae0008fc28cbf00046b64657800238aa32ac001187d194e0008f7a8ca300047d4462b8002463a302c0011be117ae00091888bcb000483145dd8002421a2ecc00120fd175e0008cb88b8300047b445a180023fca2b1c0011dd9149600090248a370004813451980023f9226dc0012045135e0009020899700046c144b380024052258c001200512be0008dbe894f000487844a580024452250c001221512660009116892f000488e449380024152242c0011e3d120e000911a890300048b84457800245b2207c0011f710ffe0008dde87fb000486143fb80023a921e6c00122d50e86000913487230004676435d800245ca1a2c0011bd50cde0008d98866300046e7432d80024342190c00121550c5600090d685af00046d642ab8002410a14fc001219d0a760008f8c852f0004734428f8002435213cc001194109de0008ca484ab0004745425180022fd2122c0011db908a60008f4a844f000477d420b80023d1a0fcc0011e1907b60008f4483cb000461141d38002355a0e1c0011c2106f60008f48835700047a6419980023caa0c0c0012375057e000804b17e62fd401d8ccf1cd24abc2358c31032646ec4ec415d8ba6089a0abc0b9288101be25f85d300dd053e56c8c6c81cf39bc70380e71a6504de000804b20c503de122929281ab06cc7fb40cbac321aa45b185aa80df156435840658a0258d202ace97030238a2003cb7527b9000e16b8e768003000400191d50006493c0034027969e44ea008c4d303be32349ae400b836655da001c00b105e000c0328003002212140134003800249cc4178001002202a4031806f0006175c7ad400380060044037864900aa2b147e940558002000c008803b026e053c242857108d6140c26b815f00de032c02a848113c60a9490b811d09fa00c407b90930bd603546648157206903de0018011026e053c000803b090a11ac27e806f0c92135c0af80cb00aa124c1529217023a15c4281848113c60b6401884b32096439c0bf85eb01aa4ebc7f586d701ee43aa065c003000200ec235850309fa19242b88011192e33e47df80cb13c617ac09180d5199240740abc1b1033a0ee4a86406f8006000401d8011026e053c242846b0a0613f42b886270c92135c0af80631fda39747568c091ce238c402a81d313c6048c01a849301aa01bc723414f826e000426b815f0022000c242882f016600ec0a4846b255e33e40de4137905e004409b8011029e158c74f414f8022053c16a90e6829f00442b141379d9239c416b8ea08223458416a90ca80231214008410b80760a944fb91dd08d601d4ae6801b00a630c44e881931af609ba008c00124e60042065c0332415004641780cb0216000c324801114b244ea008c4d70002012c64b81110021042e41780658002000ca5485710b42135c02580c10ae2129432480550076020c266940525c20194254851b04f2194c32384a7242e20fc09f89b31b95032e065800109ae057c001803b105e11ac0858c97255e30c409b8cf51d5643240c98710826f20bc84c8e67025f0b0473c410b905e032c08595db1d55042e00080030c9220bc26b815f0152042c088c6cd09620b646248f8a8217000401d846b0a0613f42b8861f0c4e19244178e0f1cce38a45f8803502460d744f180d51d2e38f4a2d819d077248c2065c001295215c42d080b301960406417895a8197040406586cd0d920004001882f09ae057c0ab8adb0ae252a428180550902278c3cb8649007620bc24986270a1211244e186dd2a861c942c3886e8203032c3668001054a485c08e80032952192401d8055105e124c2b885030902135c0af89e309fa02a42658e171cde38bc01a80d51c8a03dc07cce9f057a3a0207bc797089206744da40cb8006032c2f580010c9220bc258806309b6236c42d85c301ee3ecc15f8fa081ef12c426d88db10b6170c324882f01d70b64b2340cb800603ac2f580ca81d700041529217023a52a4324803b00aa20bc24985710a06120426b815f13c6189c27e80a91c2e39bc717803501aa39140758e8081e706048f483450e7503ae15e8e9f03a601ba06ad16929be053a065c001054a485c08e94a90c9200ec02a882f092615c4281848109ae057c4f1861f09fa02a4338929511b623841288873112e1a343c380cb00de39dc16b82c51cc1032e06582c11c42381c0a78e348197388c7308e37006a45a2037c19d07720fea021c2b9221900e61968604800700049398002804f44f48bf82bb222500464d38e888007000c003c20b090a58147338005057e0b047554005a2220b6473c4003800249cc0028039000e010c00184d7233a465c84580cb03f2125a002c00124e6001401380ea800b000493985e501d600e400380430006135c32f81c301aa508c008944f000a00cc06088db03f222c443f806f0fda182c24c80f329c24bac19884fd206a439c9f98fd281e708a48a940eb800203ac93980390006396a075c00124e600e40018ec90086001c01c800309ae032c0fc84971d85032e01c800709ae032a046d1590572449a021c039000e023400580010076246431a829f01e607b2005d2730001001e00092730016001c01c8003000247d40cc400b81d6001e02180010072000c00580071936) (q (ReplayFast.packedGroup 6 0x21ea4edc9eb000e49cc4ed49eb816e02cc15549db854a1a6c4ed870707ba279e03a84ed131617fcb0049db8616018413b82ab0f3200ec23592af1862064c4ecc2db10f5273e6d382d31b65272e15f8f7293870afc36646a7857e124a210c5ff08410ece353804a805f00bc0228283076514ee093853b1a3d024e25f867705ce08fc63880928a7714ec33049bd824e048c32f477d82461df21e8c30311c204f450f4055905e015473583d114663a324d9c4c30ff749cc34ec0bb1fa90f4602a8e6b1c2603bc3fd89b31d761c743808bf717f207c493989fb0c5e509c69f8013007e4c34244869d07a23a9a4d9c71d09861c045fb8bf903e249cc4fd862f284e16dc9c88d3f1cfa004c7ea82bd1d3657b424484f128023a9a3fdc0551cd63af402a87fa932b13048b3847e8ff70b0473e45898e0e02dc2744055905e01521efc4891d5d0bce2fe960680ab0bcc077899507be07c402a80bb0a531be47ea84ed0c5e509c2c290ba87bf246402ac3df00aa34ac24485291c1d01561ef80550a5313049c8846f80ee11ba02ac7010a5252844c084890c92575402a930c8a5334ccaea8d35057a34e21efc1f10d360f7c6958e17024e26a470a852909821c1cabc8e1b0d961f0c4f389b68a5334ac2448e0e87bf26a44d984c10e0e55e44de812709ca171c5ee84bf03e21a6c32480770c3a04f41ef8589296e06ec986886b02d2225447b820d0f1a1fec7658a5f0f86202c72285ab010a14a43578aad0b0a2b223fdc2c10d963a123c6ca89137e079c21c81172649162609384c109ca171cabc84bf0d363b0c76386cb13121abc56187fb151206cc72189bf087205842c4819d15821e3474e49bf898211f423d817d002651da3fdc1f103622dcc4a5886b112a082410681690ff6570c55f43df8d3639bc7368e73054206ec3658ac307be2a224dec69b1a8635046a386cb0f8619240f8813d1a5a048c4dbc9890d5e2b0a4dac70929b526ce4d4879b0e0e19244d98985091204ba4d9c1f1027a350c69d8d411a5a14540dd85d5024626c43658d470bfa2a1c9858aae93632ac49858a8893531c1ca504995932a13824d3c7030bfa2dfa270d2731231137e27084df16fd26563248994933717c4533499585e602dc07781f10d360f7438382a500ea58044c5c9d107525302179c2f3130f20bc49ec29704aa0ad43fb42f3905e0bca483c48907f50bce14b87f705820af442495d510f508be939822d92f22122079c12301e504e6244834481df001c7098e5701de08b409c8e8d16ca541c75e422d8e3a130434d8e2d02723a341708b651d7a1be44cb84e5016a17e4301822d1a7e3aec76081250f861b4c54b9479158504e69c6871c81df001c75380ef091234fa077d273000e395c38e8b791d823af436580ef1d1a04c64178a5081df1c745bc8ec1016a3a9c9578707054a04c409c8b6d284a148c75d822f0a2a1f0c19582f31711001e00380ee8d8f0af443d40ef8d36205470286c7098255e472f80ef1c9e0b8436989071cb61be44cb94a1017639649e287c30ec60c0c59849078d8e38145fd80ef902a1304abc8e5f17be1a6c38383dd294213946988e590b8e297c3e184b70c9211bc0428e1f027a396c357812501dd1b1e72984891a6220bc93989068c9f330472d43dd816e44221a4c57118da510c2f8864f237103e615280b70e0e27dc03a805300a235f200cd15b0741001e34d80190bfe03e400386f9272252842769425093e130405a862f07ba11a45f4858b24ba527c496898105c20d242448515170a351a07cc01901f234ac2448e0f288220bc05c8e070d8e382a07cc0190bfe2de435380b51c36383c4e08e150ba61454a54949f14a9001e00c80f9003220bc003893d2881001e4178007127b02e448c492d925a34da003c9850f3617fc34d89c1176213b43838703000e068c2c78305293e0b3449e4007800e26161928d42930335042448ea88f3734cc0afc4891ccd03e6a54882f016a17fc27685710cba01d461889c10d4e527c383830917622de434d815f01f2068c0c9830517e23034af38bfc81f3001c07c4479859a3b0a0afce6f17c6064c003401984a221bc0af881709120fec30e898113f6173ca13862f0032140c28484790e5a1e6c9894981909220bc4bcc29712cf0b043fb49519b6236acaf38db6928f0ad425743498d363aa45f88bef06923abc36987c30ba64ec249ed3d71d1e2e14045492d89123a22182c5ff2b360c1441082368003000456a492b800226a247dc001237d23ce00094948537000414d48e1800226f246fc001178d23760008bd2919f000446747c780021f1a46dc0011279236600095fe91a70004a3f48b58002540a457c0011785225e0009192911f00045e248858002319243fc0011a0521ee00089d890df00045f9485780023ada424c0011d6921060009084907f000464f483b800231fa41cc001194520a60008c82902f000469e481580023952406c0011c7d1fde0008e7a8fb7000475c47cb8002342a3e0c00119fd1efe0008c848f73000461246e180021b8236fc0010dbd1b8e00086e28f4700046f747998002434a3cac00122dd1e2600091188f0700048c64779800246523a9c00121051d1e0008fc68e7700048a247358002451a394c00122811c7e0008cd28e3b000475846e98002461a373c00123151b9600091848dbb) (ReplayFast.packedGroup 6 0x3a7a26ac4bf00fa432486386710f161b2c2a9896d26e1122e8c082d9219911466f28de90482378a1fbc707284a171c05c89af218200fc235949f2b2656248e7848908c200fc23584fd08da27ec03e869b07ee114428784d5091614543e187131711143e23084fd097e01f43658bcf1bf6145416a86ad1d3e239c68e90f32421122e230803f08d611b44fd869b09aa14543e18b8902fa18b424595f321e62baa26ac4fd097e01f46fd8bcb0ce21e2c16d93711d3a3474a7744519b62099c6d943f79c020b646db43158c6e143c4b74277908a2ccc42342678ce209da037c03f01721c1c8e790c113f626bcac4846b2b26527c133806f09120b648ba406f8d3637846f98df51bf2118428a87c30d9601bc5c48d852b221fa2133cdaf091243120f5c0b90d360c5438390c1135e5624274849f246609bc0f5826707ee122416c8fbc87ef122485b82d922f1099e15f826683d701f40f584891f1642dc86341eb9ac636c46d98dab1b6e06342a981eb225e239a18ac0b9062a1c1c86083df091216f486243df9b5e0afc6e042478126091ca8380550172473c884803f07ba1c1c23694252b1211ac30f85c709fa26042a983df09123aac7578241848256721efc4bf00fa350c69d8d470ce21e2c230937087bb02e438389ae848f024c1238385817218bcaec8fd4848f024c02a8315017201f438390c1284a26bcac489850b8e0e1412385010783122471442478ce2171c1c283df0f161b2c34d89810f86091c54143858ce234b469d8d411a8e14042308276862b1a6c137c14f295200ecac492af03921c1c152826f14c90c464cb879a84ef1e2c541424188a21d2a09bc72905a61ba2049c241026e024ca8382bf11a61e22120c1370126090412a82cd2a0e2122120c13701260604120886f04a24bf2120c84912ce04de049829711a6541c3cc409381260aac3538814812701c4049813704820a7416586508483012c12093a910b2471413b82bf062247842534311857e012c25742778642478416b4241853e1ca41208344826f024c26a809311f601c409b8277057e0f044f582eb8df614040c6862f2c8a1a6424b87870bbe44c213bc071012623ec13b8137861612fc14f8839107e0634280809505ae011409280870816216442e91c500f221d44a1806701be0ba41758385018e1ad204ad273026d024e03882970cae024c02582550482205a049c29700aa08bc40b822d0cae06043fb823f0cee0b9c37d850110de094425f862f24665914af693830d321f6c38b87870bbe02542be8169119e271c06983ad02c206c40494095808a23bc47388eb109a471443a82b3012a05341d681b10ffa20320c0c18110f509e6939884884ef0afc25240cb9256343443d40378e0e00dc0e482a507ba02dc029898b00e902ce15f84a680e3192406583f700e2001c13b827901660b2c09a40b39ee202cc2ff9391098212247c542798d3635846b385ff05a635c437c862f284e4e4485d94a10a0613043d2925d1ade14746b595e71ae909de06583f700e2001c13b8279062202ec294891886230b54092802f021e0afc2ff82d90a5e43da13cc277000e032c1fb807104f202ec81e8529062109e62ff85ef04f214bc0d185ff195a32bc24490c909821874acd858f0f3a1ebc281872d13c619049c9846c84f32e0437c862f24aa4e4213bc00701960fdc038827704f2364c05d852905a6367a13cc5ff05b209e418a852f8df218bc9c887b121750c561658dd484f31a6c38886f90c5e509c9c890bb2942140c26087a524ba147416a8e9d1bb6579c75142778d36363c4e785ff0df218bca1391b909ca42ec28184c10f4a147492e895081970fdc038800709aa032c15583370bca0906092802e819714bc09280cb057e00bc25340cb897e0c8413b827923c20b4c436886b09121e6448888f707fa18bc30e89fb284e173c00b801326ce13245f4832d062a09043e185d30da614649a580ca8a5f0b5c4a3833087ef01c400383f70e0e57bc29789cb1ee114be38395ef027a0c2c030852f0f960afc16a89c313a6575482849d38e0e57bc82d49c3857e049438395ef29421a6c2449053098255e482c85a920b91f2e09294a10d3631e482384892082130430e95790b9e413482485a98d961f0c4db452f8e0e57bc6c787072bde16a2286c2bf095d13564e1829c87ef001c1fb95d511b10fde003813707830b641d943b9a2ba12821d9c2bf0f1104de469879881673e1c1698f9080e3001c059813700e249cc1aac35507660b4ca4243b3995641a21aad03d06230b4c8244071862217fc05a84ed0df20c245d8890516f20ecc34d803b0ae252a432e865b293e01d40388c3100a60a340d18193060a0ddc183835505c20b4c5208d2686ab022c66595e719ad0c462ff80b509da1be418485712952197403a8c311702064c65782d3193104de09b804b05a649cc3a940b3800e1a6c185806113b6042c05986530caa00ec23592af1862064c4f5410b854a1c1c1ee80b713cd02ce93989db0616018400380b30d4e001a059c9f901660a944f584470346042c01d846b00ea0d54618858503260f041fb410b93d6068c22380b3054a1a6c08580850ac20c4426a8d1302ca0ee42b896310951042e22381a301661a6c0b985710216274c286865b0ebe14ba286c5710216274c382865b0eb614343e549eb85aa)))) (q (q (ReplayFast.packedGroup 6 0x2f8c68e8e34845f05c433041c980a6018c022808900de049c244822d045e0fc409e80550bc215bc25f8077039238bc280818323563b0c2db8ecb04a63a04173809110ce21ac45888950afa202c45942538b6e130438384e5218226fc55485b125be05144d285b5107a1a3c1918ade839308b40298063008a02240378127091208bc260870709ca01dc5ee83f1027a01542b782530c120724365878b131226fc56085170eee16d44f1846884a7022402a806f00a6049c02282531c420b0471142538b6e46ac2f1422f811201bc02a879b130a38a4280825323563abc2db8ea8839339cc1608e8482934c647514053905e0524243822f0ade0fc434d803f00ee27ec0288d331a860b0469a4051807e11ac283846d0c4e18cc38380b70b120a940e490c12b2613b426180751a26573402980511882307430492dd13a21f4c2208c4b0f0a106c1954149905e121c117814900ee0fc46988d33175234b42f085010306123438089fb284e18bc0098d35057a34e4af695d90d3213c43c3847d0afa34ec98b8a16891b0fc46988d2d0306048c2808d33006a12fc03e8d430ce2094c6a385b71a824dac908800f2609052605b83f10d36052407c422f845e205a245c2bd095d094e0c186710d961e2c99888ef11d614c443a868d04a60382243c08900a911e691d9210885f1ac40a684da883b12248bc44158a020534981857c87ef0adc257429d853a053428c43f183e20d6604480de86ab541c24a4339895a0ce21a8c02d2435063e0c78cfa861f0d4452942e5a1f60d62131c4b52691097e18e841481b3165c06c425986ce13aa010c021061d0906284896883fb4fdc52d415d84be49b413140f1858e12ba06fc82f00dd01c69db88e711d601c498440938ace0b94a67407190ea003c06f406f826a0574037809300e207f412c824113f600fc07882bf216e3dca150d0c109ce1c0c30441fda08a411c0fe904913f600fc85b8f7083fb411c63b8c7903fa31b46c7804500560b6c85b8c75207e3dc425b823f807e11b468e846a83fb17242a98c7718f212fc03e869b208222dc897848910ce23d44738d8f12624d2448e8571295240f4629903f1a3a03e209ac06f1c9605740498071026a34c411f8e5b0c5e27eca138013049e13045dd847d0c1212340fe424f8912394a11fc06f1982392a0aec093098601bc038815d047e09043fd862f13f6509c37c830b002600fc0308243049e0afc6c8848905aa3224828847d0a2e57b2127d0451b1e40ec7b8943b24b10906037895a847f130c939858906a9059668e810e82bb024c261806f097e015472581351a6201144ad87fb0c5e27ec37c8e4d002e00fc1738677047e04f49198e1f0122128c092886710d221cc44f8079029a0af41598ce1096e394412683ad049e1a6454d83f102c904d6939864e811f18948f1406f80de024c038848b011e04d40ae82cb0399085e6b88d89179e2f344bb421589123eea0e6c1cd042a42dc15c92bd13f600fc7c242159b5e07ac022802b23c227ec37c8869002600fc03c8f8f091204948628067098211f41408494839b0ae484f415d85c202d42b894a916f21d3431382d3059649cc01d8063149a436c6578cad21d2057485b81a11fd23ecc0e6841c826b024c038806f0916023c03082170462085472082412a0e42dc09a4241857e1352118d0ad215e369c64c8045005631d485b8fe31f0e00fc236846b13f634743b790b0842f01f40a78571295249cc5bc861f09fa022c10b823104ce0a84120913a8543154c04587c30ba612fc03e85150b4a23d445b91ad21ed099e16c914c84630b648a94217a15a42bc85490b10b92118413340e78dfa5612047c05501ce0a84118808f13f6509c37c8013007e085c260847f08fa191c9288495065f0da4154421780aa023ca1389fb007e051437c869b27c62604a4f85530b92085c3f1832f005e04941e0432f9a76351c28a86d32c41085ea1389fb007e090c96f84fd002e1be431782e10d36180c35b958521761e1c3cf87a7282a47ac3958867116215dc0b48487159e0c0c10b8b290a6e2a52047c4bf011e130435b8a3108f2154c1fb91e1005e0b3443585371d9623dcae9408f9302143c2a984610912023c6a1423180aa039c150869b065e27eca1386f90026005401f892d0982265c5dd847d0d6e1abc11884f1107a022c10d868e865f015474785c90aa6039c1508d37097e3a4433884891d12130435b808b198e1b2c3e189950c7a1aa4485890d116223dc471852b0e950a8603e80b5029e15c4a54927316f21d3431384fd14620a84197842f0a1f0b34755442f8da60b84939803b097e013428785530a2a1f0c53085a511ea23e445888e50e9610bc5ff8c011c8a3a7c0d092810fe9143e03185e315190cbe1668eca85433a3c7488e89198e19c42308a8281cf015425f8e631cda154c2e4832f1a66478443588f70912399c26080e713f64e44009860308fa0a8490940e79cc6039c31e8994865f39b42e48553097e01f40a794a91cce13f4230927316f239bc1978e728917024c037848a89ab0b6487b448b8bf2130c228d39112310fde1668d42848f291c73741eba1b60b4c856406f848e0c2c0308093017201c40f5803f00de1c1c8e790c113f611b44d7958908d6509430f84fd0b8e0fdc22880450056122c26a82d922f233d416a8c7514c6) (ReplayFast.packedGroup 6 0xc8204ac82f024e0254169802f0f31025600188d30e7501f604480df012a122409b807d2496000c1f880890ff6130c06a407d80c620bc093800301120fc405d80d5098616dc274807d05a600bc86d81cd21d101f636485b70986000c03e826703d501f6001808b024e018c04483f1017604f44a6894f0056011425f807d030e4dec24392c51436218442c885d086610a40db81a91222471419a80790ace250c92c806709520ba4337875506c2227426a838a81ab049c031800301120fc405d84bf01aa130415041cd886a121a09bc03f13f603d600181be81ab035401781cc81ab44e45059136812b000c1f880950e66179204ac095024e018c001808907e202ec34d83d0812b000c01f809513f604da04ac003097e02249bd8859238a23844a1409182fe170c0dd916310bd012638382990c620cf4a6b86b92bb256ec2724003905e012404a809100060d641f884bf01ea1c1c32494a101aa08ac12995d508ed094e7b2930d1fb108ae38394a10c923c9c286930d2baa12341f740d580060244015804506b20fc425f82c71e4e4c3406a92c481eb012400188d30455012604a83590122000c25f804901ea094c92c886710b64dec7f390db2a0e05b429d8f8e84a7049c84e83df1fc103d602480f50e0e02541ac8091024e000c25f82bf05ce143c12984c32372171c24a8ff502da198224ac70706160184093822f09123fe462c8ff105d718bc4fd94272bda004c64a42e78006024415f80f50e0e02541ac812707e212fc4d684ad091a16dc8dc85c70cc23fd47fe8fef0862121a024c0f50e0e02541ac8091024e000c25f82c7092a01248dc85c705b242741178fe081eb0b9c175409581220d6400183f1012a03d411587070c92528414a95d50a1a0afc7c894a321c114367d094a322450a5638394a10c920a5431791d70d3108ae001822b2baa13e63c484eb857e1e6207ac095061601841ac809100060bac383850d01ea14ac27c84c309d6436c654862f13f6509caf6801309e2122423e90c48a570c2c030809106b2000c1f884bf14164c3486d8ca925fa174227cc3ef21b24ce492c40f58a1a02541758707061601841ac8091024e000c25f82bf0a1e094c2b391b90b8e13e465e912125fa18bc4fd8f9d002e1a640bf80f5036228a41f481668a1f0c2c0308a0b261a32f4890817f25fa3e72129c30b00c232fc891911f25fa18bc7cf924904a5143604a82eb0e0e0d640488127000612fc286852b0a1e16dc8dc84f921be171c84e90b9086249640c292d5041d14ae50591f32619143e7ec83ee8a1b000c15f84f905aa440227cc09505d61c1c275c3590122049c001802b008a12fc9bd848710b2217421391c500f2250caeb8066895b282c986818522010bae0488359000608ac17582bf24b24ce414f42eb861601843c484a50bae0bac97e86cc84572364001409586b202440938003008a02541f882c70456234c3838649027a12244eb819d095a22f416c8f84895b52847cf910f02fe130453d89b50d964492246c2d51d3908ae0018359058e02440158045097e0b9c2468495009216dc2b3822b213a42940c3937b258a217c0d888ed2b9e4cc42808f84892b282c16c909c80930124001448d93ae000a243c1270bc2206223bcf6d261a3f3c29d9030852b0a5474f930d05aa438220dc46d08d6189c31982430a2213d4ac343e3824e03d424485e122e90f7e2f0822e876717b42f086e6854b347427c40f98e12522a04ac063105e0246048800306b2025407c83df0e0e17840c383b31b4a00cc9bc885f11da0b64299862f284e13f415243b3830e0b1c299862f13f6509c01484fd06574de442f88ed054b592434c40f987e21a6c028c2a5016e0c2c0308051226603e2173c8d30005025600180950d36024401b822b0af214e204ac69b012200dc383800306b212fc6d282e70c92358ca50817f1b6206ec98791ae8123000c04a8090861f57544f5422d90be22540054095812a000c1159273076508ae16c8002812b0254001410b9bca35c41878dfb009a05fc96d4037806e042a0e4c4c117ba11a423693670afe005446240918a1a0b5a029c46b045611b2001c0032496000ca838003045a1c0404480550ade014c0e48127008a12fc19583e31c460b9c048886900f2338424482811c520d54260847713f50f8e0298003045a1c0425f808900aa07241298787295d0cae25f808900aa049c2f0822f008a38d47108e61005a46ac0c1867705ce39b407a80910ace06c44338873113e2594062800d801a54ac0b342538bc2049c0228501030623a42be842711ce23ac8e280790122575c670422d8006492c12881c9011201542f0807700a6049c00183f1052e08b43fb82bd25fa21ea116c08900c602f42b7813d0cae28840c1860f143659140d741c980060224925813481bb122420740cd89120ff2001c82f0112015402984bf00de049c2f081c9045e08b40018c0117fe391401f8085019a11b42358627068634741f18e9f03124c3407a8ec30362130c06e40f5a5ae252a001c053091208b425f808900aa01bc09385e1045e0724031803f00ee11b4235812f09822f7407a82c10006347471b4003824e178401f846d08d613045ee800301eb189c1f184c109fa18cc71a8253010a0d0c7328777118a06243c9878111d22cec21380f5078d04be097879a84a7)) (q (ReplayFast.packedGroup 6 0x49c2f0807702ca00fc604846d08d613f468e80651c8d059601f80031a8a049c2f081551d421e4c0c485b708d63b3427e843111d105560018ebf00ee04d62f080031d8a351425e930d024e08bc0c181890912391c7188ea1047e3ab2085c00b0216002c40b81d90016241a085c00310ad0246244848080cb06cca8f817102a9002e0df81b90016019401bc0b723ca00da032c00b00ca06e438380910c925284085816502fe04d20b2c4891f7904d6986841c812306e4032800b0e0e07640018dff0c9252847e994a32341002e0dc80f5012206cc0b68065026a07640b285e1001505966fa917509720f8a005cc670016379209ac0031bfe0f7c8ce40918372024407acceb00a1024641781b900ca02440ec80f4820f11b49d5846a81eb581424485328123000c6ff8d23206a34848ce81270bc2061c244848726f629148bf885f2342130463d88950b6e08248d281b108623a7c11f830680cb20bc0dc8065026a041c0488ceb00da018404480f519d652a426286ed12c60bfc34a40f599d6475407a90ad22a244da07acc6708550246675806d295213f40308c5b02ca03d47b185c30122217c80388ed12e225fc0459331200905966758c5b00da52a427e85710e9a018426286490a0e40144ab8d0f0952401c2b2863b14ad041e0dc8135098a0194044810702ca06cc0bc80bb043e359c0488c6b1ba627046e8421fa542002a0bcc1b900ca04d40838165105e131437a817909ca171c4648123045a170a0b2c0890716087c37a81651abe0244a508d8682cb087c0b2848903b23de20b2c6f5261a52840ec8164843f04f403081a9188e0a44417821f1b0a357c2f083590a02048c2e18a771b0e217c2fb88ed2662363210fc02b261a021c244885f11da0a9c7b3901702ca14044b89331203d041e3248135043e20bc08341799246002a083c1b901120e2c0838061054e258c2e3800b1b5e45446f0400b82da049c01595bd0015041e03085e118ce041c09382a702f1087e09a806503720a44417821e852302241c5421f83b2581424482d91af105966c38489203104d6032882f043e06e40b294a909fa000c09a82a10522048c01885c30122217443a9169201640cc152c0b71381087e41781650372000c152834282cb06e4001816505c205241f7882f043d0fbe001900b1f5e03d46eb81e1836614ec247881b03c1087e10f89a907dd087e00185d50122087c7b743ef80060b6487142e1837219240b2c0030836059409e8149214e06a4170902d1bee3f340d9853b091e206a170c003214e1784417810714ee0b841ac8f6f10be0fbc28088ed0bee0fc220dc0032016375c1ef914e82cb20bc00182e110b2471420d83ef08ca12f40b28df68837000c170885f11da2254261841b205a37dc09387071246002a20dc03f000617840c385b708d613f4a8f83f1a66240e21f7c0031bfa466481983df824e0eee2f0810680cb06e403283bb19d606fa1ddc065105e06e40018135054200dc1a142a180a2453a148c0031f5e00dc7e641358372000c2b7805106850196417806481d71584254867f048211aa032c1350522019404888c9008a22f4075406580ca01840dc808905420e2e05d91e485430a9c37a82a107165284847438b858e370a1b0c01708350d660c390b7261a2322032c2c705b201947c2434385b242ca19ec48d21c50cd686e82d522c90c1e183846906434b7c9904311800637f4244917a860f0214313863306861c3c254846b0d06005cb2741498daa048c6b94135826a05240dc94a90ae233ac030808905b6043c37682ff1a3904d60a480610372000c2b894a9054a337c09a42a58c9201420a4c82f03720a440a4803f0c920184236846b05b232a41524149807e11ac4b184fd05b6343c34381870bc2049c9bd885f112a23b41048575266206c42a895cf02910ba66fb82e7891245da170c2d91b6a4dec86e42918006428a11fc4c117ba08fa0dcc1b9041f20bc27c41b9905e234a032c1870bc2048c2e185010816217c44a88ed041e082403293310afa0e0c14881b90775041e0d981071122002a150c4892c0909d6244879484cf0b64190413789120f32001c00306b103d60b6817f1ec500be40284e30fe5000e09b800307e2022401780f5136603d4017800307e21a6c044824684a7048c30842478df249cc3fd94270c5e02ec26090bb0a5213b496f8609106209d206acd371ace42dc6e9406f80764f141a48052805f000c1f8808900de0b8401780c10d3649cc09e89bd01a908aeb00830706ea0d9409f402f800600bc037822b01120fc406086a3123101be001802f04aa0cc403792730e7501be001806e84571e8c1698816836f130c8f3416590be225442c88d1030e17840dd85271a1d04d616d816480fb1cec037c2c7094d00be017806f011220bc09a402f836e492c244812700fa01bc031800307e2022405d822b005e0c42115c9971d1106de417812700de06dc017824683d7004c02941cd8ade01520dbc00300de398c73a8e9080fb01bc1f88815024e01bc0db8003249601f412a41b7800601bc06fc2551092025615d87f680fb00bc14b406f80fa01bc031800301120fc405d852901e901be00183f10112025403785e505a6492c3a9409580fa049c031800301120fc405d869b0c9204f404a82e101ab0c0c50f4095812a492c00180b38166) (q (ReplayFast.packedGroup 6 0x18c002806101aa1314376882f23fe0b6411840d580c6006203bc14900ba0b4c002806105021314376882f0d6e47944b191ff011602d42e38dd1177a08c42a982d501aa1e2c019810f00ee50a422790f28503012c198426780961b42129c14900ba0f2c97c824b05a6099a0a7c14f00950526002814923ca02d4125805d125a0aec69a84891cf1092e32189948293017404ac09504a90176002814904960174002830b00c20a9c4ee825308ae12243684253800a27741858061054e094c16d887b0922234a129c0f1216e0372125c005029200141858061054e2774117d15707f501760028149000a0c2c030805d054e277409c83cc80bb0c2c030805d07b608bc121c489048320bc10f422f800a01744ee80f0843f0b641fe405d800a01740a4c4c50dea4f6a02ec30b00c21c740a4805c837704d433f8240829327740024101a3b2198a002c003000a087c72e81012a0e001410f80030202210437c8005043e000c0a48da1008a04040dd908d10823e0436a8489275241f442e89fb105e130403c80132096338423e828106a9087e9278101800a04020f0cda3024a3e0a0ddc005000602240dd884103c2087c4e094a72941087e001800503762104044821f0c9220bc1238918843f06ec00280031cba20bc82582d520e657544ad41e1800600140dd8e5d03c241ac93982d3212507860018005037600dc42041bb8292022411780bb23ca06ec0a481e1000a320410f422fa49e00141858061029206ec0f0848907b62ad45b7421f800a0f6c3ab41e1800a493c417868b1b3d06ee0a480051a622f7c1ed824e83671bd405d4149800a49cc0804135810a1584254412b816e13b2002c0052a0e04ac0b48253026a001404481a905c206ec150813504a604ac1708003029204f400281a9034e02240f381b3143a575405d41bb8006215c355851b03c21812095c253026a000c10f829505c20524174812b1f9a0eec7b7412b8006094c1708149026a087c09e8005052a04ac0dd870114f60c2c03083070986286c1748685006227ec2db94270c5e4e4436f8013048629e448a88bf0c420b5411795ed09e20afc12594011ff63e5c889412b80061aac2f5812b0a35087e10f9266852b000c12982e1029204f414a8005026a0bfc183c08903ce06cc534429584a604d400280030112215c3558295024649cc96741bb84a6000c044814903750ba60018e471c6204ac75f4295843e49920bcc99d0a6a268a07fc0ff14d205e45664135800a541c14a81350006094c1708005060e130c18890a706461be44fd94270c5e4e4401484fd0b8e0cac1744323826a0a5418384c3000a02245ee86f913f62eec31787fb002e004c185847d00c2145c5db95ed133d0c4600280031a8a3a0c1ab84c3000620bc7388cdd056a3b347498701298646e44fd9427002611f428b85b106aa20f410d83230d1d0c1e00182e104a6052409e8295000a022442b80bd0bd6429c50d85e1035e28843178baf0c1d0a56002850b026a0b84002808905420a5217fc4c30be24e42150c9c129421c0405d429580060b841298149027a00140448857017a1aac0bf8a1b033a21ec16a924b051d04d6002950704a60b8414a8135000600140a490a705fe509c27e82a1009a4b6c18842ff85c2094c14a813505fe20bc002800301122eeca1382470c1213f4b2283351a1e0cf209ac2ff0006301409a8ebe852b0f9c044825305c2158418382ff00060014342814906b220bc12395d5052a0e2c0268de68717000c83d92db06790d662b0825305c20bfc00284c117ba2eeca1387ab0b9d0c1e17f8005000630246028d4509123ab426085ce85ff000c42b86050c56011401584bd261a0e7c0bf85eb0c921aaa170d27300090a868bd8d0f22ed0a46a0a86650a21094e9278004846b197403a422f80064594809812b1f6d08b62b0819b1fbe263490189091335081696f870e837702ec9664179823a08140bc41b3836606ec819421f82fe05ac723420d817613b20dcd26f0d810626165879882f32a1c58281ff15a1059680f84891b1905562ea85e10dc9042e24484a081e70f6c41788d310dd019615c8788801717c42ad852128a90016002830b037d0016085800500ca002c07980031352215a079c64900063b140dd85d510ae0224718812301e6351409e930d296e12240b4816b10d63ab47238895098202142b0820d136a1c1c76686af0f1a20443ff8ac7151e2dccae140f3806e215a002c0650c92001467591d50016195c09180650076094403083fb0ae211ac31384fd0a12140c41789e312ae0a5c01a8a35101a021490782410dba06ec12980f302d21f3c43d400580ca1924032800b000a2ffc1ed8984800b0194005800500c2017640b848907b60fea002c0650dea5284005813d00ba131437a84e50b8e5284abe812f27c626040dd84bd259220bc435879b112a23dc1068155058200120aac981091214546a385ab0ffe26c2097c123024e34b2032c0650217002c748882f0bdd0196032800b0006042c4248ceb1d91042e03280f523ea002c4bc406580ca002c0018ec903b22612032c0650215041e2448ea680cb002c032823480ef00fc0834065801601940ec882f091204ba032c0031d7e05540018d45008a049c0328e310a0200b40c1882f0b6e39c4766933111d601e443a8067049a0382032c0031a8a) (ReplayFast.packedGroup 6 0x38e163889681230b1c3a34039815a02fc22380910396065409b8038812302fc0c080ad0152024432b8817101a233c2ab80c9029a21c48e081510362249c4834091888e02b418580610152038c34f934705ea02444478688812302b434f82f503ae33f49a394b109a2111c0dc8091033e111c056830b00c2087409d88850d1104ee2808557029a21c443a8879238223ac09d8b170af60e441d682bf0f0e494c1fa834d07f9087618580610caa1a220dcc69f05ea02b49a3830b00c2175c34440e3833e02b405480e2833f06340bd85c081c701ec0cf81b1124e24041dc81b90cbe181436883ff0a0219dc07141b9812223cc0dc842f08ae085e43c813a837300ac24481b9081d067e0cf865f0c0a132c25786d1276e19dc25d9628833f23cc08881cf033e1aac311851a839f23cc358842f16c2136a0cfc677005612ec0dc85c1163221c44739211057e13f4935829c82231b345b485a0817f02a443d80bf26e604441174137815a1a7c9b682f5003a0ce2088d373022102fe0c0892b10f602a405f8657102e2034064814d10e2470484a87f6817f02fc088c0a905860ee205fc0ad015252c449381b1026e02fc479802b0222067c2e085a1037314040928070833f0b0c31186cc8303541c0b7830b00c202a407d822f0152060403e4189858e12620c0c24304e903ee056898301f6249a0b7c87b0292000e0018848829303dc43d4137858612ba088c2c3093103de16182db0f1100e601c823681e70b0c15e829681c711849b540d58bc212bc36685a10a02118c0a640b38a2a2ba2044c98701120192046c02b0a4a2c243a3407d895e0b1c3d1406580fa0b4c03240898112492c49e4089a4960a6c059405d80ba02241cc8d050e75022612a887b05a2212202ed24b11b2017202fc3f7066101760c08296808b0b0c43d400581ee0572001c2c50fed0006022950700be011402e8001000a000c04680890df2033c06a802701e650ba06ac82f0df218bc8ff90bb0f621224088408d808a0004001808924e602346eb40cf93f6004c41786f9284e49cc2608bbb08fe11f48ff85f901974944323832f06a902366e382b900bd022602e8045070a001202fc0450002000c02f924b1ce1017e001800100ba001402f80b901aa3a4a02fc0030002017c02e8045132e0d5a02fc0030002017c6a2405d808a0004001805d2a0e1aaa02ec001000601742f58501008a017c302812501ae001442b90b7275218ac42e89fb105e21d400b828f029a032ca67851a80bb000400180890e6a0174925804481130114000800310ae492c187828e80bf49cc022405d851e0ad4241404580be0014022800100060174764890501720232022c001000601740448dff008a12248bf40458006000402e91a11d9202246ff802b008a348402f882f21ce033c8ce90b718ea0b547e99035047e3a7a067c05d0006000402f882f21ce3b2400281570596456202ec05f000a01742fc8f35037d017602f80cf01c6017441782d30002000c1a1405d805620bc000800500060c2c05c87072b120184af790c101e604dc01f846d08d605242448cf92196017416a8d1d22c10526000800305cd04de0008003285d03ce000800305ce122485b917a81c7033c04480030002172a02ed01d00ba460a067c0010006033c34b8e9281ab0ad474140cf80be001405c80010112000c6a2870721820d5a05fc2d5105e0a3a04ac2c7090502260df8005000209bc02fc0030002215c029c82f051e0b6444b4033816a2f82000d24f0001009e2fc91b88003001401380010bf2258a011c01700a5000601380050112000442480230dd2025402580bf0f4600ac067852512aa217443a814d0e8e09d44aa885f11da05ec2ab8d0110fe133c46686431ec2017c35287790bbe44fca14857510f61e1c27e819f006627343f080e30cb62012067d4b319621d1c3bc8489031a14049d485df0f2a217c46688ed003a15f4a67878f10f502560008d01000a277415382750f45008e0008d01004e0014011887b0f120af441787988003000404a80cf000a012c06a40f189120d72067c095004e0004002808901e2033c015864300be03cc0a4813705a612c402e808a82931bac3ea81b90fcd04de169872881e7233400e94cf1a09033e067800481e3001402580f301ab0b4c00c40cf85a60a0204ac001012900ce009801d109e4b42000c027000a0c2c0ec80d501e2033c0a481370312000442f88ed091212cc2ab817b0c520d740b787870065000601582d9010e255400084910a31062618581d9029712242078b0d096504de067830b03b204da0a4c4cf000a073c2b3882513b2001402688d2819f0c2c0ec800500c2008c43d848900d30b5441783fc8047133c2fa855b1046033c284897f0a06255c011863f00d103c606a830b03b2241a06ac00513ba024e078881680ef1c5cacf405d82f61e2c2ef8c12809b073c1858061012500ce0a594fe804f0134019805d000a092c41791e501720c942448026809b00cc02e827500ba212468082a707961cec97c8188806701740028077006637ec05a91e4806701dc262805d000a092c376882f23ca13948ff80b5043a350c6f28df51b66013485b803318ea085a03bc05d000a1e8c4ee804a80bb01740a4825300ee03541698c6881ab001413391e5016a0b4c6e9407784a6052402e807705a6))))) (q (q (q (ReplayFast.packedGroup 6 0x14540c4813f1dd201fc2ac85a511ea062c77b85ff016a2f2445b8f3083170004797851511fa192476b418980023cbc79485150f861fb434d83d926162e245c285ff09c62dcc3248571250a08d209fc0011c1615840428f2f1e5214542e987c30fda1a6c4168ed70312043c0c581910ec61abc3f4862d09be0dd41b281672ae604fc5a64191832217fc0cb8af4832300047978f290a2a3bdc22d812319e22a8cb138b56831300044168ed70ac23ca428a87c30fda1a6c0ce95090f7a107c0898b8515da17fc0bf8ef6809f013c05584c712be31bc4e08935277e13a40d882dd0bfa1b2404593ed06fa41bc6658cd70c96536409a88f90cde119a098c001026219cc0c48f2d0e5233549f641898ce61a6c00080a903da0146137805082571c1c0954115800200ec08a89fb1e9d045601d81fb24e6344408a86e882630004398813120c2384a098c13103120ae49f384a483134f9c38e41818e4615940bb87650b7505de2b293c8804f1be426180270ff5039e05a80e681ef19c407b4153a3ca4eb44b14139859e0b0c25340c98e02577492280c88223541c148942681ef1b2c4f040c981721c049dd4089a6ce51aa038c87b0f120b6c3fb400f801a070c00781bd009b0b1c242400fa4e6003a018c8b71215003e07b83c3001a070c0448245006207b428080710616074c092800f044e02f409e85e126f6121c13590b70816288442e885f0706183c43a88950fda25948e880c7040d003e00681d301ee07b40e18089048a0634280807b00e21ee411480c9037a19c4088856305b207e4026820b09764edc9b588eb001e21d41a841118222074a064c00d0112074c07b81c303da01c4088856302ee0322088cb0d048903de00680f70385032606481f881f7064422c40f790f60b0c2424089801a070c0388089037a0b6c43d849105b207e2044c1e50f724bf404440c9857e1212044c9eb249607e2038c00d0386066415c8484801b02240068071079a02a409c40718e3a17ac03893730bb200f437484a5019221ec15f8177053d0326161871c80e31c7403886e9058e1292038c0a9068a1c7403884d70cd605cc09284cd010603240d4813d0bb2129407b887b057e0a7c31c92f70c1e0ecc53b40f787860ebc1df8a6e819303240548345015a52c449386e5094a06c4974888110ea0d4427e926b057e0a7a038c5eb00e2176401e95070dd101c638e830b00c203ec43d82c3094900e6b1e8794801b022401c807100a6003406ac0dd01c61224046c481007a1e52029c815109200f442b400d899a016c04480710152014c07b85e1030e04ec4de802b26f6218442e885f109a21d444a82090362250418c82dd011a003401e8094801b178444b874709f21e2428093d512ca4a6c33b85510019023604682c701a903de088808880a7133402d8071022217840c3813b26f6121c093886110be109c4268895041206c44a0831905ba03dc029803d0f121aec33b823d05660b0c1d68ba510f503de09d937b10be23b4430884d01ee21ec0c088970a36120ca7f867505821e1c0a9828e830300f4292878929fe19dc3c384eb02a750d441a9520827702a43d1803d0c090446038803911bd0396163849280e300e4038811d01c603742f0818726f6217c476848901ca103c280857d0f0e1beca5740e581c603740c3802b26f612241c8885f11da1784185806101060c5496084fd0a0e11e42ba929f25e202fa038c11100720c2c03080a900b6541c03888150cae04bc2f085010306039409d8dcb05ea065209dc857015204f430386dd154e051409d9389157a1f0c3ed86ff0f4e306209dc6dd124e078c4a080d905ea0c743ed87eb108501c6a8384cd00b604440548153030e26f409d865f0c0a140401884af00e21b440ef831908160d049b082bf05ad0396054813d00b606bc53b8a730c0e05140ef8dcb236a039209dc0a92a0e054c4de81870bc200e409e84cd00b604441858061010600ac9bd848710ba217c43a8895041206c420281e312820c6409d82f503020f0c0c48195832a5914307419581061334806906f26ba2f0428b85bf0fc906263428607156e2a44254867d0fd62af43ff895d118e245c371418190f60b0c45a951b0d99054ea8384cd00b6044401c80a910820cdc329802b0a020634092849300e21b5c0ef831908160d049b082bf055504ee2a8815329e90446a83811101c6052c08ed63d07f5038e05480e2822300e4a838c47035202a408888150cae205c097880d0bc21404016826a822302a4088865f066e132c2808123006217841354111899a02a409e8083022217849bd8127090e035453b885f084e183c3038895041240340d8894113720b0c1fc887a822312dc586865281c758f41ff40ddac7a169a05fd63d08ad02462f08990807302a40568181007202fc223809126e6065491e8903023a08bc03e80dd0772038c0c68501005609d403881888123111c056830b00c202a404884d10d3e075ca588cfd05ea044432b8857102e20341fd87f70aae085c0a6411180fa067c46e805300f6044409d8151858e1492088c5a10f1212842ab814d225e21c2048c0a90122195c40b880d119e1eb436e4091815201f40cf807b11e6024406e81110f06115c2178871225e18aa088d3b7091223ac4e484b2812300ac0cf88f3015a249c0d88111039e0244280812500e2) (ReplayFast.packedGroup 6 0x7361708229249e0b0416240f381e612241a2413b8e0e18bca1383f30cc60a8c24d40f381e6079409d83db061d04ee0e680f38386130411480f30e0e04ec16289fb0c5e509c009847d09e214fa0b8c84b02e206d4112413b85820b82079c2ff056a0b82071c2d300fb0b1c14a4071878603cc038405f84c25382002c00500be49cc02680a900c9017e002827900be20bc14b405f800a013405482cd04a9001640b807d000a12bc19882b9102d0016002887b2baa04fa002c2b7000a0a3416b813f03a6223c45786a0800b0a3415b82d7008204fc4f981d30106223c45783c300be038c09d84cd24d640ac95d86390009017e15b805e859341bc1c842b7809a02a409cc13904aa0adc3fb428d8916013405483c3051a0b2412a400f8b665002000c001001d0ffe0008f0487fb00044524105800204121fcc0012bc90fde0008c2e87eb000461543f180023bc21f7c0011ab90f9e0008f4e87cb00043dc41c78002071a177c00105dd0f8e0008f3e87bf000479843cb80023bfa1dfc0011e590eee0008d528773000477243b380023b821d7c001181d0eb60008ede873f0004767439380023b421c5c0011dad0e260008c10870f00047a043858002352a1acc0011dd50d5e0008ee686a3000479c434d80023c6a176c00105d90d260008f20868b0004707434380023b6a1a0c0011e750cf60008c20867300046ac433580023552197c00117590cae0008f08864b00046a7432380023b4a18cc0011a990c560008f028623000477b430f80023862183c0011a550bfe0008e0a85d3000477742e780023d4a170c0011c110b460008ee2858b000470b42b380023cca150c0011e490a7e0008f00853b00047a8429b80023cda113c001044d0a560008f18851f000477a428780023c72137c0011da909ae0008f3c84cf0004797425780023bf2105c0010415094e0008d5a848b00047aa424380023d6211ec0011e5108d60008ef8846300047a1422f80023522116c0011aa107e600081f884530004703421d80023c5210bc0011e25084e0008ef2840f000478b420380023c2a100c0011e1d07fe0008f5c83f7000479141f780023c420f6c00103d907d60008baa83e7000461441ef800230b20f3c001184d074e00081d2838700040e141e580022f5a0dec001037906660008198839f21d44499406838b1ea4a68953703d105ae0b5881502e6194a0b5c1c5101a05ac32b41c582e605b42e041b984264c9a0d5c5e1024600d40cfc50104d5062e0008484809b0004026818a832b1f0c25d85db2c390136000804d03850646000804c831749cc0de4185ac7a12ca048d37b10be2254048417dac7a103a0adc6d7007a18aa09fc001001e205c927807c82330004927800e820706140be84f10ebe2564a4f837106f2045c0c8819f13fe16b42d785b1031604fc08c854d1412040c0ad84a912ae2742081c001141206e4a4f89590206161c2fa8af703e6177411380dd04222b2a08cc00102fa06144ac81170322527c0cf89ff0b6204fc208818b0b5e165c08c837506e21d7c55f898903722b040ca87c9127649041c98a9302b6040c0d580a5063225fc4b0415b86f213c4a508511007e056c23682570c2906e6a4f85af0b5a25641b884f10ebe1614254929f0a09067e2a38549157d0646589854d1511062e0c2817d293e16c409f87510e921d3438a872f0b2e25641bc8411032206542a68b4317362e743b6818b0f9a1a6c326866283170e1c0c5419595821fbc55f41918822064454e8ac1157e1f241c48286832310442a68b4317362e741c387c9031724e490f873682070004208949f0b6216bc2cb895906e2040c278875f0a22183c007803f03e21a6c4ab815b038a1afc30c888d0e5a24fc3b587cc8313148cb13851d293e0da438b8221030b2ddc2a08543157d04fe5cf854d158504364fa86af171103b600094a10ade018c27681ef016e013c059810d01da04fc7a185150baa15145bf40ed89da02dc086927301d904fe34d84350f86176c57840ed8ade018c059804f0bfa03b2086c56f00c6013c00094a1021a49cc7aa410d800252841f240ed80aa139424e94a1006603b416981ef09ca12ac01994a1027d03b62c8858f0f2e1ea40f7869b01da0614086818903ee08040c5845527122d9c550859918062d4a0c5cb07151220846018b150b322c2a0c4cb5b10421154454956110250436000842d040607d40ff8e0d161e2adc76c81e7021a08b20c2c0010e663812076c7a90d362bbc0768ae500020e64702842d1c1903b641084550b3e2bea059c001009e04c436486d30d9e528401980ed09ca07bc24e81890b22163c9398eff1eba3d5479f8e170f523a7c0c2949f0baa02ca0c4c131009e1b2407684e5095607bc01994a10d9e0154939813f80023bfc7aa8f3f0c9220bc2ea85151dc23c4c47e8eef05aa17a2076c0010d9e1b4c2fe92731eb9013e00081310d36013c09f86c929423cbc25d80330c9252a407685fd01161b2c1238f3081db00040198ef71dae048ca508f2f0baa13940f78f291c16527c28a817f11fa2ba47748aaf0b1655ec07689a11706043c59e83d716a104fe0008c1b00c204fc4e080b51dee01b40c0c4c30be20d242b894a90a0606044f1413f80023cbc09f808b2af22de42608ef71e52175428a8545134d04fe63680011e5e174c3e184bb1e52)) (q (ReplayFast.packedGroup 6 0x17401380c1020601440c480bb019617c42fb810106e20d8c1b6871917b22f548f781430442117411d84351012541c0d441018c5e492c08180cb0bee1be40e483730202043c1bc8367056228fa087c1030196009c02885f10176020c37c82a9074e198c0e0810e8203492c0e483730df2009c0818111019617dc02880bb010609e419881d7038204020ebc6f906f20d9c2c68a3e83931be408180cb0bee19b40e483670b19072637c86670d26070633c880e82230df41b5837706f61c843ac95cd147e18c415440cb82061be421f80c100a2062402e89fb284e493c01484fd04c24de442f88ed29c2032a081c0510df20832060c055098e4e4469d81031a82145402e8027018234fc02a80af03121824a8394271a5a04f4097949f030629d460a862f021b1be434c410380ba009c69d80c100aa02bc0c48ba71752079437c8279021a17dc6a384350222351436981c9042246c40e0942b02060cc41458741074619ec33395a708b9072637c9507027a04bc55041c1842246c441981028223079437c8679021f1d14088410d861e0152060c055015e1be40608d410be20cda060cba700aa152c05786f9066e351402a84c70bfa351c36987c30219009e94880512a0e4794013824680bb0fb469b400f808a17dc007404580ba0154022810f01820174013410f80ba043c06083df037320bc10b82b503f5043e060805d01c503061ee804580ba0154022818b0ade000492780c0808b017402281ed098617e40878937004d043e02e80450692043c16383e6821f017402a404580ba015408789c10089043e02e810f008a02e4071410f821e011402e81fb07ba0f7c02e82b5026f20bc10b412d8ab6130c411812c821f4a6402e810f069a011426185f5126e0b3c14a412d937613c4994410f808a0b0c26192990bea24dc15c810e808b017409681bd00ba062c94c8044825b01740c840c1858e06f202ec0c100ba0f3a060c12d00ba030426880830392156c39e84a90ef61f941ba8c8f0026016c099c95908d504b60608fa50001017602e806106160db409681c10d8602bc437405d826604dc0dc805c838303040eb84d1144e3daa09bc5fb03ae134406081330002214c3e8855b026e552c04180ad29624d1c7c9885518061c9ca0995b08373075c0608133000204b40d187a90896330c5369474835b06b45ae8395153d06b61c6838f157104de060813303ae17ec9c280008267075c2fd84d1172e02bc9a3871b0266338c2118882826702bc2fd81d72a960e942688f930e36030409981c1060104ce057936d00262e5c601846a825b075c2fd954b09a2020c09981b9172e02bc40e936d074a4d1c38d801d002647bc7c98443046e21949268d2904f604b40f08b1f0e12266409b81ac83c302bc38d81d7074a030418041b9826606e427881d70bf6552c2688083008207242ad85f310a627cc46b84a90fa20784157872d0c76186c0ae41e189e2020c089895906e2015c19d41c9818200020dcc1d70bf60304020926b09a2020c000855b10a611c425487d10e9d04ce06081d70bf64e140e081b902664db20e0c5fb03ae4e140608921000106e62fd81d708be1f649c280c1289a1c6c099c0af000104ae1608296818303041f583ce81bf1cfc3d940c1a6b602f6927806580ca037a026c0c1009a02f2077c063024e0782073c82f21ca090c36d89ed01160b2c7634075816a130426180e72c4e01d2073c4c1098e02d40f881330b8e039c0778bc9025607fc169808a8267131c1188461098e130c1218515016a295426380b500ea04cc1dc8d130986090c24e84ab0bfe1374111821905ce0584280805507e205cc03d937515d61ab447341b589521d142b289e282eb131c04184a3087605dc2e240ff88c212d49b540cb9a820ae46e140c9836a06e2047c4c7010601440c4805b249641bca02808f0c92032418487010dfa18bc0e484690a12140c9b382832412147c09a855f09ee160c2c08369042202941ad80ff244a05d49f78d388193501492191bd0c5e0722047d40524964b8437c90970196509a028c3db00a2094c461802680a3014424f862f23c501461ed8051019215ac2b484a3065e07d404740c987b6014404284a90cf208b418382b905860eec19a87f5019101461ed830700a20cd4161822c80a3014403081c107b60eec19783390e0202242c941c187b60c1c1c285c90382541c117405187b60a8c02843db8df22e8a1c8c1f101ae05fc68b43458ba6280a19bc30b0312083400243318e8a2b72106d24304190c660ce83bc861f131c9c841899a6206243998d9283130cdc4f68318821b165c23985150312043217fc2b903f50b16a2e93c6856f048440c42a3857208b2073c5c9058a0a8c26382b70bbe090cac482a3098e0adc2ef8243058a130413382ff048a09ac073848904a50bfe15184c705c30b4c02a42c58546131c15b85c90bc2095a025c04d00950a8e15b856f0002172415142b78ade130c26780008547134c262820a851b0d9c8364283899a41bc62b427989a24032130c1311bed08a6244826a844b12241a141e581060152026c0a9009900d601a828302424d144c741d386220ad414741cd89120d020e1c7490a090146925805081e713148ff80bb2391015641780518386073418780550ade03cc18381d300a20bfa0e9c0f3060e49cc16282cd0451) (q (ReplayFast.packedGroup 6 0x3c093813d037e26d40c485a905b2081a01bc18b0016006c636800f09820624003839304ae04f4092806d2af20f2c18a87c30d9626dc383807301761d8c512401b800e006c01b80f9046900de00d800f091200da036c0070016062c03e8246806f006c003813d001e049c0c4800b068600dc0bf8054806f062c417820304d6003c01b846d08d2005c27e805510fa0b541ac829b0ee206741798407265608c201bc82f040618bc0c783e28037006c93983e3105e00ce0c782028037002ca54949f0066062c2b8856f105e00dc317832300360b341d9403380aa062c003800b00da145401985d5105e00dc10982cb062101b60c5856f105e00dc0fb82cb003500ce0c58007006620bc01b81d3042500ce0c585712952062400381230066161c2c58aaf01da2e0c41780370cba30c41158b1d167a0f84594403382fe062c0c4856f15d200cc05b8a2a8067018c0c580b315d6138c51540078312001c019806d105e080a036c06d031617fc0f8800b029e130400784e5272a20bcabc80730646033c03a8206800f00cc036818b0bfe01bc26084e5272a01b4019806f0016001c1c582b504dd001e0c585ff098213940a7800f000e099c0b8870300e601d609285d30f861d8c9048abc800f07c4165800680e7130423e847b00260b8a037c1f1000e0b2c11e4033831207c40038473031617fc005806f07ea07bc41780f9295215c401d80b5006649cc0d0949f0cb609141b28ab324320b6c0c98e9c80df03e40c481f1000e11cc036818b001652a405a949f0a52062c2ff80b5176200cca4b856f003615c41cc80b50bfe068c1db83050cba579c03a406d831600dc03680550316055c05c85ff001603e41f1807300de023c11881a3088e08dc1ec89aa80df02e4229870900dd01ce02a818b02ae02e42ff808f0346111c40f958b0ee901be934884506ea0d942128141047101b6210818a809f0674540401b80c6062c02782b28017062c2f889630322062c26185f10ab6208c02694a9054a140ca50830900de0c0c005818100da130c2f8855b1046528418494a90a062704152803b0ae20f2432e89e303021f7c00d830d149201ca0c8c18b008a130c2f88963105e4e4414f821307960b64003418b8322492c0c581f9057e01520c8c19100a90666316859a832306440de413b858e015209bc5e1033d04c6098829c80fb1c043179255284e140c284862f0616018438084e5136a04ec2c286910eba4a7a026c04900fa07b41f28055009a04dc0de86fb2baa036c43d82d503f104de02a882f07fd013603e818900920114026822703da003c09b81bd12fa049c1e8413785c2066203ec049026e06ac1df807d105e0f9c1668200835704dc02280bb138104de024800f026e26a4185806109860f9c38381f30c5e27eca13882f00aa004c10082d506a257b4278848908fa0d0209bc04900aa26a4097c82f05b2080203ec4c3008a1a72024c1ab00fa04bc09b807d0092003c02a802b03120b6c0db820b1d3a07dc13382990e0e57740dc8256836f0624024800f00aa00ac16381b703734de40c3886110be14c4476959d17ce4cc20dbc045051d06ae024818f85b201520b8c7030e0e022a09bc2e1009104be41780fb83f207dc2db8206819f07dc022821280fb0124170818900920154007807d00c21224417856f0002033c16c8202819f154c01585c901f612ec3389109017242dc16c832b04260c8c11f817106ad023e16d829a809315bc000808f00920154007802b091218bc37c80cf24aa3f52067d42709fa541c85b84790686061c06783928093023c02480f98912003a024c055009203e44178203057e0a1a07cc56f000201142b789970176337407c86f92a0e18bca1381450f6e1a6207cc30b19ba13245ee8bbb132e1be402280610c5e27eca1395ed002613c4a004049841609ac4cb8049019f02e406740498416265c5dd800f00aa00ac2b782570c1202ec9bc804910ba07dc43a95072c8a0eb40c78e9c811f04dc0dc83df001e023c12281bd00aa00ac38380f9218206da07cc1bd017242dc1e583b3030e04bc960408f801e06dc02283cb037a06e41ef800f00aa130c07c81ff0bce00ac9bc885f11da22540c383f7116610c474f808f07664b0411f84fd26ea0ba2047c0450796003c02a802b26f2217c44a818703720f7c0de88b3024e1c1c2f388ed0ade035c28081ab027a15f4174880b011e0c8455441b789120f8a0c4c055105e0a8415f821c827f53440ce945b0aba034c98587bc825f13f423c411186d60dec15495cc821f05fc53b400f905e003a028c1df1ebd003e028800f0e1634da049c1a9027a04bc53b400f80a243b4007833e80a3003c02883ef13da1e8a028c10f00a227b409f405180a2024c0c487070009024e0878973012501460888051102d044684b810f80aa20bc16c832480a30b1c028405d81624422028c4af13da08b2007c0510312001402e924b064a50e40074101900250aa007c0510312003c002405180a2017492582d680bb043c02e8101128d043e080813f095e040eaea86c68203003c4f6822d057e0c1a065c1350aba4d9c1e28470811f02140db40278eee2282007d24f00a2009c0078997011e02ea007c0271776265c02280bb00b64b84007864712820c040138997008a02eca0286f9177617c4925837306a903060418a10804f) (ReplayFast.packedGroup 6 0x16c454087ff062e022a024c049000d013e0c385e1008a018c0158127090e4dec244813d009a217c50d8a77112a23b42fb84e314f6013c7d389531f81013e2f08501026e15f440581648087001c01b81870bc20114008801b2796007c0078513024e0244243937b0912101442e885f00f221d446a88ed0082044cb1c81af0786010c280840b0a9e15f445c8807006a0f52021cfa705723e62020c01b00220104003856717b2077c1b08166806f00dc00393cb001e1224008801b003e159c5ec81df0046059c0208043226d010600381df25c225043239524806f011448781a9006e048c020804d800e02a405892cc8083001c0208037024601140d4890f09a233549f6800f027a122450d91370b6e016c23e89290116145c8a785ed14ee138c2d88a7b15021b2c3f8914d043629fa020c0070082012601d877e8083003c2448045027a00dc0d4890f105e16dc1328007105e048c50d89290596437486f85ed0da629dc2718390806f001c02281a9121e310c9f6800f027a049c50d80b11f5620bc1658f8e803f001c2b380c103be13449ae85c502ea17dc20f94f88037001c00892c30036007c0ef8567018205d433f8c4517b22464020897b134a11aa019c929000d007e00381df09a2029400e96390036015c00989410066011400f81af0266271200fc00709a253f40ef80a5003e004c96180110ace20945ec83b514ba515c48c40338012001c2b38bd903be13442f89455271e4d7448f86bd0cfe53f418c812c80374b0c0088064802b0fa493e4011800e006c00a805700b601140198567001a00444ac8bec8067001c00484d103be02c4051801b002a015c0098567003a059c02d80c101fa04cc21d4027800e194c3a3803d0d55006e003800909a2159c0ef882517b2006c0b093a3002e034c07e91cc8037001c4d4801b1b960bd4ae4831d033a21ec0038009104e13442b381df104a2f641de805102ce005c417846d08d631443138027078d006e00384d10ace077c4128bd9003a004c02d80572c72059c00d8009000e134407e806b033a159c0ef8933178217142c3885508e21c9c016c62f0d05006e00480ea802b001c6e595c905f202c400040098106001e0049507000d0026003864900120f9c0978054801705b4043922b1325002602a805f0012001c8e780090316017c05c91e50091002602f830b0012002c0078049091207641f1400b8316017c2b780f48013062c02f856f01ea017c1858061001e01244178489054e00ca003c00b002a013400780070012062c0a9830b03b2073200ac009000e0d2409d81148013005402a80090016062c261882f24e6162410b82cb07bd005600d805503160024027800b0986165c00a882f0b6e52a42c484fd2752217c476933101f60b34045401580aa0024005818b098601142c482d30621002601b85c700aa062c005804d0dda003c00d80450b2e054c18581d92752217c44a806f23a206c40048aab09fa0052004c2b72752217c44a91d1080a0484476885d10ea01e40c6802d259603842be898f07ae0e0c39c8009018e019c0e38889115a09341a340158016011400d800f009a062c0a9830b03b201bc0308007249e00dc2fb8055027a1bb434d84c308d611a400b80150c6606d419987b30946255c03685b109f501be244823480db4ea442f88950b8e048415b91d1084e101428093c716962ab455485550f8d00de005818b12c6013200dc01b001e002c0c584c3105e49cc2c4832307660b341c5401b844a002c031804d075e001c46681eb2429002e003818b0016079c0f9801b026201542448341105e080416a8351006e0b641f3403789821be4175401b80aa001c005818b0036003c67583bf105e0b2c100401b800e002c03681cc8017002c9278037001e006c112806d8496062a00dc037001e12240c5801b04960f8a00dc037001e1224036801b0316092c15d8286803700dc280801b0316092c11e401b8316526402a80b9003501b601b800f0912062c125826a80bf038c17f83de806f062c675882f09c1002e0058055009249cc122882f00dd002e024800b006e49cc1d9403780aa01242e485530589002e2a9818b009252a463684fd006e0b441c38461096a013c0059210809f063402a40378b92154c0c580492952001c2b8874d0a2213d42798c6d00aa01ec01b8169031a05ec1a1839f116e058447a81b104c500de0c5805500f619c402494a909fa31b407f82c7050d006e2a9800f003600ac2e3805f278e0e4a005c8e7267e0a82003c00b000e00dc027818b12c617fc376924f105e092c03694a908d2003c07986270616018411494a9001e0154244833d046a080c0bf82d501920a6c09f835880db062c26285030a1215fc25486810cfe0fe4244800f19d62462027c0370316001c4b184c52af2002c1258015010a0794236846b02e618cca4f8587133a14dc0bc94bf12e900de003818b12c61314abc86ed249e002c1258389075e0eb41a183b907661454244800f19d652a41c5949f0d2a1b644fa401b8316131427381b309c9001e02a818b00361304003803700fa1fea01bc18b0016006c6368007027a00dc0078127098206240df89b500da07fc12283b30f8620bc0bf8195042e0ba416a80851d3e1abc027406d8016062c0df882f0e0e01b4037c2d903ed01b60c5801b0982002c003803718da)))) (q (q (ReplayFast.packedGroup 6 0x1de418580610dde0be464984d3009e02a45c78ab7027a050c1cd80d7167e2cdc16d87da805b200c3fc8077272e1dcc28f94030f661d24296401f800e013400082f9249e1a6c00e85cd0c1602a4007830b0dce177407387790dc2154c09389131146007c46d879109fe15cc478886326f61f6a00fc00701520c2c55c8b5d165a11d42018b2304d20bba00ec04d003a0004016801f10f6493c038401f800e013400e830b00c2000437982f91926134c027801f00b627a417e844105120c9a02ac6810d89007e003804d003a000437982f919260c2c0308249005a004402a801f09a6013c927869b0c0e1fb4054852311760a6413f8441125e1f5c499804307021d9c42392050f7614b429e872f06a604f406b80571656236c596405784d20a1444c889b1146487c177834b08122cd2016c057000e013400e800109a60be40168011061601843798c93009e250429184490786015400f924f0d36181c3f6814700b22d445938b5b021210343708913110e228c0e382ed0a2a0fec163879480b3001c054830b080a016459586e11226246c4438851020a10dc02f8a9480b3001c20280a9061600e402c82ef114e228c44588c1020a2ed455b805f8702050a02cc007080a02a4185835f04d210dc59088c108ea221c0828ab680af001c0168449078601340088055003a007c00086f305f21a6c30387ed06162c3c5828b03080600e637089131236228c42882ef06be0c4a016c00703ba0c2c0268061003a000437982f91926134c02791a92b71007e0aa85d90b921b5a00ec009000e013400e856100aa0c2c03080a9001e192409e802d003e1bfc08094270082161c141808918a205f443d877d0199007e003804d015200b402a801f003a1584008830b00c2003c24482c900a200e4224819d0f5258bc02b95091282078c3de862d076a0bc438680d1073a1c9202bc3b1000d014604680068073001c0a48052805b001c026856100aa0c2c03087bf01ba133440a85cf11bd008641782aa803f002400384d30ac212a433f8055009a0c2c03086f305f2324c0dd804f249e004400f8021027e0522010c007249e016c4a082fd038a052200fc007009a0c2c03086f305f2324c00387f7249e2124350812a803b0024003830b00c2007437982f91926134c0278561002225ac25487a112ae15744948522803b001c004856100aa0044185804d00c2007400f87bf01ba133402d84a90b22163c3d487970f42140c39686172a824cca00fc04d002201542b0801d10ee007c2ea86490041009e92894048043001c054800f024e014c09e810f004d007e003815b0f050076003801d0ac2004400f8021013600b428f92510e461c9c9b180092b6100b6003804d002201540cd819d10f6007ca028007015204f4007852301ba02fc09385d5155e145403483fa8043001c00f804d033a02a402a819b027a00742b0801106160184007805102ce005c21c802d01ba02fc01081270baa1d6c5578515090200f401c86ff0f4a2f440654051800e18b401081e312820bd4ac14021800e02a4007852301ba02fc09385d5150e2af42d18aae803f001c0ce80a900aa066c09e801d0ac200441b4837506f2015c0ed80d10236012400f92f30a39007e003830b00c2078cac18ae6803b001c02a8011009a02a400e819b027a008402884cd003e001c054813d00a2133402d89e504b24e64837830b00c20162028c0070152003c06e80bf024e17545104021800e0c2c03084d305f21bcc050801f19261104194401d800e0154008830b00c202a400e81db0042134c17c86f3274e511405088cb192601444ea8475074e2aca010c007003a07740ed80110616018401084cd20de4e6412c805988821c1401b4021800e01340ed8055002202a4007930b01ba02fc09385d51442050c1d481fc803b001c2b08011009a249c3de8163003a00849d38199017d0156003804d015a072c2298945001a065c300823680a3001c02c80972b81013e003836906ea076c52e4049800e076ca8b4043800e275452e4041800e58f416440398072001a01bc2772b1a23fa016d405000d007e003805703b6027a00dc045006e007c00d8023009d007e024813c8037007c022801b0ded007e0038045006e02ac00780230162007c0168e251c460aec9278e2e805b001c0228037003602ac0078023003e00b40588c47000e16dc49484891d4e38f474480411d5d00b600380ab001e24a41274023824e049470f401f800e007c02280ab027a003c058801b0352311c01b84d10b6e20bc24480230bc2024c2718a7b005a38e4712808b1d1210543f8805b08fa16c4540402d800e02ac007802d1c623b347238041839e0532016c6d31ce60ad474240239c9e393415a8e4a803f001c02280ab027a003c058801b0352311c01b8e571d1a049c2db8ebf1cfa0b7c5358e571d82097c21a8a70803700240038bd90036007c2b380c10046077c0b384d101fa0104309802c80830104003801b003e0044236846912b2004c9968dca806f001c022804300224f2c00780370912010466c40438086013e024800e8087011401b8043009a1ccc832404d93da001a021c007006e011448784b7008627b401580451eea4adc0a64043808a1cca01bc00709a2011401b85e1030e010c0d48049001e04f40938487009e29dc50d804d00b617dc271847d14f6) (q (ReplayFast.packedGroup 6 0x1bec00a924f00021ec43d2887b0c1a036400640118006493c02086fb00020c2c030859512fa000c9278001002257540d3400d801a125a005c01f000e002c06e401da496000a00ac0030df6493c3e080012baa036c43d8499057a0cb2001c04d003a0054022849900060b1c0164015809a00b400180e5000e0134001802d007a0254003804d000600b4010801505920c2c030803300560f34350821e8057001c02680030152003c015816d010e217c47680110bc2052c1a793748043001c016804d007a005400e801109b6146c2dc84b2803b0074026802d00060054120401d800e0074185804d00c2260c1b48a190002165c003800920de133430e940525c212a428f864107550076026801d0016008401682d90005002e00380a9001e000c015800a803b0134008801d0b4100b6016803100ba001a018c20f000500b600380a9001e013413a401d800600440a8400d8586000e00389ed001a21244bc800d003a000c43d401d800e0074128830b00c200b401b803107f6260c7d194d2806f4d640034031800e003400e8857109200b4008880d008a1b742ac80ad00fe0a64ad482dd0e0a1f6c01880f6805b001c006801d0dde014a00fc0070022061200ec0070152003c48380070012003400e80ad00a60be44a084cd003e00b432183d30d8100b6003801d015a00342dc8052803f001c00e80ad001a014c00f85b90db900961b492ec803f001c00e80ad001a014c17c89410b2e007c00382f9128200440f4864305ed007e003805b022e252200ec00700b61334006884900222034128830b00c25114493939904b2279442b805303a21674022844d0dba1564000801d003e00dc3ed401f800e19c402d84cd0f861b2c1a2401d800e011436e867100b613342e386010fb61f0c3658a02801b001c927800d000e047400380110616203400e80450dba15649278857015a0184266805b130607543fb844d0cee007caf187db0f860d14003830b003a01844c1844d249e0114266805b03aa007caf187db0dba1b2423780d8803f00243f5877b1fa1007600480070616018400e801f0fb6009408c855b0506504a012c01f0fb6493c00087f70dba1bfc00e88150022203412882e5052e0af443d81a50cae05ac064401f800e493c00e88150022203442b80250dba007c2ed84bb0f861b2458d88f912221fdc6729070804b001c927830b003a133412880610002156c2e7401f8fda1b7430680d8803b04740034011800e0c2c026806100221d840008007002202b44159547002e0094016801d0532266497c863502b9007600380390022027416e9547018a20ac185804d00c21d849b98045003a02a4007801f08c2011c02187db10ae21243fb8657052e1b7407b80811215010e0038039005a004404e82f52a8e03440e580ad04e60c2c026806111a653b443f837e8073001c0168011013a0bd47be862f2bd100b6003801126e6551c0688025002e065c04e882b009a072c05680a90df60c6c18f823302820e6c12d8015003f58141fd4015800e02a407c40118072005400886fb000e013406a4011800e00e400a804d003a02a400780110c1a02fc244802c802b001ca028007003e007402680110c1a005437d81e303b6147c92887170e46013c3da819d08010056003801108720074026860d099a007c02182f500a2013c00a851f0e2e1c8c9bf8007003e007402684cd008215841858061033a173c3da4015800e15840ed8049002a1ef2028c0070872158492881db00920c643de404f803a0134008860d0ed1010e0038011003a013430684cd0082007c1858061009e250428f925103ba46a4021864715ce0154028876880ab001c00f804d099a01042b0830b00c2173a028c7230e2e0074a0d87b480874b840034039800e007417c86ef0072016c3218941129228543604039800e0024185804d00c20be43778c9309a6013c00f924f0ac20074054800f0022010c02886c10c8a015402c8fdf00722754291860d00ae04f422288370a59016600380550dde0be400e801f0ac200440218051009a02a4007956f00af18343fc80f080ab001c37782f909a6007400f85610022010c02886c50d021b04927873f0cb21ed40ce8925064d014620392290071010e00386ef05f20074008801f009a324c30680070012134c2b0830b00c225aa01cd4fb000d007e0088007009a0034003801f003a0c2c03084d3249e0be43778c93009e0ab401c86c10c8a010c003801d061601844ea837f087a104ca80829280870134222816e8073001c185804d00c20be43778c9309a6013c927801d1a4a106401c91a9088a0e5c43d80710c6a097201cc0070ef60c2c03084d313be1f743228042805b001c02680dd003a0d7406c8050803f001c026801d0b9a182c18580610152000434d84d3249e0be43778c93009e007c9438055005a4e8401c402d800e00740268001249e0be4377801f00aa02a430585cd0616018464984d3009e4a1c016869b001e049c08f883b105217642ee87530f162cbc5af83fd04d209b45928659171900e655b8a95153e2a6401c8aba80ab001c26980df0ee6015201cc40307ae202c01c402d801e0e040948143153e0e0c54c401f800e0c2c026806100021bbc17c8c9309a6013c927801d0b9a182c054800f005a17740938057003e0e040a181ac80af001c026801d249e) (ReplayFast.packedGroup 5 0x3c0af892d0046093c00883c10306041a008c2091122224c244887300f200d47144009800e15c4417846d0026131c00580a5001a02bc01f813d08d2005c0048011285a00542c28ab2802b000c417810d12310046001875909360d8c012813526ce2462004c007098e005400b846d001a02bc01f84690c124e4400880070012005c00680af0c12131c2349391002a11b4009800b014a15c401f813d003a006c0d481591a3100760038609188e076c9288ab28037002400384c708d2005c00680af0c124e4400e9243002a1abc2b8846d007e04f4007802f01de29f42a38a76802f11b401f80170035007600481c2802f001c00184c7105e17c4228400b800e00240068015098e02640059579002e51540bb9234802f001c00484c7001655e4234800d003a005c01384e30afe57140164027800e000c00e800d08da02bc2b8803f027a11a4a4f84c7001655e400a953309dd005e00384c7001655e4234800d002a2834016830909c6005c1b38271093619a200bc0070012000c263800b2af211a42848503001a0264236803f002e20bc05780150ae2009c3968be501fa1ddc26c825f01d20c02013c00306d60aa4455401d8006005499680268017001c001846d007e11a4417800d015e00542b892df003a002c27186090056283413e9405004e20f41b482a90cd900ae00186670cc609c43b382a88017001c00e846d007e11a441780150ae2131c9c8800b00231d0c015400b800e000c96f800b280a283400886688017000c005402d8cce198c1d3849a801b001c263846909d21c0c2368013140a00540168007000627944b0800c805b001c001828d093500ae0048204802b00544b14027800e009c2344021905e000c48c401f800621d403c8fbb20ee00d489b401588d2000c00a8679037d005600380150bfa1bc406084f308da00fc148800312f6246200ac007002a007c271846d08d2004c01f8a050d6603042bf81450c120bec2b6401f88d2001c0048003002a15c4263801f0c12142441781110d2a0d8c1b782a92b8d007e5d18006803b11b401f801a802b005494785f100350056003800908da11a4921803f061238cc00d401186e62582006c66913ca1f12005d32d24a1000e00389ed000e0024001924f0002002c02084d10616018480894268017001c00584cd0152003c008800d02150046003801d01520334007400d8006493c08180008017001c00186fb001602b418580610152003c12c841729da494c24482c88017000c37d924f00020c2c03080410016128ca6a800d0d21002e0048007002a004425484cd00150046001924f008200041858061001a4d9c008400d8006))) (q (ReplayFast.packedGroup 3 0x4a00cc009000a07c4031801f000e006200ac2c7002900b62448012805712240024029809603e2001c0030271009e00180bc804b000c140401980060062003c0032782001a011d06f000d007e00180c2803b000c39d401b80061c7a00bc0030bc9005600184a68027000c1d04011814e001a006c00304a9002e26680068013000c004882f0c5e2462004c007001a02bc2b8800f098e20bc2368469002600a401f84fd001602940d880090b6e0f24abc942d0b8e50140088015002e049c04882090912431400f8892802f122483c847920ed005600a8017031a28da00bc0031eea0ae47b94015830e05fc10a40118006) (q (ReplayFast.packedGroup 2 0x12009c0030df2241c005c0030612002a001c62f29ce0024001887a801f18bc007846c800b001440a400f8076003a008c011001d002e011800a801b0024006800180320002006c009001a00740048013002e009400d8061005a002e005861d0b9d003600480150019006600480268027002400c802b0066) (ReplayFast.packedGroup 1 0x480010042003c00580030df21224006800505721282002c0130006493c37c80050022005400383fa802b004c00186f90052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35996 : (runProg 6 (evenMask 217) (s35996,get4 s35996 0) p35996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3899 := (m.poolC true [11] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h22 h36 h38 h44 h70 h85 h98 h102 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s35996 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3274,Z7334,(R u1 Z3 1)⟩,⟨Z790,Z4659,Z790,Z790⟩,⟨(R u27 Z1554 27),(R Z6092 u70 70),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2477,Z6882,Z2477,Z2477⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3445,Z7463,(R u37 (R u1 Z213 1) 37)⟩,⟨Z989,Z4920,Z989,Z989⟩,⟨(R (R Z1815 u97 97) u100 100),Z6318,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u101 Z2740 101),(R (R Z6968 u70 70) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z511,Z3778,(R Z7582 u85 85),Z511⟩,⟨(R Z1196 u85 85),Z5192,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2130 44),Z6618,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2901,Z7080,Z2901,Z2901⟩⟩,⟨⟨Z683,Z4090,Z7795,Z683⟩,⟨Z1394,Z5820,Z1394,Z1394⟩,⟨Z2361,Z6770,Z2361,Z2361⟩,⟨(R u121 Z3149 121),Z7200,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3294,Z7371,(R u65 Z28 65)⟩,⟨Z815,(R Z4744 u8 8),Z815,Z815⟩,⟨(R u91 Z1596 91),Z6136,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2564 u34 34) u52 52),(R Z6903 u70 70),(R (R Z2564 u34 34) u52 52),(R (R Z2564 u34 34) u52 52)⟩⟩,⟨⟨Z349,Z3524,(R Z7498 u85 85),Z349⟩,⟨Z1032,Z5008,Z1032,Z1032⟩,⟨(R u101 Z1897 101),Z6370,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2811,(R Z6990 u70 70),Z2811,Z2811⟩⟩,⟨⟨Z576,Z3854,(R Z7620 u85 85),Z576⟩,⟨Z1237,Z5399,Z1237,Z1237⟩,⟨(R Z2220 u108 108),Z6702,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2938 121),(R Z7101 u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z710,Z4174,Z7846,Z710⟩,⟨(R u91 Z1426 91),Z5871,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2398,Z6791,Z2398,Z2398⟩,⟨Z3196,(R Z7224 u85 85),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3312,Z7402,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u1 Z842 1),(R Z4819 u8 8),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1641,Z6210,Z1641,Z1641⟩,⟨(R u116 Z2623 116),(R Z6926 u70 70),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R Z403 u70 70),Z3614,Z7521,(R Z403 u70 70)⟩,⟨(R u22 Z1102 22),Z5052,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u101 Z1985 101),(R Z6438 u85 85),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2854,(R Z7026 u70 70),Z2854,Z2854⟩⟩,⟨⟨(R Z615 u108 108),Z3890,Z7661,(R Z615 u108 108)⟩,⟨Z1307,Z5637,Z1307,Z1307⟩,⟨(R u44 (R u36 Z2237 36) 44),(R Z6726 u70 70),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u121 Z2974 121),Z7143,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z739,Z4250,Z739,Z739⟩,⟨(R Z1499 u85 85),Z5994,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2432,(R Z6812 u85 85),Z2432,Z2432⟩,⟨Z3214,Z7264,Z3214,Z3214⟩⟩⟩,⟨⟨⟨Z139,Z3378,Z7425,Z139⟩,⟨Z933,(R Z4898 u8 8),Z933,Z933⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6260,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2691 116),(R (R Z6946 u70 70) u85 85),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z482,Z3696,Z7558,Z482⟩,⟨Z1158,Z5140,Z1158,Z1158⟩,⟨Z2047,Z6489,Z2047,Z2047⟩,⟨(R Z2884 u52 52),Z7050,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z666,(R Z4014 u8 8),Z7703,Z666⟩,⟨(R u27 Z1377 27),Z5737,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2311 101),Z6749,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u44 Z3064 44),(R Z7175 u85 85),(R u44 Z3064 44),(R u44 Z3064 44)⟩⟩,⟨⟨Z768,Z4526,Z768,Z768⟩,⟨(R u22 Z1518 22),(R Z6046 u70 70),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u44 Z2448 44),Z6850,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3257,(R Z7307 u85 85),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3278,Z7340,(R u1 Z9 1)⟩,⟨(R Z799 u8 8),Z4710,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1564 27),(R Z6096 u70 70),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2484 u108 108),(R (R Z6888 u70 70) u85 85),(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨Z300,Z3463,Z7474,Z300⟩,⟨Z1016,Z4933,Z1016,Z1016⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6330,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u22 Z2762 22),(R Z6973 u70 70),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u27 Z531 27),Z3818,(R Z7587 u85 85),(R u27 Z531 27)⟩,⟨(R Z1200 u85 85),Z5287,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u98 Z2160 98),Z6624,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2905,Z7084,Z2905,Z2905⟩⟩,⟨⟨Z687,Z4106,Z7806,Z687⟩,⟨(R u27 Z1398 27),Z5834,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2371,Z6776,Z2371,Z2371⟩,⟨Z3166,Z7204,Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z35,Z3298,Z7376,Z35⟩,⟨Z819,(R Z4759 u8 8),Z819,Z819⟩,⟨Z1616,Z6148,Z1616,Z1616⟩,⟨(R u98 Z2573 98),(R Z6908 u70 70),(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨Z385,Z3563,Z7503,Z385⟩,⟨Z1036,Z5025,Z1036,Z1036⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z6380,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨Z2827,(R Z7004 u70 70),Z2827,Z2827⟩⟩,⟨⟨(R u44 Z585 44),Z3861,(R Z7631 u85 85),(R u44 Z585 44)⟩,⟨(R Z1251 u86 86),Z5559,(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨(R u44 (R u36 Z2225 36) 44),Z6709,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u121 Z2943 121),Z7109,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z719 u70 70),Z4190,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u91 Z1430 91),(R Z5956 u70 70),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2406,Z6795,Z2406,Z2406⟩,⟨Z3200,Z7230,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3317,Z7408,(R u1 Z99 1)⟩,⟨Z883,(R Z4842 u8 8),Z883,Z883⟩,⟨Z1647,Z6224,Z1647,Z1647⟩,⟨Z2632,(R Z6931 u70 70),Z2632,Z2632⟩⟩,⟨⟨(R u1 Z411 1),Z3618,Z7536,(R u1 Z411 1)⟩,⟨(R u22 Z1106 22),Z5056,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u101 Z1995 101),Z6458,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2859,(R Z7034 u70 70),Z2859,Z2859⟩⟩,⟨⟨Z621,Z3903,Z7666,Z621⟩,⟨Z1330,Z5692,Z1330,Z1330⟩,⟨(R u44 (R u36 Z2241 36) 44),Z6731,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 Z2978 121),Z7149,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z751,Z4374,Z751,Z751⟩,⟨Z1504,Z6010,Z1504,Z1504⟩,⟨(R u44 Z2436 44),(R Z6817 u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3234,Z7270,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z175,Z3385,Z7431,Z175⟩,⟨(R u27 Z941 27),Z4904,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),Z6274,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z6951 u70 70),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨Z489,Z3743,Z7565,Z489⟩,⟨Z1167,Z5165,Z1167,Z1167⟩,⟨(R (R Z2060 u100 100) u102 102),Z6522,(R (R Z2060 u100 100) u102 102),(R (R Z2060 u100 100) u102 102)⟩,⟨Z2889,Z7056,Z2889,Z2889⟩⟩,⟨⟨Z671,(R Z4030 u8 8),Z7731,Z671⟩,⟨(R u91 Z1381 91),Z5750,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2320 101),Z6753,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3101 u108 108),Z7180,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z773,Z4546,Z773,Z773⟩,⟨Z1536,(R Z6054 u70 70),Z1536,Z1536⟩,⟨(R u44 Z2452 44),Z6855,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3262,Z7317,Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3282,Z7347,(R u1 Z18 1)⟩,⟨Z804,Z4718,Z804,Z804⟩,⟨(R u27 Z1572 27),Z6104,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2516 121),(R Z6893 u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z323 u8 8),Z3470,Z7482,(R Z323 u8 8)⟩,⟨(R u116 Z1022 116),Z4945,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u37 Z1880 37),Z6342,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2800 u102 102),(R Z6979 u70 70),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u91 Z548 91),Z3824,(R Z7602 u85 85),(R u91 Z548 91)⟩,⟨Z1206,Z5297,Z1206,Z1206⟩,⟨(R Z2166 u108 108),Z6664,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2930 121),Z7090,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z691,Z4118,Z7811,Z691⟩,⟨(R u27 Z1402 27),Z5848,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2379 u102 102),(R Z6780 u85 85),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3175,Z7212,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3302,Z7389,(R u1 Z40 1)⟩,⟨Z823,(R Z4765 u8 8),Z823,Z823⟩,⟨Z1622,Z6161,Z1622,Z1622⟩,⟨(R u116 Z2580 116),(R Z6915 u70 70),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨Z389,Z3572,Z7509,Z389⟩,⟨Z1057,Z5032,Z1057,Z1057⟩,⟨(R u37 Z1961 37),Z6393,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2832,(R Z7010 u70 70),Z2832,Z2832⟩⟩,⟨⟨Z596,Z3874,Z7641,Z596⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5583,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2229 44),(R Z6716 u70 70),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2947 57),Z7115,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z724,Z4207,Z724,Z724⟩,⟨Z1469,Z5966,Z1469,Z1469⟩,⟨Z2414,Z6801,Z2414,Z2414⟩,⟨Z3204,Z7237,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3339,(R Z7412 u85 85),(R u65 Z116 65)⟩,⟨Z898,(R Z4868 u8 8),Z898,Z898⟩,⟨Z1651,Z6230,Z1651,Z1651⟩,⟨(R u116 Z2675 116),(R Z6935 u70 70),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3661,Z7541,(R u65 Z443 65)⟩,⟨(R u22 Z1110 22),Z5066,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u101 Z1999 101),Z6463,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2867,Z7038,Z2867,Z2867⟩⟩,⟨⟨Z640,(R Z3978 u8 8),Z7677,Z640⟩,⟨Z1347,Z5725,Z1347,Z1347⟩,⟨Z2276,(R Z6735 u85 85),Z2276,Z2276⟩,⟨(R u121 Z2982 121),Z7161,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z755,Z4414,Z755,Z755⟩,⟨(R u22 Z1509 22),Z6021,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u44 Z2440 44),Z6823,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3240,Z7285,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3412,Z7441,(R Z190 u100 100)⟩,⟨(R u91 Z967 91),Z4910,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6286,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u37 Z2703 37),(R Z6957 u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z500,Z3749,(R Z7570 u85 85),Z500⟩,⟨Z1180,Z5175,Z1180,Z1180⟩,⟨(R u121 Z2093 121),Z6582,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2893,Z7067,Z2893,Z2893⟩⟩,⟨⟨Z675,(R Z4042 u8 8),Z7774,Z675⟩,⟨(R u91 Z1385 91),Z5793,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2341,Z6761,Z2341,Z2341⟩,⟨(R u57 Z3118 57),Z7188,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z777,Z4614,Z777,Z777⟩,⟨Z1545,(R Z6068 u70 70),Z1545,Z1545⟩,⟨Z2463,Z6861,Z2463,Z2463⟩,⟨Z3266,(R Z7323 u85 85),Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3288,Z7365,(R u65 Z22 65)⟩,⟨Z810,Z4730,Z810,Z810⟩,⟨(R u91 Z1586 91),(R Z6118 u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2529 121),(R Z6899 u70 70),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z334,Z3508,(R Z7492 u85 85),Z334⟩,⟨(R u116 Z1028 116),Z4984,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u37 Z1885 37),Z6356,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6984 u70 70),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u91 Z558 91),Z3830,(R Z7609 u85 85),(R u91 Z558 91)⟩,⟨Z1233,Z5383,Z1233,Z1233⟩,⟨Z2211,Z6678,Z2211,Z2211⟩,⟨(R u121 Z2934 121),(R Z7095 u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z703,Z4142,Z7835,Z703⟩,⟨(R u91 Z1422 91),Z5852,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2388,Z6785,Z2388,Z2388⟩,⟨Z3188,(R Z7218 u85 85),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3307,Z7397,(R u65 Z64 65)⟩,⟨Z828,(R Z4772 u8 8),Z828,Z828⟩,⟨Z1630,Z6174,Z1630,Z1630⟩,⟨(R u98 Z2586 98),(R Z6920 u70 70),(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨Z399,Z3589,Z7516,Z399⟩,⟨(R u22 Z1098 22),Z5039,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u37 Z1971 37),(R Z6420 u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2847,(R Z7015 u70 70),Z2847,Z2847⟩⟩,⟨⟨Z608,Z3882,Z7655,Z608⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5601,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2233 44),(R Z6720 u70 70),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2953 57),Z7122,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z732,Z4226,Z732,Z732⟩,⟨Z1483,(R Z5978 u85 85),Z1483,Z1483⟩,⟨Z2427,(R Z6806 u85 85),Z2427,Z2427⟩,⟨Z3208,Z7257,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3372,(R Z7418 u85 85),(R u65 Z126 65)⟩,⟨Z924,(R Z4885 u8 8),Z924,Z924⟩,⟨Z1655,(R Z6244 u85 85),Z1655,Z1655⟩,⟨(R u116 Z2682 116),(R Z6941 u70 70),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z471,Z3689,Z7552,Z471⟩,⟨(R u22 Z1114 22),Z5116,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u36 Z2028 36),Z6482,(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨Z2874,Z7042,Z2874,Z2874⟩⟩,⟨⟨Z648,(R Z3994 u8 8),Z7685,Z648⟩,⟨Z1356,Z5732,Z1356,Z1356⟩,⟨(R u37 Z2291 37),Z6742,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7166,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z760,Z4486,Z760,Z760⟩,⟨(R u22 Z1514 22),(R Z6034 u70 70),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2444,Z6828,Z2444,Z2444⟩,⟨Z3247,(R Z7294 u85 85),Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z194,Z3420,Z7456,Z194⟩,⟨(R u91 Z977 91),Z4915,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1811,Z6296,Z1811,Z1811⟩,⟨(R u101 Z2729 101),(R (R Z6962 u70 70) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z507,Z3755,(R Z7576 u85 85),Z507⟩,⟨Z1184,Z5188,Z1184,Z1184⟩,⟨(R u121 Z2106 121),Z6596,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u116 Z2897 116),Z7073,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z679,Z4054,Z7788,Z679⟩,⟨(R u91 Z1390 91),Z5812,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2353 u38 38),Z6765,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3138 121),Z7193,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z783,Z4642,Z783,Z783⟩,⟨(R Z1550 u86 86),(R Z6080 u70 70),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2470,Z6873,Z2470,Z2470⟩,⟨Z3270,(R Z7329 u85 85),Z3270,Z3270⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3275,Z7335,(R u1 Z4 1)⟩,⟨Z793,Z4662,Z793,Z793⟩,⟨(R u27 Z1558 27),(R Z6093 u70 70),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2481,(R Z6885 u70 70),Z2481,Z2481⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3446,Z7465,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1001,Z4928,Z1001,Z1001⟩,⟨(R Z1817 u97 97),Z6319,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2748 u85 85),(R (R Z6969 u70 70) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z512,Z3780,(R Z7583 u85 85),Z512⟩,⟨(R Z1197 u85 85),Z5228,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u98 Z2148 98),Z6620,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u116 Z2902 116),Z7081,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨Z684,Z4093,Z7796,Z684⟩,⟨(R u27 Z1395 27),Z5821,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2362,Z6771,Z2362,Z2362⟩,⟨(R u121 Z3150 121),Z7201,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3295,Z7372,(R u65 Z29 65)⟩,⟨Z816,(R Z4747 u8 8),Z816,Z816⟩,⟨(R u91 Z1597 91),Z6138,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2567 u34 34) u52 52),(R (R Z6904 u70 70) u85 85),(R (R Z2567 u34 34) u52 52),(R (R Z2567 u34 34) u52 52)⟩⟩,⟨⟨Z350,Z3536,(R Z7499 u85 85),Z350⟩,⟨(R u116 Z1033 116),Z5011,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1901 101),Z6371,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2815,(R Z6991 u70 70),Z2815,Z2815⟩⟩,⟨⟨(R u44 Z578 44),Z3858,(R Z7624 u85 85),(R u44 Z578 44)⟩,⟨Z1244,Z5400,Z1244,Z1244⟩,⟨(R Z2221 u108 108),Z6704,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2940 121),(R Z7104 u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z713,Z4178,Z7847,Z713⟩,⟨(R u91 Z1427 91),Z5872,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2401,Z6792,Z2401,Z2401⟩,⟨Z3197,(R Z7225 u85 85),Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z88,Z3314,Z7403,Z88⟩,⟨(R u65 Z859 65),(R Z4823 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1642,Z6212,Z1642,Z1642⟩,⟨(R u116 Z2626 116),(R Z6927 u70 70),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R Z405 u70 70),Z3615,Z7531,(R Z405 u70 70)⟩,⟨(R u22 Z1103 22),Z5053,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u101 Z1986 101),(R Z6441 u85 85),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2855,(R Z7028 u70 70),Z2855,Z2855⟩⟩,⟨⟨(R Z616 u108 108),Z3891,Z7662,(R Z616 u108 108)⟩,⟨Z1321,Z5647,Z1321,Z1321⟩,⟨(R u44 (R u36 Z2238 36) 44),(R Z6728 u70 70),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u121 Z2975 121),Z7144,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z745,Z4258,Z745,Z745⟩,⟨Z1500,Z5998,Z1500,Z1500⟩,⟨Z2433,(R Z6813 u85 85),Z2433,Z2433⟩,⟨Z3219,Z7266,Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z141,Z3380,Z7426,Z141⟩,⟨(R Z934 u86 86),(R Z4900 u8 8),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6262,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 (R Z2694 u100 100) 116),(R Z6947 u70 70),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨Z483,Z3697,Z7559,Z483⟩,⟨Z1160,Z5141,Z1160,Z1160⟩,⟨Z2057,Z6490,Z2057,Z2057⟩,⟨(R Z2885 u52 52),Z7051,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨Z668,(R Z4018 u8 8),Z7709,Z668⟩,⟨(R u91 Z1378 91),Z5747,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2313 101),Z6750,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3074 u52 52),Z7176,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z770,Z4538,Z770,Z770⟩,⟨Z1529,(R Z6048 u70 70),Z1529,Z1529⟩,⟨Z2449,Z6851,Z2449,Z2449⟩,⟨Z3258,Z7308,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3279,Z7341,(R u1 Z11 1)⟩,⟨(R Z801 u8 8),Z4711,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1565 27),(R Z6098 u70 70),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2485,(R Z6889 u70 70),Z2485,Z2485⟩⟩,⟨⟨Z320,Z3465,Z7476,Z320⟩,⟨Z1018,Z4934,Z1018,Z1018⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6338,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u22 Z2768 22),(R Z6974 u70 70),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u91 Z541 91),Z3820,(R Z7597 u85 85),(R u91 Z541 91)⟩,⟨Z1201,Z5288,Z1201,Z1201⟩,⟨(R u98 Z2161 98),Z6628,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2909,Z7086,Z2909,Z2909⟩⟩,⟨⟨Z688,Z4107,Z7807,Z688⟩,⟨(R u27 Z1399 27),Z5842,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2374,Z6777,Z2374,Z2374⟩,⟨Z3172,Z7206,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3299,Z7385,(R u1 Z36 1)⟩,⟨Z820,(R Z4760 u8 8),Z820,Z820⟩,⟨Z1618,Z6150,Z1618,Z1618⟩,⟨(R u98 Z2577 98),(R Z6909 u70 70),(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨Z386,Z3564,Z7504,Z386⟩,⟨(R u22 Z1044 22),Z5026,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1958,Z6382,Z1958,Z1958⟩,⟨Z2829,(R Z7006 u70 70),Z2829,Z2829⟩⟩,⟨⟨Z586,Z3866,Z7634,Z586⟩,⟨Z1252,Z5568,Z1252,Z1252⟩,⟨(R u44 Z2226 44),(R Z6713 u70 70),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2944 121),Z7110,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z721 u70 70),Z4198,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1446,Z5958,Z1446,Z1446⟩,⟨Z2407,Z6797,Z2407,Z2407⟩,⟨Z3201,Z7232,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3319,Z7409,(R u1 Z100 1)⟩,⟨(R u22 Z890 22),(R Z4852 u8 8),(R u22 Z890 22),(R u22 Z890 22)⟩,⟨Z1648,Z6225,Z1648,Z1648⟩,⟨Z2639,(R Z6932 u70 70),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z434 65),Z3619,Z7537,(R u65 Z434 65)⟩,⟨(R u22 Z1107 22),Z5061,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u101 Z1996 101),Z6460,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2861,(R Z7035 u70 70),Z2861,Z2861⟩⟩,⟨⟨Z628,Z3931,Z7673,Z628⟩,⟨Z1331,Z5721,Z1331,Z1331⟩,⟨(R u44 Z2242 44),Z6732,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2979 121),Z7150,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z752,Z4378,Z752,Z752⟩,⟨(R u22 Z1505 22),Z6012,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2437,Z6818,Z2437,Z2437⟩,⟨Z3236,Z7280,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z181,Z3386,Z7432,Z181⟩,⟨(R u27 Z945 27),Z4907,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),Z6276,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨(R u116 (R Z2698 u100 100) 116),(R Z6953 u70 70),(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩⟩,⟨⟨Z492,Z3745,Z7566,Z492⟩,⟨Z1168,Z5168,Z1168,Z1168⟩,⟨(R Z2061 u102 102),Z6525,(R Z2061 u102 102),(R Z2061 u102 102)⟩,⟨(R u116 Z2890 116),Z7059,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨Z672,(R Z4034 u8 8),Z7770,Z672⟩,⟨(R u91 Z1382 91),Z5751,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2322 101),Z6755,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3105,Z7182,Z3105,Z3105⟩⟩,⟨⟨Z774,Z4550,Z774,Z774⟩,⟨Z1538,(R Z6056 u70 70),Z1538,Z1538⟩,⟨(R u44 Z2453 44),Z6857,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3263,Z7318,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3283,Z7351,(R u65 Z19 65)⟩,⟨Z805,Z4719,Z805,Z805⟩,⟨(R u91 Z1580 91),Z6106,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2519 121),(R Z6895 u70 70),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R Z324 u8 8),Z3471,Z7486,(R Z324 u8 8)⟩,⟨(R u116 Z1025 116),Z4948,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u37 Z1881 37),Z6346,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6980 u70 70),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u91 Z554 91),Z3826,(R Z7603 u85 85),(R u91 Z554 91)⟩,⟨Z1210,Z5307,Z1210,Z1210⟩,⟨Z2170,Z6665,Z2170,Z2170⟩,⟨(R u121 Z2931 121),Z7092,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z698,Z4122,Z7815,Z698⟩,⟨(R u27 Z1403 27),Z5849,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2380 u102 102),Z6781,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3178,Z7213,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3303,Z7390,(R u1 Z41 1)⟩,⟨Z824,(R Z4766 u8 8),Z824,Z824⟩,⟨Z1625,Z6162,Z1625,Z1625⟩,⟨(R u116 (R u98 Z2581 98) 116),(R Z6917 u70 70),(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩⟩,⟨⟨Z396,Z3574,Z7510,Z396⟩,⟨Z1068,Z5033,Z1068,Z1068⟩,⟨(R u37 Z1962 37),Z6398,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2836,(R Z7011 u70 70),Z2836,Z2836⟩⟩,⟨⟨Z602,Z3875,Z7642,Z602⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5587,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2230 44),(R Z6717 u70 70),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2949 57),Z7116,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z726,Z4210,Z726,Z726⟩,⟨Z1470,Z5968,Z1470,Z1470⟩,⟨Z2415,Z6803,Z2415,Z2415⟩,⟨Z3205,Z7242,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3351,(R Z7414 u85 85),(R u65 Z117 65)⟩,⟨(R u22 Z901 22),(R Z4873 u8 8),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1652,Z6234,Z1652,Z1652⟩,⟨(R u116 Z2677 116),(R Z6937 u70 70),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3663,Z7543,(R u65 Z450 65)⟩,⟨(R u22 Z1111 22),Z5069,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u101 Z2000 101),Z6464,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2868,Z7039,Z2868,Z2868⟩⟩,⟨⟨Z642,(R Z3982 u8 8),Z7679,Z642⟩,⟨Z1348,Z5728,Z1348,Z1348⟩,⟨(R u37 Z2278 37),Z6736,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7162,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z757,Z4418,Z757,Z757⟩,⟨Z1510,Z6022,Z1510,Z1510⟩,⟨(R u44 Z2441 44),Z6824,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3241,Z7290,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3413,Z7442,(R Z191 u100 100)⟩,⟨(R u91 Z970 91),Z4912,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1765,Z6288,Z1765,Z1765⟩,⟨(R u37 Z2708 37),(R Z6958 u70 70),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z501,Z3750,(R Z7572 u85 85),Z501⟩,⟨Z1181,Z5176,Z1181,Z1181⟩,⟨(R u121 Z2096 121),Z6590,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2894,Z7068,Z2894,Z2894⟩⟩,⟨⟨Z676,(R Z4046 u8 8),Z7775,Z676⟩,⟨(R u91 Z1387 91),Z5795,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2350 u38 38),Z6762,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3132 121),(R Z7189 u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z778,Z4622,Z778,Z778⟩,⟨(R Z1547 u86 86),(R Z6070 u70 70),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2464,Z6869,Z2464,Z2464⟩,⟨Z3267,(R Z7324 u85 85),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3291,Z7367,(R u65 Z24 65)⟩,⟨Z811,(R Z4733 u8 8),Z811,Z811⟩,⟨(R u91 Z1590 91),Z6124,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2532 121),(R Z6900 u70 70),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z335,Z3509,(R Z7493 u85 85),Z335⟩,⟨Z1029,Z4985,Z1029,Z1029⟩,⟨(R (R u37 Z1888 37) u38 38),Z6358,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2806,(R Z6986 u70 70),Z2806,Z2806⟩⟩,⟨⟨Z560,Z3832,(R Z7610 u85 85),Z560⟩,⟨Z1234,Z5387,Z1234,Z1234⟩,⟨Z2214,Z6681,Z2214,Z2214⟩,⟨(R u121 Z2935 121),(R Z7096 u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z704,Z4146,Z7836,Z704⟩,⟨(R u91 Z1423 91),Z5857,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2389,Z6787,Z2389,Z2389⟩,⟨Z3192,(R Z7219 u85 85),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3308,(R Z7398 u85 85),(R u98 (R u65 Z65 65) 98)⟩,⟨Z829,(R Z4776 u8 8),Z829,Z829⟩,⟨Z1631,Z6178,Z1631,Z1631⟩,⟨(R u98 Z2587 98),(R Z6921 u70 70),(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨(R Z400 u70 70),Z3591,Z7517,(R Z400 u70 70)⟩,⟨(R u22 Z1099 22),Z5040,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u37 Z1972 37),(R Z6426 u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2850,(R Z7022 u70 70),Z2850,Z2850⟩⟩,⟨⟨Z612,Z3883,Z7657,Z612⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5606,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 (R u36 Z2234 36) 44),(R Z6722 u70 70),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u57 Z2955 57),Z7139,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z733,Z4238,Z733,Z733⟩,⟨(R Z1494 u85 85),Z5982,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2429,(R Z6807 u85 85),Z2429,Z2429⟩,⟨Z3209,Z7259,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3373,(R Z7420 u85 85),(R u65 Z127 65)⟩,⟨(R Z930 u86 86),(R Z4886 u8 8),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1656,Z6248,Z1656,Z1656⟩,⟨(R u116 Z2684 116),(R Z6943 u70 70),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z475,Z3690,Z7554,Z475⟩,⟨(R u22 Z1115 22),Z5120,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6484,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2875,Z7044,Z2875,Z2875⟩⟩,⟨⟨Z650,(R Z3998 u8 8),Z7686,Z650⟩,⟨Z1357,Z5734,Z1357,Z1357⟩,⟨(R u101 Z2304 101),Z6743,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7170,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z761,Z4506,Z761,Z761⟩,⟨(R u22 Z1515 22),(R Z6038 u70 70),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2445,Z6830,Z2445,Z2445⟩,⟨Z3251,Z7296,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3434,Z7458,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z979 91),Z4917,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6302,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u101 Z2732 101),(R (R Z6963 u70 70) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z508,Z3756,(R Z7577 u85 85),Z508⟩,⟨Z1193,Z5189,Z1193,Z1193⟩,⟨(R Z2112 u97 97),Z6606,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u116 Z2898 116),Z7074,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z680,Z4066,Z7789,Z680⟩,⟨(R u91 Z1391 91),Z5813,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2354 u38 38),(R Z6766 u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3142 121),Z7194,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z784,Z4654,Z784,Z784⟩,⟨(R Z1551 u86 86),(R Z6082 u70 70),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2471,Z6875,Z2471,Z2471⟩,⟨Z3271,(R Z7330 u85 85),Z3271,Z3271⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3276,Z7337,(R u1 Z5 1)⟩,⟨Z796,Z4666,Z796,Z796⟩,⟨(R u27 Z1559 27),(R Z6094 u70 70),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2482 u108 108),(R Z6886 u70 70),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3449,Z7466,(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1011 u52 52),Z4929,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6320,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2753,(R (R Z6970 u70 70) u85 85),Z2753,Z2753⟩⟩,⟨⟨(R u27 Z518 27),Z3811,(R Z7585 u85 85),(R u27 Z518 27)⟩,⟨(R Z1198 u85 85),Z5261,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2150,Z6621,Z2150,Z2150⟩,⟨(R u116 Z2903 116),(R Z7082 u85 85),(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨Z685,Z4094,Z7803,Z685⟩,⟨(R u27 Z1396 27),Z5822,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2367,Z6773,Z2367,Z2367⟩,⟨Z3155,(R Z7202 u85 85),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3296,Z7374,(R u65 Z31 65)⟩,⟨Z817,(R Z4750 u8 8),Z817,Z817⟩,⟨(R u91 Z1598 91),Z6140,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2568 116),(R Z6905 u70 70),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨Z352,Z3539,(R Z7500 u85 85),Z352⟩,⟨(R u116 Z1034 116),Z5021,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1902 101),Z6372,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2817,(R Z7001 u70 70),Z2817,Z2817⟩⟩,⟨⟨(R u44 Z580 44),Z3859,(R Z7626 u85 85),(R u44 Z580 44)⟩,⟨(R Z1248 u86 86),Z5401,(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨Z2222,Z6706,Z2222,Z2222⟩,⟨(R u121 Z2941 121),(R Z7105 u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z716,Z4182,Z7852,Z716⟩,⟨(R u91 Z1428 91),Z5946,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2403,(R Z6793 u85 85),Z2403,Z2403⟩,⟨Z3198,Z7227,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3315,Z7405,(R u1 Z89 1)⟩,⟨(R u65 Z866 65),(R Z4825 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1643,Z6214,Z1643,Z1643⟩,⟨(R u116 Z2627 116),(R Z6929 u70 70),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z406,Z3616,Z7533,Z406⟩,⟨(R u22 Z1104 22),Z5054,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u101 Z1987 101),Z6450,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2856,(R Z7029 u70 70),Z2856,Z2856⟩⟩,⟨⟨(R Z617 u108 108),(R Z3895 u8 8),Z7664,(R Z617 u108 108)⟩,⟨Z1324,Z5661,Z1324,Z1324⟩,⟨(R u44 Z2239 44),(R Z6729 u70 70),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2976 121),Z7146,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z749,Z4270,Z749,Z749⟩,⟨Z1501,Z6000,Z1501,Z1501⟩,⟨Z2434,(R Z6815 u85 85),Z2434,Z2434⟩,⟨Z3232,Z7267,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3382,Z7428,(R u36 Z161 36)⟩,⟨(R Z935 u86 86),(R Z4902 u8 8),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6264,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2695 116),(R Z6948 u70 70),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z484,Z3727,Z7560,Z484⟩,⟨Z1162,Z5144,Z1162,Z1162⟩,⟨(R (R Z2058 u100 100) u102 102),Z6491,(R (R Z2058 u100 100) u102 102),(R (R Z2058 u100 100) u102 102)⟩,⟨(R u116 Z2886 116),Z7052,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z669,(R Z4022 u8 8),Z7721,Z669⟩,⟨(R u91 Z1379 91),Z5748,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2316 101),(R Z6751 u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u116 Z3089 116),Z7177,(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨Z771,Z4539,Z771,Z771⟩,⟨Z1530,(R (R Z6050 u70 70) u85 85),Z1530,Z1530⟩,⟨Z2450,Z6853,Z2450,Z2450⟩,⟨Z3259,Z7312,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3280,Z7342,(R u1 Z15 1)⟩,⟨(R Z802 u8 8),Z4714,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1570 27),(R Z6100 u70 70),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2486 u108 108),(R Z6890 u70 70),(R Z2486 u108 108),(R Z2486 u108 108)⟩⟩,⟨⟨(R Z321 u8 8),Z3467,Z7477,(R Z321 u8 8)⟩,⟨(R u116 Z1019 116),Z4935,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 Z1878 37),Z6340,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2774 u38 38),(R Z6976 u70 70),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u91 Z544 91),Z3822,(R Z7599 u85 85),(R u91 Z544 91)⟩,⟨(R u22 Z1202 22),Z5291,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2162,Z6654,Z2162,Z2162⟩,⟨(R u57 Z2916 57),Z7087,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z689,Z4110,Z7809,Z689⟩,⟨(R u27 Z1400 27),Z5845,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2376 u102 102),Z6778,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3173,Z7207,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3300,Z7386,(R u1 Z37 1)⟩,⟨Z821,(R Z4761 u8 8),Z821,Z821⟩,⟨Z1620,Z6152,Z1620,Z1620⟩,⟨(R u116 Z2578 116),(R Z6911 u70 70),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z387,Z3566,Z7506,Z387⟩,⟨(R u22 Z1046 22),Z5028,(R u22 Z1046 22),(R u22 Z1046 22)⟩,⟨(R u37 Z1959 37),Z6390,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2830,(R Z7007 u70 70),Z2830,Z2830⟩⟩,⟨⟨Z592,Z3868,Z7637,Z592⟩,⟨(R Z1253 u86 86),Z5569,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u44 Z2227 44),(R Z6714 u70 70),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2945 121),Z7112,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z722 u70 70),Z4202,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1447,Z5960,Z1447,Z1447⟩,⟨Z2409,Z6798,Z2409,Z2409⟩,⟨Z3202,Z7235,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3326,Z7410,(R u1 Z101 1)⟩,⟨(R u22 Z894 22),(R Z4856 u8 8),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1649,Z6226,Z1649,Z1649⟩,⟨Z2646,(R (R Z6933 u70 70) u85 85),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z437 65),Z3620,Z7538,(R u65 Z437 65)⟩,⟨(R u22 Z1108 22),Z5062,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u101 Z1997 101),Z6461,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2862,(R Z7036 u70 70),Z2862,Z2862⟩⟩,⟨⟨Z634,(R Z3974 u8 8),Z7675,Z634⟩,⟨Z1344,Z5723,Z1344,Z1344⟩,⟨(R u44 (R u36 Z2243 36) 44),Z6733,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u121 Z2980 121),Z7151,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z753,Z4394,Z753,Z753⟩,⟨Z1507,Z6018,Z1507,Z1507⟩,⟨Z2438,Z6820,Z2438,Z2438⟩,⟨Z3237,Z7281,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z184,Z3388,Z7433,Z184⟩,⟨(R u27 Z954 27),Z4908,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),Z6282,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨(R u116 (R Z2699 u100 100) 116),(R Z6954 u70 70),(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩⟩,⟨⟨Z497,Z3746,(R Z7567 u85 85),Z497⟩,⟨Z1172,Z5171,Z1172,Z1172⟩,⟨(R (R Z2063 u100 100) u102 102),Z6572,(R (R Z2063 u100 100) u102 102),(R (R Z2063 u100 100) u102 102)⟩,⟨(R u116 Z2891 116),Z7060,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z673,(R Z4035 u8 8),Z7771,Z673⟩,⟨(R u91 Z1383 91),Z5752,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2325,Z6756,Z2325,Z2325⟩,⟨(R u57 Z3106 57),Z7185,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z775,Z4594,Z775,Z775⟩,⟨Z1539,(R Z6058 u70 70),Z1539,Z1539⟩,⟨(R u44 Z2454 44),Z6858,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3264,(R Z7320 u85 85),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3284,Z7362,(R u65 Z20 65)⟩,⟨Z807,Z4722,Z807,Z807⟩,⟨(R u91 Z1584 91),Z6110,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2523 121),(R Z6896 u70 70),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z326,Z3472,(R Z7489 u85 85),Z326⟩,⟨Z1026,Z4972,Z1026,Z1026⟩,⟨(R u37 Z1882 37),(R Z6350 u85 85),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6981 u70 70),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u91 Z555 91),Z3828,(R Z7606 u85 85),(R u91 Z555 91)⟩,⟨(R u22 Z1212 22),Z5309,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u44 Z2175 44),Z6666,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2932 121),Z7093,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z700,Z4134,Z7816,Z700⟩,⟨(R u27 Z1404 27),Z5850,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2381 u102 102),Z6782,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3180,(R Z7215 u85 85),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3305,Z7395,(R u1 Z43 1)⟩,⟨Z826,(R Z4767 u8 8),Z826,Z826⟩,⟨Z1626,Z6166,Z1626,Z1626⟩,⟨(R u116 (R u98 Z2583 98) 116),(R Z6918 u70 70),(R u116 (R u98 Z2583 98) 116),(R u116 (R u98 Z2583 98) 116)⟩⟩,⟨⟨Z397,Z3575,Z7511,Z397⟩,⟨(R u22 Z1096 22),Z5034,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u37 Z1969 37),(R Z6402 u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2837,(R Z7013 u70 70),Z2837,Z2837⟩⟩,⟨⟨Z603,Z3880,Z7652,Z603⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5591,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 (R u36 Z2231 36) 44),(R (R Z6718 u70 70) u85 85),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u57 Z2950 57),Z7117,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z728,Z4218,Z728,Z728⟩,⟨Z1476,Z5970,Z1476,Z1476⟩,⟨Z2418,Z6804,Z2418,Z2418⟩,⟨Z3206,Z7245,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3353,(R Z7415 u85 85),(R u65 Z118 65)⟩,⟨Z911,(R Z4876 u8 8),Z911,Z911⟩,⟨Z1653,Z6238,Z1653,Z1653⟩,⟨(R u116 Z2678 116),(R Z6938 u70 70),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z455,Z3666,Z7544,Z455⟩,⟨(R u22 Z1112 22),Z5070,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2009,Z6472,Z2009,Z2009⟩,⟨Z2869,(R Z7040 u85 85),Z2869,Z2869⟩⟩,⟨⟨Z643,(R Z3983 u8 8),Z7680,Z643⟩,⟨Z1350,Z5729,Z1350,Z1350⟩,⟨(R u37 Z2284 37),Z6737,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7164,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z758,Z4442,Z758,Z758⟩,⟨(R u22 Z1511 22),Z6026,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u44 Z2442 44),Z6826,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3245,Z7292,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3415,Z7453,(R Z192 u100 100)⟩,⟨(R u91 Z971 91),Z4913,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u36 Z1773 36),Z6292,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u37 Z2710 37),(R (R Z6959 u70 70) u85 85),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z504,Z3752,(R Z7573 u85 85),Z504⟩,⟨Z1182,Z5177,Z1182,Z1182⟩,⟨(R u121 Z2100 121),Z6592,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2895,(R Z7069 u85 85),Z2895,Z2895⟩⟩,⟨⟨Z677,Z4050,Z7784,Z677⟩,⟨(R u91 Z1388 91),Z5799,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2351 u38 38),Z6763,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3136 121),Z7190,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z780,Z4634,Z780,Z780⟩,⟨(R Z1548 u86 86),(R Z6072 u70 70),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2465,Z6871,Z2465,Z2465⟩,⟨Z3268,(R Z7326 u85 85),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3292,Z7368,(R u65 Z25 65)⟩,⟨Z812,(R Z4734 u8 8),Z812,Z812⟩,⟨(R u91 Z1591 91),Z6126,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2537 u97 97),(R Z6901 u70 70),(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨Z347,Z3512,(R Z7495 u85 85),Z347⟩,⟨(R u116 Z1030 116),Z4987,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1895 101),Z6366,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2808,(R Z6987 u70 70),Z2808,Z2808⟩⟩,⟨⟨Z565,Z3835,(R Z7611 u85 85),Z565⟩,⟨Z1235,Z5390,Z1235,Z1235⟩,⟨(R Z2217 u108 108),Z6682,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2936 121),(R Z7098 u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z707,Z4158,Z7840,Z707⟩,⟨(R u91 Z1424 91),Z5869,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2390,Z6788,Z2390,Z2390⟩,⟨Z3194,(R Z7221 u85 85),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3309,Z7399,(R u65 Z69 65)⟩,⟨Z830,(R Z4777 u8 8),Z830,Z830⟩,⟨Z1634,(R Z6182 u85 85),Z1634,Z1634⟩,⟨Z2594,(R Z6923 u70 70),Z2594,Z2594⟩⟩,⟨⟨(R Z401 u70 70),Z3596,Z7519,(R Z401 u70 70)⟩,⟨(R u22 Z1100 22),Z5041,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u37 Z1973 37),(R Z6428 u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2852,(R Z7024 u70 70),Z2852,Z2852⟩⟩,⟨⟨(R Z613 u108 108),Z3884,Z7658,(R Z613 u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5625,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2235 44),(R Z6723 u70 70),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2956 57),Z7140,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z735,Z4242,Z735,Z735⟩,⟨(R Z1495 u85 85),Z5984,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2430,(R Z6809 u85 85),Z2430,Z2430⟩,⟨Z3210,Z7262,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3375,(R Z7422 u85 85),(R u65 Z129 65)⟩,⟨(R Z931 u86 86),(R Z4887 u8 8),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1657,Z6252,Z1657,Z1657⟩,⟨(R u116 Z2686 116),(R Z6944 u70 70),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z480,Z3692,Z7555,Z480⟩,⟨Z1148,Z5127,Z1148,Z1148⟩,⟨Z2045,Z6485,Z2045,Z2045⟩,⟨Z2879,Z7045,Z2879,Z2879⟩⟩,⟨⟨Z656,(R Z4002 u8 8),Z7687,Z656⟩,⟨Z1358,Z5735,Z1358,Z1358⟩,⟨(R u101 Z2307 101),Z6745,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7171,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z764,Z4518,Z764,Z764⟩,⟨Z1516,(R Z6040 u70 70),Z1516,Z1516⟩,⟨(R u44 Z2446 44),Z6837,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3252,Z7298,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3441,Z7459,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z980 91),Z4918,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6314,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u101 Z2734 101),(R (R Z6965 u70 70) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z509,Z3757,(R Z7579 u85 85),Z509⟩,⟨Z1194,Z5190,Z1194,Z1194⟩,⟨Z2117,Z6610,Z2117,Z2117⟩,⟨Z2899,Z7077,Z2899,Z2899⟩⟩,⟨⟨Z681,Z4074,Z7790,Z681⟩,⟨(R u91 Z1392 91),Z5816,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2355 u38 38),Z6767,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3143 121),Z7196,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z787,Z4657,Z787,Z787⟩,⟨(R Z1552 u86 86),(R Z6084 u70 70),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2475,Z6876,Z2475,Z2475⟩,⟨Z3272,(R Z7331 u85 85),Z3272,Z3272⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3277,Z7338,(R u1 Z7 1)⟩,⟨(R Z798 u8 8),Z4670,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1560 27),(R Z6095 u70 70),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2483 u108 108),(R Z6887 u70 70),(R Z2483 u108 108),(R Z2483 u108 108)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3460,Z7467,(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1014 u52 52),Z4930,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u36 Z1825 36),Z6326,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2755,(R Z6971 u70 70),Z2755,Z2755⟩⟩,⟨⟨(R u27 Z522 27),Z3816,(R Z7586 u85 85),(R u27 Z522 27)⟩,⟨Z1199,Z5264,Z1199,Z1199⟩,⟨(R u98 Z2152 98),Z6622,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u116 Z2904 116),Z7083,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z686,Z4095,Z7805,Z686⟩,⟨(R u27 Z1397 27),Z5832,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2368,Z6774,Z2368,Z2368⟩,⟨Z3158,Z7203,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3297,Z7375,(R (R u65 Z34 65) u97 97)⟩,⟨Z818,(R Z4751 u8 8),Z818,Z818⟩,⟨Z1606,Z6146,Z1606,Z1606⟩,⟨(R u116 (R u98 Z2570 98) 116),(R Z6906 u70 70),(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩⟩,⟨⟨Z384,Z3542,Z7501,Z384⟩,⟨(R u116 Z1035 116),Z5022,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1903 101),Z6378,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2821,(R Z7003 u70 70),Z2821,Z2821⟩⟩,⟨⟨(R u44 Z583 44),Z3860,(R Z7630 u85 85),(R u44 Z583 44)⟩,⟨(R Z1249 u86 86),Z5535,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u44 Z2224 44),Z6708,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2942 121),Z7107,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z718 u70 70),Z4186,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u91 Z1429 91),(R Z5954 u70 70),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2404,Z6794,Z2404,Z2404⟩,⟨Z3199,Z7229,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3316,Z7406,(R u1 Z92 1)⟩,⟨(R Z878 u85 85),(R Z4831 u8 8),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1646,Z6222,Z1646,Z1646⟩,⟨(R u116 Z2630 116),(R Z6930 u70 70),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u1 Z408 1),Z3617,Z7534,(R u1 Z408 1)⟩,⟨(R u22 Z1105 22),Z5055,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u101 Z1988 101),Z6452,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2857,(R Z7030 u70 70),Z2857,Z2857⟩⟩,⟨⟨Z618,Z3899,Z7665,Z618⟩,⟨Z1329,Z5689,Z1329,Z1329⟩,⟨(R u44 (R u36 Z2240 36) 44),(R Z6730 u70 70),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 Z2977 121),Z7147,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z750,Z4286,Z750,Z750⟩,⟨(R u22 Z1502 22),Z6006,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2435,(R Z6816 u85 85),Z2435,Z2435⟩,⟨Z3233,Z7269,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3384,Z7429,(R Z162 u8 8)⟩,⟨Z936,(R Z4903 u8 8),Z936,Z936⟩,⟨(R u98 Z1758 98),Z6270,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z6950 u70 70),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨Z485,Z3742,Z7564,Z485⟩,⟨Z1164,Z5145,Z1164,Z1164⟩,⟨(R (R Z2059 u100 100) u102 102),Z6492,(R (R Z2059 u100 100) u102 102),(R (R Z2059 u100 100) u102 102)⟩,⟨Z2888,Z7054,Z2888,Z2888⟩⟩,⟨⟨Z670,(R Z4026 u8 8),Z7724,Z670⟩,⟨(R u91 Z1380 91),Z5749,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2317 101),Z6752,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u116 Z3096 116),Z7179,(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨Z772,Z4542,Z772,Z772⟩,⟨Z1533,(R (R Z6052 u70 70) u85 85),Z1533,Z1533⟩,⟨Z2451,Z6854,Z2451,Z2451⟩,⟨Z3260,Z7314,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3281,Z7344,(R u1 Z16 1)⟩,⟨(R Z803 u8 8),Z4715,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1571 27),Z6102,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2487 u108 108),(R Z6892 u70 70),(R Z2487 u108 108),(R Z2487 u108 108)⟩⟩,⟨⟨(R Z322 u8 8),Z3469,Z7478,(R Z322 u8 8)⟩,⟨Z1021,Z4936,Z1021,Z1021⟩,⟨(R u37 Z1879 37),Z6341,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2784,(R Z6977 u70 70),Z2784,Z2784⟩⟩,⟨⟨(R u91 Z546 91),Z3823,(R Z7600 u85 85),(R u91 Z546 91)⟩,⟨(R u22 Z1203 22),Z5294,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u98 Z2163 98),Z6662,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u57 Z2929 57),Z7089,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z690,Z4114,Z7810,Z690⟩,⟨(R u27 Z1401 27),Z5847,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2377 u102 102),Z6779,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3174,Z7209,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3301,Z7387,(R u1 Z38 1)⟩,⟨Z822,(R Z4764 u8 8),Z822,Z822⟩,⟨Z1621,Z6158,Z1621,Z1621⟩,⟨(R u116 (R u98 Z2579 98) 116),(R Z6914 u70 70),(R u116 (R u98 Z2579 98) 116),(R u116 (R u98 Z2579 98) 116)⟩⟩,⟨⟨Z388,Z3568,Z7507,Z388⟩,⟨(R u22 Z1051 22),Z5029,(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨(R u37 Z1960 37),Z6392,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2831,(R Z7008 u70 70),Z2831,Z2831⟩⟩,⟨⟨Z593,Z3873,Z7640,Z593⟩,⟨Z1254,Z5570,Z1254,Z1254⟩,⟨(R u44 (R u36 Z2228 36) 44),(R Z6715 u70 70),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨Z2946,Z7113,Z2946,Z2946⟩⟩,⟨⟨(R Z723 u70 70),Z4206,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1455,Z5962,Z1455,Z1455⟩,⟨Z2413,Z6800,Z2413,Z2413⟩,⟨Z3203,Z7236,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3327,(R Z7411 u85 85),(R u65 Z115 65)⟩,⟨(R u22 Z896 22),(R Z4858 u8 8),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1650,Z6228,Z1650,Z1650⟩,⟨(R u116 Z2674 116),(R Z6934 u70 70),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3642,Z7540,(R u65 Z441 65)⟩,⟨(R u22 Z1109 22),Z5064,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u101 Z1998 101),Z6462,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2863,Z7037,Z2863,Z2863⟩⟩,⟨⟨Z639,(R Z3975 u8 8),Z7676,Z639⟩,⟨Z1345,Z5724,Z1345,Z1345⟩,⟨(R u44 Z2246 44),Z6734,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2981 121),Z7160,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z754,Z4406,Z754,Z754⟩,⟨(R u22 Z1508 22),Z6020,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2439,Z6821,Z2439,Z2439⟩,⟨Z3239,Z7284,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3390,Z7438,(R Z189 u100 100)⟩,⟨(R u91 Z964 91),Z4909,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z6285,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨Z2700,(R Z6956 u70 70),Z2700,Z2700⟩⟩,⟨⟨Z498,Z3747,(R Z7569 u85 85),Z498⟩,⟨Z1173,Z5174,Z1173,Z1173⟩,⟨Z2086,Z6578,Z2086,Z2086⟩,⟨(R u116 Z2892 116),Z7065,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z674,(R Z4038 u8 8),Z7773,Z674⟩,⟨(R u91 Z1384 91),Z5789,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2329,Z6759,Z2329,Z2329⟩,⟨(R u57 Z3112 57),Z7186,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z776,Z4610,Z776,Z776⟩,⟨Z1542,(R Z6066 u70 70),Z1542,Z1542⟩,⟨Z2455,Z6860,Z2455,Z2455⟩,⟨Z3265,(R Z7321 u85 85),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3285,Z7364,(R u65 Z21 65)⟩,⟨Z808,Z4726,Z808,Z808⟩,⟨(R u91 Z1585 91),Z6114,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2525 121),(R Z6898 u70 70),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z331,Z3475,(R Z7490 u85 85),Z331⟩,⟨Z1027,Z4975,Z1027,Z1027⟩,⟨(R u37 Z1883 37),Z6354,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6983 u70 70),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u91 Z557 91),Z3829,(R Z7607 u85 85),(R u91 Z557 91)⟩,⟨(R u22 Z1216 22),Z5382,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2207,Z6670,Z2207,Z2207⟩,⟨(R u121 Z2933 121),Z7094,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z701,Z4138,Z7834,Z701⟩,⟨(R u91 Z1421 91),Z5851,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2382,Z6784,Z2382,Z2382⟩,⟨Z3187,(R Z7216 u85 85),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3306,Z7396,(R u65 Z63 65)⟩,⟨Z827,(R Z4770 u8 8),Z827,Z827⟩,⟨Z1628,Z6170,Z1628,Z1628⟩,⟨(R u98 Z2584 98),(R (R Z6919 u70 70) u85 85),(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨Z398,Z3577,Z7514,Z398⟩,⟨(R u22 Z1097 22),Z5038,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u37 Z1970 37),(R Z6418 u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2841,(R Z7014 u70 70),Z2841,Z2841⟩⟩,⟨⟨Z605,Z3881,Z7654,Z605⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5596,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 (R u36 Z2232 36) 44),(R Z6719 u70 70),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u57 Z2951 57),Z7119,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z729,Z4222,Z729,Z729⟩,⟨Z1477,Z5974,Z1477,Z1477⟩,⟨Z2421,Z6805,Z2421,Z2421⟩,⟨Z3207,Z7246,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3355,(R Z7417 u85 85),(R u65 Z125 65)⟩,⟨Z913,(R Z4882 u8 8),Z913,Z913⟩,⟨Z1654,(R Z6242 u85 85),Z1654,Z1654⟩,⟨(R u116 Z2680 116),(R Z6940 u70 70),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z459,Z3670,Z7545,Z459⟩,⟨(R u22 Z1113 22),Z5115,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2011,Z6476,Z2011,Z2011⟩,⟨Z2873,Z7041,Z2873,Z2873⟩⟩,⟨⟨Z645,(R Z3986 u8 8),Z7681,Z645⟩,⟨Z1355,Z5731,Z1355,Z1355⟩,⟨(R u37 Z2285 37),Z6740,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7165,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z759,Z4470,Z759,Z759⟩,⟨Z1513,(R Z6030 u70 70),Z1513,Z1513⟩,⟨Z2443,Z6827,Z2443,Z2443⟩,⟨Z3246,Z7293,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3417,Z7455,(R Z193 u100 100)⟩,⟨(R u91 Z973 91),Z4914,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1791,Z6294,Z1791,Z1791⟩,⟨(R u37 Z2716 37),(R (R Z6960 u70 70) u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z506,Z3754,(R Z7575 u85 85),Z506⟩,⟨Z1183,Z5187,Z1183,Z1183⟩,⟨(R u121 Z2102 121),Z6593,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u116 Z2896 116),Z7070,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z678,Z4051,Z7785,Z678⟩,⟨(R u91 Z1389 91),Z5811,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2352,Z6764,Z2352,Z2352⟩,⟨(R u121 Z3137 121),Z7191,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z781,Z4638,Z781,Z781⟩,⟨Z1549,(R Z6078 u70 70),Z1549,Z1549⟩,⟨Z2469,Z6872,Z2469,Z2469⟩,⟨Z3269,(R Z7327 u85 85),Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3293,Z7369,(R u65 Z26 65)⟩,⟨Z814,(R Z4737 u8 8),Z814,Z814⟩,⟨(R u91 Z1592 91),Z6134,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2541,(R Z6902 u70 70),Z2541,Z2541⟩⟩,⟨⟨Z348,Z3519,(R Z7496 u85 85),Z348⟩,⟨(R u116 Z1031 116),Z5005,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1896 101),Z6369,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2810,(R Z6989 u70 70),Z2810,Z2810⟩⟩,⟨⟨(R u44 Z574 44),Z3841,(R Z7618 u85 85),(R u44 Z574 44)⟩,⟨Z1236,Z5394,Z1236,Z1236⟩,⟨(R Z2219 u108 108),Z6701,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2937 121),(R Z7099 u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z709,Z4162,Z7841,Z709⟩,⟨(R u91 Z1425 91),Z5870,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2392,Z6790,Z2392,Z2392⟩,⟨Z3195,(R Z7222 u85 85),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3310,Z7400,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u1 Z836 1),(R Z4783 u8 8),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1640,Z6204,Z1640,Z1640⟩,⟨(R u116 Z2621 116),(R Z6924 u70 70),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R Z402 u70 70),Z3613,Z7520,(R Z402 u70 70)⟩,⟨(R u22 Z1101 22),Z5051,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u37 Z1974 37),(R Z6432 u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2853,(R Z7025 u70 70),Z2853,Z2853⟩⟩,⟨⟨(R Z614 u108 108),Z3886,Z7659,(R Z614 u108 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5634,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2236 44),(R Z6725 u70 70),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2973 121),Z7142,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z738,Z4246,Z738,Z738⟩,⟨(R Z1498 u85 85),Z5986,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2431,(R Z6810 u85 85),Z2431,Z2431⟩,⟨Z3211,Z7263,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3376,Z7423,(R u65 Z130 65)⟩,⟨(R Z932 u86 86),(R Z4888 u8 8),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1658,Z6258,Z1658,Z1658⟩,⟨(R u116 Z2688 116),(R Z6945 u70 70),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z481,Z3694,Z7556,Z481⟩,⟨Z1152,Z5131,Z1152,Z1152⟩,⟨Z2046,Z6488,Z2046,Z2046⟩,⟨(R Z2882 u52 52),Z7048,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨Z665,(R Z4006 u8 8),Z7702,Z665⟩,⟨(R u27 Z1364 27),Z5736,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2310 101),Z6748,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7173,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z765,Z4522,Z765,Z765⟩,⟨(R u22 Z1517 22),(R Z6042 u70 70),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u44 Z2447 44),Z6848,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3253,Z7301,Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3443,Z7462,(R u37 (R u1 Z212 1) 37)⟩,⟨Z985,Z4919,Z985,Z985⟩,⟨(R (R Z1814 u97 97) u100 100),Z6317,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u101 Z2738 101),(R (R Z6966 u70 70) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z510,Z3763,(R Z7580 u85 85),Z510⟩,⟨(R Z1195 u85 85),Z5191,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2129 44),Z6612,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2900,Z7079,Z2900,Z2900⟩⟩,⟨⟨Z682,Z4078,Z7794,Z682⟩,⟨(R u91 Z1393 91),Z5819,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2356,Z6768,Z2356,Z2356⟩,⟨(R u121 Z3144 121),Z7199,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z789,Z4658,Z789,Z789⟩,⟨Z1553,(R Z6090 u70 70),Z1553,Z1553⟩,⟨Z2476,Z6881,Z2476,Z2476⟩,⟨Z3273,Z7332,Z3273,Z3273⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35996 ok35996)
