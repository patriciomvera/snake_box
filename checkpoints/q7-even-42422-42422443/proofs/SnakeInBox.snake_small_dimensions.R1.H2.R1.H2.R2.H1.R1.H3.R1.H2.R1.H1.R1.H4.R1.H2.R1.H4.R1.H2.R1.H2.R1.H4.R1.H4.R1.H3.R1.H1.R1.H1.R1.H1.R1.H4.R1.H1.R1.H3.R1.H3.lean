import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s42861 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139104664527069) (lf 57349) (lf 57349)) (node (lf 95119098552483) (lf 15301959780) (lf 95119098552483) (lf 95119098552483)) (node (lf 11658900734477227950124) (lf 9297942731852075089960) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 123709958095008) (lf 15570878600) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 1155085) (lf 141304224686305) (lf 1155085) (lf 1155085)) (node (lf 90068884532267570048622602) (lf 1080971125033140276) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 106115557105825) (lf 8855392014166615818286) (lf 106115557105825) (lf 106115557105825)) (node (lf 1925227) (lf 1044931880103051278) (lf 1925227) (lf 1925227))) (node (node (lf 18143619768341) (lf 3326251) (lf 18143619768341) (lf 18143619768341)) (node (lf 1071961176664227982) (lf 1135043454868357240) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 2023560) (lf 14430134419) (lf 14430134419)) (node (lf 131407143362735) (lf 8781442900588476366880) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 52228882882575) (lf 3539303) (lf 52228882882575) (lf 52228882882575)) (node (lf 93696104730989123072213014) (lf 136352327729216) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070875) (lf 12013928496) (lf 14967070875) (lf 14967070875)) (node (lf 16980549845) (lf 8707854091473201627184) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1597575) (lf 141304358985967) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 954870333587488792) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16980123837) (lf 7896161319033439420456) (lf 16980123837) (lf 16980123837)) (node (lf 59930162520101) (lf 8707556834106585333772) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 783713206178758790) (lf 3326211) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 59926672416805) (lf 1008911878976176192) (lf 59926672416805) (lf 59926672416805)) (node (lf 827477) (lf 9150593965840568942644) (lf 827477) (lf 827477)) (node (lf 62129722662957) (lf 792714901499232276) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10404368998033136959498) (lf 3522871) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11216124835161333661736) (lf 98966650126366) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 134155184283796) (lf 9529876494) (lf 134155184283796) (lf 134155184283796)) (node (lf 141303419363561) (lf 1153011673150603300) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 122608365592731) (lf 3391859) (lf 122608365592731) (lf 122608365592731)) (node (lf 1515577) (lf 139654083887216) (lf 1515577) (lf 1515577)) (node (lf 15101305045) (lf 14764703795) (lf 15101305045) (lf 15101305045)) (node (lf 141303956283625) (lf 999920076843630684) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 10000343173) (lf 70927023841393) (lf 10000343173) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 1134993976845107230) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953575611) (lf 8264925065921484406828) (lf 12953575611) (lf 12953575611)) (node (lf 1099008066820260004) (lf 96766418878476) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 7748434236364146507923) (lf 3227925) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 130303739076749) (lf 1080980471888609364) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925325) (lf 9298113881832055013440) (lf 1925325) (lf 1925325)) (node (lf 132507057627309) (lf 6936696432321592819738) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12684845205) (lf 3227973) (lf 12684845205) (lf 12684845205)) (node (lf 1466419) (lf 136350717116456) (lf 1466419) (lf 1466419)) (node (lf 8120967255) (lf 10335739930) (lf 8120967255) (lf 8120967255)) (node (lf 1007667) (lf 846773490995822634) (lf 1007667) (lf 1007667))) (node (node (lf 1297089473536073758) (lf 3441021) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 12953526425) (lf 8855211858086892765208) (lf 12953526425) (lf 12953526425)) (node (lf 69825364353055) (lf 16577839214) (lf 69825364353055) (lf 69825364353055)) (node (lf 17114816747) (lf 140753461313646) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13356032135) (lf 70926621089857) (lf 13356032135) (lf 13356032135)) (node (lf 101716168319113) (lf 1116999921515298860) (lf 101716168319113) (lf 101716168319113)) (node (lf 70922862567473) (lf 7896161321232462676012) (lf 70922862567473) (lf 70922862567473)) (node (lf 132506789404901) (lf 5903651735997144842254) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14295670933) (lf 3293473) (lf 14295670933) (lf 14295670933)) (node (lf 34637770743823) (lf 1117015865977405536) (lf 34637770743823) (lf 34637770743823)) (node (lf 1695823) (lf 9150593984532266614870) (lf 1695823) (lf 1695823)) (node (lf 69826572574767) (lf 122056126218266) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 990879889287708812) (lf 3293533) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 103916265447589) (lf 131953073193006) (lf 103916265447589) (lf 103916265447589)) (node (lf 1794139) (lf 11006828580) (lf 1794139) (lf 1794139)) (node (lf 9224480056518695862450) (lf 15972810794) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2886000675) (lf 11543863340) (lf 2886000675) (lf 2886000675)) (node (lf 9224227824150620029082) (lf 9297915704756752678942) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 84671522488346) (lf 1843297) (lf 1843297)) (lf 114852675792889672658419772)))) (node (node (node (node (lf 286727) (lf 9445872513900345131228) (lf 286727) (lf 286727)) (node (lf 125905692565667) (lf 16107266160) (lf 125905692565667) (lf 125905692565667)) (node (lf 12953559227) (lf 8264952085320225423400) (lf 12953559227) (lf 12953559227)) (node (lf 6913040483) (lf 15838806124) (lf 6913040483) (lf 6913040483))) (node (node (lf 1206988890263601156) (lf 141303956250817) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 26941055131685) (lf 864793392365174842) (lf 26941055131685) (lf 26941055131685)) (node (lf 141300197695665) (lf 9372026949020989390894) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449960547) (lf 1153030365788504078) (lf 7449960547) (lf 7449960547))) (node (node (lf 88520954929301) (lf 3211569) (lf 88520954929301) (lf 88520954929301)) (node (lf 62125695688749) (lf 1144052853146370172) (lf 62125695688749) (lf 62125695688749)) (node (lf 696403) (lf 98415686270988) (lf 696403) (lf 696403)) (node (lf 9372026984762365821102) (lf 13288865824) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 88521357615247) (lf 3260781) (lf 88521357615247) (lf 88521357615247)) (node (lf 1515671) (lf 131955623329876) (lf 1515671) (lf 1515671)) (node (lf 1810525) (lf 1112519961656279088) (lf 1810525) (lf 1810525)) (node (lf 16443416757) (lf 120958896275516) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1335443) (lf 141304358887615) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 1026927927625547800) (lf 1368103) (lf 1368103)) (node (lf 16980091053) (lf 9371900844932887904296) (lf 16980091053) (lf 16980091053)) (node (lf 7852564517) (lf 87970325725196) (lf 7852564517) (lf 7852564517))) (node (node (lf 7600842271574514024582) (lf 3195149) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 33538124849165) (lf 1080971125838446656) (lf 33538124849165) (lf 33538124849165)) (node (lf 963883583311200390) (lf 7896071256936496496698) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429734148749317144620) (lf 96766955749396) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10671579283) (lf 3244349) (lf 10671579283) (lf 10671579283)) (node (lf 106114751783081) (lf 131951999451166) (lf 106114751783081) (lf 106114751783081)) (node (lf 118211661586583) (lf 990869989521514510) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507057856689) (lf 8117360116132747804708) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8191075032088930599054) (lf 3252619) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8120639541) (lf 6198817661073102192664) (lf 8120639541) (lf 8120639541)) (node (lf 14832804045) (lf 14898937907) (lf 14832804045) (lf 14832804045)) (node (lf 9445854497302812360888) (lf 129757136912476) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 11074183301) (lf 70927023808609) (lf 11074183301) (lf 11074183301)) (node (lf 10920724719606218145828) (lf 1008913530189774888) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12819325103) (lf 9297942734051098345516) (lf 12819325103) (lf 12819325103)) (node (lf 1612353544697692198) (lf 13288701964) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 10182981044251920580612) (lf 3162395) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1062946280693858444) (lf 1144030866671910996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1925327) (lf 9371954901322555981888) (lf 1925327) (lf 1925327)) (node (lf 139104127393965) (lf 90170288537626) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14832607387) (lf 3162443) (lf 14832607387) (lf 14832607387)) (node (lf 417811) (lf 105564659515436) (lf 417811) (lf 417811)) (node (lf 8120885273) (lf 1112485875721568288) (lf 8120885273) (lf 8120885273)) (node (lf 2007267) (lf 1062946276330831914) (lf 2007267) (lf 2007267))) (node (node (lf 12953329823) (lf 3383707) (lf 12953329823) (lf 12953329823)) (node (lf 16711622809) (lf 7084360455804573614104) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862871) (lf 127558113525811) (lf 140202833862871) (lf 140202833862871)) (lf 16846119099))) (node (node (node (lf 83572078723204) (lf 141304359002361) (lf 83572078723204) (lf 83572078723204)) (node (lf 128105521225897) (lf 1008913530592428078) (lf 128105521225897) (lf 128105521225897)) (node (lf 96718788228421268288241712) (lf 8855401020266358947884) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 132506789404841) (lf 720654008523685902) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5838675991) (lf 3309861) (lf 5838675991) (lf 5838675991)) (node (lf 97318524477583) (lf 1144037459983581280) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966972615) (lf 9372026976508780085344) (lf 14966972615) (lf 14966972615)) (node (lf 110620845065368920025317422) (lf 140747824168986) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 990895282853150860) (lf 3277151) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 103915996881045) (lf 105565196386356) (lf 103915996881045) (lf 103915996881045)) (node (lf 6241869851) (lf 98418102239274) (lf 6241869851) (lf 6241869851)) (node (lf 8121131093) (lf 103365904662576) (lf 8121131093) (lf 8121131093))) (node (node (lf 15235063971) (lf 12080734260) (lf 15235063971) (lf 15235063971)) (node (lf 35738222026805) (lf 9371783745845017919518) (lf 35738222026805) (lf 35738222026805)) (node (lf 8657838175) (lf 10738532384) (lf 8657838175) (lf 8657838175)) (lf 141304224768237)))) (node (node (node (node (lf 1106053) (lf 9335178535360133824700) (lf 1106053) (lf 1106053)) (node (lf 125905692598437) (lf 16912572540) (lf 125905692598437) (lf 125905692598437)) (node (lf 12685107373) (lf 8264979106917989695528) (lf 12685107373) (lf 12685107373)) (node (lf 15504023779) (lf 891790800940285964) (lf 15504023779) (lf 15504023779))) (node (node (lf 43432789794823) (lf 9482770506747171700928) (lf 43432789794823) (lf 43432789794823)) (node (lf 33538124898341) (lf 1008913531397734458) (lf 33538124898341) (lf 33538124898341)) (node (lf 9445602264933595545776) (lf 7822284277342989189172) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906726115) (lf 129751902421006) (lf 15906726115) (lf 15906726115))) (node (node (lf 101715631349909) (lf 3391797) (lf 101715631349909) (lf 101715631349909)) (node (lf 35737416605737) (lf 95667712540696) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241820693) (lf 12013633548) (lf 6241820693) (lf 6241820693)) (node (lf 70926084202605) (lf 15570567200) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 122606352326807) (lf 3211631) (lf 122606352326807) (lf 122606352326807)) (node (lf 1466519) (lf 139652339056726) (lf 1466519) (lf 1466519)) (node (lf 1567305453124927572) (lf 16577429564) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 974951) (lf 130854501072956) (lf 974951) (lf 974951)))) (node (node (node (lf 1089541) (lf 140203773386943) (lf 1089541) (lf 1089541)) (node (lf 11342766243) (lf 1135014318682636312) (lf 11342766243) (lf 11342766243)) (node (lf 4362592303) (lf 9150593959243499175976) (lf 4362592303) (lf 4362592303)) (node (lf 130307497681061) (lf 8707601870102859120652) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 5570207763) (lf 3326221) (lf 5570207763) (lf 5570207763)) (node (lf 103915728511141) (lf 1135014321366990912) (lf 103915728511141) (lf 103915728511141)) (node (lf 745551) (lf 9298023806540972556346) (lf 745551) (lf 745551)) (node (lf 139104127639781) (lf 120956211920916) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14698111123) (lf 3350935) (lf 14698111123) (lf 14698111123)) (node (lf 132504104607917) (lf 94569274638376) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108003719927611542) (lf 12013699092) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445818464107210014896) (lf 13288898596) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 8191210140077751713934) (lf 3449251) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 3825541145) (lf 7822176175558769311768) (lf 3825541145) (lf 3825541145)) (node (lf 1826911) (lf 1900723) (lf 1826911) (lf 1826911)) (node (lf 2056315) (lf 129757271130206) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9597689991) (lf 70927023611969) (lf 9597689991) (lf 9597689991)) (node (lf 92919941079177) (lf 878300894926897196) (lf 92919941079177) (lf 92919941079177)) (node (lf 17114325167) (lf 9297969755648862617644) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777063) (lf 120955675049996) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10182981059645284720644) (lf 3293467) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1433647) (lf 1117010368419266646) (lf 1433647) (lf 1433647)) (node (lf 1925339) (lf 9298276011418640646208) (lf 1925339) (lf 1925339)) (node (lf 9298240007368015970476) (lf 6936768489915630878746) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12684894349) (lf 3342667) (lf 12684894349) (lf 12684894349)) (node (lf 1466515) (lf 125355869110316) (lf 1466515) (lf 1466515)) (node (lf 991317) (lf 16577200160) (lf 991317) (lf 991317)) (node (lf 2023651) (lf 1622058) (lf 2023651) (lf 2023651))) (node (node (lf 123708011454623) (lf 3539327) (lf 123708011454623) (lf 123708011454623)) (node (lf 34638576050203) (lf 8265096191712208519192) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245099679) (lf 9396355084) (lf 122610245099679) (lf 122610245099679)) (lf 68727732019293))) (node (node (node (lf 92369178402948) (lf 141304358969569) (lf 92369178402948) (lf 92369178402948)) (node (lf 8560118009301034123428) (lf 1080971124630487086) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115691421857) (lf 9298167914032467279916) (lf 106115691421857) (lf 106115691421857)) (node (lf 136904835899561) (lf 87970459942926) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14429659287) (lf 3424553) (lf 14429659287) (lf 14429659287)) (node (lf 131403519221903) (lf 1117018065000661092) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966972559) (lf 9298276037806919712880) (lf 14966972559) (lf 14966972559)) (node (lf 132507192090855) (lf 792721498568998944) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 34636831121435) (lf 3309923) (lf 34636831121435) (lf 34636831121435)) (node (lf 9002857885867424759972) (lf 105565599039546) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107586587) (lf 1466410) (lf 6107586587) (lf 6107586587)) (node (lf 8389566517) (lf 1062958375522631728) (lf 8389566517) (lf 8389566517))) (node (node (lf 55528088969251) (lf 12886040640) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723570860085) (lf 9372080983420424912926) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321697) (lf 1153011673688178724) (lf 6510321697) (lf 6510321697)) (lf 139105067180221)))) (node (node (node (node (lf 1597573) (lf 115457138711704186634747998) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 878294296514854936) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559221) (lf 8265006128515753967656) (lf 12953559221) (lf 12953559221)) (node (lf 15772442787) (lf 8707529812508821061644) (lf 15772442787) (lf 15772442787))) (node (node (lf 9961593105863866925062) (lf 9482761497348356702400) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 59927477723179) (lf 1135014320964337722) (lf 59927477723179) (lf 59927477723179)) (node (lf 9445602263833815416992) (lf 8265096207105371308084) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1126030764565946594) (lf 84672327663636) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 828750302635278484) (lf 3359031) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11215908654132681343016) (lf 136349643374616) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 120960574963860) (lf 738668407637180430) (lf 120960574963860) (lf 120960574963860)) (node (lf 13577380161132323242032) (lf 792723697592254500) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 87421577519247) (lf 3342703) (lf 87421577519247) (lf 87421577519247)) (node (lf 1368215) (lf 139653010145376) (lf 1368215) (lf 1368215)) (node (lf 123709890978005) (lf 1622195) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023655) (lf 1900742) (lf 2023655) (lf 2023655)))) (node (node (node (lf 2483200005) (lf 9445881518900173848766) (lf 2483200005) (lf 2483200005)) (node (lf 15503515811) (lf 837756401438113822) (lf 15503515811) (lf 15503515811)) (node (lf 4228341791) (lf 6641611587432091074604) (lf 4228341791) (lf 4228341791)) (node (lf 134706081079461) (lf 9395585036) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 14161191059) (lf 3293455) (lf 14161191059) (lf 14161191059)) (node (lf 130304812916909) (lf 1008922874092453972) (lf 130304812916909) (lf 130304812916909)) (node (lf 1486246157188972554) (lf 9372026955618059157562) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 132507057823949) (lf 130851816718356) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10805797005) (lf 3522881) (lf 10805797005) (lf 10805797005)) (node (lf 1080961229026328744) (lf 105564391079976) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 712789) (lf 84665818234906) (lf 712789) (lf 712789)) (node (lf 1153054011597586608) (lf 15570599972) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 53330676293663) (lf 3219847) (lf 53330676293663) (lf 53330676293663)) (node (lf 12416622761) (lf 7084324427007554584600) (lf 12416622761) (lf 12416622761)) (node (lf 53332689936415) (lf 16577822828) (lf 53332689936415) (lf 53332689936415)) (node (lf 17114833147) (lf 15973810286) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 10134610055) (lf 70926889525345) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402121) (lf 1008900883859898412) (lf 128104447402121) (lf 128104447402121)) (node (lf 35738356162593) (lf 8265006130714777223212) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870068535266394310) (lf 130851279847436) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10268876933) (lf 3178785) (lf 10268876933) (lf 10268876933)) (node (lf 26941189316623) (lf 1035951072684589152) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906611405) (lf 8855446078252865290324) (lf 15906611405) (lf 15906611405)) (node (lf 69826572574827) (lf 13288816666) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14832279693) (lf 3178845) (lf 14832279693) (lf 14832279693)) (node (lf 64324987297813) (lf 139649520484396) (lf 64324987297813) (lf 64324987297813)) (node (lf 794649) (lf 806241101328810020) (lf 794649) (lf 794649)) (node (lf 2056371) (lf 14764703786) (lf 2056371) (lf 2056371))) (node (node (lf 123708011454617) (lf 10604339230) (lf 123708011454617) (lf 123708011454617)) (node (lf 138001528627387) (lf 8265105198911463276568) (lf 138001528627387) (lf 138001528627387)) (node (lf 9371954918371161194654) (lf 9530572814) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 68727329366109))) (node (node (node (lf 352267) (lf 141304358772929) (lf 352267) (lf 352267)) (node (lf 32438747504683) (lf 954870335466537012) (lf 32438747504683) (lf 32438747504683)) (node (lf 141300197744801) (lf 7822230230848925761582) (lf 141300197744801) (lf 141300197744801)) (node (lf 1080992019110461608) (lf 6936768483318561112078) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 14429708439) (lf 3195179) (lf 14429708439) (lf 14429708439)) (node (lf 1071961176731410598) (lf 1117024658312331376) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430150867) (lf 135805658841139) (lf 14430150867) (lf 14430150867)) (node (lf 132507192058031) (lf 6936768493214165762080) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 52229017165839) (lf 3359079) (lf 52229017165839) (lf 52229017165839)) (node (lf 466995) (lf 138550948364346) (lf 466995) (lf 466995)) (node (lf 16846135515) (lf 15569674282) (lf 16846135515) (lf 16846135515)) (node (lf 16712114405) (lf 15570698288) (lf 16712114405) (lf 16712114405))) (node (node (lf 55528894341157) (lf 14362435670) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723839311917) (lf 8264916056523206393896) (lf 68723839311917) (lf 68723839311917)) (node (lf 123710025212065) (lf 108864268730428) (lf 123710025212065) (lf 123710025212065)) (lf 141304224719037))))) (node (node (node (node (node (lf 155653) (lf 139104664527037) (lf 155653) (lf 155653)) (node (lf 99517145063587) (lf 15302418532) (lf 99517145063587) (lf 99517145063587)) (node (lf 11658900736126696718380) (lf 9371729708147047514152) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1153045214564941984) (lf 14765064284) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 147335430619140) (lf 141304224686273) (lf 147335430619140) (lf 147335430619140)) (node (lf 90068884532266470469812234) (lf 1116999922052169780) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 141300197728433) (lf 9150539919346505515054) (lf 141300197728433) (lf 141300197728433)) (node (lf 7449976939) (lf 103363622961166) (lf 7449976939) (lf 7449976939))) (node (node (lf 1677910037) (lf 3359023) (lf 1677910037) (lf 1677910037)) (node (lf 1450033) (lf 1135043458626453624) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 15570722952) (lf 14698569875) (lf 14698569875)) (node (lf 9372026984762366017742) (lf 891816091050278944) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 86441664369572614550765582) (lf 3178861) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515699) (lf 138551351017536) (lf 1515699) (lf 1515699)) (node (lf 14698569883) (lf 11812134960) (lf 14698569883) (lf 14698569883)) (node (lf 16980549813) (lf 8781641067768174051376) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1204363) (lf 141304358985951) (lf 1204363) (lf 1204363)) (node (lf 8412526037914533249156) (lf 963877532842246168) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12685058221) (lf 8265096200508301541416) (lf 12685058221) (lf 12685058221)) (node (lf 6778806309) (lf 6493974566855176880140) (lf 6778806309) (lf 6778806309))) (node (node (lf 927828394254614662) (lf 3547567) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 33538393350157) (lf 1008913531800387648) (lf 33538393350157) (lf 33538393350157)) (node (lf 178127595274244) (lf 9298167918430513791028) (lf 178127595274244) (lf 178127595274244)) (node (lf 68727060930605) (lf 108861583605780) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10404369013426501148682) (lf 3359035) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 97318524526761) (lf 105563719991326) (lf 97318524526761) (lf 97318524526761)) (node (lf 1761367) (lf 12013649934) (lf 1761367) (lf 1761367)) (node (lf 132507192074417) (lf 6936768495413189017636) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 122606218043535) (lf 3424627) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362543157) (lf 138555109113976) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218701) (lf 14765416540) (lf 139103322218701) (lf 139103322218701)) (node (lf 141303956283577) (lf 1153052359779156078) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 11074084997) (lf 70927023841377) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 1144001176099864606) (lf 1384489) (lf 1384489)) (node (lf 12953575599) (lf 8412499018511429255212) (lf 12953575599) (lf 12953575599)) (node (lf 1099008067021611172) (lf 8707655913298387664908) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 1220629) (lf 3277077) (lf 1220629) (lf 1220629)) (node (lf 130304812884109) (lf 1117009265149542484) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679499) (lf 8855446067257749012544) (lf 1679499) (lf 1679499)) (node (lf 139104127590605) (lf 891800697484607514) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14832328853) (lf 3260741) (lf 14832328853) (lf 14832328853)) (node (lf 434227) (lf 95669054717996) (lf 434227) (lf 434227)) (node (lf 6510272537) (lf 990876586591281178) (lf 6510272537) (lf 6510272537)) (node (lf 111830139851395718072385586) (lf 108863462703146) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10625756967207516225560) (lf 3473789) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 16711688377) (lf 9150359763266782461976) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 17180917811) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114816731) (lf 1153049062854885470) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 92919001325703) (lf 70926620958785) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160357) (lf 1135014320024813612) (lf 128105521160357) (lf 128105521160357)) (node (lf 70922862567457) (lf 8265096202707324796972) (lf 70922862567457) (lf 70922862567457)) (node (lf 136904835916005) (lf 6493947546356924235790) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7822230218758660702340) (lf 3326241) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 61027123585067) (lf 1135030260728823904) (lf 61027123585067) (lf 61027123585067)) (node (lf 7449862223) (lf 9150612004428334268512) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291535) (lf 15570518042) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 990895282853200020) (lf 3342685) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 103916265447573) (lf 136351119769646) (lf 103916265447573) (lf 103916265447573)) (node (lf 6376104027) (lf 16577232932) (lf 6376104027) (lf 6376104027)) (node (lf 2007157) (lf 17180917802) (lf 2007157) (lf 2007157))) (node (node (lf 6644129827) (lf 13087637548) (lf 6644129827) (lf 6644129827)) (node (lf 1126003273486450842) (lf 7084324430306089467934) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510338141) (lf 108861987029018) (lf 6510338141) (lf 6510338141)) (lf 114852675792889672658288700)))) (node (node (node (node (lf 286731) (lf 9445872513900345131196) (lf 286731) (lf 286731)) (node (lf 125906229436579) (lf 16107724912) (lf 125906229436579) (lf 125906229436579)) (node (lf 139101174472891) (lf 9150395800859894513704) (lf 139101174472891) (lf 139101174472891)) (node (lf 7181475939) (lf 15973023854) (lf 7181475939) (lf 7181475939))) (node (node (lf 918828891447050372) (lf 141303956119745) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33538393350187) (lf 878307492936286266) (lf 33538393350187) (lf 33538393350187)) (node (lf 141300197695649) (lf 7084387492795500675124) (lf 141300197695649) (lf 141300197695649)) (node (lf 8255299691) (lf 120955809267726) (lf 8255299691) (lf 8255299691))) (node (node (lf 84122774184073) (lf 3309873) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737416622121) (lf 1144052856904466556) (lf 35737416622121) (lf 35737416622121)) (node (lf 761941) (lf 135799081615372) (lf 761941) (lf 761941)) (node (lf 9372026984762097385646) (lf 1062958374448889888) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 105014166282395) (lf 3309933) (lf 105014166282395) (lf 105014166282395)) (node (lf 2023609) (lf 136353669906516) (lf 2023609) (lf 2023609)) (node (lf 68725987057755) (lf 12616958003) (lf 68725987057755) (lf 68725987057755)) (node (lf 9298276040562678857908) (lf 122058407919676) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1597587) (lf 141304358756543) (lf 1597587) (lf 1597587)) (node (lf 3154452519) (lf 1080971123154092056) (lf 3154452519) (lf 3154452519)) (node (lf 9298023808194401697964) (lf 8265105207707556298792) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13134604257418382426148) (lf 738667307521572876) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1204243) (lf 3244301) (lf 1204243) (lf 1204243)) (node (lf 59927477723173) (lf 1116998270033264704) (lf 59927477723173) (lf 59927477723173)) (node (lf 1035941177349128326) (lf 8265006138411358617658) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429788193594314407980) (lf 8117360107336654782484) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 12550660251) (lf 3277117) (lf 12550660251) (lf 12550660251)) (node (lf 132503030849705) (lf 136350046027806) (lf 132503030849705) (lf 132503030849705)) (node (lf 122609976533143) (lf 81367283351572) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419347121) (lf 8707655926492527198244) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 8191210140627843104918) (lf 3375481) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362543145) (lf 6641584554839210524696) (lf 4362543145) (lf 4362543145)) (node (lf 16980353237) (lf 14899634270) (lf 16980353237) (lf 16980353237)) (node (lf 1153058410315284664) (lf 130856648556636) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1105927) (lf 70927023808577) (lf 1105927) (lf 1105927)) (node (lf 1333096278779019300) (lf 1026927928699289640) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 12819325087) (lf 6862999537914772619308) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777123) (lf 999907978323410956) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 10182981059645284720658) (lf 3195163) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1062952877965025420) (lf 1008923977362178134) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1695883) (lf 9150666030031676768320) (lf 1695883) (lf 1695883)) (node (lf 9298240007368016167116) (lf 846761396367867930) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10805747853) (lf 3195211) (lf 10805747853) (lf 10805747853)) (node (lf 1482931) (lf 116559775957036) (lf 1482931) (lf 1482931)) (node (lf 794709) (lf 10737836064) (lf 794709) (lf 794709)) (node (lf 2007251) (lf 108864268107818) (lf 2007251) (lf 2007251))) (node (node (lf 15100813471) (lf 3408255) (lf 15100813471) (lf 15100813471)) (node (lf 9150449853405299277976) (lf 7084387477402337886232) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025162911) (lf 1071977664975962163) (lf 123710025162911) (lf 123710025162911)) (lf 9372081034554964132026))) (node (node (node (lf 92368171745412) (lf 141304359002337) (lf 92368171745412) (lf 92368171745412)) (node (lf 128104984289417) (lf 1026927929101942830) (lf 128104984289417) (lf 128104984289417)) (node (lf 96718788228421268288241696) (lf 9150548925446248644652) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136904835915945) (lf 6493974567954688507918) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10268893331) (lf 3326245) (lf 10268893331) (lf 10268893331)) (node (lf 131403519221927) (lf 1144037463741677664) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040714439) (lf 9298276029010826690656) (lf 16040714439) (lf 16040714439)) (node (lf 110621361578709332567638062) (lf 1153049058291482650) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1302559) (lf 3318163) (lf 1302559) (lf 1302559)) (node (lf 134702859460773) (lf 123157382692916) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376087635) (lf 103358119960618) (lf 6376087635) (lf 6376087635)) (node (lf 8121131061) (lf 8191201142220318539824) (lf 8121131061) (lf 8121131061))) (node (node (lf 15235080355) (lf 13087703092) (lf 15235080355) (lf 15235080355)) (node (lf 35738222026797) (lf 8265006123018195828766) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510338081) (lf 90169080627236) (lf 6510338081) (lf 6510338081)) (lf 141304224768221)))) (node (node (node (node (lf 1138821) (lf 9445872510601273245884) (lf 1138821) (lf 1138821)) (node (lf 125906229469349) (lf 16913031292) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100906021037) (lf 9150422822457658785832) (lf 139100906021037) (lf 139100906021037)) (node (lf 15369789603) (lf 78074720927756) (lf 15369789603) (lf 15369789603))) (node (node (lf 43433863667727) (lf 9482770506747171569856) (lf 43433863667727) (lf 43433863667727)) (node (lf 24741897609229) (lf 1026927929907249210) (lf 24741897609229) (lf 24741897609229)) (node (lf 9445602264933595545760) (lf 8265006135112823734324) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16846266603) (lf 130851414065166) (lf 16846266603) (lf 16846266603))) (node (node (lf 101715094446217) (lf 3424565) (lf 101715094446217) (lf 101715094446217)) (node (lf 62125695672361) (lf 98966247473176) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510330785941) (lf 9396215820) (lf 121510330785941) (lf 121510330785941)) (node (lf 62129856946225) (lf 129753110380576) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 105014166282383) (lf 3260783) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564839) (lf 131956428636256) (lf 1564839) (lf 1564839)) (node (lf 1567320846489067610) (lf 990895278289027123) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 974935) (lf 140750105870396) (lf 974935) (lf 974935)))) (node (node (node (lf 1409392645) (lf 9445881521099734106334) (lf 1409392645) (lf 1409392645)) (node (lf 11745435815) (lf 1144021517937393688) (lf 11745435815) (lf 11745435815)) (node (lf 4362592287) (lf 9298167911833444024360) (lf 4362592287) (lf 4362592287)) (node (lf 134706081112293) (lf 792710503452721164) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 5570256915) (lf 3162383) (lf 5570256915) (lf 5570256915)) (node (lf 97318390243469) (lf 1144019867797536832) (lf 97318390243469) (lf 97318390243469)) (node (lf 876623) (lf 9371810782835944980538) (lf 876623) (lf 876623)) (node (lf 130307900350637) (lf 122055723565076) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 14698373275) (lf 3375425) (lf 14698373275) (lf 14698373275)) (node (lf 132504104607913) (lf 95668786282536) (lf 132504104607913) (lf 132504104607913)) (node (lf 1108007568553853078) (lf 9933086740) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1085498367919587504) (lf 1071965573972082724) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1318945) (lf 3473785) (lf 1318945) (lf 1318945)) (node (lf 8120639529) (lf 6420241640352802766872) (lf 8120639529) (lf 8120639529)) (node (lf 53332690034719) (lf 1900663) (lf 53332690034719) (lf 53332690034719)) (node (lf 8523849851) (lf 130856782774366) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 10134560903) (lf 70926889590897) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402149) (lf 837764098019508268) (lf 128104447402149) (lf 128104447402149)) (node (lf 17114325151) (lf 7084387488397454164012) (lf 17114325151) (lf 17114325151)) (node (lf 128108608413863) (lf 122055186694156) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10268876947) (lf 3326235) (lf 10268876947) (lf 10268876947)) (node (lf 34637904994347) (lf 1135024766928781398) (lf 34637904994347) (lf 34637904994347)) (node (lf 1794187) (lf 9372062987713613070400) (lf 1794187) (lf 1794187)) (node (lf 9298226494919463764140) (lf 96767358402586) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14832377997) (lf 3277139) (lf 14832377997) (lf 14832377997)) (node (lf 1482805) (lf 131952938975276) (lf 1482805) (lf 1482805)) (node (lf 696345) (lf 990879885126164512) (lf 696345) (lf 696345)) (node (lf 2023603) (lf 120959567364138) (lf 2023603) (lf 2023603))) (node (node (lf 12953329817) (lf 3211649) (lf 12953329817) (lf 12953329817)) (node (lf 94905178124558541550665770) (lf 8855392002071987912728) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202699579551) (lf 693632417067646990) (lf 140202699579551) (lf 140202699579551)) (lf 70926889492573))) (node (node (node (lf 106507) (lf 141304358969537) (lf 106507) (lf 106507)) (node (lf 8560081976655523119240) (lf 837768496066019380) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 141300197744829) (lf 9371954890327439704108) (lf 141300197744829) (lf 141300197744829)) (node (lf 136905372803241) (lf 90169483231246) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10671546515) (lf 3457321) (lf 10671546515) (lf 10671546515)) (node (lf 131403384938639) (lf 1135032463510175844) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040714383) (lf 9372063014101892137072) (lf 16040714383) (lf 16040714383)) (node (lf 140203907735787) (lf 108862388912160) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 52229017165851) (lf 3391845) (lf 52229017165851) (lf 52229017165851)) (node (lf 9002857885867424759956) (lf 123157785346106) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8255135771) (lf 974890) (lf 8255135771) (lf 8255135771)) (node (lf 7852564533) (lf 1071965574777389104) (lf 7852564533) (lf 7852564533))) (node (node (lf 29140078370853) (lf 13087801408) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570860077) (lf 6420241649148895789096) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010313249) (lf 1114154) (lf 70925010313249) (lf 70925010313249)) (lf 139105067049149)))) (node (node (node (node (lf 1138823) (lf 115457138711704186634747966) (lf 1138823) (lf 1138823)) (node (lf 125906229436549) (lf 878296495538143256) (lf 125906229436549) (lf 125906229436549)) (node (lf 139101174472885) (lf 9150449844055423057960) (lf 139101174472885) (lf 139101174472885)) (node (lf 8634112179769926238370) (lf 891797398010150924) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 9961593105864873598986) (lf 3162371) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 59926403964941) (lf 1144021520219095098) (lf 59926403964941) (lf 59926403964941)) (node (lf 1630403) (lf 8855392017465150701620) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 8707556838504631844884) (lf 1941613) (lf 1941613))) (node (node (lf 828750302635262088) (lf 3408183) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 91882494649641645491191848) (lf 92369580261406) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1098999269653364884) (lf 78068748468238) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507192107241) (lf 846766893926006820) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 122606218076311) (lf 3441009) (lf 122606218076311) (lf 122606218076311)) (node (lf 2023591) (lf 131956697071716) (lf 2023591) (lf 2023591)) (node (lf 139103322218715) (lf 1622135) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023639) (lf 15839314028) (lf 2023639) (lf 2023639)))) (node (node (node (lf 172037) (lf 9408965512754617893054) (lf 172037) (lf 172037)) (node (lf 11745419399) (lf 1008913529518686238) (lf 11745419399) (lf 11745419399)) (node (lf 8523341883) (lf 6862972516317008347180) (lf 8523341883) (lf 8523341883)) (node (lf 1099008067021611234) (lf 1062926485121482764) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 10403111059) (lf 3326223) (lf 10403111059) (lf 10403111059)) (node (lf 130304007577741) (lf 1008922877850550356) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695949) (lf 9372080998813587701818) (lf 1695949) (lf 1695949)) (node (lf 132507057823917) (lf 140747421515796) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12684894363) (lf 3547567) (lf 12684894363) (lf 12684894363)) (node (lf 1080969475564880044) (lf 116559507521576) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8120885333) (lf 792718200235491354) (lf 8120885333) (lf 8120885333)) (node (lf 1007733) (lf 129753378816036) (lf 1007733) (lf 1007733))) (node (node (lf 53330676293657) (lf 3375485) (lf 53330676293657) (lf 53330676293657)) (node (lf 12416622745) (lf 7822194189957278826520) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701855) (lf 15972810803) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980599019) (lf 17181769856) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11208351879) (lf 70926889525313) (lf 11208351879) (lf 11208351879)) (node (lf 101716705222821) (lf 1008913530458210348) (lf 101716705222821) (lf 101716705222821)) (node (lf 70922862583857) (lf 8855301941074556616748) (lf 70922862583857) (lf 70922862583857)) (node (lf 9076870068535266394278) (lf 140746884644876) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12147957909) (lf 3211553) (lf 12147957909) (lf 12147957909)) (node (lf 34637904994319) (lf 1080987065200279648) (lf 34637904994319) (lf 34637904994319)) (node (lf 14832738445) (lf 9150593983432754987092) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574823) (lf 990900780008177690) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14832607381) (lf 3195229) (lf 14832607381) (lf 14832607381)) (node (lf 93091568025198314593337380) (lf 105564793733166) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120967193) (lf 846766893926080548) (lf 8120967193) (lf 8120967193)) (node (lf 1859795) (lf 14898937898) (lf 1859795) (lf 1859795))) (node (node (lf 1008911880453079192) (lf 13087522846) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 138001528610971) (lf 9150548914451132366872) (lf 138001528610971) (lf 138001528610971)) (node (lf 9371954918371161129118) (lf 990869992474640398) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 68727329366077))) (node (node (node (lf 1155211) (lf 141304224751857) (lf 1155211) (lf 1155211)) (node (lf 32438613270563) (lf 1008905281906409524) (lf 32438613270563) (lf 32438613270563)) (node (lf 106115557171377) (lf 7822284274044454305838) (lf 106115557171377) (lf 106115557171377)) (node (lf 1117020816129425576) (lf 891809492772454414) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14429642887) (lf 3244331) (lf 14429642887) (lf 14429642887)) (node (lf 1071953480082833550) (lf 1135039056821846128) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14698586323) (lf 1114163) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735759) (lf 96767761055776) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 17044242358287) (lf 3408231) (lf 17044242358287) (lf 17044242358287)) (node (lf 516147) (lf 116561118134336) (lf 516147) (lf 516147)) (node (lf 14832853147) (lf 129754385449002) (lf 14832853147) (lf 14832853147)) (node (lf 16712114389) (lf 129754184122416) (lf 16712114389) (lf 16712114389))) (node (node (lf 88253503491431971867082756) (lf 14362894422) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723570810925) (lf 9297933724652820332584) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345490593) (lf 12617580604) (lf 141302345490593) (lf 141302345490593)) (lf 141304224653533))))) (node (node (node (node (node (lf 286725) (lf 139104664395965) (lf 286725) (lf 286725)) (node (lf 125905424130211) (lf 15436636262) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557187765) (lf 6862999535715749363752) (lf 106115557187765) (lf 106115557187765)) (node (lf 140752589668512) (lf 14899282014) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 1206988890263601156) (lf 141304224555201) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 90068884532267569981440010) (lf 1135014320561684532) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 141300197728417) (lf 8855446057362144362542) (lf 141300197728417) (lf 141300197728417)) (node (lf 8255283307) (lf 13288718350) (lf 8255283307) (lf 8255283307))) (node (node (lf 31338296188949) (lf 3408175) (lf 31338296188949) (lf 31338296188949)) (node (lf 26941189365801) (lf 1144050654123114616) (lf 26941189365801) (lf 26941189365801)) (node (lf 8043744303020015894674) (lf 16577790088) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372026984762366017710) (lf 103364830920736) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 86441664369572064459407374) (lf 3195245) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564857) (lf 139650862661696) (lf 1564857) (lf 1564857)) (node (lf 16846119067) (lf 16577331248) (lf 16846119067) (lf 16846119067)) (node (lf 16443547861) (lf 13289095228) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1335435) (lf 141304358985919) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 1008889888743620632) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139100905971885) (lf 8486457129393218813992) (lf 139100905971885) (lf 139100905971885)) (node (lf 7852630117) (lf 6936696424625011425292) (lf 7852630117) (lf 7852630117))) (node (node (lf 927837190347636870) (lf 3383707) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 59927477755949) (lf 1026927930309902400) (lf 59927477755949) (lf 59927477755949)) (node (lf 127008023044231) (lf 9371954894725486215220) (lf 127008023044231) (lf 127008023044231)) (node (lf 68726792429613) (lf 9932455956) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10404369013426299748362) (lf 3522875) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 106114751783085) (lf 117658348077086) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976631495) (lf 9530433550) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303419363505) (lf 891809494248849444) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 122608365592719) (lf 3473779) (lf 122608365592719) (lf 122608365592719)) (node (lf 3825639465) (lf 139654620758136) (lf 3825639465) (lf 3825639465)) (node (lf 16980386013) (lf 14764925020) (lf 16980386013) (lf 16980386013)) (node (lf 141303956185273) (lf 122060555403356) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 10000375941) (lf 70927023841345) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 954870334661230632) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953575583) (lf 8855220876281263800364) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 891816089708101644) (lf 1892455) (lf 1892455))) (node (node (lf 46732801155093) (lf 3293461) (lf 46732801155093) (lf 46732801155093)) (node (lf 846773498580074636) (lf 1117009268907638868) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695939) (lf 9150593972437638709312) (lf 1695939) (lf 1695939)) (node (lf 139104127590573) (lf 87971265249306) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12684845197) (lf 3293509) (lf 12684845197) (lf 12684845197)) (node (lf 483379) (lf 98967589650476) (lf 483379) (lf 483379)) (node (lf 991319) (lf 1071941381091909658) (lf 991319) (lf 991319)) (node (lf 2023669) (lf 11811553322) (lf 2023669) (lf 2023669))) (node (node (lf 1297089473536073752) (lf 3539325) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 12416524441) (lf 9297933715856727310360) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424664121374) (lf 17181335680) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 17114816699))) (node (node (node (lf 92919001325701) (lf 70926084087873) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447385737) (lf 1144021519279570988) (lf 128104447385737) (lf 128104447385737)) (node (lf 70922862469153) (lf 8855392013067104190508) (lf 70922862469153) (lf 70922862469153)) (node (lf 128108608659625) (lf 84671925010446) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1237015) (lf 3359011) (lf 1237015) (lf 1237015)) (node (lf 61026049810447) (lf 1135030264486920288) (lf 61026049810447) (lf 61026049810447)) (node (lf 6375989263) (lf 9150666047623862812768) (lf 6375989263) (lf 6375989263)) (node (lf 69826438291503) (lf 129752707727386) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 990895282853200012) (lf 3162463) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 101716973625493) (lf 139649654702126) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241869907) (lf 990882084149420068) (lf 6241869907) (lf 6241869907)) (node (lf 8389599349) (lf 1062970465587003434) (lf 8389599349) (lf 8389599349))) (node (node (lf 87650737709102135901454371) (lf 11678081070) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1126004372998078618) (lf 8855211861385427648542) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010329693) (lf 10335879194) (lf 70925010329693) (lf 70925010329693)) (lf 114852675792889672121417788)))) (node (node (node (node (lf 286739) (lf 9445872513900345000124) (lf 286739) (lf 286739)) (node (lf 99517413531813) (lf 16644137080) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685107381) (lf 9297969753449839362088) (lf 12685107381) (lf 12685107381)) (node (lf 7181492323) (lf 17180983424) (lf 7181492323) (lf 7181492323))) (node (node (lf 1171471) (lf 141303419248833) (lf 1171471) (lf 1171471)) (node (lf 26941055131661) (lf 954870335869190202) (lf 26941055131661) (lf 26941055131661)) (node (lf 141300197630113) (lf 8264979113515059462196) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449960491) (lf 122055320911886) (lf 7449960491) (lf 7449960491))) (node (node (lf 88520954929289) (lf 3326257) (lf 88520954929289) (lf 88520954929289)) (node (lf 62125695688745) (lf 86871619387416) (lf 62125695688745) (lf 62125695688745)) (node (lf 6241820693) (lf 846775145632071692) (lf 6241820693) (lf 6241820693)) (node (lf 9372022478413690945710) (lf 120957017227296) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 122606352326811) (lf 3342701) (lf 122606352326811) (lf 122606352326811)) (node (lf 1564851) (lf 138552693194836) (lf 1564851) (lf 1564851)) (node (lf 68725987057749) (lf 12617932860) (lf 68725987057749) (lf 68725987057749)) (node (lf 991351) (lf 15570796604) (lf 991351) (lf 991351)))) (node (node (node (lf 1597603) (lf 140204578824415) (lf 1597603) (lf 1597603)) (node (lf 6912548903) (lf 1116976279800709144) (lf 6912548903) (lf 6912548903)) (node (lf 1564735) (lf 9150548923247225389096) (lf 1564735) (lf 1564735)) (node (lf 130307766132963) (lf 6493992581253686394892) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 1543675923) (lf 3260685) (lf 1543675923) (lf 1543675923)) (node (lf 59926403915789) (lf 1116999922857476160) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035945575395639430) (lf 8855301948771138011194) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788191944845590572) (lf 103364025614356) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14698143899) (lf 3309885) (lf 14698143899) (lf 14698143899)) (node (lf 132504104607919) (lf 138549069316126) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568553951430) (lf 792714901700608020) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303419314353) (lf 103365099356196) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 8191210140627843104910) (lf 3408249) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362543129) (lf 6862945483724127797272) (lf 4362543129) (lf 4362543129)) (node (lf 16980353229) (lf 16577708126) (lf 16980353229) (lf 16980353229)) (node (lf 1121531563521933496) (lf 140752253354076) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1543626759) (lf 70927023743073) (lf 1543626759) (lf 1543626759)) (node (lf 1333096279248805926) (lf 1080971124227833896) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 17114325179) (lf 7084360466799689891884) (lf 17114325179) (lf 17114325179)) (node (lf 128108608643271) (lf 1062958373106712588) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 83418980840614172431630340) (lf 3244315) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1062952877763625100) (lf 1026938375871692886) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1794243) (lf 9298239982621621616704) (lf 1794243) (lf 1794243)) (node (lf 9298240007368016167084) (lf 10335109146) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12684894357) (lf 3260747) (lf 12684894357) (lf 12684894357)) (node (lf 1532083) (lf 117659287601196) (lf 1532083) (lf 1532083)) (node (lf 8120967253) (lf 12013797408) (lf 8120967253) (lf 8120967253)) (node (lf 2007219) (lf 12616957994) (lf 2007219) (lf 2007219))) (node (node (lf 106113677910169) (lf 3441023) (lf 106113677910169) (lf 106113677910169)) (node (lf 1531963) (lf 7822284261949826400280) (lf 1531963) (lf 1531963)) (node (lf 140202833862815) (lf 130857453862963) (lf 140202833862815) (lf 140202833862815)) (lf 2072701))) (node (node (node (lf 756688309476966532) (lf 141304359002305) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128105521160329) (lf 1035935128356700206) (lf 128105521160329) (lf 128105521160329)) (node (lf 96718788228421268019740704) (lf 8855446056262632734764) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136905372803301) (lf 6936696425724523053070) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10671562903) (lf 3375401) (lf 10671562903) (lf 10671562903)) (node (lf 105015240155279) (lf 1035953271707844708) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893165199) (lf 9372063005305799114848) (lf 13893165199) (lf 13893165199)) (node (lf 110621361578709332299202606) (lf 6493992592248802672672) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 18144022454295) (lf 3342687) (lf 18144022454295) (lf 18144022454295)) (node (lf 134702322458773) (lf 131953475846196) (lf 134702322458773) (lf 134702322458773)) (node (lf 8255168603) (lf 103366105989162) (lf 8255168603) (lf 8255168603)) (node (lf 8389566565) (lf 8707709976285125509168) (lf 8389566565) (lf 8389566565))) (node (node (lf 1017911383462019235) (lf 12483387450) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 68723839311931) (lf 8855301933377975222302) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329633) (lf 108862658117668) (lf 70925010329633) (lf 70925010329633)) (lf 141304224768189)))) (node (node (node (node (lf 1204357) (lf 2089087) (lf 1204357) (lf 1204357)) (node (lf 125905424130181) (lf 17046790270) (lf 125905424130181) (lf 125905424130181)) (node (lf 16980091067) (lf 9297996775047603634216) (lf 16980091067) (lf 16980091067)) (node (lf 15772475619) (lf 81373255860236) (lf 15772475619) (lf 15772475619))) (node (node (lf 9961448981879698046982) (lf 9482770506746634698944) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 59926403964965) (lf 1080971125435793466) (lf 59926403964965) (lf 59926403964965)) (node (lf 9445602264933595480224) (lf 8855301945472603127860) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16040943843) (lf 140747018862606) (lf 16040943843) (lf 16040943843))) (node (node (lf 101715631349897) (lf 3473717) (lf 101715631349897) (lf 101715631349897)) (node (lf 62126769446957) (lf 116558433779736) (lf 62126769446957) (lf 62126769446957)) (node (lf 134705007206549) (lf 16577036300) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926084202545) (lf 130852622024736) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 122606352326799) (lf 3285391) (lf 122606352326799) (lf 122606352326799)) (node (lf 1564823) (lf 136354475212896) (lf 1564823) (lf 1564823)) (node (lf 1567320846287716436) (lf 1071960072789655603) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 2040055) (lf 14765572188) (lf 2040055) (lf 2040055)))) (node (node (node (lf 2483134469) (lf 9445881521099734106302) (lf 2483134469) (lf 2483134469)) (node (lf 15503532199) (lf 878296495940796446) (lf 15503532199) (lf 15503532199)) (node (lf 8523358271) (lf 9298275998224501112872) (lf 8523358271) (lf 8523358271)) (node (lf 130307766132901) (lf 846753699786473484) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10134659219) (lf 3211535) (lf 10134659219) (lf 10134659219)) (node (lf 130304007577765) (lf 1144021520621748288) (lf 130304007577765) (lf 130304007577765)) (node (lf 647179) (lf 9298167921729048674362) (lf 647179) (lf 647179)) (node (lf 139104127639725) (lf 15570468884) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 8043618172539877081226) (lf 3408193) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 864788446912544936) (lf 98967321215016) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9076798001593970114710) (lf 16577101844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153054011731837104) (lf 120957285662756) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 35736342749209) (lf 3539321) (lf 35736342749209) (lf 35736342749209)) (node (lf 8120639513) (lf 6641602569237720039448) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701911) (lf 2023656) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389615675) (lf 140752387571806) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11208302727) (lf 70926889590881) (lf 11208302727) (lf 11208302727)) (node (lf 97318121824393) (lf 878304193461829676) (lf 97318121824393) (lf 97318121824393)) (node (lf 9371810785588751483038) (lf 8855274919476792344620) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 131407143526599) (lf 15570403340) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 99516071190675) (lf 3440927) (lf 99516071190675) (lf 99516071190675)) (node (lf 26941189349391) (lf 1144031966183538774) (lf 26941189349391) (lf 26941189349391)) (node (lf 1925259) (lf 8265105231896812109908) (lf 1925259) (lf 1925259)) (node (lf 9298240007367613317292) (lf 8191147086930162090010) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14832607393) (lf 3342675) (lf 14832607393) (lf 14832607393)) (node (lf 33538661720085) (lf 136350985551916) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120868889) (lf 1112518861070893088) (lf 8120868889) (lf 8120868889)) (node (lf 2056419) (lf 129755660517418) (lf 2056419) (lf 2056419))) (node (node (lf 15100813465) (lf 10201686040) (lf 15100813465) (lf 15100813465)) (node (lf 94905178124558541550665754) (lf 9150539907251877609496) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918371161194702) (lf 78074452721678) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926889492541))) (node (node (node (lf 122891) (lf 141304358904033) (lf 122891) (lf 122891)) (node (lf 8560118009301034123400) (lf 878304193998700596) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115691323553) (lf 8855464070661142249516) (lf 106115691323553) (lf 106115691323553)) (node (lf 1117024664621465828) (lf 9529802766) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14429642899) (lf 3522857) (lf 14429642899) (lf 14429642899)) (node (lf 131404458745999) (lf 1144039662764933220) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071978770998018190) (lf 9372081028500401651824) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507192090799) (lf 10737762336) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 18144022421519) (lf 3457381) (lf 18144022421519) (lf 18144022421519)) (node (lf 9002839869819446395028) (lf 131953878499386) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967087323) (lf 2023466) (lf 14967087323) (lf 14967087323)) (node (lf 7852433461) (lf 120958090969136) (lf 7852433461) (lf 7852433461))) (node (node (lf 55528357437477) (lf 14228217940) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738221977645) (lf 6862963506918730334248) (lf 35738221977645) (lf 35738221977645)) (node (lf 8657838113) (lf 140746616209450) (lf 8657838113) (lf 8657838113)) (lf 141304224719085)))) (node (node (node (node (lf 1204359) (lf 115457138711704186634616894) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 878297595049787416) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559213) (lf 9298023796645367906344) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 84671790792716) (lf 1876069) (lf 1876069))) (node (node (lf 81605370723245044522893318) (lf 3227907) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 33538393350181) (lf 954870336271843392) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728707) (lf 9371900851529957670964) (lf 1728707) (lf 1728707)) (node (lf 68726792478821) (lf 87970862596116) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1269787) (lf 3424567) (lf 1269787) (lf 1269787)) (node (lf 11216124826914795126824) (lf 94568603549726) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 134154714497172) (lf 846754799298174990) (lf 134154714497172) (lf 134154714497172)) (node (lf 141303419363565) (lf 11006197796) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 105014032031887) (lf 3482023) (lf 105014032031887) (lf 105014032031887)) (node (lf 2023575) (lf 136355548954736) (lf 2023575) (lf 2023575)) (node (lf 14832853205) (lf 2023622) (lf 14832853205) (lf 14832853205)) (node (lf 2039929) (lf 15973531758) (lf 2039929) (lf 2039929)))) (node (node (node (lf 303109) (lf 2105473) (lf 303109) (lf 303109)) (node (lf 15503581351) (lf 1080971123556745246) (lf 15503581351) (lf 15503581351)) (node (lf 8523341871) (lf 7084333445201925619756) (lf 8523341871) (lf 8523341871)) (node (lf 1062977070778040484) (lf 1152998479011069964) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 14161207443) (lf 3178773) (lf 14161207443) (lf 14161207443)) (node (lf 103915460010125) (lf 1026937276360065108) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679555) (lf 8265096213702441074752) (lf 1679555) (lf 1679555)) (node (lf 139104396091597) (lf 8707854076080038838292) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14832378011) (lf 3178821) (lf 14832378011) (lf 14832378011)) (node (lf 1080969475564880040) (lf 123156577386536) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 5839167513) (lf 10335182874) (lf 5839167513) (lf 5839167513)) (node (lf 958515) (lf 130852890460196) (lf 958515) (lf 958515))) (node (node (lf 1297071879269629976) (lf 3391869) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 16711622837) (lf 7895981166252251250712) (lf 16711622837) (lf 16711622837)) (node (lf 69825364451359) (lf 15973376110) (lf 69825364451359) (lf 69825364451359)) (node (lf 16980599003) (lf 130857722298476) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13355835527) (lf 70926889394241) (lf 13355835527) (lf 13355835527)) (node (lf 97318121808009) (lf 1026927928967725100) (lf 97318121808009) (lf 97318121808009)) (node (lf 35738222010417) (lf 9298023798844391161900) (lf 35738222010417) (lf 35738222010417)) (node (lf 9076843046387410583718) (lf 81373390077966) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14295441557) (lf 3244321) (lf 14295441557) (lf 14295441557)) (node (lf 61026184060943) (lf 1080987068958376032) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906480269) (lf 9298167936022699835476) (lf 15906480269) (lf 15906480269)) (node (lf 62129856897071) (lf 1062958374046236698) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14832607373) (lf 3244381) (lf 14832607373) (lf 14832607373)) (node (lf 93091568025198314593337364) (lf 116559910174766) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 991257) (lf 11006271524) (lf 991257) (lf 991257)) (node (lf 1859763) (lf 1900586) (lf 1859763) (lf 1859763))) (node (node (lf 1335331) (lf 11275427880) (lf 1335331) (lf 1335331)) (node (lf 855787295844221082) (lf 8855446045267516456984) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918370892693662) (lf 999877191729397774) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 68726792364093))) (node (node (node (lf 1171595) (lf 141304224751841) (lf 1171595) (lf 1171595)) (node (lf 90067113590792198824411146) (lf 1008913530995081268) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 106115557171361) (lf 8855301942174068244526) (lf 106115557171361) (lf 106115557171361)) (node (lf 1117024664621465768) (lf 96766553096206) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 7895918115861830975622) (lf 3260715) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1071961176731410574) (lf 1135039060579942512) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14295916691) (lf 1466504) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735727) (lf 8191147090228696973344) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 34636696870927) (lf 3424615) (lf 34636696870927) (lf 34636696870927)) (node (lf 417831) (lf 123158187999296) (lf 417831) (lf 417831)) (node (lf 14967070931) (lf 846773490995847216) (lf 14967070931) (lf 14967070931)) (node (lf 16712114357) (lf 130853695766576) (lf 16712114357) (lf 16712114357))) (node (node (lf 88255274378863047984037892) (lf 15033524320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11658630518499585720364) (lf 9371720700947792756776) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 141302345474209) (lf 1622152) (lf 141302345474209) (lf 141302345474209)) (lf 141304224653501))))) (node (node (node (node (node (lf 155655) (lf 139104127525053) (lf 155655) (lf 155655)) (node (lf 99517413499043) (lf 16107044875) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557187757) (lf 7084360464600666636328) (lf 106115557187757) (lf 106115557187757)) (node (lf 140752589652128) (lf 1900680) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 147337511018506) (lf 141303956250849) (lf 147337511018506) (lf 147337511018506)) (node (lf 1417261) (lf 1144021519816441908) (lf 1417261) (lf 1417261)) (node (lf 106115288670369) (lf 9150593962542034059310) (lf 106115288670369) (lf 106115288670369)) (node (lf 7315742763) (lf 990900779202871310) (lf 7315742763) (lf 7315742763))) (node (node (lf 2214797333) (lf 3178801) (lf 2214797333) (lf 2214797333)) (node (lf 35737416622125) (lf 1144050657881211000) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 1112477078286237708) (lf 1744981) (lf 1744981)) (node (lf 8855513644349823500462) (lf 8191201133424225517600) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 88521357615255) (lf 3244397) (lf 88521357615255) (lf 88521357615255)) (node (lf 1515687) (lf 123159530176596) (lf 1515687) (lf 1515687)) (node (lf 9224371956933029675162) (lf 990888681219186736) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443547829) (lf 1062958376327938108) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597579) (lf 141304358887647) (lf 1597579) (lf 1597579)) (node (lf 8412526040113757855876) (lf 1008913529116033048) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 16980091061) (lf 9150539916047970631720) (lf 16980091061) (lf 16980091061)) (node (lf 7315693605) (lf 891800696545083404) (lf 7315693605) (lf 7315693605))) (node (node (lf 927837191354310794) (lf 3178765) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 59926672416781) (lf 1080969473014235200) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035945575865442498) (lf 9372026952319524274228) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788193594314408036) (lf 1062930883167993876) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 85232590957989897410068490) (lf 3178813) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 132503030849709) (lf 123155906297886) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976631447) (lf 16577052686) (lf 122609976631447) (lf 122609976631447)) (node (lf 141303419347177) (lf 96768029491236) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7010483411371519295630) (lf 3539315) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 3825639449) (lf 139654889193596) (lf 3825639449) (lf 3825639449)) (node (lf 139103053717709) (lf 16577691740) (lf 139103053717709) (lf 139103053717709)) (node (lf 1153058410315284712) (lf 15571058780) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 11074117765) (lf 70927023808625) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061861) (lf 1008898684836642856) (lf 31339370061861) (lf 31339370061861)) (node (lf 17114341567) (lf 9150368781461153497132) (lf 17114341567) (lf 17114341567)) (node (lf 13208400242012121219110) (lf 103363488743436) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 10182836929063844724740) (lf 3326229) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1062952877965025444) (lf 1135023667417153620) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1794255) (lf 9298167925027583557696) (lf 1794255) (lf 1794255)) (node (lf 130307497500845) (lf 8191075029336124031002) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14832328845) (lf 3342661) (lf 14832328845) (lf 14832328845)) (node (lf 417827) (lf 102266124582956) (lf 417827) (lf 417827)) (node (lf 712729) (lf 135800423792672) (lf 712729) (lf 712729)) (node (lf 2056437) (lf 990888681219162154) (lf 2056437) (lf 2056437))) (node (node (lf 10805829785) (lf 3359103) (lf 10805829785) (lf 10805829785)) (node (lf 16711622825) (lf 7822203197156533583896) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424395685918) (lf 17180917879) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 16846250171))) (node (node (node (lf 756688309476966532) (lf 116061638510497148122693696) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 101716705222793) (lf 954870335063883822) (lf 101716705222793) (lf 101716705222793)) (node (lf 96716463925156082222497824) (lf 9150539918246993887276) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 136905372803303) (lf 1044919785474965518) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2080579607) (lf 3227941) (lf 2080579607) (lf 2080579607)) (node (lf 91277957943850287122137102) (lf 1144037459110920203) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449731087) (lf 9298240000213807661152) (lf 7449731087) (lf 7449731087)) (node (lf 110621361578709332567834670) (lf 130852219371546) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 990895282450497676) (lf 3211615) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 134702591025317) (lf 102266661453876) (lf 134702591025317) (lf 134702591025317)) (node (lf 8255152219) (lf 96760446189610) (lf 8255152219) (lf 8255152219)) (node (lf 8121131109) (lf 140753058660394) (lf 8121131109) (lf 8121131109))) (node (node (lf 11208532131) (lf 13087653934) (lf 11208532131) (lf 11208532131)) (node (lf 1548349) (lf 9371720695450234617886) (lf 1548349) (lf 1548349)) (node (lf 53332690051105) (lf 108862389682208) (lf 53332690051105) (lf 53332690051105)) (lf 114852675792886373586534460)))) (node (node (node (node (lf 9518673074317735018500) (lf 9445872513899808129212) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 95119098552453) (lf 16644595832) (lf 95119098552453) (lf 95119098552453)) (node (lf 139100906021045) (lf 7084387486198430908456) (lf 139100906021045) (lf 139100906021045)) (node (lf 13060772241828668530722) (lf 1062970467466182748) (lf 13060772241828668530722) (lf 13060772241828668530722))) (node (node (lf 25840603750407) (lf 9482770506747171700960) (lf 25840603750407) (lf 25840603750407)) (node (lf 59926672416811) (lf 1008908580441292858) (lf 59926672416811) (lf 59926672416811)) (node (lf 7121298999747529801888) (lf 9297996781644673400884) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040960235) (lf 15570419726) (lf 16040960235) (lf 16040960235))) (node (node (lf 88520954912905) (lf 3375413) (lf 88520954912905) (lf 88520954912905)) (node (lf 62126769446959) (lf 94568200896536) (lf 62126769446959) (lf 62126769446959)) (node (lf 696341) (lf 9395658764) (lf 696341) (lf 696341)) (node (lf 1974385) (lf 122056528871456) (lf 1974385) (lf 1974385))) (node (node (lf 88521357582479) (lf 3162479) (lf 88521357582479) (lf 88521357582479)) (node (lf 1466535) (lf 123159664394326) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441861204) (lf 12617441340) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1040503) (lf 129754989428796) (lf 1040503) (lf 1040503)))) (node (node (node (lf 7158066364012550996100) (lf 140204578824383) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6912598055) (lf 1116999920173121560) (lf 6912598055) (lf 6912598055)) (node (lf 4362592315) (lf 8855446054063609479208) (lf 4362592315) (lf 4362592315)) (node (lf 128108474425509) (lf 90169349013516) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1812111379) (lf 3293453) (lf 1812111379) (lf 1812111379)) (node (lf 59927477723149) (lf 1135012668542779456) (lf 59927477723149) (lf 59927477723149)) (node (lf 8486466157489704943750) (lf 9150449853951027707962) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314358828) (lf 13288767508) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 12550627475) (lf 3326269) (lf 12550627475) (lf 12550627475)) (node (lf 106114751766697) (lf 139648580960286) (lf 106114751766697) (lf 106114751766697)) (node (lf 1108007568553951382) (lf 9932529684) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153054011731837160) (lf 8707709969688055742500) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 8191210140627843072142) (lf 3424633) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8120705081) (lf 7084306412609045069848) (lf 8120705081) (lf 8120705081)) (node (lf 9298167940976811344076) (lf 1900595) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1153058410315186360) (lf 15571075166) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 2617368583) (lf 70927023743041) (lf 2617368583) (lf 2617368583)) (node (lf 97318121824421) (lf 1135014319756378152) (lf 97318121824421) (lf 97318121824421)) (node (lf 12819226783) (lf 8264952087519248678956) (lf 12819226783) (lf 12819226783)) (node (lf 131407277777095) (lf 1153030365654286348) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10182981059645083369476) (lf 3277083) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8707709976289488437388) (lf 1080981571400237142) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1925315) (lf 9372026958916594040896) (lf 1925315) (lf 1925315)) (node (lf 8855504637150434525356) (lf 1062934181702877210) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14832378005) (lf 3293515) (lf 14832378005) (lf 14832378005)) (node (lf 1466531) (lf 123156845821996) (lf 1466531) (lf 1466531)) (node (lf 6510256153) (lf 10738393120) (lf 6510256153) (lf 6510256153)) (node (lf 2056439) (lf 1062952873400696874) (lf 2056439) (lf 2056439))) (node (node (lf 123705863954585) (lf 3506559) (lf 123705863954585) (lf 123705863954585)) (node (lf 33539064422427) (lf 7896161310237346398232) (lf 33539064422427) (lf 33539064422427)) (node (lf 140202699612375) (lf 135805659840622) (lf 140202699612375) (lf 140202699612375)) (lf 70926889607277))) (node (node (node (lf 92369178402950) (lf 141304358969585) (lf 92369178402950) (lf 92369178402950)) (node (lf 6789194545579406164104) (lf 1080959577409585198) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115691421873) (lf 9150593961442522431532) (lf 106115691421873) (lf 106115691421873)) (node (lf 132506789388457) (lf 891800696679301134) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10268893319) (lf 3408169) (lf 10268893319) (lf 10268893319)) (node (lf 131404458762415) (lf 1080989267981631588) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040845519) (lf 9372081019704308629600) (lf 16040845519) (lf 16040845519)) (node (lf 110621361574202983892762670) (lf 90170691190816) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 18144022454287) (lf 3514795) (lf 18144022454287) (lf 18144022454287)) (node (lf 6936804533563976614036) (lf 138550545711156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6376087579) (lf 417834) (lf 6376087579) (lf 6376087579)) (node (lf 8389566549) (lf 13288996912) (lf 8389566549) (lf 8389566549))) (node (node (lf 1351717) (lf 13087752250) (lf 1351717) (lf 1351717)) (node (lf 33539064504365) (lf 9371954882630858309662) (lf 33539064504365) (lf 33539064504365)) (node (lf 8657838173) (lf 11006967844) (lf 8657838173) (lf 8657838173)) (lf 139105067180253)))) (node (node (node (node (lf 1335429) (lf 70927023726687) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 17047249022) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557138605) (lf 7822284270745919422504) (lf 106115557138605) (lf 106115557138605)) (node (lf 15504007331) (lf 8117234002149041668108) (lf 15504007331) (lf 15504007331))) (node (node (lf 9961593097067773902854) (lf 9482770504547611443392) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 33538124898317) (lf 1135009370007896122) (lf 33538124898317) (lf 33538124898317)) (node (lf 9445602264933327044768) (lf 9298023803242437673012) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16846282987) (lf 1071984264193359886) (lf 16846282987) (lf 16846282987))) (node (node (lf 720660063086346376) (lf 3522869) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 62126769446953) (lf 123155503644696) (lf 62126769446953) (lf 62126769446953)) (node (lf 134155184283858) (lf 1062947927746248716) (lf 134155184283858) (lf 134155184283858)) (node (lf 70926084186161) (lf 140748226822176) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 122608365609119) (lf 3309935) (lf 122608365609119) (lf 122608365609119)) (node (lf 2023615) (lf 138553498501216) (lf 2023615) (lf 2023615)) (node (lf 1567320846489067604) (lf 1622067) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 2089207) (lf 14899789918) (lf 2089207) (lf 2089207)))) (node (node (node (lf 106501) (lf 9445881521099733975230) (lf 106501) (lf 106501)) (node (lf 11745419427) (lf 783713205909569566) (lf 11745419427) (lf 11745419427)) (node (lf 4228341807) (lf 9372080988917983051816) (lf 4228341807) (lf 4228341807)) (node (lf 134705812644005) (lf 108861046734860) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10403094675) (lf 3260687) (lf 10403094675) (lf 10403094675)) (node (lf 103915728511117) (lf 963886881576763476) (lf 103915728511117) (lf 103915728511117)) (node (lf 876635) (lf 9371954898024021098554) (lf 876635) (lf 876635)) (node (lf 139104396091621) (lf 129752305074196) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10805797013) (lf 3440961) (lf 10805797013) (lf 10805797013)) (node (lf 8855301943827497320616) (lf 102265856147496) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6510272597) (lf 1071938082557026324) (lf 6510272597) (lf 6510272597)) (node (lf 1153054011731804336) (lf 122056797306916) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 53328528793625) (lf 3187075) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953526453) (lf 6862963498122637312024) (lf 12953526453) (lf 12953526453)) (node (lf 53332690001951) (lf 15839158380) (lf 53332690001951) (lf 53332690001951)) (node (lf 8523833403) (lf 15839592556) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13355786375) (lf 70926889590849) (lf 13355786375) (lf 13355786375)) (node (lf 128104984289447) (lf 954870334929666092) (lf 128104984289447) (lf 128104984289447)) (node (lf 1581121) (lf 9297996777246626889772) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 129751768203276) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12147925139) (lf 3490079) (lf 12147925139) (lf 12147925139)) (node (lf 61026184060971) (lf 1026943873429831776) (lf 61026184060971) (lf 61026184060971)) (node (lf 8634058124478226382986) (lf 9150548947436481200212) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1957999) (lf 103364428267546) (lf 1957999) (lf 1957999))) (node (node (lf 12684796045) (lf 3227993) (lf 12684796045) (lf 12684796045)) (node (lf 64325524299797) (lf 138550008840236) (lf 64325524299797) (lf 64325524299797)) (node (lf 991329) (lf 98417296883748) (lf 991329) (lf 991329)) (node (lf 2056403) (lf 140750776959018) (lf 2056403) (lf 2056403))) (node (node (lf 15101075617) (lf 13087473688) (lf 15101075617) (lf 15101075617)) (node (lf 94905178124557991190806554) (lf 9298113859841822457880) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8265145767599913156766) (lf 846754804398522382) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889361469))) (node (node (node (lf 221195) (lf 141304358904001) (lf 221195) (lf 221195)) (node (lf 8560118009301034107016) (lf 878307492533633076) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 141300197744817) (lf 9372026947921477763116) (lf 141300197744817) (lf 141300197744817)) (node (lf 9150666052579048063144) (lf 127552878624782) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10671546503) (lf 3162411) (lf 10671546503) (lf 10671546503)) (node (lf 855780697969049742) (lf 1135033563021803622) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12470404365078758055954) (lf 16576307242) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 140203907735783) (lf 999887084515049504) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 34636831121423) (lf 3539301) (lf 34636831121423) (lf 34636831121423)) (node (lf 9002857884217955877012) (lf 136351925076026) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832853203) (lf 120952453488682) (lf 14832853203) (lf 14832853203)) (node (lf 16980582645) (lf 122057602613296) (lf 16980582645) (lf 16980582645))) (node (node (lf 55528894308389) (lf 14228676692) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723839311925) (lf 7084324435803647606824) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345490653) (lf 11812274224) (lf 141302345490653) (lf 141302345490653)) (lf 141304224719069)))) (node (node (node (node (lf 1335431) (lf 115457138711701987074490430) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855906) (lf 878307490654584856) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 139101174472877) (lf 9371810772940340330536) (lf 139101174472877) (lf 139101174472877)) (node (lf 7315693667) (lf 8117261023746805940236) (lf 7315693667) (lf 7315693667))) (node (node (lf 113811198828687) (lf 3318163) (lf 113811198828687) (lf 113811198828687)) (node (lf 26941055082509) (lf 963877535526600768) (lf 26941055082509) (lf 26941055082509)) (node (lf 1859779) (lf 8855446060660679245876) (lf 1859779) (lf 1859779)) (node (lf 68727060930661) (lf 90169885884436) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10404224882845061103626) (lf 3473719) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11216124835161333678124) (lf 95668115193886) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1098999269653364884) (lf 108861181026318) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507192107185) (lf 1062939679261016100) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 122606218076303) (lf 3359091) (lf 122606218076303) (lf 122606218076303)) (node (lf 9076653869361316282518) (lf 138554572243056) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218709) (lf 15570878515) (lf 139103322218709) (lf 139103322218709)) (node (lf 13872528070710259515448) (lf 17181491328) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 9463472261) (lf 70927023841401) (lf 9463472261) (lf 9463472261)) (node (lf 15503515783) (lf 1116979578335592478) (lf 15503515783) (lf 15503515783)) (node (lf 8523341855) (lf 7822203208151649861676) (lf 8523341855) (lf 8523341855)) (node (lf 1099005867797004452) (lf 891809492638236684) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 14161240211) (lf 3195157) (lf 14161240211) (lf 14161240211)) (node (lf 130304812884133) (lf 1035944475614822484) (lf 130304812884133) (lf 130304812884133)) (node (lf 1794253) (lf 9150539929242110165056) (lf 1794253) (lf 1794253)) (node (lf 139104396091565) (lf 6493974574551758274586) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10403094669) (lf 3195205) (lf 10403094669) (lf 10403094669)) (node (lf 1080969475564863656) (lf 131952670539816) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 794711) (lf 12013748250) (lf 794711) (lf 794711)) (node (lf 1007715) (lf 140748495257636) (lf 1007715) (lf 1007715))) (node (node (lf 1297089471455674392) (lf 3416479) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 12953526441) (lf 8264916047727113371672) (lf 12953526441) (lf 12953526441)) (node (lf 69825364418591) (lf 15972884590) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980598971) (lf 140753327095916) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13355901063) (lf 70926621089889) (lf 13355901063) (lf 13355901063)) (node (lf 128104984289445) (lf 1080971124496269356) (lf 128104984289445) (lf 128104984289445)) (node (lf 35738221944865) (lf 9371810775139363586092) (lf 35738221944865) (lf 35738221944865)) (node (lf 9076870067985174806694) (lf 1044916486940033038) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117110136316053) (lf 3277089) (lf 117110136316053) (lf 117110136316053)) (node (lf 61026049810471) (lf 1117015862219309152) (lf 61026049810471) (lf 61026049810471)) (node (lf 129757137707148) (lf 9150666041026793046100) (lf 129757137707148) (lf 129757137707148)) (node (lf 69826572574799) (lf 120956614574106) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 846764701211852940) (lf 3277149) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 93091568007182266614972436) (lf 123156980039726) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12691900407449786155032) (lf 12013830180) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 1728691) (lf 15838576682) (lf 1728691) (lf 1728691))) (node (node (lf 2885984291) (lf 13087604776) (lf 2885984291) (lf 2885984291)) (node (lf 1126004373065261234) (lf 9150593950447406153752) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371950412022486253726) (lf 9933226004) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 114852675792889672658419804))) (node (node (node (lf 1269899) (lf 141304224751809) (lf 1269899) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 1026927929504596020) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 141300197728441) (lf 8265096203806836424750) (lf 141300197728441) (lf 141300197728441)) (node (lf 1117024664621449384) (lf 8191147080333092323342) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1253401) (lf 3309867) (lf 1253401) (lf 1253401)) (node (lf 8781505959783715618958) (lf 1144046259834699888) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698602707) (lf 1114231) (lf 14698602707) (lf 14698602707)) (node (lf 140203773452463) (lf 8707655924293503942688) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 52228882915343) (lf 3457383) (lf 52228882915343) (lf 52228882915343)) (node (lf 516135) (lf 131954281152576) (lf 516135) (lf 516135)) (node (lf 16846151899) (lf 11811577904) (lf 16846151899) (lf 16846151899)) (node (lf 16980549861) (lf 140749300564016) (lf 16980549861) (lf 16980549861))) (node (node (lf 88255274414894044026257412) (lf 15033983072) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11658900736126696767532) (lf 7084333443002902364200) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 140752589668572) (lf 120959567724636) (lf 140752589668572) (lf 140752589668572)) (lf 141304224522429))))))
set_option maxRecDepth 524288 in
private def p42861 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28e621784351472245c52144ab907a3c9425581b300fe01ec03e89d9213206a42d88a150f1e1ecc8758435103a27544e383ad139224cc0b283e708d143ae03f81b300fa03b40d3838521d3046403f807d01da069c21681a90b62285486a878f0f66207449990e79392271a792c4ab036601fc03d816b08663c9441e90bb02ca05841f380c301b603744f489f507461dd41ae90d3a0ee11a2792c4ab1efe211473f816b036601fc03d90bb142a05842e480dd21a627e2255c027004a004c00d84cb21ce43a42fb8f7f2176216c4228857141228545068797079230b43d586730cda199c3be89dd0446280425589e903ee3c92874d0e71dab276473fc07f00fa398c76a816f1cfd398e03f807d02e605e473150e7836601fc03e9099035217dc7bf8845142943960d68aaaa1c71e541e387a8a1c315bc0bf8120a1bf05540ad89f113aa0f047ec90dd872a125a86dc1d7092943660578120a1af430c04250d580fe01f407680db034e27a4225844513da3f244f850d38a7227d249fc9b9127d434622284970712069a867c9331f91433609090cb9fe2229a864c55b13a9431e07c90c589f214c2861c8b11262251a860c44f05ee0e640d3508d80fa423249cc9391276271285fc1b300fe009c01280130036132c03e90bd0352174c22981a7186227f40dd89d4a17b27640dc89fca17727640da89d4922726c448949239392248a85cc44f05ed42de3348934881f103c82850b5860e2792859c9f1141a212c50a4935846a1972233c93508cd42c622190aaa15f18b43b050ada10e0d72838c795078e41c2855c23306520bda854c7950ce21ea2853c7170e2a3ef2852c79520e1425e2228496a12b1e541e387770ce61ea2832c4510e0d2a9e8328adb15f2218c5535065a0ca425442f8aa0a12b21844318adaa11f0efc223833309211bce379908f2129245e22690969147228c48b435d86860d72851c7970f7220ca837c5a503ae41ba850c34b08360edc3c18372a0df01fc03d906ea13f27244d54afb95f6215c4298aa695f72bec4308aaea13b284442b89f091e72674479509b892e0e1c17b509980fe01f42e681a8a12f01fc1a687c507c94256559886315d1424e49b89af936226ba848c77f10190dde1a58376a11f21244258aa0a11b1bf417d507b80fe0d3483d508b86960edc1b950898d7e0b2a843c911135906b60d68ae310ae2a820d6c85510c62aba0d4c1a9072a06b2842c1bf210722a477bc9b911b53b1e76383cf1ded42063c1880ca0ff1e0c3dc880ca0fb228c49c507b88820f724bfc99d12fd41e63ca877920f20e1c3d4499f8f2a1df41de87a8914b22944cf8742a0f3184432e5077926a24464df8910a0eb1f1441b4919914a24641c05073926e23c64d888f092f327244bc50718eee1ea2837c42102c941b63ac839ea0d701fc03d8023002610640718160a0d324cc233506785d60e7a832caab10ca2b7a831c0fd073d41861a687970f8a1d821b8c34b06e10dd61a583749c67417c7a482ad1c65417e14982951c852c165808b05108a2aaa78cc2af1e810f4e1a283d29c5b3cac716829b1e31417642e8b00a0b70a6c34386aa85fb1ee441a42fb85f60e4c17e5059a0a6032282bcbc30a9a2eea82ac1e70481414e4a188c3932a230a409c4f90a390dbe1a5836e901f204c3a3880ea0a30d343df83e2a09f1e6c07884f90a5d30ae3ca87792065190e1a683dc8c7b1e5461544998f3208e430b865a823718f43a48642822f046c1c48116892b12641c28494a09b3324674886119d933c66658cf1108a33ca825c879088e20da824c3c504e9411e2448477073d411603d82c109ba011c0455043930e41064d48940a07f0efc13a903d8726124281dc3c30f5d40e624d84aaa06f1e541e387ae8de72c1456f8851155514863cd86f309ae13fc2e787c30a5e0e5441b45198a321d2c29050358e8e1d5c28b42778566022a139c273070e09da819c3c70f5930c607680eb0bae134c0174bd5a0662f545ed853717bd30b61e487ae98570f243d64c21984230b46188537184d30866108c2b0a76308a610c5410a9a3082819cbcf17b214ec5e84bcf8a8215345e7503180fa0292817c7790f4d40b607c85d308a614bc3ab8836a05700d414f808520530c74813c8a913722422812c07d01460294035806901f2113c1e28fe0a04701e413f5021936e23da80fc3b7092540760438593203722b480cc99512bd227e44f88fea02f1a3c26b48e992d623a280ac57d0ec123e64dc88f8a0270b7404c4fed9fda23e2808c58109ad3fa601a8fe9010b01cc042500f8d1a0b5c13f500d8eee1eaa04cc0750131402e00f8017201309ac0355007878a09c2802c9bf1341400e38986a8a0031a1c3544fff88860c027fec25d00d53fee016801f0c9e12aa7fcc8f7136e229a7fbc26500d53fd645388b3936e22ca7f9c10d073d3fc64db88c89fdf232c7f6c9b911693fae4c5896b115d3fa60fe8fe79156239e4d488e69fcb16343b787e281b3034c06c802e9fc713bc3854fe18f3208d41cf4fdf889a1f141f04fdd89e602a27edc205042a00ba7ecc3c103a604627ebc433037211b27eac7970dfe3f4e11e865e9fa308d432d4fcf8c1218aa7e6c3a3068607e41fa835a9f9703c4297425784d2095c1cf4fc987460fa42344fc78c12191a7e2c4d5099e083e100820f005d) (q (ReplayFast.packedGroup 6 0x3bcc4c14de79cde379c22f90c989c212cc87d807d219226126f3d00d010202342708de6a01b12d425990fd1f0e3914153900ca1fb392472684b50966021c457896b131643ee3558f9aa1f326544954e4d854a0a8c72648b1926222c287bc4b5010d3b76028903091bf265446f4de380fa13842598edd1bc61aac0288985014a26e416890f592120c7a879c8f721e326dc48350ef9372256a779c9b71192048c1e78ef2a1db25f44d889cca1d717642be90e98f3614c2872d0190b25437e1e78280a1ab15d42ed50c99372242486450cf8aea209c86750d18aea433e2fb85da9cdf0a941458f549bcf39bc7138de71e1701ec78550c9863e0b4405350c180fa3c2e02880a29e0712cc7858f03054a1aaa85fc4b31e0142ee3cd87970bbd42ce3cd87970ba942ae1c7875d0cb5427e130806ca1371bfc81c508d86a6088a761c195033e3b0a83bcb09015e4332467c995119d41d641385da8fdb1fb43fc8760a0df015c81c506b85ee1c32780cf01010941763ee82af201b1aac7f580869f9317744b0448b88f2122c1cf4f6b897a130c792c351069e00ba780cfeb0d553bf65808fdc9df3193c81c4ef181fe06ec036824306413bb64b5890a9dab209c4474ed1832a175a75fcebf1f5a178c7da4ebf8bd217bc7d2423189363f841cf9039095a08c426584e9005e14042974e7984da39ae089806c961301cc0198082960b01ac03483c502312c060c78193073d2bee01980891fd61aa22eec96b131517662ee84c70bb12be626484d10bad2b7e07a852e95871e5c2269074906f1e5c41b4ab9878e09d2559c7b30f1e2104370881a955f0d2c06d83bb06e50f761a683dc955705540a6851a94872c145218aaf107e2aca521c84b10ae2c22520cafb15562c0442d8af8947f077c7f441ada1ca06b482e8ade93f34274506495192a212e21eec44b07b9245e22384908f571e543d5427993f2075c5088a3f1efe27f4520884310b20f0c50a8a09122e111c84689ed0922279420e89e104f23d12520ca0d10aa27f23d7c7950f5d28fe4fc848520f61354261807b142227b40e48a4107e20fcc4f489e1058a0b2c10c86cb111228fc5064a4193b212140eb84d300fe132c03e8ed11cf228fc0bf8a0d1ed621cc2ed4a3f83ae27f40e990c893f31354265807d147e290c520888d13f20bec2218a8f85ee08f438149f9818a01f47358ef109aa132c38489f8948303147788f7f092a426c5208497088227944f6827921d9290652183c321e6284251fc0c500fa39ac03f8ebf148205fc77e8a3f1487245c22380c51de201fc75f807b1c460094009807d13da0f3c77c841d0832278413c829313ca3bb4855821c9483031403e8e6b1de201fc4ec81a91e4a290451f882713f327941728f00818b031450889f90366108424a8a4313f206cc4368a3f1da9290e4fc80c520de284251fc4d30996176c83585d493f303144fc8a10938f427c4e34a2d916a28964dc898493f327e40d98a3f21a2290c7e4807f00fa134c0d484cb0baa03e40d3844b085a16c48068a25145a155c5554a2d947e134c03f81b300fa06a44fc84cb1486175407c90d103762a3c2ab8a2c951f04642ab80dd0a962b0a512caa1151e2b7c57487b70f1a15742a8881d144a2ae44e3811901be27248678a7aa01b27e40d98a3f21a2290c7e48f7f0996290426a887b0e12282450a89e50dc23df27e4c83d1cfe1bca521c0c51422290c51f807f036601f40d485cb21a227e47e48f7f10fa283487789d49f9320f48598e7f8f2a4032521c9f9142a28fc0d9807f00fa03b40d3844b13da1edc3c780c5142210b41cb81a90b62434408c8a43103a271c4e4893321a9290e41e90bd2165290603f807d218128fe4fc8fc913e23dfc06284d3099628fc73f85df142a212c3cd90bb141a42f45084a3f948629044258a3f0f2a42f485d4fc993f2134c2658fc90bb63b527e4c9f1217620f406281b300fe01ec76a89d9142217dc219816102ca105443e80c301ba036c1f389ed141a27d44f483af0ed23f2483b835c93f303144fc8a1110d606cc2d28606a17b0f24806506b80fe01f42228e6381f2069a618c67321c527e685f89f08957111c43b8496818b03144fe84ab186227e44ea4c319daa12ac06281b31862398a76ac1b300fe01f40d48ed493f301f40d9807f036e276422281a701f2150c4fc4c31878230c4750c0dd023130c601380250026006c26580f11861398e06289fd0f9a134c26185af13ea16347ba44ab818a06cc4fe89f110ba42fc85e81bb21a2275407690e8818b031425589f0818b398c7bf84ab036612548758497072e111c22090f1018a285441f906b141a1dec3d540c5a136125486f89e513da107420c815b0b4227844f489f504f2031475050f3941a20fc50a50f19cc606cc07f84950956437c30350eb9cc63dfc1e183c121d639fc50689d5107e28542e490ef8a9227e2875d0eb13b1426e03e84432135398e25589f11116223443c883d21d606cc03f807b13b228545048a0d1cc639fc3c7843f0f661d942fb881d138e27244dd816507ce1f8435190ed883a27821eac34507a943ae25581b300fe01f40d485cb21d627e44f884451116069c50680ed0a922752875c1b309563c944f850d180fe01f484cc389070a069a792c07f00fa4342255c1b309563dfc4228f2521322852792cf2513b1) (ReplayFast.packedGroup 6 0x9fc8aa827f225e455c25880e502d6067c80e85e11ea6117c46491670a61232622f84b50962449c89f83cf024623244db88d9038144fe76f87dd1dc9449e7af87dd1eb13d4e8b28f52a03b455c8a9912f01ca05ac0cf84e1060609fc38791270f9a3d4c22f8531034a40742f88b7d091e0f041df914302c5407613f9153225e138438780e502d606940cf8303224e1f348ab8f5308be14c432185f111ae2dca298cedf0a6225ba7a9c4b509623bd489f8ec5061e4452072cf5322ae03940cf816481cb13848a98827225e1b5c8ab883d0606407422f80e4a03b13848a98827225e455c8b2901d0bc2458a8a9d15304fd45b64ad89b911b607028b5c26d073d03962d8808d00fa0b2c0b2819f014e0bd40725169913e2342490c381127624828abc5f704fe1c3c18184e122a6433c897912702d6067c3e69156a20322548808896a2cf070477b8592a27f3bd489f8ec4919726e4465501d896a12c4786901d1c51459678987dd1e19458e2ed858102c93bde77b895aa2c319fc33e86110cbd457e1218318a2bb187433f515b8f4222628acc04304ca089a8abcf091db23d4422f913ea2ab3e6c38b8f9ea2a73e6c3898f9c9c6b0a9c71a5151937222a2139c21104e5453e2328b7ca29b127426b4e35851e38d27efc34d1fbd452e5518ab510922ab24afc95f132a250a8a4c7c3106d451e3ee86aaa28b409c18f514380a244328a0c82905ea1c2289cc445227206ba885c45f22150f861a6844b07c144fe1e7896ea27b2e145be8849170144ee1a683e0a2730e242474e63889e398a89bc76121e2127c26b511988be0c7a875c07d014601642fd882721d644624bec9b112f944c61e78f5a921b24c4486512f854a44c2735c4f90ec12f8e1e08066939f098473549a193421d0a4b7c4b5096244ba46bcde5079e37ca40ccee9079e3d8a298cedf079e3d621efc01f0441061600f821c81cb05940b4811d0b0202dc85d85df026a0d341ef87570f6214c40728389091e2f8c62f843f0f1e20640c289cf12de235a89ac51321e144ce0b58efca2630a2c7af512f87fe048c896cff1124d449e4139126a25717c42c8512981da2c12893c895111e0f0c24781a505ea176c26887089bcf22546f3870884ff09fc7c248bf937222fa892c395091d448e3c58760a243041c064511f8f3603e4298510f819e431e4d488c09e9723244db893c9c9b08cc17c48f7869a0f7a13fc27f0f9a39347cd90ff054a1f547a581531f2e431c0a38f0908be139474284e11db223dc8875111919226dc46c48f782d6056447b50c79f2e13947a98e849e973e7c26d85750bee16bc7a585f70aea36742708e8509ce3e748678827218d3d2e0a98f0908be051c76c81591d5e13847a5816b201a23244db8907222144761e4839ea237014401f806a91c724c447150c58f364312878c6970d2a1d8247bc2d1063e43c447b4e4d84fe393487f5119832a41d287fcf9b0fba3e5277ec07d014d3bce22f81c09c9b393413f90ff1de644647aa8f9b1c923e5c2728efd1d09445685f83cf11fa233c0914efd80fa1f547cf85fd222a134477e51158f9a12d425885af029e04f42839114a23339343e684b5096215d42fc85af029e04f42838e49222b3abc76c8087006602bc45388ab136e26a446488c1024a0fc40674ef3a1fe393413f84c309823bcc7aa8f9b1c923e5c3ea84e51f3e3a142fe8efd8faa3e7c01b8d991b3a1f342708085115e25ac48588ff1f321c8488a87090e0e20a432891170712016477e511789160e7c3d28898a22b12d425982d1063e3d441f682809de712fc87f8e4d04fe13847cd8e490faa00dc7cf8ef31d0a139c0428f9d114e41d44db816b031a232476c900d029e3aba889c2cb0441444618f82d1221d43fe72684e11c923c2487b845f115e25ac485831f05a243fc887d03100a237f2886c04100d9431e86385d4a2170b2c5a44f559f3a138c7cb427f84fe3e12737c0af018d09fe737827e9bc717bc66e427f9bc609fc25984b11f361aac4c4899512be054c7ca814b1eaa3aba884c50b0b2941d62fd9074a20f20c42ed5105808604541308070a207209c38451018eee20426f1cf9b1bc6392287dc7bf07bd261624f876084ff39bc784827f21fe117c259831f121226e44c290faa1ff3a1416a8f509d4726dc464900c91ef232447b900d217e3a8a87ecc1507d2303286fc3c1091d43661e790bf07fe23dc4db8926a19317942c950bf896a12cc86f4f87a042260a495c113073d09fe7c28e6f125609fc0b581891f0d403625a84b121b13e1e25a84b309623e6c76c86ab130626dc4648123079e3d4213fcf5304fd3d5628685949ea713847a5cf0b1bf93c0e028810f00d13bce27081951d8743046fe4de785a2115c18f492b9f0a24ac7848de702d6117c73784b31f2e3e6c35589851372236c6fcc5eb0381379e784845f1cde432213fc4e1096a12cc87e8f871c8a0a9c85f86ab1bf200144c18051136e40c447b82d104fe3d2a6f1c037217d24ae7c2900d1cde379c0b581a5033e3b0c22f8de308be39bc18184b312561aac3218f55079e2dc45ba8b7911061252495c45f096a12c44c18985131226dc4dc89951192236c484892b12be048c09081bd063e100c1e780ab015e03fc168835309c240c40088ea30962056407185070b2a3d4a761cde702d612d42588f031d86))) (q (ReplayFast.packedGroup 6 0x3b5c0578d8d1b2226547c58f4d0d0e3f1c0b581970392064412a833d05a2408c004809c9f8f15d42fc814f1d5a04f476b80af1f1e3f1c81285db102a3e1402b852b217a3e4483ad09b20e942f602b868705ca1bbc83bc645207141d62ba85f90e1e36346c8899d04aa0cf482fc1d300dd095612a8267073d40967e385d6a01f143c2514fc79f1e13bc7c887111f2612340ed80ff21ed38d6276805d014527261728f4c9283053c756813d1dae02bc0198f8f010201cc8978085115e229c7768ff112823da44e484b309c240344d3816b0c3a37ec31390c11e5a3a0c021809301220c7444d824303ba444a4e4c14f1d5a44bc09e8ed71bf627245e7ce83137a2bee86084ed1f0927264a08f691f1e053c7568033225e021445388b3115e227c7a6868705aa26fe04c8009204526f60b58195011215bc7c5497b92f625943f149b985aa3d324a0c303128126de27089b1814601747c246fb80a24092290c6fb0a4126a603b9076934f01cc57d4089806602224d2c2a51c69268e2799140934313bc83a499d89de441a4cac07721c1263e144905e84ef01ec13b49758ab62f3a13ec07904f90a0e03c8282903b1e447e346498f221922323c7910c8d0a1603c8284850301e4140479f80f2403a1ebc34507ad1e363c6879e8f1f1e3c40e481f8f1e207a40dc78f1035049e03b8126823f01dc08f412580ee0492091c0770245048603b8120813701d404d435b86860d6a1afc34306bd025603a8094813b01d404e409780ea025a041c0730105021e039808692e70d3487d494d89d63be249dc4ef219d249649d892491eb24ec47a493193622532472c9b111c9003e498800e925f24c4497490192622402475c93111d5234e49888d2918f24c446348bb926222ea48fc9b9123d25c64ce897492d726fc4d04965937e26f24abc9bf12e507964e481e492072724481460f92d6183a496c96b125925264ca8948913b26a444e49559352255a48dc9b71235226e4db889a92a726dc4c7494f936e25923a1c9a70e8525364d18742929726943a1460f92e2183a27bc95509ed25264a984f68973253425c491f929612e248ec94f0971246e4a484b88703247c1c048e5923a0e02450c91b0701079647281e4801f2284007489d913a003a44dc89b001d42de03f807d035142ae3ca90bc956710f455949358f3224d2854c799216d2b7e2808ade85fb1e5c17e5079878e42a2331c66320f1423e43b908ea0971e5c825502d8f2e40b2616c795185940be3ca902ea0771e5481d50338f2a40ca09ac07f026912be24d84ae894f126c25340a180fa02827eec07d1fb902a603e80a890671e5c41943e5869a0f921f1c34d07c520ee3cb883a906b1e5c41a4505893a14123d6c7950f591ea63ca87a88f4f1e543d348398f2e20e2060c35101810dce1a583728cbb1e6432e4fd38f323f4a32fc7990cbd19663cc86589f9b1dcc7e64fd18f323f4232dc7990cb512b624d84ac8953126c254461b893e186a0f6c34f03d93fee2758ffa814701f4051408b80f6022a7e5c79b1f9514b63cd852c8a6b1e6c29a452f8f3614ba299c79b0a65029627980a48ea71d4c855509590f6425251cc433147130ae3388c2a928325044c9c1531c8d25a637585c5132626544b4408980e60222866c073029e3ab40198089815e433404449419f1e3e147b48dfb222a3ab401991531e5a0ab42878627094625044d489872261455632b8240a2a7015c89fc0431ff944c680286a8a25f23fc7c7512789d6135a7a9c5791ea5445602b9101821e43fe0208068a1ef143c06448c19352230406450eb85d20e7a4cbc96b132d4366039868705362bea80ec8170dd53b4627885750bf23b42802c6871e993c6e243898a9cf30124110498b80a6262a6d6c47505de0cf24c5c055073d25be00e80669217410c35448ff85363d32464c2ad05363c6a038c26b00df01bc008807091531f742c940a7814e3e122e0c0411cf116e61c08743200a246a072c50b0b21029e13f915504fe44bc45488ff014e05ac0c48ed91ea20f3c6d6830f12dd029e13f80e51eaa22a447f890b1f3236746cc84e1014a44bc03e870f0606029c05182d105ea01647a8839f0b7204e4464901d1db116e618182cb163a2d5c2dc85c1169e21ac5ac490ba25e262c0b581891dc2242c1878f5b1b5b12d4258911493173ebc6d68dab09c20294897807d0e1e0c0c05380a305a20bd402c8f5b09160e7c4c581391dc2232480ed0d9079e0c5c59b8b4704c60b1a4c5cdab06060b2c5ab8b4921f60c5c5a38b3107d20ee45a2422784c60e7a10fc227002e087a47fc8a901ca09fc7aa870f09c21f3487f85fd014a36646ce8f9911fe064c0c79116814b01f402d82f3014923fe03e80a701460bcc17a8059222d22a607288a911fd256e3bf88109217407477048ffa1fe44bc27084b309623e5c7848f9b1f2a179c22f859312c2256c4b589b91316242c49688db0d5a100c47f816b1de53b0e0cc839e91ff0d4c30e807d014e028c1688011003e0c6412181f704463cc2454cec302d6039489788a902b23abc47f81471db123fe270900d1bfa234476e896b05a223fc85f8f509d871384761501da26225ba7a9c5770ec122a67848f9702d6392487b88a91372236c2f58ef29193190c1f186972281039613f915509c203940ca90eb22a514c62bf910081cb) (q (ReplayFast.packedGroup 6 0x46ac3ba91bb1f1a3e4c32789a18e42268441391a88a6325042728f8b09ce3e444c98f8911fe391c7c782b3232e14c44078b5684f723fc72381391dae052c75680af13263e244a084b509623e3c1478f69232e16544ac8ff1113609ec8c24d8b913e408a4c4c00520451dd647f8e4702723b5c0a58ead015e264c7c48941096a12c46c58d8f1306261c4c4898d1136431c80c890d03c2464418e831f08ae0eac0ed88a101fe244406480c70eea0d6a8e7c8270ba903ce07980f7005d473646788b7012d472e09c814b1dae3ab48e4c0af0241471e121831c8d3b1a742ca51c59e9645fa8e1c1df204525064a08f4c9df3193c25349419bf63e3c3438079128223fc723814b1d5a04e401d85111dae15a405789511236231c49e80c922fe03fc3138ef8a383178c2c8501189de40428dfc5610ac6135c2778f8aa37b015c01751bb8fa61c5c35545318e4a268424685fb104e14c28dcc2d5236e22d404c51b780ea1a1c48f499391fe264a8dac1db236703fc06451b192b200ec28891af819215642c851ad8ac6461e57d9022a2e325642c851579316019a77ccf8d00de09947964afb920225424a0c8ff1c8e054c7c448ff9f1e25047c48afb22ae3be48b88f9111fe3a0c7c2805d1fc725347c648ffa2e23e4447f816b096612c438784e51f0a3e2c0c68ed7010e229c8c388b31fe23da40908717000e3e4c7c68095104e193c1688fe2a2e3138c2738f8b032a3a0a77ccf8f11fe021c7c78afb22ae45c47c884e112823e248d68e8322263da40538ef91f1946b68b88f9109c212cc2728f851f1646ac8c38f68a3571c3c38b8f931f1a209c4d0864f235313443815187915e177447f870f232e1ab430e8dfb1f1a09ac8bcc64f0cf145c627389b7936e3a0a8abcf8f11fe021c8bc8f8f11fe455c043513183d244c28abcf8f200a22b480c88a722e23e3c4a08f8900e6246c2b491571dae3e4c09b87d31d5a17bc8c351a784d64696087806ea2e345c46fd80571f09468e3ab90e8a2e32bec7c78f910e263da43888f93091a3e3438780811bf609ac8b8833ea343142c251516384d60cf26f3c2e520452bee7c78de71d0623fc8d084b10966138457d8f8500ba021c0c48ed702d622bc453889f1fe20484006903105a2458a8d0cf8f1bce3a0c47f8afb03123b5c8d088a7010d46864a08f891f1e01cc8029188a2eb01448804afb9bce2bea85ec4ed00ba0b440544de792823e247c790bd096212cc27384e51f223e147c588ff22ea3da46f3816b031a3b5c04388a711663fc40908007137202526f3c8ff010e12cc2738f911f0a13947c591751ed223fc27088af0bba3bb435587cd0fa63e4c2fd89a1104e13446f387211f1945d647f91970d562634458919b22ea3ab28cbc7d3232e17ec7c950bd9f1e23fc85e9179010d467e0f3802ea2f325047c788a71f1201cc8029178a17b3e3c47f90bd010d467649289d0a33700cc04251998b0226828bfc511094542f685e89411f123e3c03988ff200a45fa8cbc7cd0fa63e4c2468725232b209c44a5193821a09528c8c5e1231b14342c8517f915e177445886ab0fa63e4c4a891578ac2158c4d08f8aa17b25047c48f8f1f2242f48bf918d22ad463e12a806ea31b45fc6fd88ff010a00cc01a8ead1e5a46060879180a317265c374517f8d0601cc4539179a2f2462476b5179831a45fa897c05700d542f67c78f9112823e246c58d8f225e3da4153808705ba0a9c34188af114e42f42ee8eed132e22cc355831d063e26c4374809901361f4c3e8822d08660eac3c7804d11ca2732897d12f22f146262b4891aa30f14342cb51858ad2460e0578124a25f3e3c0ea912f1bf623fc04280351e5a460612e806ea25f3e3c7c8868312823e2403988af114e177489786ab0fa63e4c2fd917f9f1645f62b1891aa2f7010c8bd51799f0a3e3c8bc8dfb00ae23fc0428031006600d47568f2d021e45ee12e8066a2f33e447c7868312823e240408073115e229c45585dd113e431c89786ab0fa63e4c2468dfb03b603fc0878ead02ce00cc28680c90156003448d8561026a0f341418f4ca21b043c8864ef980ba3be28bbc2f1206145d688a8dfaa2e709540355171859a010c035516f8c9e1c1a8b3c56f011145962b7891aa2c7408c7a64f1b9e36019a8abcf6902230a9c0434109821204441cf514189d612a2898c62f0c96186a889c2f1220f13cc77e4afb9d062bec6fd50fb8d0e0a0287bc4ed00ba02a2120c651048143868a88086a19f1a1c866c2d5050142f645388b3115e265c039868305ba26c404d85bd1235426e2ed90258f8a113447b4bcf82fe26544dec007012d26c634182dd0dd525067c7813d1dae25045e784b109c226f438b82a70e263e4c8668f9102d624ec7c584e513623a0a4dec4e109621c3c09e8ed7029e3ab46c68d911ed226f474184e709ca3e447c28f8b1bf640940b5819703920644044825520eb0a1c19f50258aea17e402b85db0bae14ac83a49bd9dae26dc47f89bc979f25040a78ead027a3b5c05780331f1e23fc04288a71fe22f3c38b87131f263e347c890251d0637ec4ca8f8b09de3e1402b8ef8a04b3b5c03989bd12763e2c2b78f4d0d0e246a7e3c05d12992f3e7c7814f1d5a23fc09e8ed71bf62f3c7b48dfb1f1e053c7568033128223fc04288ab218e229c7f888b3115e227c4cb870f027a) (ReplayFast.packedGroup 6 0x43ac818527987760dca93bc0c924eb231c4b14aa589422a92939c17d1d0637ec028807d24e300bc7a6926f83ba1e7a936c0290156088c1a980c6a4d722ac863923aa4d30bcc17a839ea4cf144c907526582e607028bdc05122f5498e0d19261834a0e7a92fc0a32062044c08590eb889e43aa92ec50121d1465e2f39196a4b7001c064525982d602a292bc0b924ab14942825253841600ba928c3d5124a1d0a927c1730ade0482926c2d105e23e447a692498d1a408a923c4f30145448e02c805b073d3b0e0ce8ec282fb391c01b8dfb1c8e003c782817d1f1236346c88083115622b48208955203217c47c280570a16363c25185910b2e3e2c30e85610ad21f342748f8d1dae12a481c92470a461494295864d0ca6010405b924900d20e7c07f81a10abe04d43ce80dd01b60f6c891524b8ad205bc0909111037d4926020811300d1491e0be9242a39b15a40b791cd02414916089898aa487003c0b4522b803e088a912c91911da0932911c68705360a0c7fc8086a243143489049c99fda026a13dc5290a0905f64e484d91f0a126c0078f051c8e00dc04188af114e22ac456889f11663fc482088df24463ab4912827b0096001c920817d2455490625192278a96154c0df427b89b2126c13d809709ce489c7c8801b1fc5488e01b800f1e0a020c4559041218e229c45988af113e136424d850f2476128c00380af1bf609ec76b805700fe05f491380989373126c911417d8c3a26e47c68f2d129a05f291fc1790bd648f691681bf246b237c45b49c99f0a391c7c79235000e012c01b800f1e0a020c45388ab1f1a22cc863894d1f22139c91d8ead244a272404d5225801e4894782523b8a1e448291cc04300d148d691a8ead006e003c7828083114e22cc7c68dfb00ae25347c884e7244a025a91bc061073d48d601b800f1e0a2c2445788ab113e431c820850f020e128c06880c91bf618743138353001a015c7c68f2d129a09947c8821f1e9a1a0c4e48287204548ce04b8f8d09ce193c7c8522d89ca48b2918c0af019148be38887e2a45b05e404b522b813612c427384e502423e447c58ed724531a3c808c07f2021489e27084e709ae1a3c7c849b9937227247b489931f2148960b781431dad488e3479126a443430c8bf521f918622b290ed0c71199486e14f8084a4331fec73f51f98efa47e290bc17f011102460218090a42b13940bf809aa427065427890c0a42313cc0528b01218145de2799176a41f1a4c906c6910ec1482e3c3837682fb05f47c85209815e2652903c21d044218e41b952058e561fec36852038526379a0bec17d1e9a379e34681df1bcd48064588950a3ff3d4c3b0869309ad47f648f8966a3f7196c3ad852ea2df1a3c275871b22dd09ee2ba857b1f163b5c272827aa3f30ef43d551f7817214128fac029044139e673c8372a3e7062405451f183be3d328f7c5830ec146fe26c86cb229b20043f78f53229a1d828ddc44912e5264e34782b5237509ee0bf8096801f003c6c68d9104f637ec4c9807b09ba04e40a9814b007e3b5c7c48ead208a022c0578f2d057600e47a68f6903be3e1424d805700d201ac07f81c7022a04341218e3504623a0c286839305aa032413888c5218e23a444f895d03fa1e7c811861d1f221a048df51ed89e63c2a8f2d1510109264e7238dfb04f63d344c98e8300a23e1471a816b038e06540c48f8b1dae15bc04490ff1d59264e723827b1f0a264c7b491e51f2237ec02b8fe2a3d71fd43b051e989b2479e3fd86caa3cb0b5434684e7006e26fe04288af114e227c45989bea3c7002404c505f806a077c0428ff90f3d264e6fd800f1b1a36444c9871f20bd264e6fd827b001e3e4434682e5006e0214457889f204607740ef89931e59417e8ef8dad20be0cf417591e19fe601ba82fd05f1bf5477e1358f8c9e370ad478d4993856a09744c951dd907622528dfc71b237e470436551dba04247664538084a3af226444b87b91075113622687c5107542be31990aea3ab184432d51d38c5625c44a551d18966408a4bfc4bb09921b3a1c0c97f0701472e7fc9022a38b028c02c839ea3831f342ca51bb8e3e1b3a13dc00f050e09ec26e8dfb236300fc04551af919e12e24a0c61d0d9d1dd6347871b0d9d09ee72389411d0609ec6fd87751ffb010c0288ffc84f709ec72351ab89e2176a4a0ce47128205f400782871b1a36447968dfb1e361dd28d4c56902493c6e021871f04ba0ce46d6833f05d63fcc78d49419c8e250413d51978ac616427f9c1151fe5464629580fc9b1f158c8e04947928e26de45880829327010c110821d0c722abc0374941811a0a1c0078f4d051a3da46fd825d00863e34394863506720cfc110847503ce0c0247fc7290c6a1b3a3bacf690a630a347a644b58f02203213dcf2d02fb0a4c7a6417ba38a4722049c009012902461328066801f23fc72381391dae052c75680af13263e244a084b1001e05ac8e588cd1fe2431c8d8400f928226dc7a688ff1c8e04e476b814b1d5a02bc4c98f89128212c401d8511001e472c4668ff1218e25648d7400f91fe391c0a58ead007604e476b80af13263e244a084b51f1e02440498f2d0c4e077c8bf800f128d024e4a084e71f2213947c588ff1c8e052c756803b13263e24288809104f6024c09c8ed702fa05ec7c284e109663e3c0f785311ed2)))) (q (q (ReplayFast.packedGroup 6 0x242448388f91166024c94940f781ee03b4034500780d201ac1199006a613237c0df50e5a1ca12e2983c03f24854c1640b85c4a607234444f8280a6031a34388829b0dd602144588998a5ff120419d52fd8b0206342eb52fb931601aa8e4c56923914be62868d8ea5ef13cc86052f592be1652497c92f12c54bce4698962a5e30f3c4a88901050106760ce92ef833245aa976c687050541ce1d59072a5d713cc818494b91e6252a921c4dd24854ba62798edca5cf0874110866d133d4b9641c8833070a1b563a387aa8d9b1b3426086d4a5c71be4970c23d0cb5412e3dc85c920954b7e2e4904b0eae3f2a96ec02f1e4a08dc1cf5073849a41cc23647bb8f761ef426b443d887a206a96dc011003e089296cc2d705014b5e02b894ca067225c44a877720654b5602e84ed20614b4e3d9881aa5a3109c55752cf8f062aba1f0c12b07c14b3634786d0a5971ee441b50c98ac64322964c57509de135a963c035055a0212962c45310754b0e34087cd0da14b0648d89830d5509de023827695f3132457c85d508a620d248ac8f312294aee12492bb0c554afe0ca81daa54715d495152bd89a21b3a95dc95711dd4ae63c6909308d1473e2fb91cea56f23dc09a51cf89de473a95ac4b92032163a959c7950ced483636a86cf0f764832958c25f056a0cfa957c89d115544a62788195014542366c785632251033684680cca55b123419f52ab82de025a475c8eb13193fa61498fe8a5531fec2d752a792e604d2952c1df03f94a8e27885d69fd73fac0425113832a444a8d5c19523554a864598906a53b0b5445990212026002494952598ca60e7a919c4e92071462e30e908ca00b1a3c3844ead8f0e4a726fdd18b123936368d7812481cb0b4492c400f801e039475680451b1a3e149448dfa9f2347f42e14f8f8f7e44ea782c2a11e093e2648d8f8e9e0b1a0c782917a8347068c0514f698d0e0a3c3548f058bba247276bc23703d914c62b1912a813b00f431384a2801f14c445a90ef1d5a039404e84db1f12003c782813f1dae3a0e2b4912a8a6303947568531013a37ec7568e831ed212ec7c88f8500ae48cc81c4f9181ca027426d8f890ad23ab47418f69001e3c1400381211fe23e3e4ac912a9f1b40648954f69801e3c140b78f691dad3e2e25b912a9ed304fc072409d9bf603947568e83013a14c609f8ed6813b003c782809d1f1615bc9508f89200a003c782809d1f164a847c4922d000e142c298409d9f0a4a847c48569001e3c140b7807501ca3ab4022805709d244ac4ac88b31fe2048400390391f1a193c7c884e7231202747c782dd1ed1401645a90ef22553e3e0729243200a3e3a950c0e502b23ab294fc399035d4a7610c83709d5b03946c68dfb007e3ab49448f84a5373c2c2278edca52f13c40d28f0aa3bf170c29184a8a01b015c94b4ead9d0637ec756800f1e0a3e1402b91df1ed24a6c7c584e502f240347c48511232e179c2b189591166253c04d85c305ba148c8a08f90a01b477c7b4900d1dae051c072529b9f0a37ec02b80e5007e003c94cc4e9252f12a42958b04a01b003c782816f1d5a02bc6fd8057007648ec7c688bd129a22cc7f88f91201a4a5616e809aa3bf37ec02b80e5007e477c03552938d0e0a3c811529185aa4a3e3439022a51b04d41e68282a5170994111528989da015c81c86fb09514a1e0069022a027139c80952858fa617cc2cb528387521e3293fc39905f149ce057924ea4e313c40cf8f0aa49b25943f052438576022a8f8c16b037d44a680c84b89e9b465c9168f2d9176258a723d12900d105f691a809a81cb05f47418f8509da391c07280351e5a3da404188af113e3d32895c50b22553f8e11c861703d93d367f18f4ca2f7189c8014fe381ca391c14f8f8502fa3a0c6fd805103be3f8a8b5c05121d609548b55171873e45ae0899142a0071a0c8014f2d81ca47c472380e5006a05f47418dfb00a240c47a68293010a3fe49264d9184b245aa298c569249e179c7f8917081cb391c6c88d8d02fa3a0c6fd8f2d1f0a13b4298917b1ed2039405b8f4d051a010c24d807d00a200bc0ee8087115e227c7f1c79f1fc63e42298cead248605f47418dfb00a23e142768f2d008636347fe8f691c8e00cc072849b00fa36442bd8b09115e22ac44f90c724fe01b407f92711f1e14c426c89b909ae3e4493980bf24da18e490752719bf63cb4021817d1d06014493f806d01fe3e147238b091156431c457889f0bba3ff47b48033093601f41538f8d129a3e4438986830d5218749369270a4ff37ec9418f2c81cb391c07288ad24fb00dc04140e5a4fa3e240078f050be23b5c2b4901901c949f6723800f1e0a3b5c01b8083115a237c94280ff24fa3e2c0b985eb037d49f6942817d1d063e142768e471e5a126c6c88d8d1bf649f48bd8f6924fe3e3c29884d9006e020c457889f008601f42ba89b91f22034c939528582fa3a0c6fd80511e5a010c036928384ca3e3293fce471b2236340be8e831bf63cb47c284ed24fa45ec7b48ed7006e020c4578eed114e014481c804300e60a9c7c6894d04ca17043298f9100da1c4c341810b073e49fc7c5856f2503138c48d527f801e3c140be8e831bf601440d280a905a2114418f90d124bf11947c9517b80a2497c8bd527d9c8e003c7828ed71d5a49ee057926b806649ac58450eb8146) (q (ReplayFast.packedGroup 6 0x1a48c9806aa31f01540298ff3231d516e161808aa8b3001c46d88bf0191515e4559455a082514e287809ca0570b748155451a186466aa27c3c90f55265605782dd1329513627484d6a4671914919544b91ce23eaa24c4e31bf5511e2858d8ea88b0354017459b8b36135aa21c257067d51062b18592937722944dd87e2930b12744c2543f914a26eaa1ec5cd106d50ee2b4935ca3bf13948ef51d185aa47449ca542b8ac64a0291ec05122ed46ee0bc923ca33b07349a54413882646ea385c43b0f6e0f4c8ce881a8e0b1c2c2648704a10f50ac84392829b1b01dc1e7868d1b19467e24d8061233d3c1e07881189d8f01fc7634ec19d8205fc78354398f6a1f8a06fc78901be49e2967c0db259d50de11786dd103950361fc86a50fc12a3e21d940c89971354265807d151e0beaa1ac0f9036150ce1d5876b10c24ae2a18c44905ed50be3b2878c927308ac124435d8ee20d72235c3af0eca0fb43da846b12721f82a16c673206d50ae3b5835aa8530edca13c78306e139a643f83c31cfd398603f807d1cd239b41e78e60a84b0ab414d8f1ca847097411054218eee1e9aa0fc7b507a950762288838a8372114a0cc7b30f1d2a5e22487089513009400991f9206e088a539ca73151128de0bf8a3694e729cc1fb8a96a82f40847f8828104fa12dc00681249393139c4e48de6a6d700dc9b54fe7810a3f9c0ff541587320c02a09c7b70f1d50463c48812a6631c7c998540f87721e1c1098374a81b1edc2dd878ea80f1df4a0353ffa7fe0482a05c445092550261de8372a80f0ef43d65405877a1df41b85403a1f222b2a00c4d509860ad436853ff8962025a9fec2d106794fee3c480e121154fe626a84c30e561ff436853f78892190a9fad21f01094b3e03f807b259d4fce3ab8834a59f057c0ea92cf02cd4fc640386d0a7df0a6c04252cf81b6134c26183bb02aa0dcc96787890b5d4fb63438f00a7d7126c24e9348a7d327fc4fe802ea7cf21a473f4917878621cc48b53e5889e01a403580f71c8e044c119839ea7c70c7c8138084a7c308f417f53df9056065c2ed53dd8ad20f3c9d1916925b14f6e1e2839ea543026c950831e90cf11843eb8866a7b3010c1b0826104394f5e18e83ab063d4f560ef879ea7a700d490d4805900a1d829e8c57d0ba94f3e02e802ea79b195c1cf53cba5420c729e4c76121e2127c96453c785aa0c729e2c4cf0e194b6634692d8a7871fac3b053c187760dba995c05d09da4caa9dfc05d09da03e425453bd820e06fa4e7c043139d4eee021912ea773047c9dbc1b507f94ed607f81c4a767133c01743df80220f7a9d8c01f093240e29d7c6e9275b24044cc53ab8526480c7fc919aa7530b748148086a74f23449d2c89f05054e8e1e78124a74305bc0e088db11b2232c459809b012a12c40038120a73f0ee41b7539d86d208729cdc25103ce08729ccc0b50216038a9cbd01b010d4e5616a8098a727097419f53918c7218c43b04969814640c40b582d112d14e3e27880a2a71b072c71a52bd897e4af29c5c22d271318243245387851a02128e9c6830d16474a9c2c68f09b24b248a484d6a70718d426e82c10ee94e06110821f03d20dac3b0537f80ee1a1c14c83cf09722474467889f024a0034976537d8ad20482916c5e70ac622a28efc563129e22cc2f3922d02f2012c8ef537b854e02129a7c465269d4de605181db00b2016c24553778c4e021445591a1a08246829bac0f90a5d4dce31a86cca6e3062471a536f8b264db64db8962a6d70ab486b809ca6d3160429280bf0a094d9e9878084a6cb065471a5363a196020a9b0c7fd0d994d7e23d825b067d4aa62ba85f725514d769878086a6b71364954523780be48da9accbcf114d4d5e0cf8134a6ab03b42eb4cbf997e15442a58cc4997f32f42ab8cbea6a700a400b80e2a6a331bc2aa8c62a69f17d40e2435f922a0d7a893c49b224d4d3602e84ed09513be62758ef8a6970f04249534981e243a29a3c95713594d160fa81f7080548ae008922aa68706f40b58fdca6830124071933f8052088a99ed22b00cd4cee0838b14a6730aa404253378b9a114c41c53358a5e25d2999cb6d16fe0fa45ba5331856a4b32997c64f0e0e0bdc02e852f095d3d2614b82a31e323d228adcf2b1c85315e3fb915a98a3312c6288c571c620a4471d4c57852e0aa478f4c5198960aac14c82af1c55312e6258c5d18a20fa462b4c4b9896314c1f88c4c98970fb41fb8c4a9ed301e47b44f1985363c62996c0ef01d600ba995c6f920714ca6106878a979f3fc445984e5179d4c9e38e92cca64b18b47a95323a42a265445a800323c94c8607a802e9e5f19542574f23855e0ab47914f2b9e5e3db41548f2a9e5f0a8c14f8f2ea0e70a747184ce18f664b4c3f1896513952f6e218830b045641ca5ecd32119c22f642ab8bda99c315742ac8ce0a64314fc2a2854717bd4c7e26884bf0e3a1b2a941c76b2505271645189c4933726bc4cd4fef924626ea66dc4d1098e335e3cc87970e05335602f903897ab02bc4cad2151fde26524bacbd512ea33542a1853d19b5335666b854f19c125d62aa89750a92335298ec50d26214c6e15387130d553e367c688aca63300dc28880af26224c5e2ac80c8a62b26f40905313807e01a2988cb09261f406c2c8530d80ae12a2985c44f05f1024e14782d5063e) (ReplayFast.packedGroup 6 0xff4a46827d08c60b9c3ef89651209464e0ce82b923254fd6042940307f9486e1a48343006e04dc697850f27ea033a8f7c01d014547164569019288d464ea3081411a59359e2c291ee9a7334e48658d76833b359c30e819d1afe486c6ae86351b5d359e0ce80372852518c26c91931a76003c1518085115e227c4968d670da61a046bed4851add359e15183450686520a69dc349068a00dc6be91c51a76020c45788a7113e3fc409284b7290a359a8e2c11d28f64712a31d1931b42432ca318d3d026e34ba8c9d429033a35fc6c3c00f1a9649f4a0191929a5735dca318d2a9a5b34b4a318d86a8c334ec8658d86a853067495984d9100e1b4c3408d7f1ade4bbe1a28347006e0a34a449386a567368486594631a7a050469752b1897e4abe26886d2a38b34ec09b8d2ca34313c40ca8efca03b0064016821c9fd313c40544dcd86c2087a6e4c0b70269367e25d84c90da536563c383709af310ac09d83e49ad72c048e24d6580ba13b481c419d833a33ea6adc79b01f20e7a694c7470eaa18fa68fc12b085534763fe92ca9a371e649594d19868a0d1c01b8d951ad6356c3468293291533e6271901c966f00dc6b7800f1b9236ea4dac47b067d0de60859142833b51940ce8d208683205c5ac419d833a0de41a08037001e37246b743798e5248f46e6419d868206741bc8dae8c27205c5d0437989b20c0c1bc837d068a0d0ca17826b1b3e0ce419f869305da23dc59b8b6716ea0934a02942911ea2ddc5bc89b525610d06a328d2106821ca46bc8051068a0d1c01b903105a2184c6b28d6e8c270d0438f8dba8683067440384d928ca0d141a380730da24b343409493255e012c1a08dbb1a365264142829305a2346412e83388683201c26c86d10d0213241a2834720620b44a40419d833a1ca46d7419d868251940ce8d1d234234648a98d1e833b34a4a3190cb068233e40ce84c509921b3c368877f1b3e34f4697805100fa010405b802f0c263ff431f4d9f8da20d141a1826b11fe0ce419f82ed285225cc5b34d29868251946944341a8ca348467c8da106821ca40ce8d7989da367a1a0c341081751946904341868e0d040ce84c90d9e1b4430e840b048609746bc8fe91ab90d06a3190cb068a0d1c135840b06721b4416884c90d0252541a04d3781da046267cd465097633e469b8d28a34300dc04188af125a0d141a182a928c2100476bc61d0f9a1b32694c0371b2634a491e8dcb1aee3726a46829723b533e625d946519f21ca46e48d37833a348267bc369043d0676a3190cb068a0d1c028819d20620b44a4d834180a2028c818844f068234e467b92ef1a5533e6a3284bb068a0d1c01b8cf90d9a527486594631a4201440ce80a32062102c168844f1a6e35963468285113e22bc0414d37868234e467b819904a9102e1a28343067e102c20d8b6699f3519425d8345068e00dc30e8cf91b9248848658d791a4201440ce90310d1a0b4414291a111f533e630e946509760d141a3862d04d618d46b2922121963b5ca43805120620b44a4d819d80a2028c91e834119f234dc0ce8d44a90f0d1c1a180372922346276bc4bd098612ec69c8d2b1a3602dc0208051005e3b5c8184d65868a0d0c6b28d7705262d1419f8405168d1bee01f86fa82f700ec0bd518980ee4622a06c76d281950ce18b943293930b944e453dd85164f72235c85708d5485e2b79216a47700ec91d505f851a417a4d0c4ef134126c638989b0a0bb01cc82e542f856a521a843c3a9210d4e8e2b493a2951340bc54453df8bf64f7a958c853285d3d261f38f489e470a9c7914f19854e3c62464c2af1191464639492b080bf017c8c848ff856a23fa0f2c34703c9433e14790cea2ff00ec8bf546d8c3251b2a2dc4dd28b54676222919ca73301049cc539b80864e6aa0dc4352835504e21d9412a7f30ae49fc4f2f89d63cba8ccc18d2331528e27881a508a202a29fdc41927f550a620d9428a5a31e0c96854a181e24312898c69522612b7e3cd8adea0f31de483c549f89921b42a4ec4d91b41526e3469494a9330d141a394978d1a0a0aa4ac2852927227c457927ca9230a4c7f3521b806e486a5d3cba5170a215c5d353f189b24fc2a47c481067d3fde0218ff69cf339e410f548d8d1a5212a45c08529133fe414154838f9a10029d2c8af0d1a4e92a3ec2e502f22722a32d48328ca51f469e548784d61ca4021863504421b343fd801f28fe01b2a30c037055251840425465a8ca3682a42c345068e0a5c141547d828651f2a41c07506920d141a392af24fa22bc453889f1fe2047c092808f096e52061428d6ea8ff42ac33f547d9a5e51ee287945f806e0d241a1945f24f951e6232831ea8ef110c17f54758e961eaaa39c7130dd1486e90d829f28c322bc4749460a8e3158c2e1546f82d604d2a36c7c70d313e367c6927ca8cb5194a318d2ea8d7229ca34c94f0b895196a328dbb068a0d1c8658d3d026e352c93e88af115a227c80c912b096e35bc1728284a8cf0a4c8c351938546464aa32c075255e012c6cb894d1b5d432e93e90cb06920d148d452af86920d1c01b92af24f941968328702a847010ca115463806e0d241a18b090a22517a9cec0492739488601b9221161151861a38343006a07faa2fd10f115551760928d4491bb431c46e5193868a0d0c22f83fca2f70a848bd518fa31e))) (q (ReplayFast.packedGroup 6 0xd261e78348a17b117c88c90bd037953e6343828f0d5553de1689342881701e420554f585ae526aa79c243044553c634186aaa9df20b43e554ed85ae0a2c18f54eb8092532aa74c3cf0501539e87b82d12231498622f8ef30a9e06f27eec04304ca014403689cf021649a47ee905524c1539680c8e82a9c7108c111527f872a49faa70c5dd0d5d537e4c1800529bb408494954db87ee421a981d303023d53660ee928ea9af02ec01754d586960d3c11154d383be263c3cf54d1872606aaa67c26104a20e7aa66c28f20021e7c30e81dd29970884111836905955326076839ea2330a9488c54c782e63bcaa62c9c10fc5530e343829523854dfe2b4937ea983170492c9038a97f01f40cf80b7026a43dc8cf94bd88920be2a4dc28b293552ee27684a901e240e4329849b00fa1a1c14790010d5618743e694b902320e7c0d290f705a24a4c0ee802f01aa088aa5cc38507920f0417c867f21ee1cd42e585d31125529e0218261294d52de18f90bd82d642f2a5ac02904394f362549039139e14ac9e642f5834a0bd487b400b801652d4680500989da4022a5ac00b0f321e6c02884ad1b3952a615085dd0d0e52a480054b3854a451a8f7c4f1033e47bc09a54b189421652a57c1dd295b2b7c01754ab9bde45ec7055001851e4002a54c89f11d24a9418691c2a92715a42c8400b8016344467e807d00a200fc792cf2509363662005d493001637f2a46c1c51dee165a494c0c7218e24a2a44c2d70dd54b06341871325811bee1b4842a8017524c00586fa91d70a8434388eaa8f711942f681c083fb0d4c068400b9ede39247cd911b2912090c13284e109e213cc7988f971f3a0a848bd868303fa260c005916528f65232113c253044d529605d813491d75294a4841fd807a189c8bd88eb03f941563289054a927524c37d54a786ca08726fdc2d7051e37eaa52cf872385527e14583cf25b245a41a4549d8bba1ab22e1c1730ade170a8d7c0770ade46bc939549b88be0f3c18f9417120d526667d8cff133237caa4ac511232d3e462b185e71f21524e276805d2072194c7e3930aa2cb01dc8b24dfb966e3e1c8bd4dc98b0237224ccc2d7051e01e4341871309c637ec374856b0ada26444cc8a2511f224348bd86a90f3e4f5c18e86250c3e07844a5c94b0495524631382a10d514c2e71a930b25a91bee37d84ed1f31523676c81471f291bee37d8f98a9171114247548980a200fc78593e51db91bee02e84a92072395437d8e06a90f017481c84a925121bec0218e2ea90b179c9168ef71de5520e3748953130552062878ddea8f73d548be8f96a8cb17cca31c463038151862878e9ea8bb143c75254298a1e3ae2a01c07d00a2010c79252538436494a9d2c21f21420cfa8fac01523e94bbe1a5834f04494bae12d8365043d4ace7b083cf1dcd4a0614b82a91e3949260b48dc902c947fe01b91ff2437406c04241a380b2068a8ffc5690b25464e79a8fab166e3d628b5c01d026943ae25f84d10da1432e02e8e35031e43aa804c7990f3601742574d6f856a1ca431a825f1a36087c1a58d6e9b9713e428b4dbb806e0f3c9d280849b530bb40c980a09b0f099c0374d7da5aa0bb4174936509da01741339039095201bc3cc8fcb0ebe3fca6b7c97f1ade0ba41768d6b1aef121c134833e9adf40c477e833900b2064c12b4d53821e450a6a2c2b91a87201c3664d3b84ce4b5417682e91c6a13b424d805100fa01041bc91431e4a044c8b58d5b1a731e642574267a5aa0bb471a84ed247a01441358267207212a43a980f91fc134b624d805100fa34ae79292889a330ae49f84b3783be4922482c4d923fd226e26c86cb09a216ba3efc4bb293d1d0679c82931eb91cf66f98e051c16102e2b1868d25011006394937286fb096c6e6437b8ad2158c77043498ade05cc091434780a20104804434381460664875419d881634ac0ce828706920d1401b8085115e229c44f8ff10686361c007921b1a7a049425b8d7c868700dc0398347069206741438085114e226c0258d2b068634ec8bb8b36868706741438037010a0d1c457892d113e34ac68c858928ca0df41bd83450d3635bc13e949905ce24144b287410e7a0d141a18d4b001e10041fe84630fbd34ae68c8d2b033a0a1c1a48345068e00dc0398085115e229c44f8ff11136012c6b792ef04fa526425b82d102920d241a28dbb1a7a3f740b581269a57067415c8d7e9a333464696803700e60d1c1a4819d050e0214453889b009622bc44f83451a86432c6958d390f3e09f46a282d125d5350e01b8073068e0d240ce8287010a229c44d804b1fe222bc44f83451aee4bbc3cf827d096e372c1688fdd02d606240938d429a5b34649598d869a33354c6968d7f006e01cc1a38349033a0a1c04288a71136012c7f888af113e0d1415a91771a3234ac69c9485291a12dca2e4d2b806e01cc1a38349010a229c44d804b115e227c1a2818901420b4409b827d1a5534b60ce82b928c204dc6964d53833a0a1ca328037010a22bc6d494610572354c8658d3c9b5335fc8c99465033a0a1c01b8085115e354c03983470692229c44d804b129e227c0078d931a9635bc59b8da9290a0bc4279871f0d1e3f7438485630bce12cc0b588150b89364e278819f0145354e496889f050e1d041be837b0e7a0d141a383430d36364c6a98d770802) (q (ReplayFast.packedGroup 6 0x55bc00781a529cd36fe8cb8f5b225615842b494bf1d99243e04094cb03ce0d3c0ee82a70f3e4a3c6e08f9d05a20e7c87b81a51f66465c48749bba6c63ee47ae82d7114b471ca66450985a6002c01b89a326f622b446f88af113e3bb42ee88a70c3e189430e82a70166010c040850b0a122294132890f1ec23d64341871302b6003c88c82d1028655bc93084f12265243ea6581dd0f3e4bb47d5815b02864acc00748a5854e4d8c7dc8db31b5e3c7c7ae42d3801602cc4d189bb04ca00dc9bd88af113e1774153804300a201f403682d31a6234d475c8ea51d5e1c4c3cf849b09da12a4a5d94ae85a703fc00584a1006e4dec45590c7115e1774453861f0c4a18740f7808100e6517c91d81fd01a202c40f38353043e0b2c1f382d31ec23d446b9868309da12a498d80f10f9a04641d094b906b63d6c48784e311490b4e01b937b1156431c91d800d28be22b446f88af113e1774153879f251e3e746df82d105a643dca7c816b061e06f278fc2d720b6446478f49bba6c63ad428790bd1f31268e00580371e26268caa68db91b6e010c0288037115622b482088df0946143c28585530a963e6c7db8eb71f5213b40a182651dca01b40859241038a53040b5817308ca43dc7d88fbf08a243424d1c00b2aa2002c0598f131f6e099430e8fbd008600dc0408085115e227c4d18eb71ebe49bca6549a3806e021445590c7115e227c91d800d05eb1e7c7af40b3801653ac0598651006e4dec45588ad2082237c251850f0a16154c2a582f525ae36746cc950b1f2a3f747cb81bf02e6050c76c42f59b6a36c47cc8eb51f4e0bd40a18faf1dc605cc0df40b38166194678892d71e1102cea75861d00160a9c279804300a200dc040937b115e22ac456889f218e406425080b30e1e1c5c4dd92d704ca19fc6ce8d991f3e01b433c87a10f4a3d4432892511fba042c7cb839f0a66465c4d190f1226a3e52928c0ff1d5e046406480ed001a55ec77e49bba6f622b480c88df115e227c15384f30086014403e8db51b623e6424d84a913763ad417a8faf15be17ac8cb8f5d005e3e9c0ee8143251e3b8c187926493774dec45688df1156431c457889f054e014408380c9001a3d7494782d1061e4d0a059c4a1001600dca75937b115a406446f88af1dda1774021805101664b5c1328d9d1b2e366c6cc806d1ea203fc82d94f7001e0b4c7578fdd1f2e465c0ad8f9485a700dc9bd88ab218e22bc44f861f0c4a0a9c0649509001a02c416940b3806e4dec456901911be22bc44f85dd0c3e189415384f30086014403e8db51b6236cc6d78f99093612a485e8eb505ea3ebc56f91971eba00bc7d3868720b607740a182831dc61ed41e7924f02e651ec05989baa17b36bc6d9803726f622b446f88ab218e22bc44f8eed0bba187c31282a7020e032485e9509001a02c49288f5c9e3f1a1ca3c8f1f050153ae7cd8fc71f6d43c633f86790f4219441cf94eb134600a4268850521e155ee168928ea9ef117ca7b9118a4a3416c169d28f24460b4c3da9250a883179ca20557980a23fdaabbc3cf282d4f36028951b24210bd6276805105ea4f32452c56d114955d616894c2aae7050c769557185363d12ab7cf5b2a863b32ab6c6871be555ae75a8faf22ce3b8aab4d539015238140b5818922ce37920fec61d094207f411154d985a25362ab3cfb11d6e3b946959166aacb3c548019563931a22c49bd55619d8643daaa2cf3d2a8a3b22aacc5dd2ab14d8e3898fb8a49f4d8c927555f893e07a4017555d8c4e3ce2aadc6871eb95566313917b29523d82aabcea529863a7aa3cc71728f155566af8d631b2115b6345856d1235534ea698f5eaaa715ec09a5551851a3d7aaa6d3871ebd521e4e3881aa05340a49bd51d387da0c7a344c68923a550fe1db839ea51319a43994f1fa8721ed4a1f4d2b853e0a3478f40a799b642ea005c00b290e04e4aa680a71c1237f4705805d09da4d9481c92d50d0619141688e051bca51243898df6814f521c03e8051007e34ac7b7800b290e04e476c803f2512054c0a880a6a51336dc9448f9aaa9b5534aa7cdfd00ba2534703554d8016521c028803f23da071c034417b8ad205eaa24c0770ade5122aa4c05d2a91029e0078f95014e552e9bf8f50aa9313b481c9547a5aa08f498554878016395caa38e59290e38740c48dd11c9213b486054878d0634446e88e4900a2484c88084ed290e394c70a94532a8624f2aa3cdd11c923954028894caa8b1a0caa1c4e322c955062fc8575133954fe3438f50aa7b0f3c96c553baa523d7aa9cc4f1032a02a2a9bc6fd0dfe19da695c49b1a5554d6a9892f3239154ce81a83e4aa6315a48c6552fa1d2177a5cdc11b173554b63cd87970bb154ae15287dd0d5d54a616b868d03be461aa93c4ed207238d43298193031e47866c891e0aa4b247c4c85523a142088a17ec86d05f9548603e849b09da4b5471a819316024b7411e951f95be12baa8ec0512471546e0218115213d546622184909e07010c781551788860be2a8ac6871e8939be1aa8e6eaa27410c356551188c23c5aa46c7dd2919543e1a49111a222531aa86c71329d943ce3cf90f329d9542e2878eaeaa13143c9185507911a1252a82c1070389540e15287dd258154062238838a9ff24bc20153c98fd61fdc9e447c78f8e0f8aa7ec1730ade1712a7dc657095d) (ReplayFast.packedGroup 6 0x1ac02b8e849fbb1e543cb88969e3f07f47034ddb9b5a419a4d1c3f7168907f624680810e5a07f46ed826b067e268c78f806f021e41d434d8fdca0eb0a1c01b90d720b7027428594531d6136fe6df8eb928a2027278fc48d0e5a09ac19f869b010201bc4cc810f1e7a3a7c34184e71e3e3f760aa82cc9e3f0a1c04080731e6a466c453891b0ad23b2409d82cc9347376c246872d04d6458c0fe8e731346514c8d28e5c93470b444a2889f134537ae3e68ddd902a22526edc1fd0e7a37bc01b90d7013a37bc6a78e03029e52026a7c03726ed18be39684eb0c9e18bc66a8d4f04ad1cf6156829b1bd507f6396848d04be07f42fe8c570e7a010c9c991052016053c897828705620dcc111861d006e021445590412a16128a39ec73d053637ca39ecdd91a0233f439e8e0b0d0600dc6f98e0b1ba7139c6bfc2e5137d1cf612f8dfd0c5f1cb46bf41fd84be1cb424680810e7a010c8b1939300de01ac805912f0562043c00e805503fa0c041cb838d0892113c8b087a124f2088c31781670e03359c09a41fd81021a6c396873d09be010c12f806b00aa01bc087810d01fe12349c982b1050e458c8059105006e0bbc00787010fba021445788ab0bba431c82081fd0d5a45fc3438ea483fb18740fe8d1b1a620e7a39ec25f0e5a123483a8dd30e79375e9ef852b073d1cf612f872d091a0cfc19e82b105a237cc343803700e6380c00786e70fba379404288af114e22ac2ee889f0e7a431c356928f0bf604dc0c684a1001a46d46ef4dd39ba6123412f872d067a0b4419f82b1006e37cc03986871c06003c37380851bca229c8cc8e0509ca45f26eac085115e229c44f88b323c64a3a6e9cddb1baa1a1c12f872d091a00dc19f833d05620b446eb87dd0dce02146e988af115a46642ee90191bba1ab42b194b08e03010c6d18da71fe6019c8ab801b00421e941e58367043254dc33b88910e021eec4084f0385620cfa6dfc50b1f55360e2858f588c6f18dc3c1821e9aff13ac327894d0cfa335403087a5073e353e17788290e09184633f867d0c2219026a5c6871ce9268ea618e748dcf0f3ca0b91d88b73090c9fe42e380ba12a2059c17328f5002e059800b1ef502b61a9821c801702cc0058037015a3c9c15682e31d52142686b945285c7002c05980ad1e4e0ab46fb80511b0a360401b91011ede3de477d84ed1f8e12a481c85c11efa194c0428683114e22ac820809d0a161b9c7ba839f1ab6050c08580b500be0b8a056c0b30016268cab880ac85c73ddcaa18ed2815b3aa42878df7008601446bf8d83006e14247b78f791df613b47e384a904ca3df403680830d0603c445788ab0232177444f90c720820e841e4923b0946003405680b10c3a189430f867f1e8a1c3c976928f0d561ed417182df0b71268e0598df71b0a3604781804300a2002c7b78f7909da0994036810b298255c40598f791ede3f1c7be86831df6002c01b8081010a22bc45388ab115a227c82090190dce128c30e89a31eee465caa195731ee9268e0d28f452996536487b46e7806e021445688df1156410445785dd114e3de47b78fc71efa1a0c27684a10a161aa47ba871102863dfc769954324823ddc0b594a321a102ce4d18e091346002c05986e6914b416c78e46e7aa9e00dcab194aa8167268caa7800b054e268c0598037114a382c34187131bfa381c6ef805d09da40e4322937b2ad222bc16885dd1dda265c18f931b0dd21b9c22b87cd09c620544228e051c1a17ec44a8667112522964d18dfd1c16017427690390c8a2294a4c8e04914b1c4c4d18dfd00ba012400582a7016600dc040953905a24dec6f988af0bba3bb444f88a49347268c7db800b0166268c2848db91b6e484c6a58fbd09e64844860826d02d606246a995669a97002c4d180b30a123cec14f921300e6352c7cd8e3502d60624ab34d4ba4263ec42718f3b026e3b942b7953a9377550c8ec49a38166002c1538051006e4dec45788ab0bba41044d184a32006143c880950b1d6a4b5ca1449a3806e4dec45392130c4e142479b8f31133238d40c495448a13484c02880432a365474abc810d1b6a36c4a908f98816702ccaa780b32a9237f2059c00b010202cc28489bb1e764f4c457889f29d6268a4ddc03726f622bc4dd899929523d7496b8f509333266479c49bb806e4dec15388af0bba400caac8f3c8a131424a75800b0166142479d93d3115e227c04089a3a9a63ef2284c00b01660b4c01b82a70c4e55749bd88af1156227c86385091d3e48ec0068f311f8e3cf43cf8f1c8a13002c05982d30c4e5574028808100fa3c7416485091e7a266696b8f308a131a1c020803726f622bc44f8eed0bba0a9c38982d70f3e4b6498d9119063e0c740ee83cd0f9a003c79884570486126c215944500d90b4e78986271ddd02ce00580370166268c15382d30a124dec45788ab115a177482088df2006128c28585530a9650a47d581c508be243e0ad800e8a130a9c01b956485a70b4c77a89a305a63c4413280b31e2a1c4c6a78d4b1aa23534005804300a200dc0368f0909da40e49bd8645115e26642ee889f29763c3a066c00d03ba0332169c2d3001600dc4d1937b115a4064457889f1dda1774453861d054e02cc0218051010214244e789bb04ca532c036834f03ce042c4878f611aea3d443418713073e36fc7ac814302b6))))) (q (q (q (ReplayFast.packedGroup 6 0x4546be8da9242648f417491611fe61d343ac875d0f5620ec7e9848d0cf20cfc36281d51129559609a8166aac7458485587deaab335f47cd4123823e048c00684b7050555360bc84632a8b17d40e0553b88c60ffa9bec50f0a163af2127c25b049e0e7a4dec16f137a4df2a9cc409026954860428ff91bcd54761cc83870231542e940800ea9d70ad4a7552dda5ba08ec1cf54f78ff617f444d54eb8e52097c9d2c635274a1002a73c33706030e1c18054e1a5ae3e6a180c385060112ce25884b329b304940068282a9a70e6c18054cd84d61ca415c948ea997077c6dd521b806e486ca5fc7d7219152ee0b98e64a9730b4413e54b183360e7aa57c2b926c1374e3468dd2a95717bca51c7d70b2d52662be85dea8f718d478f545f9e760a4c7af54558fd21d82a28c80709b21b4aa25c72912fd4c16273856f02fe4c126a1c7291a854916020806b248a01baa24c3c902315116a3781bca87f47e43d587790445228602788a0a567111c38452118fd62252900c72d1e7a003c6df8f3ea27b0bac89e51db879234da8ebc7990f2a19f26e9c0371ba546d6241833ea31f0d2c1a7821ca27b0bbc1cf4f2180b21114790505582de0caa790cd1b044637d61a5943e9aa71cb40fe473d85624e722dcc05b20a90cae1e792ed001a047a0fec483066d073e40a913d109621445ca411b8236073c96a8f99023607f47fe923d006e01cc8c79211240216246a98683285647620fec11b039e4b546fe41cf8236073c6ff8e07039f046c17882d100e6073c90983471ffa35f47cb8f55231e48442c485631aa61a0ca158951114e24048cd9556839f046c17682f105d21a6c01b80810656097c0fe848d0e5a44cc7818287039e003c6fe82d109da402471a90cb03124aca0e7c07d07120e2c3d2916109da4d9471a805d0312073a0fec32b03fa16e2308ce351f3d0cae08d82d10d3600dc30882430e7a37cc5808d5f06552c0631394c328964a92195c32b04d20ba45808df19c6a37f2308c11b05da0ba40fe869b1e4237c43968dfd09da4d948048e3505c6063c297874b0ebe18443d28d6a9be30b440fe80371bea37c48ed94c29e4346d439682ad05363c820e7c49b0f4a475c2fe81cf09be0f2c103821704320d940178677018219343ab85030d32135a580c193031e2c047f087450ea21e549f9c6410ce94d0e2c384d6a603102c8ec52b39ae21b9c69f526f87924582899c25f0e5a0cfa6ffcf9900a236a491e84ed20124b546c3903905d21d4c7f941fd83fa046c01b8f9925aa0bc47dc936525aa3d747d782d1102e138c9804dbf8faa44ca1bec2b106f9242e30e8f1e83fb37fc2c4811b240207f49378dfd247a242c6a9c11b24de37f491e826b1aa6463c6df8f3ca4df35f47e38e0aa40348046fe92131f2d48069b28d7d1c0946d614391b5067d37fe08d8dff247a430e7e38dfc9bff20f408d92012af237fc7028dfd1c1613b471a92d500ba40e434187112185480608d918f2422382c3889200a423046c9098d7d1f2e3e7434180371f2a26ec09e8ed8a40320f46ff8e051bfa382c34184ed1c6a4b5402e9039218706241688645289237926ffd365218637fa8c7c11b055a0a6c6f98d7d1e6143c68b181cd0141430e2fc91291da206542ba84f12342016487485db05da4fca7f5d19b218645fa397c6832401119e488846683fb138c908411b83fa43c408d85b98b721cba08dd0f102364acc0fe872f0e46097c7f5804325ae36b46cc8d9d231d3fae12f8723006e37f46f9864f1ff6253434386790cfa004430e91f9043a0ac400787d51fd61ab2919c2b1066d43c69198f391c0e3e6402b9101256600dc878523382361c8c9198ddba5ae01c4805826b1b5a043408a8d991b3a0e7c4c58ddb048148ce08d85090c4e4acc0fe80371c1a37cc3438085115e22ac2ee90410d5a02743ea948118eb05340074509933237ba08dc11b0a12242e705872f24c23e72284c11b0a121cbe85e8e068b7338349308f9e8a13046c34192b3006e14246e9926e8a13419c6ec411b82363cf470585091f71046e01b81fd256648cca2286830d360204485872f18ea381c7cc811b0d52015c1668983130e4404240902111ce41042dc945d0945242e34192b303fa242c9a186a90e223d8c7068de7234e23eca2a8ebaa68700dc4c189872042410490184a31be6469ca2e490b8d063a549a18711121551163418f3f0e223fac354523383fa4acc34180370c4e37bc7398f3f1e3a139c38882e51e62015c04288af132e33e437492331e6d14269598037234e142475c53fd9286230c0684d05a9c222ba63ac7111f75046e34d811b03fa1cbc959955d18ea34147dd53778c8219ea9a1cdd928a6469c72e52b385360ab47ae8f1d24df37cc9308f50a4cb12e480c8594a4c3097c9dd525180ae12b20c5c18b08a948463e9868300e617942b1942b256a260c25086a69a0b1c447dc4d039a0a340c1cf51e3a46e14ac25746a78d061c4435351c78faa1aba8dac4811191469602b8066a2fb382cab68711227d16e6a6185b9254944fe3ea8f00a26b23e481151338e2253c286bc7570a393c7e1588cf69e07120478141fd83fa3c7c86b82ad1f32015c89f8f38a1af3c7c0fe90d6a1e3142475a50d79f3242f402b9101006e021445590411e72514c75a50bd80860974035907580ae3e62833c04304ba) (q (ReplayFast.packedGroup 6 0x17417190390ca62c2445388ab218e4104a618e03285645fc702861d0a560df476181072a123792a61c0311bbe2c2445590c70066041ca849497829237928bec8ad203217c42cb4343801e097c36b80311bbe37446fe8d0119fa00cc8be82af010a13b402e8e0d11561cb486390412902128c08395090c3a379433f87a506853b0e761839f05da02a2a3dc16b07d206f2a33d11b28c3406c2cb53258c664c92a2fc0b702c9517612f947aa4331ca420086350cfe4bac90c5429a7de37ca9f2c19f0151027e04f88aaa2fb0abc8be53b9913e4a3a44dc7fb11354ebe3fd86cc8e8305cc939856f0e814e9e1e68134a2d7077ca6192ed05a20f348b580a89c3f0a4470f50f991f623f486388cf21f24ee4713537782e6171295bc16b271d49be5a293c1161d48f60cf8dc89c3f0f3c70f52058faa54ea353c7d30d4d4806006828487670ecc12451fb8fba165a8d6c40b12b2510282dd05b24e546769f280a2a2e3466c685cd0b1159446e01a9338a21f45a48c150fb86aa329286cc0790d1a077ca33506d815e389a82dc5c312db234c4b64ffda312256259bc68d275e2cda7f3c4c909764812713c03906aa031a70fc1df292d37fe3028ce89b1b15bc1e78d3b83be1a3414893a7230526d61aa81fe868f0ae44da42d386aa3f9a018c0311a760d1c7cc403180620b4c7fe911b04d63ce2169cffd05a638ba195c2990655361e8b4811e84cf138c2b180af1b1900c6018803f00a201ac13582671f31342e80c92f8834713c40d14b01807a0a54580403180620b4c70a8e5728a62514724889f25aa55d471c4031a60e0b4c018826b1ca9342688788fa80634c1c16980311ca931466858d09073d00c601887291b0e0ba462880709b0f1ca402880311b524c1c169807123ae34447f947498086463a018c031260e0b4c72a47419196259c2e2403180623b74174874080634c1c1698e5509da00c4143923d04d61ca4a2583390c5a3f4c394826b0e9219f2018d30700620b4c1a38e54813f41042514031a60e0b4c0188edd05d21d0472a403185a64c1c0188ffd00a248f427084c709da13c47138f971f3238547178e591c7209ac394906d0d1a01e40ef806b05a2027c8c391af002a158c70f905b02d100c626c8051247a01f401884f1034615d476e8b0505d200643a084d71f321a4432d90388063014491e80311dba028c17487411f32361c171903901da47ea018c4d91ffa4c1c1698051247a131c26484ed1f3209ac39491d720da01bc03582d105d200c48b08dff0ff61b2c30e8e391c2a38bc72c8b3711f64104807506d84d61ca4a30806e9c2f142c70b4ff980f2077c34691ac9afb4f040374d1f9a3e0582628c0510142073419e4809902e2e621bcc37922e120166ca94270d991fce7ad82931e6d1d4609a813b11ed1d2619f8e690fbd1d06135872923ae0144035801900de0d1c91e807d014603b4ab4811905c649ba19ac5cb0a5d0b4e7fe8037247a0b4c7cc92d505a23ce47dc87411eba02147fc8b3685a735f4028923d068e09ac037874905a60ae439491d728c20cfc174847b0906046407680a31c6a558a169c74904d601bc1a38d7d1ffa00dc91e82d305a20cd471a80ed023211ec1e487510cfe0cfc30e828728511d46135806f068e35f419a8e3501da04643a4847b00a213b481c864d05c60b4c17682d11ffa1d4439683271c6a03b408c83bb070603fc01b808118a220240d58525010a22bc455889f218e41b40b088050fe60f34215506d9dca542475b4805aaae43eca848ecc8fe71fcc402480981da04641dd819f1a3e14bc3a587570292202219ac2d31ffa09ac3a4806f068e0cd282dc1350812104419f4dff87921814ab643359f360b4401b8c51066a0214455904120b63cc219acf9b01fe00dc62881491db2021445788ab113e431ca84955685a71d24028826b00de0d1c6be8ffd006e40c496a80a128c213c47cd80ed0e1e3e5c08c838508f606ac19a82870292021445588ad2082406482d82d31e6a525474f47518f2a1e643a2875126ed3146a12945e919317cc7d242d39dea0b4c78990d91d391d261a38d7d010205a46be88c91c6a13b491e805101023ff41a3826b00de517416680ed02320f0419f872d077601ac00c807d02be04ac096874918a1202e3a7906c8e9316b43dd84d710161d2434c48c9a8ba09ac03783471afa3ff4040805111920284a30872d233a0b3419a48c9a8ba3e6c1a38d7d1ffa00dc040923d05a20ba417688c9059a37fc95b8085115e22ac2ee889f20824804a299556aadb42ac3d5877b0b5d4ade028826b00d600540378347247a475c8b0833f079239a49a5811911161e8407680a30976131c2d7851d02be1d5c95b4c5198a2003aa2ec05104d601ac00c806f068e35f403e945d09da38d4171956981da1ca408c83c107920cfc33f86b30d8e135c27f85d10a5d55662bd815ea8bb37fc135872923ae01bc1a38d7d00a248f4a3082e928ba458414383c90232486407687df014551860289558a8bb37fc26c826b0e52475c03783471afa3ff401b8051247a0b4417491610792046490c80ed01461324365861d2853021445788ab113e4104251945d28522cdca3055679fd634c2aacc0a1067a03b4878c3c1023137fe1a3808102d235f608d80512ab237fc038872921e2014408d95591bfe09ac39491d700e2) (ReplayFast.packedGroup 6 0x57f622088f6a5a7494c6ca524d8f6a10ec969870b13960a3c92655fb8f6e248c87383d305ae10f24b6c52312d955be0b78bcf2add516634b84d6a47f05e491f9459277957e683292caabef05e494a53db89e60144052806900d656bc07793da8fcf08343f347678ece1e32afac7c1106557ce1b4939a8c671c9c319501780fa13cc80b55f19056113c2ed55ef8b4a1084407476b8ed64a0ca2ad24d135918cea2a920f0fea18cc36654558d9e1b44319862d28a957b61e7834903be45a4976534399460fa466347558eb61d542c34f8787861eb2760c68703be1ab47c382828c3300b40f6875b0eaa18649a14e6d9d8239b2af5c66b12693f4e36b8fd2894b2b7c01784a501f614ca7b3c9c725053bae7c98eeb079e3d9aaeac1f71e71234e4698962a8e3062486052f3979e4f0a8c1c173210a49f24b6d1c912da51c2856c2951bcd3fbe8c192f32a610f563da87e11fde0f523f3c3b9284d1f963f2873b0fcd322e1fd83f319153d3e3b590ad250538ce2349093250538b67198e2c991f0fac1fc83f5191d3d267a48f4ea873212caea4f4187e250e22dcc29f1e81094e12985b89a870ae46a1535f85624d7a865d009219511ae217846a9363139c4d853d585124f52ad9c6312b650f4e21d83d2a517010c94555bf89ba56fa92bc57d24ad52be39594aeaa83065caa040a789de029a92ec77b1b95100615a840081eb03d492e532f89d64cba4b4c4e312d108c691b8230a30f01e48c35381a9aa4e02936c01524d957a63e084d6a9830b745ae5083a10649f2a5cc4e500ea246a8e6c057298146262739189114e020c000800323993db61e694b9220d3d3e78c8f4f051a3db2af3c0571fed57968228d68a85718b4a1555b383d21954ad955e3a0ca0bdaaf0c70320ca452298dc6832635577e26486caa2fb142c8be927c9a9f0ab46a7529589ce4a52aeec7d30fba3e4a66fcbd30aba337aaedc2a71a5544168828265002e50fc33f55d98a224c3c8cd4b5196a62d5c34f8b50a9c7538c1104f2b8dfa114441a4f239e463caa00bc01f002e01aaaebc50b0bde318a70bc56309ca01d47824cf58a1e385a678c443089e076a668cba719a233c467a95d699a3211c427884119a133d6430884b19e9575e423883f199933d642b8cf4abab20fc4248cc6aba70e443af852e813f00dc04f8084928f00dc4a384a2a7974f2c04c53bd8bd64ef2466d273015e2334ae8d0c724753d360ea80689a17342c58449b7a32e3d344b18001136d375615382d51ba9573e0039120a89b160403f849b289957364599012ab973bb418f55c9806e01cc2b4891b114e020aae3c8d312a1364e6c9819f23de016ca5e8efca9671a0c38994b2ab8b1c4c88c4b0d822e2c32ae1c77b0f5957060cf85daa32b17ec8ca55bf85864c9e3fe9326a82f00fca2d52a989b24aa27f4c0511fd1249e1e79417124e0ff230bc2390c2e1972a94c2892a511eae1e1877911161eaaa6dc85729b556f61ad8915049556ee336902e99a756ec6698cc5109e33b27a0c2a905263d02669c84d10ca334aaddc86110be211c66440ef81da03bc05155b99d7e2e3c5ca853b170d56de41f8b82ab6b073c5cc55b38d22186aad8c29b1ba556be818844f01454cf6021933c87a71edc1e955ad808608841dc94cf1316535aad5c4d90ff64c9a865c4ed219556a61518084a9b3140407a80c096731dec3d54901967e2ce41878b3291a7234c48094d8ab4f111c22087caab4b00143cf55a389de440aad0c2b504be18d410f559f8f5619daacec28d1ba54f3e03e834f06a2126c9e7559b8d1e1364964528b869e0d2c31a928aab3309c40334d698062002a6acc9ed13d20fa44f84d579aae35641498d689aaf0a7c1468d5698a30a3c6284d7b9a2e0a346bd5597857e10aaacac51d0b5d564e41d888e9adb04b40b24d0d9a1a0a341518d6c9a1b0e3c1c68383072231441458d0cab230afc31a9158ab1f117c4f9558d85aa23aaac5cb49061e2d4aac4cb6916e20fc45c15587896e1652ac2c3f125d9560e03d9582aafb0acc023957c936b00e44da5583807e46f2ac0c2971ba555fe15a8748aafb097c8c7474984ba1d22abdc4d913715396a7288acaaeb0bc4279868f0e3e1c1a8dec34f06a2126c8de557389360d3c1a88041237947be2c091eea8731dc4a1c555796e62dac1f48b7c9b7700dc14b80851b76229c0068ff127454c0614b9300a95b0ae412f86350802109c10f520d89b2483440086cca8af0ac44038400a85718cc482542984be0ad431a8401043e19fc400940885c70174276849b00fa0b8c9d894aca4231cb429585250c9a194c90843438686315e0188dfc86870d0c0188dd118ae00c40a08de5006e056c70185692256258c4589428a787229c93e4c57801e50ac157803119fa01742769009006e515c04282e3207222bc456852b0a4a193432985dd2032555c706872d208e315c701850b0be247ea62bc5f718ae4f0cab4542b8062381415780730d0600dc04288a72a8650ac6f295718286380aab7c8d9037d55b62af8857038955a644c88950f4a20ac1cf556388f61eaa908d0470bee315c3b088232421555e1578dbeaa770324006928e8c2b185432d54c39f5a179c7da43438686515e0188e06868700c41a18ddf1ba237bc761d45716110d0e34180310686377c6e88dfd1a0233f4019807309da))) (q (ReplayFast.packedGroup 6 0x1d7612f821e8ea733f41a7cd810eba55fc6db8753069e00c46918d112b6235c23aecd810ea60d3c0188d231a22357c6b887498526374a1d4c2e5006a0a4c4df434f9b7a366496b8db086374d5c2b18daa83a3074405140478752360418d8047051235c2023cd5f0636011c8228d11051a35c2023c31b008e02043ae404790ee1d2418d8287071e0e341c1834f07220d2c547866f008e0892547c31b050e0e3c1c68383069e0e441a5821d008f011c6288d168e930ea418d8287071e0e0c13a874890ef0c6c1438043231e09946d8475d854e35ea3a4c75d0e9a0d2c31d821e875321dc6db83a90636357c14a8d7087530c6c143874919f90c6e18d83a9006233f21e9c4f10bf2065486a43a987520f4c460cd110ea7560c6cc43d39a460ea43a9831b0e1e35c417283d31abe480c44f88af11824b1c6db48c1863621de3948db087a71a34abf825d1b6e0f4c30e86a91306263481088b1204621be002808487531d4c691886f07523442437c75306361c3c68187292afa348c6db8d5f0d06189c35489832042379c6b8475396f236f2371c2f92341162e5af8b6310922d9228dc2dd09ce4f2a18dcb7906361b8c28d858a8dc719a43a9458b9b022de46de831b04861c3c69182dd09ce4f2c18e8001121233f46cc91512b060214688451b9aca36621e9c04329a90c6e67e8b79063636046d8851b1a460e346de83d3071e0be46b882d70b1635a228dcb79063636046d88dbd07a60e3c1c6808d05ba139c17f858b1b6e1a0c01d851b1b31162e5bc8dbd2516357c6b881df0f3e23ec820850f01861d343af834b0b1607dc28e8c788b1700ec251451bab0634444df8d7087a72de46988cfd1b7a01046cc9583279e344469183a99ba635c218dcd8116f21c3c6de8c031b6e1a0c18d83a907a636dc3ac874d0b16003c6008811029e054c28d458b82a2053428dcd111a6200cc78043d38636353422f800f16f2300c6de870f0a350ea618d8b79180636f45f9870f17fe003c1d483d30a37146c0ae858a8a3735343a683830ebe0e446d1858b02ae34c408c851b020e14345d8458b9a224ea46918d6919f90f4e3a6875f02aa0544555814d1b463444698850d22e2308c2fd8daa87530c6c5bc8c030e6636dc1d48759071a2de45f985e108ae1f34449883b17fe003c3a683830ebe0e442c586e3155604641e985d317b11b8e5ff800f08ae0d343e6858b1a62178444983511842173c2e981351a7e02bc1e9815502a2368c688858d0066466c61388ab0ab623021e9c3830722353408c81bb03722ea21d4cbff001e2de46de8bf310de199c1d483d30b1705340ad8d4d0be2368a1e9cbff001e1a0c69883d302aa05446d18d110b161634039919b184a30a445386e312350f4e1c183911a9a04640dd854b17610ea65ff800f0e9a1d7c5558d4d0be2368c0ad851c86372fcc3a683830ebe0e44547800f063622244438c190a96156460b8ea1175d0c6e5d5800f16f236f441e870f0e9a1d7c1a6834b10ee301c6078c1b0f6a0ea49418f4f135626b406189651e82162418d8c1f10ea30647f2851b182d0c6e87389232bf60f4ca09831b0816241a43bc83d0696121443b888d1a9a2cd41a68b41250626ac4d690e712ca2eb420e8bf4975b3d0420e8bfd17f2179c21d94189757003c5d58883083a2fea5d5c00f17ee10a460e4a8f97e62eac547888910f63072547cbf318062eac1f387590e9a2a3c60e8c1b1102204460c85ab0a9a305a547c3e7107a0e341c1834d069621dc441888d091e30dc60a8c0d186a30cc94189ab0392439c5478be097570f9c1c68383180a2224446848f069a0d2c5d68c091816156c0e98baa975b0fc46088c1303a6156c5d64c05869a0d2c60383f1181d300e5f987271b6130061a6834b21fa2ffe1a6834b07da0fdc6024bf396f21d641c7838d070620d439a8dbd1b02371417c8d7105ae30045f98d5f057e12445ff800e98032de4387838f071a0b5c9ea82f917e6300c81086bf120e3004422831a97ff11845ff5633a00228b49ca56319096283a5bccb791b613a865558ea09a070e3c1c683830722340a9abc34d06a215842b493571a7d2de65bc8cfcac5f348c16a8d70ac5b05441634b79a5ae36625b7cb6f07d22de2b15c5cf229158a65ca8b97107e2e62592c28f1649589e24f84cf0c7e19043939622ac4b1f2c4c25623897a1b44320432d88860cb424b56218f0e1902b0fc447106d58762238873092d4ff601d917f0a224ff2b0dc7c32029585602196149c5b22cc45e4e2b9c5a0a84715560d80665832b0cc44508860282b0bc25d2c2111ce23994ce9c570a3c71553b389aa4eca621cc43094230faaedd5db1c5958561289608ac2705fca9a561180860f7c035560f897a133c36952af80b6028a6cfcd9f0b7e4abc2ed560d9612487c068560b8a9a283a9e2c4c52789028602880a0887b1b8421e55ff81b6058a721c00f1c860a2c71d550783b2541a5c8c4dd0d952c9638982d7188916fe25d84bf0bb516de2df85b7165e16d459245b78b6e16ec5c8524785ee491c17c46e7852e1b9a06ac3bb01aa57faa7dc06109d653eab04c1e70441581e2a88b86971f036c9e045bf97322e3c2df8b26a4a3494425484eb093158163ca8797111d580e31a867e8cb7467c32d560181b605a27ecc0db1fb1554e0b4955302bd57fe1b9874b0181) (q (ReplayFast.packedGroup 6 0x5a7e57784a115812ad6b3f8ab51562210c5515699ad322bf44328ae4ad33216c42e8adca2975a648a55677acee215c4258b0aad3b1e5c3dc804713095a6e24f87790cda18eab33c02d0032599c1125699ad322bac4258ae0ad33218c4288b06ad2f14e45665695805a0064336867329c559ceb3996508a5b127424d852cad271dec28b5691893e1de4320501d893e18ec320867120395a3e29e8acead1b00b400c83c3287d407e20d901ead17133c26292b388864acab44c69f14b95a1e25e801901155a162e68ac2ace3127c24d9670950b293c57995d515095a0e57786a515f95a060e9806683a3008426281d0acff59fc585885115c959fe42e884515d559f68fc8a84acf714ec565567995822aae3c08aaaacef2c1c4228b02aceb133c25e86730ce21b2ab39c857141d59c637b8658a07b0e1c81e452d8b9214b2adec4cf093e131424d95bcacdf1e5c3dc898497ef0e8c5fb566d899e1314abe83bf065a1c32b35c83f141d4b9e24f802d00324b9cb34c7790c7d599e83c821cab4f133c26683c32b4e124ab30d66114155996b32884f10b62c2ab32caff108a2bf2b31c84f142d59865078853142538f61458e3cacbf232c47c832aacbb0f3c0915349893a126c507855b0a82275c9a489faacb700b400c802100564fa2835c2350cbd3d5e50286db142d2ab66e98f5695171e241bb4a7794ee0fc45454a9f8b42037428c4a5187d60fa45284a1f955a287c2a48a9e87371e641cb839b0f2e41aab2cc4bd00321074045565793d60fa44f75655801a07ea61bc4cf097a0ae461b56538f121472b28c49b1f3d593e24d8f98ac9b0a347b14ac595762b14b25c49d0936156c2a08a2126922adab05d60b27d14ffe00680091fe222cc9ff545989e201f42bf9458842f042c02f4207840e085c01750dd87124372b24c07f0af655ea91ad2351de5591e07085aeac8b41e497353ff82de4ffa1a8c351017e4e42b20d6411d49590e1c383732735061e0c394a4ac77158cb1d5641851a3aa2b1fce551f4e488475a563da5ea45fab1dc5e526dd58e62be9390ac6f15fc9c856358a1e3ac2afdc0432bb718d47034c559f260a8c7bf4c5396a62cc41868b4297eb31545fa831718a557061468feaab7b0e4c32e9064a37312a427f89b8a05313942b191b88a371c4c153851b05ba000481455a58d7e21ec407524b878a492a25ac5ab096955f61df833309550dfe18b824906fe11b2a79c4570e1e0c5c48054d78f7e204282bd0570a9e156c63354d59dea0a6c78954c984c2010c037801707760872a45c07f00a6535aa04c58109e25702840c3c108862fe41cf80f10bbd24e622284431df924660738433123124563b881f306b6245449c440f8f7e103c0a19080a3fb10648454c178652305a4adcea9029e3dd2444c88918611f963f289c506b50cd607c83348fcf47f42e244158d8a256a095c12b08961052212c4250fcd4f2e106939ea7830efc1978490a77f074c86f53af877e0cbc24741f983f2421a20bc3b7082e123a849c3af08da424c3b353a9a0f21b3249cc30512714e1e91b84aea247448c05447738ee607dcade5375a132522a9abc703047a1c2230bc6170cba127c01752a5886208ac1d59224a3771a3c38d87028be717cca5151378a26145489b50f38bd6041c935800723753fb6230828b21e538ee39393ae9c631c9c3f486ca9bab0a9c16a8dd50d0e001400090231fda4e52715c03d2549263e71595db1c76263c7184e2babb638aa996c98312a626c2990c4c7202d4a2e30e928aa58722bc9e9528b8a16027a925c23317f145de15f86cca28f0774a79510389fe12a287ecce519ce215c6614fe5a5ae3b9a7c7c48523292cd62838b349e9f264467c4f418d06246a253c79b0f32129a790c4e501313a867fa90129cf335dc8654dc599da33bc42b8cc89af71c7c9664d5f8ffa1c9c36641af87120e140d746b18d621b0c26b44c78aee134c263942a9a2f0edc1df8222986f30dc3684d038d0e0a543544c518fd21fd44c24c378fe2200c4c24c358f060dca59bc289166d30ce1c9838504e917462e89374876708ac18683b2903b08bc372881c985311140d74c2788c20a7418f49418ac6138c95a491f8a2216444ac895d12364104340894122fd164e877891f2586164a612ce352b5e4efc0d54c2384ba585c00b806f043a1e1c5574c1f8e4609ac6d68b40983b0a9c8018983131a22cc458901300024dea60dc61d2845173e27f85cf0b0d30664398834982f0efc119826e982b14942574c13851a3bd2608c4e505ba205c3764c0f80c2195c81c4b3785ae2cda606d32d0231302e3438299228d120e241889098131a3c38f8d18980f0a34ad29386980b1fc43b04c038d1e18043038c0189de1c7488145a385e2094c279872304be45dc77e833d0022007c790459b8b46166a5ffc869259507360e68d3697fb0f0c3d4488b8786222c59c4bfb888e45225fcc44f29912fde3b883f706b52fce1de877d1cf250125f0c77b289d2f662bf85d4975f21b420d849082130d2c7ec841707320e749e0810921bd2eb63be9408975704ac1ee40fb81f64c825d4c77b10250d7e3b981f706be092a20ac4151f1d2de6afa90a30da12d9601f8b6384d644ba5a0cb4100aa014c8f04b4180d201ac12c8ff2966b187404f4aab8b3e145a547c0af249521de34184e712a1) (ReplayFast.packedGroup 6 0xaa416946638712478a2b6c2652aa9153e8eb91608a5b0a5ca65437589c615b21a2c03b2a110cc6abf8f1a864b127c24d95ea836b284c074c32501d25984b2840e9864a039c0da80e9099a1274262849b065a0efc199957d21ba125c58384452a5e14d42a28ad4865b0064010849b00d637f2192c32d2d260c94197c7932d550c96196969301ce0f0c3ca81b501d20c94ad38493071a111c4c287790cd90c96196969301ce03a419287ab0cd90c960da80e7065a0f0cb0e879506061d4c61b832f2d260cc419296ab0ef247e480e43318f2a0c0c3a98c3706720ac4b4896aa865f5a4cb56432daca200b400c802100560cbc07383c3065a0cc43c980470f2a039c0da80e9099e13343368a870ef60dd4b12433181ce06d42238493083227aa196c0e7078606d4196879301d20d1428384a10cda29ac22384ab2afa124c1988a4b07ce14b452e434581ce0f0c0da832d0f2603a41a28be10cda299c22384ab2afa124c1988a4507ce295c296c3a512290d1607383c3036a0cb4023879501d20d1444489850a5a569c5198a1d14320f9c25583a5122a0cc450d43458f260f0c3bd8345157914b61d380e7078606d41968793008e1e540748bfd1112261433395a707ce277c2968af514d612ac48a833114b914b61d38773045608b453641c982fe3b120dac0e703ae06d407481c9071a111c22081f508e22a6c3be8a8707e2003a0e4c1c9036a0f0c24881550a5a10740da81c92d0e1e4cb0781d308320534b33898f14b6286c331854f14ad198e24e877b0a3d14b60e481b50a5a5a1cb288663099e12f436886e5131d198e52d885914bd14b60e481b507861074248432f941621649f441c9aca20064010848103925a1c0a99243065e074c033852c839359440748855144211d40da83c303921b5460c41c990aa06d426784bd098a126c0e483250e0e198c36581b503920cbc240968d0599072648c81c894432bfc42c8aea923306d4372d1f92ccd14b600787d70faa383a0e4c481036a0f0c07484cd00565014296902503a6072409a8b39099a12f400c802b0dc9215624081b5078603a426684bd005a0064015879306620cccb438bf303a607242969025026a2ce4372c0e30b5e059a296ca65150e0fec00740e781ce27ca0dac0e713e6283cb288855036908be11789e6836b075cb2d40e9836a03a4b35965086eb0edc2208405092507d626784cd072e1104b1240e983ea2b1c0da80e9160507d60da8551160506d6b2881f506ea14b4b4986e512321eac0da4919aca20dd42969693108207d43d5969e8dcb2b1c4208ac08a5b14b4420884315b914b657e884d15c90dd63c9837515e607d41e184a116722b1a1bac7932ca2210c1ba8ad72d262af429693eb2d2d14b63c9969312310dd6b28884303ea0f0c250837516722aea1bac1f507862054016801909365a4c8fc8a7906ea0764616832d285a50fc33393c514ce291455f86e503ee3cca1bad693078629e41a2c02d0032008424d942d287e291403681f71bd907d640a80e72ca22ac455a88412d262aa454e87931549039eb28845701ce20544228ab52cee5994b498793158e06d62508af281d3126c2ae81b51461039e07480e7160615742a28a3127d62b4a0dad4a10a8a2b4a074c0e71616594424f849d093606d483c87790cc61e4c527906115ee5a6457e83ab062e08b454c87910a5a513c1a2842f15a628c40749224836b039cb288af3036a5a64b4984a1158d06d60738b0b03ea2bdc579849f093a0dd43398a4f09422b1c3bd9061036a2a621bac0e7133e2bcc016801909422b1c3bd8c3104462a120fac6672ce106d65f08a31075a59f411683e90ee5039eb28849f09362174b3980e7036a59fcb4c8fd51e561e4c56c87470f8a2b5c6188a91149207d41f683ab045a5a8c3b98a7d077a03841b9969506e906d607396732d2606d4515866d0a5a3cac3a3944f145228842a38ab694531284514853d159928ae0da965110b65a7a0dad65110b61de4a2787932cca2b04515852d2d1d039eb39965110b6039c0da9693147628f4b3287930cd928f6b28885b099e131424d852d2d0a4cdca1e8747289e28f433187930e0d28f6b4f86f7149a12845358a4b15da28a45668a3d152529365338a45157e288455b8a8d147b0c2c3c880e9147928ee83c866d287a1d1cb5090e28cdb2bd42508ac8836b594442e969914d250b4b289699149207d41d5822b0616199c3368ad915ae4e244c088f50499039eb39965110ba06d4b4c8a69147650b452480e703eb07d456b8793ad361e4a073c30b2ca25a64b3f849f093a199c56c87912d462f843bd8a2720c2039c5488a3d868a4a920fac61d149200b400c899f0446575453e41b5ace606d4a1696732d2606d4b5482870f260fe451e866703ea29ac52583ab122a47e453f41f58eda1a942508a67148a2afc18383ab045607d430492ba947b59cc00c8021093630b40368e0092332af42a98a288f2741e433692e6836b59ccb28885b093e1274b328a71147a5a4c296843115822b3c3c984a115de41e43bc8a4d289e41841d5822b061628ac54a81b5068a0fb448c9068ad535aa4b3956ada0f25aae4fb84a114055aa6b4989e313ee1284501969b8d765a6ab49c49d0b425a4ab53c49b1bf95a962089024a87b114ca1e56a3aca25a6455d866d09422b5ab50d0790ce6)))) (q (q (ReplayFast.packedGroup 6 0x12f400c82c70115028e084869b1426039c24f80a30e9a190421840a3814607d460b8a3b0886039c00c80210e3201a2051c1091426039c05186730861028e084869b142603a40fa823301ce28ec24f849b11223f5405183830e9a4fcc13840a3942603a40738899014607d44488451046628ec01081cb248d028e13783890ada06ec21581f501ce284c074889108a22264084869b046628ec01084c505ee028c2e687628adb039c5098109082209ce2b68a0a84df07d41198a3b04e609ba2b6c6a313c509ce50980e901ce07d44488451046628ec17b8a1301d2039c3b681f500320084262919c8377039c0848273084606ea203c49f2c4109ce267849f147a084c3c3962283770ee4084869b03ea08cc51d8019004208349e5826f059e052c0ac813f2bfe01a2084c56d1476284c07384cf097a06ec36586730212101c0fa80e911221144368876d0cba006424e80211c9a2084857900704e5101e1a5834d080e003a2b6c1f501ce284c0748109099e12f40dd86cb0ce6224422888990da21db432e8233147600849238e4d0c5620842e682c3050e18741218019093a5a94304827104de42bc07b856d1a2228fc6b846098846292c0e583e701d220f41c483c50356047450f89ef07ab10bc1ea41bb8212197450980e903ea08cc0738a3b004206ec3048389070a0f1c4488899248e173436e876394760b240a2815103551b760738109147627cc24d8a0b13c60c547b846098cba28ec25e80190ec607d41198a3b0cba09bc0dd8db701ce006401082c902ae05440348b05072a1c620ddc65d14760b1c0dd4407946229da0ddc4bd0032022c34f89e2821307d41198a3b0cba0efc1388c170886284c074883d01ce133c25e8019004218243689675141e01a408489eb03760f9c203876b0f6a27ba0ddc4430032008403481bb0589182660b84430032008430481bb00d1182616486088d3f003c791907322b5197650980e9107a039c0f7865d0ce608441098a0f13c627ac1fd90868cbb284c07481f501ce133c25e849f09361b2c6db869f0cba1b741928fd511211db63ca879711211b760f780e9107a127c24e89d713e6280c50283ad0eda3f3c4bb895712e2228c4d689c317ee1d9c4f58a0f0efa08343ca876113c61ec4a06465d899e039c25e86cb03ea08cc51d865d001651da32ec1f5142608cc073849f09361dec36e865c8d3f133c07384bd0d9636dc0fa8a3b0d3e110c38c477b81d2133c016801900421314015870310e621e452447198466133c01084c5248e393466b924a8d3f1a7c36ec2652d4d1a7e2628021099e039c25e86cb1b6e07d434f87952496028c1198a3b05ee56f417d469f899e039c25e86cb1b6e284c07481f5046628ec01088910f2e114492592468863280c34f8a0a882f1edc1dad487250507d607384c5099e10c438484cd1476284c50b89e7141628140748841156627344be89af286e280c3398891111e283c3b2878d25060ed44f589d70696084c3c381d92c4e07d420b46738ce228aa218ca1301d210c443c8873103916362c682dd05ae39d22c6c6731cf9133624f849b20d510c650980e71476133c26289f313ce282c18784cd1446279c505830f086203a441e84cf093e131424d8a0f0eca0ebc2c68707046a1974332878d13361c622c6c3af0eca03a441e844d13de0fb495c44cd947627cc0738a0b061e36040748797093e006424e8021104e208c3b084cd10e2172450789fb2d4e01a454f853b13ed13364f980e714160c3c0748a3b099a12f40168019004200ac44c93e9064a1dec50285af13ee1b742c68f8294470c943838a050dba3df2339c2e51e89156e1fb835c8a830e241cc82748a6b14d43398acb0ab62b4229aca27145e150451140f9893a126c07c853494971dc43b28a828ce715242a18ae081cf039cb2741bbacb24efa0dac02d0032008401589f327d206ec4eb40e78ce6039c0da888d103b00b400c8021005629223b1c08b0c13263c4f140e781ce1c8451d8021098a182481895af1c9918264f9860901ce1c84393883d0cde19cc24f849b215228ec0168019004200ac5098a05141e280c3b183af0f1a26ac4bc82fb13ce207450b887514934d249f44a458c4e3dea315c49d0936447a304c6730c1208344f98a1313d607bca6d8a0e8c1307bc3378673093e126c85480e7107a284c5028a0f140627cc4f18765075e1a94304878d268e18aa515c4cf097a127c515877904221b4431d4a3d947a298cb448a5e947b5a0c35186a115e528ee1968a3b04d65a9a38cca0b01d220f424f849b140619d434f865f0dae1c6251dc32d0936127c49a8a1301d228ec50584cf097a28f419189e30da21a8c7db4a3d940a282c26784c513ce1c1c36e8fb894771cb4b274763893e1d8c3b687650c822bc2076c0ed18510d7e1d2835e94671e843b04a3187ee0fb453a4a2b893e59a2336d4570cd90b4e01c82d29453134457c46638722198a0fac44703e928863bc901c943b1534b254217816a085a50dc6931c612866145953c9377111c5d749858f2e586a48cc05724a10d161fc8c8a839b041c1a240eb8782073206ac0eb01a9245644295ee84a70bcc12945d189fe1742444c4eb181d0bf622382fc81d31f340744855869656b23d5cfdd2ad11e4e14a916a8ee70a6482a46e5806626ea36ac0792a5119b6394942885a7) (q (ReplayFast.packedGroup 6 0x23cc4f1834d0f7e104c3b089e70efe04241d9402d804e00b43cc84310032028c4358881107a133c24f849d098a133433287090ea61fb407389eb1406278c1fa81f881cf10c405184132cae003a016c4310032028c4358881107a03e40738551099a0c3c50b89eb0dae10bc20b402b81ce10942a840278032028c43584310f321e0c24f849d06961d843df83330f6220f424d80271356439c50b843d10363f4c4f3402781461e643c1849f093a0d2c3b087eb08620ebc41e878d0ed240d44fb40218032028c4358881004e281200cc0f913e600b400c802100564fa407480a3065a218c19240e981d2028c2d589f7093e1274b2887f70fd604ac4f581b507d227bc1a687610f361e5413789fa836b028c07487ff001d04ae05180e90fd61fdc24f849d06961d843cd879525a214d2074c0a3003212f4074808b085200b4010802b27d204ac0da95a5269106d6016802b003200849f480f913e612f404580a314162194b288fdd036a27ac968842500ce5a9a0dac0f913e6028c00c84bd011610a40e893490eee06d20e8c0a3003212f4045842903a20c3a0dac0f913e6028c24f849d1b02003c3b083e90f7e27ba095c0f913e6028c00c84bd01d2022c214827724862074a02877713d6535c0e889ee81d303e4051849f093a04ac18189f3103a1e543bb81f72ca21d4c3b087ed0f7e27bc0e889eb077a0dc40da80e8837706ec50141b584be593a074c49d014620743bb81f72ca21e5424f830310f61d4c3f68869142e03e44f987610f6210d43df89ef03a227ac1de837103de00b4015801900424fa4074878f13a241f44e688f113be0cf41d58fd708da09244ed81b504522fe20e8c3e9001d04ae07c89f3014614dc214800f014614dc07c82fd2ca2101c7ee81d103660dfc28f8c51061e028c21489ef0f7e04aca6b841513b61ddc50184332126283a187c0a313de282c209830f13cd147e1a689ee86ff03e417e9651080e3f7405183e90a3e0dfc628834b13d50dfe20380a30a6e10a440887b914160bf4051853708520b3c0f783e903a206cc0168019004200ac9f48a1701d227aca0992d1084a27344e889d713be23c483e83ad06fd14de07c82fd2ca2101c7ee80a3093e12742a88d810fda314429b878329ae15322b6ced3079e3d1229bc4070aa2127407c82fd2ca23f74051849f1b021fb40078c5103a206cc016801914a214dc3bb8a2129ae08942da8a548a6f154424e80f92ca23f74051849f1b021fb40078a5118a200b400c88972cde1dfc11285370b6a29742b68433212516d61fa869f15021a8453f456d94aa04ac51a453795060fd4530440785fa5944051887b10390cce21a842f15350bf607c833313e60bf44ff433381461ddc0fb41d18a6e07440fbc32d13fd07460e880f90146127c24e965103ee10a41998fdd0fda36042a889f28667101c05141f783a214dc051849f093a0ccc1a687bf03ee1d82199d65103a2028c199840790f6283a199c40706661534218455193c60c54505454d801e278c1f589ee880f03e46c08d4d2b1e003a199c0f92ca23f740518c510595074629b80f901461e74199965103a23534b3788970e1e101c3e6849f093a1ff43f68d491a0e35546a38c13006e4fb2203c537066659440e88d4d0146101c4f18537066659440e88d4d01f21e74051966f2112225a203c4071a92388c0078c51055e3bfa203cc131a0e389462882a51e250cce3ce80f90146452c203966f10be218c19941d1814603e40da81d1143a27fa29bc0a30eee14dc50789ff2ca203e443189f28a6f028c3c187770f02006401587f902d2038c56293eb0a9a2b8429b8ad08a9b1534b3d451f81461e0c4f5443181f227ca203c0f91546028c8a58ae12cde21840238adc8667011c554432d81f227cc051886510a2282c194d69d142d0bf64318a0e84e7028c24e8aaa83ef1e5450741f5893a59e20e8c0dd0f02074207cc0a301f212744fb87810b56145a0e8c49d0b56147a013c49f0936009c32c40f983a2028c24f802d00321274010802b01f259440fa87970f72111c13993e905fa282c0fb885f0ec20c963bb8a0e85fb028c3dc8797093e127402387610eee4d22139c0a303ea03e4283904b13f609cc505832f04dd09ce05181f5209627ec22380f90f721e5c0e8849f093a07dc3b0877704df14ec50741f781460e0c3a983030626124420f89e283eb03e4b2880a3142e07d450588471cd2283a0fac50701f20cbc13940f9814600b400c80210056221443f960a81d303e407441d18a0e028c0168019004200ac4ef81d105fa285c0fa8a0b03ee221443f8a4883ef028cb288847141e41c433896aa83eb028c199888303ee5aaa0e8c9df0146127c24d826f2152220c84a966d2ca2283c0fa8a17278a212485881d113fd09be4ef8507099e13141378703064a09ce2a88a0e84df5a2c13983bf0146133c24f8021098a126c43692cb092e44a4858826e84e7133c24f84c509360ccc194826f8e0e24d433296aa83ef19bc35b873083eb028c210908e81f316c42da80f913f506ee10c84068213277c4f581f7140503a62dd89da804f133c00c802700421314015849b26ae185c38140e793be282c18b89f281470cb40738a130212028c07481091426039c13940e9842210c2051c0a302121a6c50980e7147603a4167827281d3028c084869b1476) (ReplayFast.packedGroup 6 0x282e14b8f44940b4fc40074a039a6a34c43b049ff832e2672323c6a30c8d27ee288871b259a1dd43e6861d2c7927de2f28e5a93af104c4eb87ea93e7033c90e93a293af054426e89d70a6d27be7c59022902320449ca49eb88ca0c7c07281c08eab0a7c1468f1c8c3334a43aa45038b0e1864281802e8eab1d542c3874b0c7d279e0b289e380fe02dc017486b90d64b2a383d5e30e0d277e007865b2a223bea4edc04928be038a4ebc4f300fa01449748f0b007e0bcc09681632426063c30c802f0183140c06049cd85160a7478e45bb8a6e16ecb1c49c79cfa39d4145800e938b13748d849c39cae241472d49b5857e1dd24c2c9850bb126ce2ad912283a3074432f49afa2a223e460349ada3f242ac99e40cd8c3a03324d5c80722ed266e28a926692fb20f43024979857e51424bbc68f0e3a1c0a3a7c2bf12091d1615a871f0d1e0cc412e87450e9e335c9568f03101a1f7a3b6c4d90e3a1db24b8c569115125be00a933e8f6f1a4c3db49578d1a52221d9c3b30992071c86049378e4e4dca49ac3cf14a524ce0c492f6920b1c749b048f3815e033a478c57908d1228e2ff8b9291073fcc831487985724bfa439c10b00d921c639394f690ab1fa4448482f8fba561c82e481d84860c5c9da806c8b6716cc48d481b8d1e3002408c8b905aa572a3fbcf81208a3ca213ec1df007202bc1e793a306aa2344474889f03f60c3413e47eb807e516c0b147e38e5a4ab23ddc16f2cb91a8e27786a28f6f15fc23447b189e24f923aec61d06a61d723c6c2bf19ed1dfe3cb80b70e020504812477d88a64012351c57f0d2e11a2066c8bf11f21a8c002c0050199185e0f394bc873b1c9c8fc435d873a0e5c0d390ba824f13cc26c868f0e360d7429b8cd7024e4c9430b477b919623e4091476d8d1e479a3b5c45f2a091da616b89268cb7196c7bf8463001d1d9e01f807b252e13c40ac80511dba0be47268387046e154403347639cee3a049ea8e968e7f0e1c2ad473b8aea13c42344731908a2e8238cd619275d1b766c883788db700344da46b189de336c85946a385ae4a4a34fc01512dd19ce25b90228ce30d54286865c8cdf0d54065465d820e032a32dc45f24bd196601f8051200e4ba2323c4ef19ae40542344641a9fe5102315c29d06aa1f5c2014617900e1b2a103c2b103f9006600c82068c130064a4545bb803251622dac0190d61166e00c859a81e70064079455b80324b7207dc01901f5154600c8c0c8a9b006496945378032405a252c019094914d600c92288a43006442a451f8032566a26bc0192855133e00c9252899b0064a0144c780322412262c019270912f600c87ba893f0064964449d8032404224dc0190a4111b600c8fda88d3006426b40d980320362107c019041d00be00c802e88cf20bc3e5443d904e1802120c98b048110d62c0953888630afc9b9442f817a4e42212c25d00620ad4394863523220ce4b0a8ffe882f28640a18ec4882b0a446f34333a73e35f2093c0190e36136480b84c7066503be16a83cf0ade05fc90a88b5119623e40778126865f1a3416b828b03574f742b4800d230d03be006827c814b00640a384f32536014401f91ed014a01ec822959b03560e241ce80ef065e5662209c01923da13740969016880f1f241f143b586aa2db21d9c72723d10eae2819390871725741bfd0c701950dc690e811e865f006434784dd202e1c6c279807b2b360cbc263864b172247a4afc91ba86bb1a3c39484f32aea335c325832e869b15d48e74333858a4af2197c0190d1e13cc03e84d9264246fa196c6ad2b0a07fa194c16b033e472476243258fd247aa187c221043e07a43c4876085fb1a3416b8273aa4a33e2137cc13010d092627f85011372196a11fc7851cd508be285850f1d5508a67ca85e31f2d0346422884b1745032e0688003019507e629591cc83ef0ee41098d9483eb40f4a3b41d1803208e411f802e8377006422892dc836b00648a495e9106d04ae1d1855a81470fdc05140f98eca03e2084c7e3138a0d7207cc3af0f1a271ca0d40e987124492073c6351435028e3b88bf7138a1f82016cd910cfd00ae3b283af28aa1e32013c30708ce3f32010c09d2086524200cc021004e0064197802b003309cc00c402bad5610c401096512c62009c051877f0651009e010965101f2028c4f98a0b004e218450787772cde0e0c9f340278042594407c89f32cc6282a010c01901f2028c267849f093a131441e888110fa21ac21880210c8a1c0c01383af005a0d2c3c1802b1416285c7ab843501ce11a41f380e918a21d843d887bf103627bc4e683eb135e278c3b381ba81d30e2c6c48dcf284e097c89982190ced039e49990e7126e26bc2188435004e0ebc01080a30032220441e878d0e761da440d86db03e900ae01684310146006444080f9005500b600c80a310d6285c01380210c8a10c400c80a310d6220441e8435005a154418787b7141627ac7ab83b4805b009c41e802d13d63d9c2188435004e0ebc01086450032028c4358881107a282c7ab89ef10364a0c719873f13560fd44bc89e30c8e104c117402d886210d4013883d13d60ebc1f48e32804f0064051887d141d008600c80a310fa283c01080a3003222045054021804228143cc8027005a10c400c80a310d620f424f849d142e27ac4ef8435250650cc4d983f52cae))) (q (q (ReplayFast.packedGroup 6 0xc427990c103b640c2052c65925d20bcc01880a513ae13cc94d803f08261374028807d0d1e1c6c66b83790dba068c33241dbaaf6174426c868f1e5e12bc8a692e3259a0554162410988ae3772062c2e10fc25924062807b260e057428f800f021239cc79b8a131e4d042606287e105c2592496b8ee300f6147c0ae800f260e3a3c7d78f79053a03bc7ae40c583b60b843f0964925ae294479c851f0b121a6c72a8a5707ce302440380c5142249f414f88ab13c2431c2118411083a27a44f689f107461dc43da846507aa07340844a57801e542c747911b114e3fc4457889f1dc61eec7ae4a5185c24b5c74782e10fc2592496b89c19caa3b8c9798fae8fc30b8496b8fa705c21a3c3f0807b09ba449c2b0930703b64b5c7478f7913823b8c0b785f1225654d44b18eb511c6055c779800e93834c1c96b8f7909ba051429a800f1f5e05e42f38ef311b643bca2347e185c24b5c7d387e103b60b8496b8f391caa3b8c01e94e501051f8617092d71f4e076c17092d709d6015c34d8f391b5e36cc72a803d010622ac456904112aa237c80c850b0be244ac25185970ace15943148623126241bc8a089c10a461f843ba8eb48fc317c452881072ada1f82528c3550a1a041cb0641db85c2076c50ed2d71e2127ee46d88d9119622cc98a49e38082278a4f2c5810b7e4094924477580821dd245bc5e111291dd67f189e285c3076c7cc8f311d0a0b8403d87750a3e3d447428f9709ca3c240bc93071ede0b5404d88b702b2237c9de8eae924b06bca054775a60e3dbc26e807b1e1236746cc868f1f2a2494277849d08d23b642be85f10a161dd4a498f51050e0b0c4ac82d52aee003a492cf95260e3dbc26e8f970ac624940078157058627ec75749259f2a3c247cb85e702f23bcc46d90ef14b50b867a88e491d0a3c2401e8d9d1b321c6c3478293010a22bc453889f1fe228747cb82e109b2147c24e801b00263b640b787bb001e34647b782d500d601a44ec924b13c90b867428f09007a39241498d9b1b2e3e5452883e7007a0a4c04288ad203222bc44f81df0be2142c895809f2926165c25884b70ace15943148623137e0a0c3a182e1124a507a528ce491e123e5450e8f97001e021445690190a1644ac2f984b1096e3e7c52f89be943b0214456901911be22ac82088a7116605e4272809b05aa3dbc2988f951812003c50e8f9f143f1db430e9240903b207418c49f38be2249e0838a8e8c330e1c24745038a22287c91041db83b6137401f808b050e05440a5815302724c1c03d89f325ae140c0078f391ef23ad47718f5d1f760d54230892705aa3a3a281d2d700ae140c803881a8a071c74347912709d6186436587e90a06161c27f94fa93e7076c0a8814b02a604e4798800f1db23e547578f5106aa02bc01c850d13e5285e7938e7d1c823ddc7548a171da524d68bf895f23191bfe7bf8f7524363dda24fcfa71f76486c7d742418a2258f20edc1db02aa0902175d2d71ca9090612081db2c924b5c1758e551e72003c1548e8f1dc6446c4538bcf1f5e147caa08643058a24d47ae42eb8482076cb2492d706061d4c0a78a571caa542c74782559f5e3b8c0bf956a83b7298412092d7093e076c72a8f3925ae3de47d38fbb053e142c2f7813b28763b8a0edc24114c2127c275868f06061c7c15c8879291e1d4c66b8a5105d609547f9813b0dfe076a24fd2d7147a127c72a8f3925ae3de47d38faf053e298e28585630bc64d72530c00f04824b5c5308e551e723e9c7dd850b0bde1f5ca334a61801e090496b84eb00ae1a3c38e8cd71caa3ce46d88fa70552142c04388ad2032450444494471f5e46642958ee3091615a48e0919494bf0b4440d4a578e3e13ac02b868f0a3e5504011801314ae04340c8805e94af335c8b94a4f8ac64c72502d4fb073d24162aa8b868dff13ac3478cd70cc6064429586550dfe017c2ef8023097e43ac401864683b74b5c81b84810bfe05340ed8519286a25d224fc71f05722944a478905149e0534a0742418482295c7cc8e8502aa3924347871b1ede281424f8a5f1f2d127e162849e94bf021c453813d179e3b6252bc2411f32295c7984a5d858a1b3252bce491ede0a7c04388ad203200d47ca850b14ae003c52e8f9f0bde04eca1d8ed894b7296c7ca4a5d9c923dbc14f8087115a406451e8a5ba88e3e5a52bc50b288e3e5c52b94ab1f3d295e38d868f2332568c76c82d10dce3d42120cf9906061d4c38f824094ab0e242974a539eb255dc76f4a5185de11d419d423d8bf608f24bbc2d51c7108f6277868f0e3a568c4138977047a33c417b4a4f89020ae4a5787fd1a5235e2526d11b2036363a525c0370dcd03ce079839e94933d648b88f5a947f12142ff4a3d8e3a1ff47c74a3b857e373251ac56926cd28c636692bd254d28be1a9922a8dbb014402086dc945713642bd8536944f14441aa9655019d24be00d8025012249e4111424184d6402c0388dad23ae043408a8ff3227a0902315c4610fae4324497862a94470aa47934a21a3f2580a50fced70b2d28762f69462943700d40198e9e942f0aa490b46dd9e4a1b72332c71b0d1e11a428187bd0f861b2c33287028eeb1a8c8578774814b00fc0a9807b00a23c940524a13939a3b240778f1c839305e40e44a05850e0a8c5024a0f89b21b2c59a85ae893f1a3c26c89e1093d) (ReplayFast.packedGroup 6 0x186c9244a639d7e12d45314a619c0e015c052868f0092298406b80db0caa01b2530ce07222a2982533c10f234929969e793cc94c7298c9a18cb494c7298c1fb83f11955298e64683ed19252986703816500fe55cc275868f19ae029405b8049233e015c4f185d301ba43fa52fcb7f1702211c5c24a5b87f6335c38083db0c35295e9ab82f70e112946518800e893f127c72a4a31ab122dbc1f683f716cd28ae44c882123d527be00789df16922da41f78b708cab080c106802f09861b3a265c4cb0e1116d6444839e8a9b11e4a8c844720090fee229844f0e110d1e2e891408647396c7d692211d750b8675f8346833702940cd87451c0d066e275868f0e3e335c1818753014a0ad4ad9832302ca05a403f80b70092467c0cd80e101b60db41b28d67246e15343668a310caa356c8fb87610fd2267c3018974833702940b48049056a0c0c3a984eb0d1e1c7c66b8165016e0c8c03f82e107f6087400f95b30c72359c2da919f03360cfc19c89ef26a60f049a58bf90c7a18043bf888e93df029415a871f06061d4c275868f19ae05a40b280b7064601fc17083fb0092087400f95b3206a27ba170c0a502ca01fc0b48049016e467c191871f06061d4c15a92eb05c127de72889f71ca50c8e2758322943f03c448c4a1380ae0f0491c49ef847e12a24ebcdcb01f924ce012821c9257209c2fd889690bb14ac25447e18a5212a23bec7811b951c1e669904d19ca212c66142ef8e3e0bbc802882920fd1b76024801d005202d4127821d06ca0e7c89e91548647029415a83228827010c8d243458826312c1a28c9707de32c20cdc0b706061d4c19f833903364d2c0718dcb2281066e2c084eb104e411c840819b00bd195605b82b525d652c451843fb84b648dc23643f98caa0fe465183f5198d0fe61fd83f9192519566278c7107ee3162320c05724710cee38f82ef0675174e9a993991255104e22b8c8f18950b861708a30868f2dac5a783fb07de2e5c4b98b7286774014223833686471c7c1779005088e0cea170c4eb0d1e1c7c66b823b05de1df211dcd5b246e4502052c0a5064504b61aa8640814b029426e807b0d1e13ac4dc812d0a3e15dc11d85d30e36193c8dd90650dba0b8211dc3030ea61952096c0a500f613744dc84eb0d1e174c38d864f2376419409695bf2c563be2096c0a500f613744dc84eb0ba6193c8dd87c30e361a3c66b812d06060aec3a9862f068d04b603d84dd137204b4209805d047504b638d84eb0d1e193c832807b09ba26e42c08583025a1b761c8838f265d195603d84dd137213ac28f868f0e3e0aec6bd8cd72b56453432a95e083d720fc926412d825a07ac11d412d80f613744dc805d025a104a332c8030ec108ee03d84dd137213ac347916f0e3608ea0f5c07b09ba26e42c1858509d61a3c38d864f19ae578485781eb1721186e8128a9711ed07ae3fa81eb1acd04b603d84dd025a26e22e7c85d07da3e4a11dc64f082608ec38344c5a6564b52209c4eb0c9e46ec25787c30b9d0d1e367909121d509a638383990a5e53ea0f5c4eb0caa186c0f58706825b04b471a40a584d202946f7426984d20c8e0528dfc84d309a40528dd085e7222438342698cca09a42e982f30e3613ac347864f20ca45bc44482f685e70c0c3a9871b09d61a3c327906519ae253466a923704ae0d1a134c5d30e3613ac347864f20ca46ec13482f308260b14ad584c485e713ac32791bb0e361a3c83283030ea60bca134c00f0552174c38d84eb0d1e193c8b780a50cca09a419182431c064a2c8bc46599ace26e2191c2a9058a1c1c1198b3084d3174c00782a90e3613ac347864f20ca46ec66b916f014a0c0c3a9902504d2253477c862f0cf219f491b962b23f20f0c00d85b5224e1b1c625426984d20c8c60b88050cb22d12332cfc70ba519665a383e91691174e0528e068a631f5ca32846302d64e9c1ff44138b720b144f042f385c2006c4a642e18d1e1c6c66b84d908d21314992876c83b72e4c4298b94824f174c25740c58c062cf2052c0c50062049c04088c10149049e4cc80c500fa0bcc28f812725ae3ebc20981db05c24f4c45688df1156410401b80c505e628ac09392d71dc605cc0598a1f1f750de696b8f7885e7266409392d71f4e104c0ed80c5024e0de417993d3115a406496b8e831dc50de620981db024e03141708379133201444f181dd25ae0a7c9e988af115a227c80c8fa70a623ebc0cf923d1eda3d721bcc41303b60b8409380c513324b5c7d393d3115a4064457889f053e4b5c32c8faf033e0de47ae4659a7a622b480c94951d690b8609392d705c20312209c2eb024d0f567f1906e83b7049c96b83d51e22049c062807d0a3e28ac01884f32182076c0b588c11aae34fcab98dab22ce34c21eac0c500620f547778f271c5e3cd49098f370eaa298a1eac12725ae03141798e551e220a7c01e92d724263e9c7d791c501090bce96b82e180623de2093c0c51b320b840938f9885c33cc406280311ede392414f80351f2a0b847848083115a40641798e831db10bce72480311ede00d414f8f9505c23c2404188ad203222bc44f82f31f2e067c7a88379a20e077c16889ee85e700c47b78035053e3e541708f09010622b480c853085c301442798933242643048188ed906f63d440b582d101121b9c63a8eae83b701f480492d700a2)) (q (ReplayFast.packedGroup 6 0x4bc23344b5841205a21d5c4eb00ae034c02191bd005e0eac4dc40c1899e03044dc41b580fe06d425a461b869e23046d18d0d2acd15fe275805701a6010c0369141040a03eca6742099c0e082402b80a5033615fc38e9101092915fe27580570d1e4acc88a85218086123c86f909e8413381c02b80a50086018431c820904262abc033420989d6381c02b80a50086018431c819b2b6608242bf871d0d721adcadd813102ca043c290802301c6372c25786f713a9148638e85208aff381c02b868f014a56cc030863904124e6c2bf910102c915fe275805701a6010c03f89e3016e46f41028a5b00ce03742e9420980860844104910d13cd14860c489d4887b226421e8890826313ac02b80d300fe46f4098449d8a5203f224dcb57168a0fc45a3446ba04a295a1e2c9f113c20c54504436d93da27a41f88a1084eb2dfc3988b9e836b0054a5a4133907e33a2098c07f0cb103467e5891880c313ac703805701a6029402183c500c2066c34d81310c3604cc5d689e5186a0dcc3a5878904ea05a40b381b312e6080c01786090a4204bc094849b01a2074c86d8d9f266903460688f93036a0db45a48b5708d62d1a24dc4eb0dee20c4a8f4275814a015c021820d0032019c2bf80d48267018430d81311c0e02941e2819b0d1e126c10f903702d2059c28c82750d7a26e424e81330bfe3afc0078b4f16e60fbc5b54275814a010c112802900ae1e2c13a89d503a601a24eac0d113a909d602384eb00ae034cad98275204a1c02360c6f720dd126e030861b0262011c2758e0700ae034c05283c52b661b0435f89b902d2059ca8d8d670a321ebc3c5418980ae13ac37b849b095d04c67038057014a018409889e5186a062436649e5808609841dd80668313015c021820d00d504c62758e0700ae034c0528043078a01840cd868f02621b3c36692bd044a130c014816902ce29940c484b482630294703804300ae0f14030819b09d61a3c4b98261040227940b381310c12003c1ed8a3093cb12542a693c093b7297c4ed8861109e2e924edcb9d10962e824eacf93134706d45a489a316ad26765cf8b9d10ae2dfa3e2cb7316fa0fb45cb461b80fe059a1edc61b0f8a0f6c9ab880a8c8321847bf41898d1e0fec0c6818925964d5c85c8708878b01843208e0700ae25cc1e291411e0e074c703864109d6018438e80a512e60f1402b91411e0e03c4837868f133a1fd43f4863d1256186c56f852f2ba613fc7f083fb2ac9267638e868f0d961b348ca84c315be083a4b9c0a52776381a074c0e921e11e0656f91408c8302943208e068eff32b464a83f119991b2644a889910524472098c07f0d1e1b24098820e8dff4c7475445858dfe39022c1c03726dd15fe03f868f0d820064098c131224d1506a6c802e8a6b021c72d44c5a99e45044ce8ade896b13ac8cf8135204a186c38483db05ed114e05284131c0d103e021806c87f3409454b8642873743f41cd8ceb10c2331a1cdc85b10b2214c662439790822164664436d96ee2e8c1f68b8081a32e9c06895b717010b8650689f50aaa275213ac05709d61bdc81684ae8477282c72041cf89d614942be84af0dee177a030ce0700ae440403041b59efe3e4c62a8e3c814729ec0518ae2824f15fca7740c589d61bdc0934061814a01240308057018a059406d89e3040601b20d0cdc5287233ac4228cc481a71e6c69c40c580c2015c0cd80d30e3a125405284eb0d1e03140da8395070a068430387af02ca01fc05b823b041e09d48128133224e176c35e8ebf039e0fe47c9427582ca181c9248dc90b0a160c958852f096a56e211dc07f00ae011c02495b3043e019c36086bf01ba26e43c58d66834306d40cd80d30e3a1254052868f08a6112c0b28d6d00fe068489386030d821af410f8a31206e073c7c941b58d1e066c0528049018a018402b80d3008e059403f80b713c6467c2e980dd036a08ec10794cf13ae40d43c088f72562492211dc049234906d60698047014a0184347819b009203140b2807f016e467c6b691270d82087c130823a818b13ac804839a80c3034c02380a5033656cc275868f036a0db41b280c500360174030827507be0e6c36089b91ace0592062c0d30e3a06d44cf80a506da066c24a80472b660b841cb8c33018a059406b80e100fe1dfc380801907b6103c3b09257098903160cd82e11866034c38e81b5133e029424a868f08a605946b680d700fe068489380190c061af406242e1814a06d402482e10406279a170c0d30e3a06d44cf80a506ca0db40cd8495008e0124ad984eb0d1e0b8471a839b02ca035c06d807f0efe467c3808019073e25cc02f84c58c0e031675f81cf018a3dfa170c0a506ca011c02484eb02ca035c03f919f1ab612a2062c603018a2df41888b4e836b066c069871d092a02942758a6118660b8400d92db00c21b048248ab91372276c0b286070a6a161409981b51d7e298cada8f9285c3066c5308c33014a034c38e868f098a059403f80b7041e150430182e1001d073e0e78ba68a83181c4f2849c898b066c530854118660294069871d092a13140d3807f016e083c5d589ee94c3029402480d3043e088c36086bf004a26e438e819b092a05940998a5090ab21548f5889081a729840528e0709d61a3c1c683fb00ae0124ad9910121fe01ac0b280d300fe296c1078747257a) (ReplayFast.packedGroup 6 0xafc966842b03aa072c02f81cf060910261ec939086470afc347918f13ca449c0118025043a4e7428c925527221fc419143ad814a0afcad98639008613ac02b80d30d1e076c1098251075a011c35b801b13ca10ac9c889ff20c22f64295880a875b029402184eb00ae034c15f81db040a1d14993868f0da21fc41d58aa710bd076e15f868f231e27948938025043a076c35b801b27220c8e206812683b7109c36840a3814a018415f80ed264e18e470380f30f52028c2ff80a509d61d14021805701a6299423881db057e4c9c19182051d7e0eb40c4802327d10eb605282bf264e3afc275805701a611c43a2804314ca076c35b83e70dae102432c432388e2029415f8043231e103a0edc2bf0d1e0eb436840a3814a018415f80ed264e17fc0528e07008613ac02b80d314ca1d1403082bf01da4c9c34780a30da2076c3f8838d106e295a051c0a500c20afc07693271c0e3afc31c80f30f5207bc34d86b70646084c102842b158606842e98aa115c62ba43d980a28ba726e43e483aa86471adc0528061057e03b49938e071d7e18e407987a90e8a054430e81ad0312068419145bf86d20302191c14d064506b652c8aa1148e06b4320457f857e0874215802507ca1f244dc440f89d6015c06988891fe601b20edc0a500c20afc07693271c0e3afc31c84eb01e61ea43a2805701a61a3c36887f12722076c10283ab15b629645508aa7062a3dfa0edc06101da029415f93271c0e18e427580f30f52015c30e81db154e46e20edc151081d03ce817812e81db029431c84eb1c0e015c06980430d1e130c25f86b90d863dac07680f303b6300c303882726ae16fc3d6843d256642042bf45bf9c0e03cc052806109861ae4361804300ae3dac0ed8607070a11fc21e83c90afd11f6086806883b7015c0218f4c825f09841b0847d022a0f2a079ce0701da1b0c35c80a50c720184275868f01e6076c3d6812f256616fc76a84968b7f381c8a980a4882721741cf412f814a010c02b8f6b0d861374261863909d6034c15f95b32776084c236842b025e02e405a8305a7220f64a67427b8a564d520edc0a500c2381c07680f30086015c7b586c309ba18e427580d3057e56cc1c3838504c24f641b08be3085604bc2e981412a6504be21585191a3e05842df936920c103ce02180571ed612fc26184eb01a628f43a289ff0e0240bc41693910a4a53ec2eb8ff301e60644a67839f08fa0f2a076c061025e03b451f860081db029431c827b1c0e1eb434784eb0d7204bc959804300ae3dac36184c301a61b240768497111e0c1441081e727220e7c294891881db1b2413d868f09d61ae409792b3014a381c02180571ed618e40698061057e00c412e80ed06d21b749ce939b073e174c08589d7028206a2076c0a500c2381c13d812f00621b2431c804300ae3dac26e84c309d6034cad9841301da154401481da88270294703825d08251b2605280611c0e1a3c27586b9025e4acc02180571ed6130c06982bf021a15fa10dc21b1efd114e0a6963e821b04347ec939b1fe509ee09780a51426381a099cce50266339a097c0a51c0e010c02b8f6b0d861ae425f84c30c7213ac06980610d921eb409785ff0c0222440a68305104220a428c802903ce4e4413d839e825f029431c86c900c2381c3d6804300ae3dac36186b909ba130c27580d3057e1a3c44c8a5f08a60974109825108da10ac0978ac302c21c2405a92692861114e52f80a50c721b240308e070f5a1ae436188990086015c7b584c309d6034c15f868f08a6287c1b4810b273610ac1cf8ac3152d287e0218119143e154252fc0a50c721b2470387ad0d721b0c44c8ebf07361374261861d00ae13ac207846d13eb2b7c254440f881e043c19146c99c0e015c05286c92a361802364c0a51c0e1b0c13083870712010c02b8f6b0d7213ac06986c913e928166618c6d062230ba4fac0a51c0e0184361836104c21ae426e861d1d7e40bc1cd83cb02260c8a364c6c900d927be66290871925279e3478cd70d9a200c602499d8ec21494254464186223dfa2eac647078a28244f8864114190fee1fd88310bbd03164ce80c510b621845d140c59702214c5c1401b89d614942be85d7224e175400d80c48b7740242dd49e58afa58da4e1d127035a27844f8897385ee42d47bf485f878a3dfa427c3bf14751cc64cf9037043d086e5a7830916bd03ce1b0820b043603ca380c6b9097e13ac34793570b7e1c248d590b88d8f0924254465997322e545a78b73172e58a43b2924d1efd186ea618f168c1317b42f28f0c875b347452b41ad80260094b2281ac804f31bc5ef8c8719c6331465083ad004d1406b2689c288cf3dd42f28f76836b06d46294305904220a49c89237005e02f42808a04836b06d459f830516c1066e233819a898b2e745d0883f173d12d65be8b93109e2e62233c2091742210c5cf420990be21345d241db82c2102438041b586260c24599419b83b62e5a030c0a5208a0294ad980610c72381c021820903361ae40988166833701847038209033606d425a43518c7a015c6158066836b13ac02b80d3014a010c31c95b30d1e2994a8d837306a204340b381c703aa01fc09891bd097e1b1c0da84c508d90d4605280572a36010c27580d30c721874ad9868f00ce0944102861b02ce01fc09886091ace11b4361839f06a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c10980d5068a27e47c940d580f63f7c4ea405faa36010c88692068033029470384eb00ae034c00d84d90d1e56cc8a691270af215dc9c8876d0da63d4c013964900321e04107401989b215e402b80d30aee4e44369805f01e6006406a869e81e716743c5405f8af2015c06985772722017c3d740ed8bd23dda013c02309d6381c02b80d3014a006cb2484d90b1256cc34786d707ce0afc4bc8807264e4fc431c95bb1ea655ec29b8155035227c44f08a0d142228e484e87651efe338485a86fd1429008e2758e0700ae034c05280430036592426c95b30d1e1c7c15a9307181200c412e957f0662264c9988027066e06a431c87ef229a1d84011802501da44f4903810b093903b601294a702bd034628f81550bf255044fe864313da27c450885cf0e3a4652013c4d909d61a3c38f82b51812264c66b92b32b5618e4249825b004d03064ec89f113da196c7308ec51cda05fc7634069ac921364abd8537216e28444f889d90cb639b41fb89e902be267c96780e105c101869598a5680bf1d2c1c483670a5e48ac2544027ab660e0c1db8f532af6004c499401b814a56cc275868f00c20afc703804300ae034c00d874f25de009c02f860700d2213c060825d092e111c22292b301a2367c0e7866481830afc347821f0f1a47d485084050a324ac40939255270101a6052874f0c0e010c15f92ef09d6015c06995b300d220c406880c10ec214949e840c1857e0dac401842b0896367a034c0a50e9e181c0348261018101a60528043057e4bbc27580572b6628ec10f878d06d6019c08c8d370a56261413d405f814a018400d874f004e06243018e0700ae017c5ca8043228201a4827960680bf029403082bf00361d3c3984027814a381c0218061057e006c977874f09d6015c06995b3029a009c28c8731025e017c06084eb1062065c06887610a4a5262068c68f0fe20f6409340c180860afc977961509d6015c0698412804f009c0528e070036018415f814d08e21d3c81d805709d6034c052961500864bbc7f985191d7e17fc5ca8905162d009e052806100361d3c2ff802680bf0dac401878a804f0294030801b027605343a78ebf014a018400d874f057e381c0a880270e8a3dfc34d8501169d009e060805f014a006c70380270406015c02184eb0d1e41bc8a094d9005e195437b86f2804f03040528e07008613ac02b8061057e006cad98225004a009c837914101a203cc12486bd16fa2e544308b92804f381c0528061057e006cb0a8745008613ac02b80d314ca017c06080ed044a009413081b325de0f9cad9906f228203cc40187f10ec214a427c824904621af42168027197e15744308bdc81e71b3437b81a081db13ac17b84510e0e1be483740c1814a017c030801b0e9e40da051d351177d017e052801b00c20afc10f8427014a381c00d80610e9e0afc10f84eb0e8a1b5c36686c11d7e17fc4cf83e7081a196200dc4eb1c0e015c06980a50086018415f80ed264e017c051902f0c0e076c12e821304c2094400d8497071a111c22289e50bb5006e05282bf264e18e4275805701a656cc34780c10b7627942ea86b7003610ac20489c28147017c0528e070c7203b403082bf264e0f9c275868f0dae180c0518bfd031203cc12e8261035a125a079c0a500c20afc076932700be062431c80a317fa180c1f384eb0d1e1b5c079846f035b110422392b30d6e19620c4c61b0c1223247874131839252ec73840f3814a018415f8e070086463c07693270c72028c5fe805f0c0613ac02b80d301e6437424b93d9078200944dc8131272213fc27d897482631d5c81a933481e7029403080ed0146108499840a3814a018415f80ed264e017c3018e0700ae010c0518213040a41e407981310756008c85b93e913b227c450681b910c63c5a098c7f107b210aa079c0a5057e097410293270c0613ac3478ebf01e61fc435b8d1d09960eaa079c0a5057e4c9c83c820504a2084c12e842b1586174c521807d154225cc52c40c18086011c1a783c52379028e0528061057e03b4993805f0c0656cc703804309d6015c06983e70d1e463c8178ebf01460cec06087f10d6e4e4483280f3154e1b1a079c4eb00ae034c021918f272240bc7bf8a0501e62a8418a8a5881e7010cad981ef13720eac12484fb0416308418b89ee818313ac0528061057e381c076805f264e56cc31c8043026240bc051833b072a3afc3018057259a06b406085bf0855030627580a500c20afc07693271372381c9668189205e010c8c7805f0c06015c06995b30d1e11241ec870d2722092427d95b881470294ad98639008604c405182bf231e13ac02b80d30d1e03043f886b71a3a4e449ab87e1073d030605295b30c72010c09880a3057e4c9c75f860300ae4cc4966857f035a0da410580c101f614642a889748147015c02182bf09d60e149ec8361004a15fc4dc87f12206161a02fc0a51c0e18e40768061057e4c9c07987a901460c1423883231b6213ac02b80d30d1e04344f294cf224e0644011805e864711c415f84eb00ae034c021918f021a019a182c0a50e8a56cc31c80430c3a13ac02b80d3075a0c8c182875f0eb20d3c4608da31ae20534ae08a02860b094402184eb00ae034c532868f13ca449c01183050fe21adc9c8852507f6220c2e68a56860b1a3c275805701a6279489380230426) (q (ReplayFast.packedGroup 6 0x29401181b900be18d438d82650cfe029401186350d1e1c6c26c86cb0eda072a02fc023014a18d438d81b904ca346c89893830032366434781c903b61d3c02f84ef104e206c9ab8a57286202fc495889110aa1fd40f58164817f206c27780a5004618d43a7871b1a3644c400c8d990d1e1e840978127017e07ac3b0412f90fa1fa480a95f0817f029401186350e9e4e0c38d919502c9017e0528023037218d438d826500be19fa04bcf9709ca3a1202fc1db00461e843d2871b014a18d40dc82650e9e346c89880191b3208341ca88290a6604bc3f4876100be359c05f820b0a0a0374070933c80bf006405280232706072431a81db0e9e006c02f801900461c6c0529383037209940e4863503b61d3c6cc8d1b0f4a0834414812f00361f3404b8561010e229c01b81cf04524dba04bc01900461c6c0529383037209940e4863503b61d3c6cc8d1b0f4a083441483950a6604bc0b29051003644c43d087e90ec2025c087820b975a14644b78504812f021c45388b30032008c052826500861c6c347806d0416012c168870908aa13840b580971d0908364c58ff6825f1a3c011871b0392029431a81db0e9e06e43d286cb097604bc98f87a100324e0c00d82651a36010c8988d99200a295c44a87cb05a218043b081eb041a082c02fc05f1c890836021810f002e2eb4111420b810e229c459806d00963a147908f968407075403741eb817e296a0edc0a5004618d438d81b904ca19fc01180a50c6a06e413291f924563fda0e7cfa11db62f3c74341cb84ca26b202fce4b1c2238dc02f8e3e8393029401180191b3218d438d81b904ca346c20082b503921ff41ef8043066e568433f87a5175a21cc89e41c983720294011863504ca0ad438d840101da19fa0dcc0191bf906c62ff84b4835b0c345ad41a19f2e486c7244197975a25bc9998167026a072caab817f90ca21345c2412f88d60fe41ca83da81db47e473f8263043d035600c8023014a4e0c34788ff09b23e547248f971f3e003c7a8829724350346021899f214a48ac1e48066818348aca8d4069832a54ba02fc0ef1c35006e00d800e804f11843bf401b803638fc14b8f42804700647cc401b85160a8c71b4019814a1a3c275801922de1c6c32790650036008c1a5838f2b423f1c17b402389d6193c8dd87b90e361a3c8328cd70c6a56cc0118663104e089c33b91f90eee48ac60a876080471c6c275868f0c9e41948dd8cd70c6a45bcad992cb10d62ffc43695371456098c1138529270d006e00c92d719fa006438d868f014a18d4275864f237610c4812840120ca335c00d8663104e089c33b91f9122e294200dc0190e361a3c05286350d96130c9b984eb0c9e46ec200906519ae56cc00d882105e6193c275805d04a612bc56f820f0cee1e943d0839f0a521d8200dc4eb0c9e419441b87570e8e09a4275864f20ca017412984af265e2b7c1c4820f2b3d006600d96491c0e006428f807d0046201c013834f118234fcb178d711496003a013c4eb0032381c02b80d30036008c3f78801014a56cc4ce40239b62006c00c851f00fa5924011802712760d34731881a804f006c00c851f09b20294998802314221a3c02f8a8913e2283442b8765075e3dfc4ef858903de1a6c1f382bf12f21f944f089e90622084c4ee40238036136405293310032147c03e8e0700ae5924a8d8023047a071c49d4023aa82055426c80a5266212440684019814a381c021801b2c92008c00c8391071a0e3c1a784cd237a36ac69f8d232c5e06c417b8a368033008c2758e0700ae034c052804300361364ad9868f0032009c40087fb100e453424a80252a3612442a686b70d7e08940a7908a804f00640118e0700ae006c27580a50d1e009c02f871d2b564acc15f852080bf13ac703805701a6029400d95b30d1e1b5c24a83e7057e25e49f886392b763d4cabd802504f24f645088a0d13c2125c2558765088228540f589ec804f00647038057014a010c00d80270eda56ac1089680804f029470384eb00ae034c00d801900461364013957b00be436c83d85af001e4fec1b6405f80860afc238847c804f006401184eb1c0e015c06980a50086006c26c95b30d1e15e42bb8f53272225e436986cb2076009ca8385992652019a013c0a50036381c00c84eb00ae034c2bc85772722010c81d80230d1e25e4a8d8491072a14bc222951917f629942db8fc30b1658a40768e8d05aa3d6a00cc02300365924013801900fa017c3fd905100d242dc06040699c0e006c02f80a500320094013804300d21adc35f822504420ee40a78c3480d3381c02b801b00be029401380192c9241443fd951b151216940a78aa7186a35647c9405f8032009c0528e070086006cb2484eb0d1e017c38e876d2b560fe431c8211043201a485b89d906a228244f88a31141a27744f489ed087250ca034c01b1c0e017c38e80a50eda56ac10880430bfa2254414840e80bf0064269807b004e029400d84d90d1e01a402f86d30d9604bc10680d51f2627c450883f713d103560528a8901aa381a097c0a51c0e009c00c807b09a601a402f802500ae010c11192cf00cd03ce2d796472821035627586c1148501a601180690035017e05286390032009c00d964909d61a3c3d3805f04321aec1fc8a411f263bac539405f814a18e43d380250046381c02b801b2c92) (ReplayFast.packedGroup 6 0xc0c3a9801b1bde382c6ec80d58e9237ca068c0131c1503062ff8ce8817b1f5cb1d4061893e3ce41548e54804b018405e84810026428c01240bd89020ae4030801301a901860a88060814702f47bc40618026006c0768013057212043668d29106640bc668401ba08a006a011d0570145006e0118013025e006c0a780d08037006c03080c10086004c85180d109b2201c40080fd030a099433b8d1b225e13d40bf86b5030e166c8df810d03d2548a0c3c265008624ba0c2c023002603b207ec023002618d407640d180360184060801301f903060c280d104ca39fc8fc80c081a341c40684185808618d43629079214a267c0c2417fac861b3c348865e821b334c383810d10c62144679410d8e0e334c6678849199503b67ae8fb91d1e3954ace8f78817b1c547dc4061817a053c0118013025e006c05e8013214603b4734806081db006c05e88070026428c4ed8bad0026006c85180bd100e003c09e9051266605fc2d284b480c3169403040bd8046006c07682bf021a004c097828700261f3409b80bd0b1a39647d580c523fe3b9a086c01b01da0afc70386350046004c09790a3021a01840eb89da821b0bec8518777101a1efc3de8e690f2a059c0c3818b044e0432076ce070046004c17d801b0c6a004c85185ff1d7e03b45c98061043504be7bf81279ec6396c7e0959d1d2904360cb800e8047006c15a80230c6a097c0769602817b003c6e880370106229c05e8a53052e3d6205ec37b26de17947024023856a0434afd82b50026008c703847504ba02f4a698338821b585c70340bd88ea121c05e40fda146049a06ad07129ce4292062cfab0bca3eca012cebf0bfe1c1a00dc01b26e60b041438013018a064400d80c50c6a4dcc00982c1050e03ec01280d51c150316009801b0c6a031426c86cb2bea1a4c268937308020bec160828701f610c407e8265004a003c086819b014a57f4097410d9c7e39ec7b98dd31e8503f608680fd1bee06845cf8ba1107e210c5ce888b172504be5cf8ba1025e20fc8fc8b9c821b09d408681a18e2a382a086ce411e8a3df46e98e7c818b006c08680c483371c547ce410da6e6004c20082c1050e10c4086819b03421c540078e591f56486c7d941a1aa022e7c5d088431145066e2c2800e8323393c7448aad1f45031600d937300260b0414380c50219029648080a529e606b2062c0c525ca3afc0d840a596fe0c2c5b0402580ae4c34021826500da580c08a94751f95006e012815300363e6202fc4d909a215e42bb93910d95006e05281910036004ca8080252076017c703903d09b2015c02196810422080407d86cb27661854a8f405fa07a004ca3b84d90fbe1b3487586d10c62475434980fd047e12bc02b903f00bd03f60eb85ae80373e6415a81910d9a18c43ef8475090e500400984a7246e006c07e419183363e7c052819b1f2600940098e0703220a1c086419180ae13643ef86cd0da213540c8834513ea133a0cdc0c5004a02944cf84d9205e1b2c0078a31032304f43e34023856a008a0c2c1852a3504be5ba8b9f07e22db205ec25d0179049e2ff8060804b00947cc410d9f82035674a8f631ba6396a012d0450026035481d9501004a3eea07ed03925c20ce206ac0d51c0e049c07e8251040203ec009804300ae41bc25486150d96130c25240fd802603f415a82fb03660432093c01301aa381c07e82b505f606cc108810d9d7e17fc1cd8b5f16fa2f6c59e40fda05e03ec81b899f0086015c11184990f4e1ebc257874b14a903ee25d95de81ab008c3668639014a003c06a90e303ee03144d140d58d9a18e406a87a70189035601180131efe0bec0da40a582a2055405240bd821a455a052c2bf0d9a1874229405f836a3dfc012c1d70335008e9c98e068037081412d8fd1049e085407d93868033099499e40138046004c00c8d990e361a3c2798cd7014a06e402193da8027017c011871b014a18d4347801b09b226ac8f488ff092a02f4aa0851f0922004c0128d16817b006400d868f00461c6c052863509b21b2c47f89ab00be47a424a8279017a42c47cf87050cd6075c03040bd80461c6c05286350d1e006c26c86cb00be39a4b01406180c208245ce8849174101865cc8b95108e2e4a00dc0230e361a3c00d84ef00be4acc052801901aa36640308827017a245c24883bf2c0502f6413871b0d1e13bc66b92b3226218d412482bf0862213c4f384bf0442125c10f92db044e149c05e81910bae076407e401b8046029438d805f024e006c43f81b904ca580a00dc05f024e008c05293830032035431a871b025e006c7c281a11f3d09e622392ca84d34024ab042638f8e0fe2130c195065100ae42b802a84a7216c1cb42498c6a26d211fc79b047d03e642580f8847b014404842258afa4952110c3b71375084eb029116841f01d47a0420d8086308a105c2951d8107ae38a8fec83b71c5460841cf80ea21da0e5c2952bd907261d8824c834306847ca412f8d1e0afc3a787f112fe587c030412781aa017c05280230c6a1c6c34784310d9612ec03089170372099433f40d580be029401186350e360ad420095a104be512c95e86372142106c1778d1b009258246fa8127203e203406a81910f72075c2ed41278046029431a871b04be100443f867e81ab008c052805f0802568420d80d4817f3e548b88eae80bf))) (q (ReplayFast.packedGroup 6 0x158c71c821b80f20882060c1f503d61c5440b8025107a004c060800f08c20a8c90d821b049220e422695011066428c1c281370e8e0dcc01342498606004c667903d1eb2089e18182d72a2e322210dc0c1001e0a8c90d807304f208847ac40c182760304039827904423d42060c715102e20f4009805d09da089c8f982d1283a086c7ac85e50181086e38a868d0435089e039827904423d642f2931d029a3a92110c71509c60bf20f5c22703d609540f581f5044e055412441eb844e009412d8025006237cc0128013044e055400781f5102e07ac0188753027a08847cc8d6f04a1088641e805d21964b546d48487283a0882113c2671ede099c0f581f5004a089c1398f991ea235bc13a81391c9109d6007827504f30dec2b78ede84eb1a3403c84e3123a12e444f9019297e3b7c70f8f3484e7138c0a888791c72394416880790d1a158c1394227804a07d41338037044e003c7a880312602380a113c02503ea099c1138f9884cf07ac0fa8817004a0174276826708ce3dd42b189690d1a3d120c3c187001d099e02e8817107a004c6d4883917410886667800f0c864e3465c810d07d20ef465341eb804a07ac110825504b700c40a98dd0844300940fa81eb044205547b78f51004a04f401881f51f3235bc00782519e6214b46f2422182aa1d4c40b822104a209560a98e4084a313b402e800f00fa20f400990cb26e2054c6d484871c3a395471c88390c860f3c6bb8cb310b6219465d8cb70d6a166a110c155001e0884124c00f09c63d143468297010e229c8b2813d1da5088601b803126e24b5471a82d102d608846b7928104923b348b3814f1d49092601b86e71bc908867ae86e71dc507ae0fa822103d63e5400794bf12b2102c7a841eb84420544724802504421d4c0fa81eb1ede089e7ca887905a235bc0188df30ac6138c86c8dee83d736d40f54221844207d43a984e3004a004c11382492a92138c8658d6f25aa35dc16882870576394471c8ff91c5d09260098e5501463e9c26e813902960aec2f28ee31d6a01dc0304227801e00940fa883d010200dc113824914161612124c037001e4dc46b7950b25aa021490d82d114a6229a113cfa726023d72110c753004a05441138e4104423952113c02503ea40243a9801303d65524110d0cb057235da0f5c4e30026028c7d38f5d10f207ac2b182d121b23ce210dc9af1e9d0856a0e92d484132de463b4201a25a0ff20fac1f5004a004c18195491f3907d6012801303023df20f5c87905da0ba415c8481067e01f49af824f1ad601644bf87df08da1fc421741818062382a012c025030207d47bb883d1b56006c79b800f00263ecc7ad81df03d507d60c081f502a2394a0fac18100263ecc0128f771d1a06c6ace8f5a830300940c081b104021c5440b858d107a004c0a8800f08c20814a0e81f5199d0816644950118f908060d88181004a054c41e875300363c9c73e8f750ac6054400780fd1e8906c60c08025107a004c6de8f7d00363cf40a980131f560544007862b02963ae20c0c0250362205c27182010e2a08140c082088423446c8138c26841316340c58e74830306c410082050e2a138c40b82dd030238e40c5c68d03164f520bfc2a302fd076e36a8e3883030b7438a84e3102e067414f93d3205622bc4538247048a3bb44cb88b3063e076c375929508b61e44306864903020e02102c83d040a348c00d8e72840b0814717959d1e39081600d8d112b3a35c2100c025107a1d4c00d8f271c8239f40d881d98e923d120d8c025107a004c6de8f7d1d26396400d80371e7a4f4c45388b3036207640fbc00f1ec20b54373813d1dcd07660098f6105aa48540dcc1491dcd06c600993d3114e22cc7d580c50ac64c7475c819b83363d820d6cbcf1dcd066e16a9215026e3b9a0c2c2fb16c105fe8a2808681db33a4a808cc2804b009426e815302a24c1c0a582bb0272003c702801301da138c0c280751c0605fc6ef41859d16397473282671ce905fe2b185e5123d03b67d580c51d263b9cb098eb880c3158c48f4025804a053c07680611ca6004c72c8817107a0c0c3a9801b1c5e00940aa800f1c2a0d5472a81850a1e17a441e8071066604540bf8ca5193a2ce40ec8cd082ff17a42878ca50b3e327205ec36f280a0edc6694061802600940aa883d06061d4c00d800f006e02f40bf819b04d6061403891a7066603fc0d6813d223622ac86380611dc239bc7594061902e06c472e85e906aa01820d8c8172236229c4a785e9260a01841aa8e98835b3ae40d0c50f2236487c337419b9c0a37640aa80d1029e377c00782a92236485c457889f1bce04f4766417f801e3cdc7398def234e3a7c9409217027a3b2205ece8f004a055405e8e0702fe065e087907521fd05fe00782a9027a095205ec83d06061d4c00d8f3880c3080c6524025907a0c0c3a9801b002603b40128e2f1ca2384c72c8e530ac60184a66817f001d018672a802581da20f41818753003600947d28f3700c253340078ebf0fae142ca3340619f5e0096076883d06061d4c00d8025001e02f479a80611d7e17fc8d383331d6214641aa850f1931018641e806083231a34172920303174eb437540bd806e02f20c3c7d726dd0616a80941d22c5009607683030ea620f4a66802482ff38e407ec4e703be1a341728291230d03b66e88013107a) (q (ReplayFast.packedGroup 6 0x2ca068c5ed016615bc0b9946911b101de03080bd0bda009441e801300ee003c23180d1260e0564705881709c606049218011028e088475787411db1060615d8147001e004c09881a903920602068c0bd004a018403b800f08c617b40c9803101a237441438031006e021445688df038205ac6f840d180c2009405e801300ee003c06884d9107a205c2f6860504cd0a561a491691c3d064e05e8061004a25f40c941c989b22de45f385a50da22fc43e383f317d1064e0098077001e034440b84630bda20f414a8287056a06040c98e131c5e51f471c419389c60c0c039819d006e064c0428d251ce639d445788a71156077c34688e9113e0dd4863902312360b7c2b581431cba0b4c1aa86290c4612840fd80cb0e8623d40e44181826206a40c0950117d50a560098077001e034440b846309b217b441e8b79052a33240c082e905c2384a174c19305523a3c73981430cd9060609881a917dd034672c8193030101de0ae883d002617b403b88170c0a0342129ce1d02b61d0470a412d8ade05cc3f340d189b220f415c8b79100e43ac6a281910b5e33bc3c2885304a6558c67640779a8a187415c880721d6004c72c815b006e3ae4302880709b2004c0a485af1dce141c9398f4b0945018605e85ed004a20f4009860300c2003c231807703d61254550812d0fae0344a5f8cc709ba258c85188e31992334c40b8777101a12f4aa68e9309da3e72096cfab0e2a3dd2068c4630bda20f42b187d7198e428c66488170b06396203bc0bd00c2003c012883d0c0617b4009807709ba0aec0688fab102e04b414a42e182f224945f7412d84ee3d641488f3481a30aec41e801309ba2de400785ed10121f5c26e8463002609dc9218f611e7a0114148812d1d7101de05e8061001e01dc06881878062380a068ce5103263a2a03bc07709c6205c2f685630fae52fc8d6895912c6253c45885c502f20b8493e8e1280ef17b40098fab1cb2158c3eb858280c3009441e8603017a17b400980d1030e205c271807709ba055c1618b7919d22b9c38a8f7500c23aa203bc0bd004a20f430180d10026061c40b85ed00ee03b42328f751c82086c7a24077830e138c40b85ed0e2a3dd47208563149e3aa403b89670b8a05cc10ac1411da5061e2f680131f563df42b181871cb24c7493e8eb9115a237c059820982823b9a0c3c01302ae3ae4a4a89591fe249cc0a28ee681a3009441e8603017a17b400982b9030e064440b8fab0412396498380d08413205c2f681810ac64bcc98e8ee702823ae20c8c83d01da33a422b90a3283a0e6c9d48336830f0ae4012883d0c0602f42f68013030e1374983815716f2034440b84e315ce051413c81911d621d0476f4191923e164c74c896726ed061e012883d0c0602f40098187041206440188dd10bda20f410a82e1806237ca10ac01304363e9c7ca8215057231cc14994ad1e69086e20593c2832317b410d8f591cea38e42b181908437138c03c868d04363944709856302f21f9a10dc03704360b847458e7308160a4c8ec42e189c605e4172809b04eb01dc45a421b84363a2c74784310f9a46b210dc4e302f20b9404d88b522a2020a104c013030e17b47d58e590ac606440c0c1811d250646272817928d649f20c3c5ed102e21047d58e590ac6160a05ec025107a004c78a881709c6061c05e8efb0e2a06444ef82051de9064626c80131e2a057477a8e2905ae0a340c58209057e3bba05ec02504ea20f40098f15102e061c05e821b09c617a471484d900263c5417082b51dde3bd40c88e7100fa3c2427682271bfd0b8600784d900260b84104421b84363c4205ec0bd04eb4c1c6f440bd907a061c0098f151e22086c40b86050bd238a400780131e2a136441e827500fa3c24276822705d20ad47778ef50a5a3b140a18e9d017a43ea174cc7305c30a5c77a429596f231ca13ace711c52004c78a8275050e09ee6e98ef484eb1364133c01316f22e6210dc0131e2a201c68c815d08623bd40ad86811c523bbc74e814905261b94762418780263c547868563030e3bec10d8ef4830f3c342b1883d0c0606240098f1509c6205c0c384dd05762de457382bb09ba490c022891f1d39061e7868563107a06247148037030e3c342b1826704e700c46f442679c523c44786883d031239c40098f15263a3a74a2e825b9dde09563a48ef4844f57d441987c308d108862768c2483eb4cdc5f641eb892a196c6614193a106553203bd15124f9009601280770326004caa48f96832701dc01280311c09030614b83cf0dce021416888af114e028444f8ff102d6048a03bc077027a030203bc0c103ea07ac38a8817107a004c0c98077001e118410281531c7101de0a88e1d1c7201dc2b78220832703040fa81eb0e2a138c40b883d002600dc0c9800f08c20814009883d09b2003c151820900e63b342b78085114e246c3408ba110721134a808027a1460e140138ead0d95081618182d7040a5074667903d044d064e06084d903d607d4012883d0026094412a8839283a064c87b8f5084ab07d40f587150c250946039871509c6205c41e801305ae0a34110818b041215bc15f8ec884930b5c0c540c183d609240078461018207d438a8817107a004c128813913ee17fc07642518e2a205c13c821b1eb2003c2f2886713a643bca5f4249818207ac0fa81511ca2) (ReplayFast.packedGroup 6 0x3eaa0e0cfa700ae4b5c8808fab1d621464389850f171104ce04b800b0172061411481c1041e003c099833b0e260ca219dce710bce0af473a828f0c0231b2099c20f001e0af42b1833b25ae139417d838902f204cc1338f6087133bd45928f14867713942b18f1102f2099c7ae420f841e39c491689610bba52cc194ce93060b4b5c747420f8ac601d4272833b2a06287478a41c1841e3a3c96b8e930e26138c0e0420f8452158c03a84e5060a4b5c1078eef1e7a04ce09995f6841f3c141078f60860b158c2728304845308a4af38e8f09ca01d40a8800f0fba158c28585e32ab64ad2114c229061b054400743059e72083c7ae42298ac6015c11492d722020c1438984e3140e540a182c5631e7a3ae431385e3126908a61298f38812f3e5400580b9030a158c04b8e8504523c240bc82df9ea2099e8db82d5116a026a114c0750ac6054400787dd0452142ca9f92b484a7142c04e895f0651083e313803d061907d644c8447111d07062b18e730c4e0b7a05cc0b91c9202e47ca8185054e021c05c800b00e622c4a9f8563012e254205cc305030a0ebc00580b925ae038c7178e131ca2385c72c40e3801607cc04388af114e22b42ee9019035a158c07181f509ca083c2858266835b3cd48bd8faa81c7158c0fa84e5041e2f3ca5c8ee7073604dc75c40b99caa061418283af001607cc04388a7017207049b18fa71d1e0e5c78840b99f4e55740f98087115e1774801809f0a0e229c02b856304a60104087813700da02e40d681f4817322248a0827107120ee407180b90a5d094e0f9955d1fd6094a1d7c30500ae3fdc0c2800b1caa0eb674783ab89ca37547ae439ba442144434e439789d6477a182c18500160c146e8439197661574623438f936216f494a41098f9a04221c0c2d51ebd0dd63b5803323ca236a1b9c28d278d0db679a83551d610d9e7ca954b1db10d469cb88a8817f02fc724434bac324efa19dc17929090ce674581c91eb10cde6ea8ef48663342c75a43298ac6178c3ee858e86470e2c2cb430d80f21a1ca54891c860b3764179c4e505e50bf633a906b0cfd0bce6ea8df285df041c6ef41af835e34da174c2a505c3057400742df9ed239d2129ce5d04a63a92150cb4d0a8a2d52133cf15232e3eaa129c4e51ba909465248ea483eb01cc7398e9303ea4f4a11dce5d22e23a2a116ce5b1d2a13946ea8f6284430a9c1478e38840b209444b41f589c61cba0f9c2a1054e38ba0f5c16f1de5072622f868705aa204488c8009226a24220e0d55d1735064e36d8e26830b06147d74191854e1c4c34182dd09ce307428d901313624a549eb86e9045a4e2c026843f070106160058fb11c0a06447468fb31eee0b74389818483234b5c7cb418992e2152c2ca4181913e3bb4153868700c20b548e990cc826722ec0e7412d806e0a9c682937a80c30a9c34394f905aa537c7804027907a004c012802700c204b47d98f0f1eee1c54232818102ba12540a380131f663b840078f5b05ae0f3c09941819e1e06243018fa503d6330c0ab82c31d660514210837b0d9a187449a4133995a4fdc63e412d80c2009c01280131f663c3c7298f770e2a11947ad807785ae0a344d790f480c3009c03b80271ca6018400780131f6638140188e8d2b023d6a076c2972cb9018601380251e1e394c030814902b63b8493d8eb280c3009c0308077a60e3812030c025107a0624013806100ee3e94729803724fa22bc456892d11be4064076800f0fae17cc9b785110ac23acc05b8531052e3d6a076c2b901a2050475940d1a4fa406c28140bd8c0606245c94077804a009c7874061804a05940098025004e20f4301818905723ecc7d28e5306f601cc01b80772a0203440308faf017a31ca068c83d0026540415c8c6d084210643668133193e1de483c8bfd185e52b40f98f3680ef004c7d982b900ee06447d780d110b64dba068c2b918b202f6a5687f280ef01cc0308cc3108a4dba030c8410db21b7c8724027804a20f405e806100ee03440ae8495028e20f432d800f09b217b400980ed050e04b440b84e3004e3b4c2b68f4502e653f43bd8966825b3df4773950f1ec103b626c85ed107a004c5bc815901da205c2718ccf0e2a3b4c3a08ea881db17b47be8ee71d72444493940d180ee018426c80bd0bda009441e80130302205c0688149001e125432d80ed004e04b47204027907a1c546678839089a57d4013412d850e20f432d84950af625f400981c881db136441e801316f2317c66787150475034601280bd00c201dc0c088170bda20f4009819301a2125432d812d1c82387438a817301da07d4667412d804a02f403080770302064c068883d0cb60a1c27188170bda004c01b8085114e253ca7e8ed30e2a081476640d189c6205c26c82bf01a2390471c8e2f0e2a0922068c4e3102e04b43468f4501a23b320c9c181102e13642f6883d00262de40c9800f092a196c62f8ccf1992028c38a85a526e6288c720419389c6205c26c85ed27e21a04129812d89c6205c2f68073025a3b4c1288ecc830317b441e80131efa396423280b31dce06040c981c083933324afa90a3141d070626c801316f2052400784950546317a0c0c0131efa02cc77384650bda06040c9c287010e22b446f81c50286041c75c418188ca20f40a4800f092a0a8c62c8c5b0b4a210462e40b3a106)))) (q (q (ReplayFast.packedGroup 6 0x411409c8013001e09f413a805704f207641bd839704a63b840c78f5a84a700eca23896112b22574474840b218e01ac1298f1c872f3acc74f8ea509c61b5213ccfb31f563ae47738f6104f2178c1e78fee84fb3df47bb8f271e8a3b4c754856d04f234ea13ac185002602240a8800f02a6052c822813903b509661aa8f1c847b3d740c78ee284773eac75c8ee71ec23cf413e83b483b73d547ce81d906f63cc436a8f5083b33d6476f8eb11e6a0db401d850f27aa02bc684418f815e4f72097d59d1ea102260448e41025e02240c280131a22394c72c818f029e04f470a8e1d132a0764709418f8026063c72941d9817e39220c7ce510ac639642718e492bce076c717412f81123952060c519017102fe02890092a4d022609780891eee00dc05f8f75027a3b4c0aa800f01823d1205fc5630bc645d437f4089825e06140ec808922ea063c05f8fb4831f04bc0ec8089030a45d405f8ebb027a3ba4b26916702d6184205fc0bf0c6a0ecc11e40bf8bfa13643fd960502aa2974007861d0546027c283850f0b5e34c4992408983b204bc05f8fa522ea3acc7cb84ed1c6a579ca38816b1e6e3b841bd829f011102fe0ec812f22ea55e402880bf201213b471a8d65269a56bc0c786532ba6478205fc0bf053e3cc20ecc12f030a06c600995491f31066e14f8f38825f0614009812f0026066c73e8f7d1eee06c47ba87fb027a3b4c7bc814f02aa256c0079217142e0a1c9b941b19cfa3de47b78d0b1d52010408783b903b23c9a0cdc01304b2066c09e81b11d263a34732814f02aa3974007850f0546027c372861d0d0247a20d8c23b03620b743fd813d2b3a09d49b98ecd050e4c8a13ac13d0eaa4c8c766423b827a004c7d992f31dcd066e0cd82751d163a3401b8e75051a4c0463a823a84eb09d4ace8f5b008656747ac8d0b1d4a3d4408783b884eb06c4ace8f592b3a142c2f18f1d0ac60a7c9ae419b80263a4c7d58fb31f3a342c75c8041021e0ee479e93d3114e22cc0cd4259802609647dc8e8f03620b7409e8ee304ea485212cce8f00263ee40d880131f7209641c4d59d1eb1096616e8331026e053400782a326463b8a102c2591b22122c10290af07121d82129c243144d08b60fa9592830b061404b8f7a830b061404b822d04a63dbc7ba8df7001639f40a38ed30ade3de496b8f7d039e22ec2c6921484a7002c0c2809704a63dbc77d8e7d1bee015c0bc84e50ac60e5c1d5852322823df21d5ce7d039e22ec2c6809a872f05e427280752a2a3e42129c185012e08b46fb830d02a63dd412983379e4e0ca67b795e71ef10c163cc84ac845b025c6fb8229801639f47208f6f1ef24b5c110cf7d035b56c47a241319dda265c459819081df0b5438540978016025c0c280ef1d2204c47898179035a0884772815d001e17ac1cb4221828e06b60058e911e26395c9798ee50292003c01b81790546117c04288ad11be37e2098c18501de025c0a9800b1d22395c01b813d1dca55449ac808481df03bc0d680ef012e0614098815d001e051c15283aa8263061411680ef0016088409884e51bca15bc9798228844308840c28097045a03bc194814900160c14007913922150ca6182817902860bbc586430589ca0cdc71440ef830a025c11680ee85bf17aca6340ef801603bc73882df02b239740ae800f1cea117c2f5876b1d0a2384776950d06510b7e077800b05be3a14174d5e71d1d0b7e0058e13006e0a9c04288af0bba39cc8bd82cf9d2607261828e8481df002c16782e902ba003c0a3813105be139407785eb072e3b340e487131fca3b8a1cbc4e50ade0e5a077cec501de3bd21dcc26523490ec675a92d71d710e5e4fd8ef285bf139476c856f05bd0bce3418020859f0b3c02182f30016010c0a4800f054a0ec4132912f072e3c221d8c00f054a002c788839785960ec2179c9c104ca44bc1cb8e48859f002c0f983b9035204c44e08b29163a0bcc38982cf25ae056c72c8ee722ce3ae21dcc1f30016050c0a4800f059e0ec47148eef1d863a721d8c17908be2c7489c8b4885e739249798ed8845b08b40058dd9012e054c17943ab9be603bc6f243898c9a19d2179c185045a0bcc6e84267ac66260c00494dc845b002c04b818502a608b41338097030a0e240218265075644bc1d7c1531c910eae1328043001644bc742839789ca0e3e6ea8f508713099c04b8153001606141c492d7072e384c7178e5900ea1394782917b130622cc4a9838e872f099c1c492d7012e054c0f9800b030a00dc04288a7115641041cb87131d263cf45e78ee7026e514c75c4397812e054c0f98155059e17f463685590a7e152c5e08c69209e31921c4c09702a60614724800b1d0a054c01b81f3010a22ac82088a7179e3cc476c9453067704dc757426784ce0ce60058e8e84cf061404b815307563952114c2671c71025e04b8fa9030a025c1148e091f36579c7db42299c123cec0058e9109ca158c7af86d51f7a07067cd92d71f6d04ce4078b9e812f04cc04b8e02835b002c6ec41338016025c6ec8185012e37cc27285630d0e0a3c16a9187001240a205cc2fb1901025e00580b9030a025c0998e8b09ca07047868179041e06b4114800f057a3d6414782d517ca311485c844f253d08a61078f0d054a0ce20d6c00b1d1607047868fa725ae3eac0d68a2d2bed083e3898fa725ae) (q (ReplayFast.packedGroup 6 0x283c30e84d5095229742958ba91026536402188990e9a467c2454019801e0a8c76c8eaf006602bcad480331156431c06780c9013e0d4c07f8f990c3a006452e4001805a004c044921300023a540848fc080030cec0448001005a08d428c801324260de41c4ce8b07123eaa1bcd2130a1604ec1bc8e5d1cca00dc93e80af0ad222ac98890c7262d0de600985fb0ffa58142428899112a20ac1bc959d002617ec3fe9605090a226444a882b0a160de416e84e9242600dc93e88a7115622cc863906f20264f840038c7f262e3a921bcc4e91b7a3ee498687a520de14ac92c423580263e74909823486770534000c02d011200040098fc124263a54084d59d1ec50006044802d021217ec007921306f2015c27480d30002348c83784a91d1e0c9629585250c9a0c92000c08900260cec28c82a305ba567404388a7115622cc86390130002001c7ac80890026142c75280c9074f13a42fd921320de1564aec8c7f0ac24f7c9f043258ca6122c19287aa8677015c27480d30bf60a8c6de8fab06763ae47f58ee71f7218742c0818d25fa41bc9ef85db0a560eca1bcc0131f3a08d60978e8482130224007802d021e01040618013046a042219cc45d06f108d61518013006e0214457889f06720cec50c82351eb10e5e3358854846b0a8c19c8037010a22bc44f8013067628644569019114e3fc44598eed00ae13a4069810f008217ec90985691b0616543e6906f095201b42958243046a0e5c691848b0f563a3a1cbc2dd20260c6400383ed23510de61238318867700dc04288ad2032015c27480d30bf636f47d5850b0ad216547dc87cd20de12a4329852b09161eaa19cc1370026484c1ec8e648213484c19d82a3006e021445388b31fe23e747ca85691d0a0b74809804b000e04220c1c4e71d0903060098f9c805b02240608f7f1c823dec081802d02aa15d49098e7d1efa139c3418f7f1e323dbc27493df03063aa40198f450b1a26fa0c1c4e91b0a36040c18f78805b3dec7ba8f6f005a3dd49098e7d1efa139c341813b2b923b4a016c4e91ef63df43418d851b02003c78c87dd06723aa4286919b115e22b47bc85dd20324c34356859520de14ac30e85610ca64f7c1cf87a500590ce67bd87dd242639f47be84e70d0601cc09b8ed30ad20bae285926482070de47b740c18112040c72b818905d60554909814d19ea384c72c82dd0e260302175d2131c26062472c84e705ba395c34187131c9213a402b800f05d639440a78e150a1e008472a8ff71c5d0bae341871300ae52cc4c1895320ee1ba20c4c2eb1c91040e044921302063efc6e38dc31d2a0a9c29a88af114e3eec7768997116606447e092d71f3d040e044818902063ef4909839685eb0a8c7de8f9b09d2484c74883391f5215d49ef83a71d6e00cc04288af114e227c459901300120bd21d3c2a309d2484c7488db91b6e021c45388b3252a05ac10b91cd1f6d0ce615192131d223ef404388a7115622cc86390130002001c19c8eb70a1a033c064835501fe3cec02183b91f6d0ce67de92131d220a8c04388a71166404c0038ff100ae0b74020810f026e3b942b48109a3520a8c04388ad203222bc776850b0b2a0fb48af806c8207062404492130756040c0848e8b2426053c72e813d1cca02bc01982a7010e22ac86383390a1e4dac06483a71ce504260448189021107e60208a6682130eac08182a70bf6021c45785dd1dda265c0fc871305ba4c6c4d88109063d07e604388ab2082431c2748fab0aea4f7c09e8ee703f23ae405780330a1e514c7dc80c91e7a0e9e07f835b80860ee20fccdbd00ae13a40698fb9030707e49864103a4260f0474983b5001e484c6908d25054e16c40d98087115e229c45588ad0bba3fc4863931b20061f643e8813b1cca15a40a68e5d0066143405791c9230a4c7406780c908720e9c2a181030306252446a8913126218841ad43d99dce567476643c1876a003c24282a70bf6021c45785dd132e04ec1e0931b1bd626c21e0c2a7010e22ac86383b5001e3b9c2b4814d26323ae21dac2a70fba021c45788ad0bba4064a5983b51dce15a488443b5854e021c45785dd296636f445690190fba015c27480d30bf616040c6813725fa4f7c2ed8eb90a561434417859526c612dc356906f0c3a0ece329802d10d2084a1d5c26307650cee19d8ed884c70a9c04381c1915e229c776899711663e746cb8d9b032106260e081890112098c96b83ab090a46543ff8fa68757003c044818904c60a9c04388a71fe222bc44f92d7011246647d38ee3127605ac1958f5c84c7098c24291950ffe3e52131c00f054e021c4538ff1115e227c8cc8f951db224ec0b5832b1ea1062604488270bf60eac96b8189090a24ac8ca9033280e1fe431e8fb7054e142c04f861d267a55720c4c08907564b5c02b9199104e17ec35884ef001e0a8c0c48db71dca4504295888909160b2c1318f5f20660f3c5fa4189801e1f74151808923320eac96b8087115a4064771856903110eae7cd9199054e0eac24291950f9a3b642b48087115a40642ca850d029a3aba1d9d2131d090eae15385892332484c0078e851db2021c457889f06ce3d4416a90be872f3a4413ed59d1ebd071e02b82fb1c6a4c2c0e3823300cd06ae34682d7035509d61e7910e84a715bc36a4089830a022426e803f01160a1c0a881530296) (ReplayFast.packedGroup 6 0x13a47bc805720de074c880851883a7336410181d50cd6337a099c0b900ae0184000802509d2034c9098013107a07dc38a813302a613640aa85f90aea003c17d858d08c229bc63e87b708d228a42928231008646f49c8813d029e074c90694d91f8a019a118c00f058a27346224133800207dc38a8061004a484c009813302960bec2c6851904b23202099c0610002009490981f702660cdc11882e901710cde05c81332bce395216dce510bde1c54007833708c2258477694ed1c7108c603092130b1a000438a883d2b3a08c47ae959104ca2882118c00f08c205fa099c00103ee01840129213026639cc16d8e12826702e4000806103ee04cc7178715004a13a4837864509ce2cdc71c413383ee02e40008061004a13a4986959d1eb207dc05c80610002009402b921305ba1c5400985ef0a160bec6408c850efa497409941f783ee018400980b900ae3fdc7dc41f780c2004c000802524263cf40fb803f02a604e4a2d814b04623eaa0fbc03d0026484c7498e59067605540fb433b802639649e988ad203222bc44f829f1f5617bc2858f6105aa470c25b8590866f528c0074325810622bc44f92031e8902e605c8f6e81830a8c01993e281730004030802501720554007846102a6484c00980c11c263a4c38a80771ce90306000806101720554007846102a6030438a82dd02fe39220c1c461184e0c7c1518e2e81730184000802524263a1403080b9208a3924030812f018102e60308001004a004c90981831d0a3e7438a82dd064a14647ca850b01710c9609b8e4924fa3e5445690191db215a428585ef0b21060e0308001004a484c009813902a2003c4e682fb064a3a4c7458e651cea060c0d543259f3a0b7438a8b6085b74f4c457889f05b34f5473a4229896212dc4df4133907a17fc26284e90b9212a2030c22902a201847bd800102661c4413ec1031ef904ce11480611ef600040a98f750fa604ca114c06104523dea11dd2d71edd0186000806102a608ec6b48e9105b23d7c16a85191f6e09f4a7090a684fb3ea475b85111ad209f464042d9821e3e6c02b931284fb538417d423b80021c5c0308153047614645c482598a1658d211dc14b00c3018472b82359ad23a447cd8fb725ae09f47de41159ad23a447cd8fb707724b5c8d28f3b1f7a090c815406180c208ec11a82a700021c5c41e8d691cba143c73a868700423a3c739826500863a1496b91a51d260bec08a82d719022ce48ae809e846b0534030823b054e000438b8001001e1f5411a823a80c3000438b80611c720b544758e2f04973954047c04304ca44bc7244061811e000403087d302aa0792120c8a7116622bc4cb8eed0481064645388b3115e265c7768d2f1a6606441d842419aba35844cc81911e7907961538da51b42021c7d388af114e3bb44cb88b303223eac090d2d71f2901860008717054e00dc780868300c23d7409092d71ec104860308f50811f000438b800f054a1f540478e550242394c724805725ae13a481c8e590c8a139c16e8683290653c2090c7171caa392496b8e5929e2205c996408f8002003c3ea82a508c21c5c0308087115e229c45585dd1dda24b47f886af0d560c7c19083ff0806182c25b8685268a0e9416d82d900ea00dc096824b11da248c0f283d7015e0484047889c825b1f5415284610e2e05fc096808705b222bc776892d06420d7c2014133907a04ca11dc00b1c2508d66b480371a963c0200cc0611d490006000815300323dd411a8013027241140a88f7d02963b4c793800f1e8a15b470f8ea9015e45a48d4423582a202260a5800f1ef6054c7ba87dd1d5204e476985690482291419b40198002022400c904502a2052c09c8013001e054c909823103b307647d542318a32003c4e682fb0a16063411880af066608ec2c693dd04b231e2118ce6529823b9a107cf9900ae13a4102c4a9276215020c6ce991cba3ae475284e703550066000801902a2052c75d81531f5a3efc01f95dd02723ba42b482410c3a189c79f91051f75059e121806e803300040a88018821355747db4019811200040a9803f001e052c28c80191d623ea42878fa70212083caf3912f06da4e7c64d410982a63e5200cc14b0bf600fc00c958300ae13a40698139021244bc5a0906f105611e433588968213142c007802d9d6a00ec7db87dd1dc615a4057859512ba4c4c86391b28033052c28581530a323e6409c803f00321f347cd8d991b3a3b647578569048218743138b411e620e141328ff7186a48aa00cc00f0bf63e6c76c8eaf0fba15a4057803b19ba16542ac92768003022401680011efe17ec6c28d811ede13a47bc930d064a41ba000c0890002396c0168019027a38742ba814f1c2a02bc954850702aa003c0098e592426384c16e803b1c9213a49ef82fb1c72190c14583cf187655dc16288bd1caa010c06480ff0771006604480011cb600b400c87fd0bf612146888e4909d23954986906f0a56194c3d540199c92006428c816709d217ec68a8d110b0206349b492fd27be176c29588231caa3644857906f0cfe1934519401989d2015c2fd8d151a2201040878e55261a46942e0906f0a561494118866b040a1fd40fa4001805a022490980010032004c093401982aa1fec9548507027a053c0078019054613a402b8575029e17e43fd813d2c0a4aa42838155013e))) (q (q (ReplayFast.packedGroup 6 0x3a3c00c8013017e4b5c0aa800102a61c3c010800f1f6e021c45781811eb902fe74280130032000438781551f3609fc1c7404d81c600640a98001017e01343878e391c5e384cac68e57002639642738b370c8a3954393906f09d2060a05fc0570002011c909800b25aa02fc2768e350026136493f80b92a8e17f43fd84af0a5e174427c85ae809b038c00080470212038c00c815300021c3c098804d03161c9c09381b1031a0004387905f1d260b540d541b19e3a3d842c681ab842206460aa800e8317062c7ae418d9ce6567479e418b9f725674747404d80020134399413180264b5c7ae899902623eda0c1ce391c5e394c72c80611cb5038e07183af0031038e7cc80e32426002c0098f5500021c9c3878f971f3a3d4479882d70316205c7cf40e3803205540714131806e189ca5492c281c73e6400c815300021c3c00780e31f3a3cc42c6804d0e4e084409340e38e1e004c3908f9f0eaa00dc04288af0bba3bb40c181310faa038c452413187023a42071c627238d01360a980e300021c3c04388af0bba01340aa81311d223a4c7398683292104c602b815301c6021c00087350bfa011c007813109d215d485982f509524f7c120852b239a0632098c8a71fe2053c098818d048104c675b8fb1027a04c20c6c8ab2082514c0c8404d809a021a098d2091dc9038e0f980e31cad042605f819a804b0a9c0128084805b3fd494a4021934a3d24721401980320c3400c802122ea04e4909803f0016579400981db038e4b52010c019007e0004010801309ba04e4822945b0296022c00786bf005a1c9c28c825903b2273408487d7171904267b18fc11dd206ac2738e94805b00fc03d81d9139a0634107823d04f1008601680210212000441e81210e69042600c8151021104b62ff8b868213008400787d708c220f440780190296096428c8cc1001e1f5c41e90db1bc50086010802d2bce3e6c000802d0e1e0064af3815104fe003c09c8366804300043878109005a0064000870f0e42052c12c812d00020064016803f0042015c8978669207212ecb16808a80430064000870f005a1c840a8800f04fe00847cd87dd02723a1476c80750ad24b047ce412d9f523eac1798f3482133d8c74a8fbf2b1a3cfa016c01902123e9c12c8151001e3e6402b8139005904260a5801880430a741528f3a8033008400c9175107a484c2ff8ebf0a3209645c34061902e092200cc021003239447098061002625dc17d850b0212053428c8b5c8213004c16d8e5880c300640008021107a02e439a92d71c91006600c80610002008441e80b9018a004c17d863504ca1c3c0848287051a0a8c10f8d83001e0d4c8fc814d0a325904641855d2c190426043902702110316009858d018a3a4a084c31f08c2003c15f814d0a32096461f40c58026163416a8f6080c3006400983890eaa00640098087115e227c0848087115e227c4cb8eed0032004c0008021107a02e4387812d026207e428c8259013e0314274906f0c8a199c17d80610362139c16e86ed063e212c64141b19e7a3ae47b085ef03e24c7416a8672818b004c062959d04a104c6009870f04860182096c0131e623e74087c7491ea1042673982d91d25031675c8fb3018a293a00cc001004220f405c873525ae3e540008021107a02e439a92d71f3600043878021107a02e439a92d71d0a0a9c01b87d31e0202144569019096e0e6c00c814d025a003a05cc73900261cda012c8af0262229a010c001008e0424010800b017e1c9c7cf40218212009472d80010e4e395c3908e4900021c3c728850b1cb21a0c01095e71c5d00960848001004a0a34153810f01723d7a08ac61d128d043e00987211f7d00960848001036202e400081090362009404395e7009b3a140e08f9a804b04240008025053e038c3938f3e804b000408481b10e1e0094393819d1f5a371c74a8fc11e7e139c16e902b0a16021c04f8247048a22bc45388ad0c463bb44cb88b320320c7c8099295009a10cc49089d11302192437486ed1b1e1a2c3c74025804a096404382351156410404e82411ce500960ea80010e1e010408781e5234a4a24837850b022a13a401241e59d0a098c08a41d59f523eac7458f350c4e30720d8d2d70e423e7a084c109033706c400541099caa04241468f5c821304240cd804300021c3c04388af1f323bb402b806b04860c742c680611d25066e0cd800103aa096428c8f991f4e3ee404388ab218e229c45980010e6e00dc1988e8f1d6a3ebc80982dd074e496a0eac70f0eaa043c0208f9900ae021c4578eed00da090c18e8e8f05ba3ee2084c0370002004c39c8fb7054e042412c8e8f03ca4dec1d688ab115a431c80c8faf1d6a466477180af02674c5ca98410982120004387810f0086004c7d3814d001e021c4569019115e177408a882f094254aa084c0131f32038c88a82590212027a071c1f31a5502e6393812680c3021c4578eed063a0dcc2c68f60804b07cc071809f0c4e3cda000c13300c2004c0008025242602e40a98155001e3df473e8e4103a756047a240b980c2000401292130266004c05c803f01fb04e4822945b001e3df473e8f751da63c9c7a2856901f902e605c8061000204cc00981d301460754af38f2683ab04cc720803700c2000401292131cfa004c1928f7c83a70184000802502663dd405c850b0bde) (ReplayFast.packedGroup 6 0x37bc0d9811704ce0dbc1bb8385076e1d1c3c1913b07650f061da8de487672f145dc83ed176d099e0d9811704cd08ee03583b3028e0f0417089cd08be08f40ac823a87af0f9c0d9816f163e4dd45ad423b87ce163436b82fb03662d6c9ba8b1f02de3b3411d8e98847b139c78e823d1d910f067938f4502ba003c0ac823b1d510ee674f80091d910ed6a29905303990ece5b2815d02b2003c7a88eaf020e143c0e38f3086e305e4770406b80d63a3c26d827709ce3de416e814702b23b8c0048eb4866f377c6f28e05020e17acab7406b80d60cdc36b8f39028e05647338e5f039a231444f8762866f057479c833702b23ad219bc00f020e143c0e38f5c80d701ac9838e0684cf37946ef816f020e00e41aa80af03e60cdc71383eb06e101ae747806b1c0d07ce08381f2847b1a3411e406b89b600fc0458287028e057401f800f04ce015c7ae82e500d63ce47db82431601099e2738f5d0d1a08f476c411f823e394211dc1070a1e071a08fc0c5023e37441258e2f1c26390416e86d71c720bec1448b4313920b140b7823a823f37440628e551c26139c1d9942f1cae1a0c1338e3902860b940ad811e84cf3954a178e570d06010c1358e1309ce385471c82e5000a003c004823b82923872004c16f039a38b404d40058a1e00ec08382670532128c30e8005116a0264004800704764a3a002c8bf11f2001481143b3818a39547098e2f07660c3c71c89c90522243a187c16f061d0ece71784e71a22345470a810707661364394850f1c72071c0078807057234646a187df21d6135426b8e49261a148c27c8525029216bc7298e1d0bc2416a0e3c355038e10521d9ce151c5e395c1d8d453075f251444f90ad1c710c3e0a18e1c823f003c70e816f079e047c04d42678a1e25144a1889f118648ec065800d20460fbc14240c5818a03341338f0d1f2a0c3c1d5c0011c050c3e5b28e0284cf3944066c0c5075638a47848de902b239c41d78efb05ba3a740668f0f17aa051c76240cd9d3a143c02b803f075e39c477d82dd1a9a354426d807b0dae13a41cd930d20de1a042928645076209940ae83b91dea0bec00780ff0516033478987b70582135c1878c42819b0b7427387130dd2099c066899087633f8c9d9814729b10bce38982f2875f2d946f443ad882e3bd21d5c153018a384c6e884e70002469c0388e1501fe00ec2878e492bce04f47178e1d075653340079231118a227c70f8e388757345468880011c9204f470e95e71c5e015c8d38e151cae1a0ca298627128a24f42ee91651ca60d4472d87111a0638e21d4c715063d0e9e459858d01310e7617d8b5c818b3e9c0628f10873713a42ba8468871f000477d438b88ca01da1c4c18b03050e0632f8679073a19ea1bfc72b255900ae015855e86f3010489741d783ae32621b3d05311e50b4e1aa80370196031c250800d05a50d462749039242212a21a5d3c9226e16ba19dc0330dcd0cde0de88dd018d0ade15b91b4866305147624325855614440c643058566083217ac2b304ba00fc03d94c9041a01bc00b81570aa1064e083819282f714440bd42e98a1a47ea16dc25d006211ec1be8661060248ca16cc4db04ed0a7e1ca941484ff05bc0df4279881a04d2133c2d504ce400213ac4fb08d10896277822484c70a3c61f425188be05fa016d27d02de00b2124c8070e521f7c254421185161a3410840c188c20302123d4b70379091639480d08483067c71a423d879e05bc3bd88b5255600240038d87050508eeae888fa823f22d446588f92402047a00dc72908021fec00d42358cda381a118c11b1c11089641387210e0508861e782990965084603c856f25e106ee3cb81ba841f1ca4a2141b18d0e06c2101c29303be472c04341f985322eda0fbc2250c6507ce1aa8bb483e30e64a6841e5900216ba0ccc79b060904a602e84ed1c6a4b5498595af033204a439f4069827601a20d8c569053206c20edd547095d07662b480730d1a0a5c1e795c683ab1a341d44069832a4e3c00e81a309e216048f78751204a1d5c034404d855e01320e3c37f11f506c60d888a883830e2c8fd41b78ad21a3403c8afb1c3d06c61e788d282f702bc01d8569126a45fc0bd81b720b102f605c80bc8357014438c834b00cd066e38994b305ba26344869118831b1f74313809d031a251425b949c832320f43908184831b4bd404e418b80a2067c91e89e30c2e3fa20c1c4e920de015c3ba40e38bce038a0c0c2a3054a395a098c441088a3722084c4f100a201f493892971dba1fac17c8e4d228608dc06c40fd8b024922071c179246a57da047c29b22e1022650c856f04e9013682e84b706a1006602194cf00cd00060268001008e042400c8f6e809b01340a9803f0032022400980fc8113054400c8088809b038c0aa8019009a038c0478f750a1600043938f7f0bde3904097813b1da504be2b4930f24f9038e00c8e41011e39f4007801303a63df205fc26523e9023e00c8e41003200040268e7d011e08ec39a408f80323dec0008721044101367bc80198032054c05f80e3011e0132071c0bf003203160a98e54817f02fc0269579033602fe00c80bf018a00dc73a8e930b1a038a093d5e71d09038e09e8e650dce0642062c0bf009a006407195e700021ccc0628191027a00dc7ae959d0dce3b9a071c0bf025e3e7205fc0bf25ae)) (q (ReplayFast.packedGroup 6 0x18cc2b493691bc90fbe1e08325075f051400743598be2142c273826b260e2d947988f9b0d06189c04e82eb128a250c2ee90190d4e47ec00781451dd21cb415b433180360cc46f441d7836e0dfc046823b07de2d947ca41b786fe139c03a808d00e2047c7178dd10be2142c1ac83af1cae1ca40db800f057238e434682eb1c3a1024729817912823e4472487cd0a46075a0dbc3591c5e023408f850b09ce01d471c868d036e423470e8e530813060c724435984d638bc046811f0a16162403885f11a1e344c00d84e71c2a146408384091cae1ca4724805702d20ae471c82e5073a394c27490390c8a103c0ef868d007a128c49a93fd128a250c2b3856506b2265c44f860f203225ac37486ef050a165c4e5843b10825062207c61d295e19fc366860721562f42204c50b075f0ebc04e437f86fe381a1f7c08d0476380a1bfce55260e0dfc0ab8159001e3e9c7db850b031a3ce21bfce55260e0dfc19883ef028a105c00743ef9f6e17c428584e70d060bac7714331a60e006c74e8eef1e2600ec19281330662003a1bfc08d04763e9a175cffd2925092e80c91fa839f0ba47e48c0a825b143499d401b85d6006c20740cda6da363a00dc0cd03660234175808100e2006c12581cf1c0a00dc6f9930118e9033636b84e70496033400d82eb0366023404080710b12146403a83ef0bc6142c0968df30d1a4232096c50b056a162412e837f02590fbe70284251f5d0dee79b93d51eb50bae1758001019a3744822801b0496000470285631bee139c1f78dee85d7006c06681b309ce023436b82eb00e237442128e5485d74c1c0a88426803702340d980c505d610241758e0306061d4c06681b3011a0314040807105d6092c00d42eb800206cc04680c5010201c436b84132179006e00d8e06819b02340d980cd010203141258151001e04e40a5837b05d63ec47728eb70bc6584a175c4e700ea1a0c3ee82ea8833189c04e82ab2a25033620c8303000203346e841ad835a3902216c2311ba10fbe36a8df287bf575c706424b8496054404681b30496020406283df07de139c213c00f208a37bc09c83bd1bc9108605793dd1be50f7e1f78e0904960fbc1ef814b1bbd0f7e04681b30496020406283ef007604cc09c8de4877b06dc6f942a98d0651ca125c1b3011a092c1f782a90779033601b80cc877b06cc046807107de1d4c20c84211bee18d412f82b52b421ca46fe83df2c0619e4a2592bd23ae12a48fc83bd0ca6375a210c3ef1c0d10660d9808d04960fbc11881ad835a3dea1f7c08d03660fbc20c841b82a20c140004419811a06cc1f7814b036602341f7803f0002054400793070102031420b8b6302723e6c285818d1d3e3b2401d8132882f3ad479c83251f6d06ae20e81aa84930ae41244069848201a2084d30702110636155818c8323004c0c84339853a0ce204bc303012d00861818020882b16c401343ef849601c41f786d70827000408d9261084a3e6a1f7c071217a00020e7d181000104ce341850b09ce01d42b480af039e246c46389590265092e6e8824b00e10fae75b8ea91a5e34cc012408f9be6377c0478e04873b4be4205895884b7302c14c8983130e4084863953a83ab14641ce407180e2096c714407189ce0fac1f7807100020752206cda11b4a3dd40128fa8819b33fc67d80251c1101c61f583ef00e20334209840d082a139c6f982e521b215a41fd441580822d8a209cf99234e37f21fdc1371bc9033603880cd1f2a380c0208b631f4d0fbe08f83eb00e20534273800f1c7206dc09b8e1c87d701c40668e2f029a3cd4273800f1e3a076409b8ec880e301c47778e9d1c524eac77a41d78fbe4c32038c1d700e200046ef80011bde4eac1d8c0011be501c60eb841700e23a7c6ef83b1299a0fea1d8c413082a22ba038c1d7082e0ec41f593ab1be614341f794cd00e10fbe9d583ee80e3104c03888aa87d7033420b81d70762380c202811b1f510ec66f783eb299a003c9408dd31e39075e20b80cd03ae0cfe0008dd083af047c6e88e150a1a38bc13583b11cae5334007851906aa075c1438e391bce23ec038d0c704aa03fc03841d78e521f8c6bb833f100a396c2f781d687630ec470a44179caa3ce475a93ab1eb9105644f92031d49104e88d800e84ab19bc00740cd819a0954777440f80021022066c14f019910360cb8e06881337dc154d59d1be503361548589019a035606a8dee83ab07546f943f98d06139c78e94251afd0aa62c480cd05520e3c00083d9ab3a3bd2154c2a90b1203341ec83f91d3a0feca66800f027a3a642968ea487f7046c75b43f987b20aa42c480cd09ce0fe41fd8405a99a003c201c07101fe06821fcc3d90b1203341fc82558b12095406643fb83aa3bd21fcc03507de0a4ca9043ef82363d7a1ecce9f05521624066803304d63bbc0aa850f001e01bc07f813d1d9248c4462889f07b10fae08d8f3a85530fac0a48f390b12033400782a9223622bc44f8de71eb90fae1f581551e210fae79c8589019a00d40078ee31d6a446c28783551156431c47943db82363eda1ecd2811e3a0b9434694e884cf0abc042423b818a047c11d826686df51dc221861884cf051c0d986d704ce056408b8def05de377c0ae800f06aa2c4c1b783010b1a2c42133c1591bde05740078ddf0782382415d8267052237ca133c00f05de) (ReplayFast.packedGroup 6 0x66c01281ad0136075638982dd2232241c94e8f58833700940d682dd000a1b5c046850b03360752125c11705de2c520cdc19b0137055c0074025835a1c4c34182dd09ce02340128589023e00dc0888c1d054e146c1288f01013622bc31282a913623bb49c587b328f225ea012c005011a0094157824b023d0abe012808d0dae006c00281ad05ba0b941578e1485cb06b4002803705ca0faa012c005011a009408f80370819009634181ad09ce17c4285819b05d6003c0a08e1d1a7a350401b8024835b00147bd81ad000a37dc19480051d523c9c17f9452835b06b40ac81ad0d0600142738f750be2142c175813f1da50bfe4a2889f215a3d12015c3f7005506b600281ac855f041c15742e580662c2445388ab1166431c15ad5cf20250abe2c4850d0a32099e5ae826716290a7e3b588dd0ce109ae083923e84cf547417f839504ab0e1408c424b9d6200cc206423580ae4a6210dc49516b505fe16e82a302fa021c0258ea082fb117c151817f010e22bc4568eed11be207204dd0e1132102660b794931e5a4a52038c16f06e1001604c80710136381c12f80051c120ad490c8234800b026400295b11be501c600280710132026c087ce0324fa17c428588ad128e381c80c861d0b2e1f342008e0903fa4a143528b510e5a3832068c5f50be23eb204cc09b04ba010c068817d0436092c8d280992b424b442004099800a01c42738f5f0a1649f41729581128e229c007861d11663c7c04c810f1d6d092e0be821b04ba010c36b8f9b056a18d4ad094232c1207a41c0421b800a01c406885f10b12097402180810dae1a6c34195b109be46247668f511b0649f48d289b7128e07f445680ff1eb61874a1188df0b0251348fa81bf28da51ba0fec2870562021c007824b115905f600280d10dae05f47ae8fb71f32086c15a850b1f5e251c27493b1183505f600295b11eb90356285894681a30974021800501a203547ac95812b623e540078fa9234a18d42008729295e51fa06ac00500e2034412e80430036139c36b942f02fa3e6c7af91a505ca374cac080ff050e003c0fe8fbf0bea03540a48ee483fb097402191a500ae50bc6dc8303069e02341a88d531f620c0414f92f302320504772417d800a01c4068825d00861a0cad88f51234a00dc07f817d1ec617d438881fd001e49f445688df04fe052476641fd855e44fa0bec25d0086469407f803700ae35d4181834f06a23d6c2f5817925e63b340be81998292003a0bed08504cd0346002807109ce023436b8fa71eba3e6417295812b62015c0078fb701a248e47dd80ff0bea03540a48ee281ab05bc0be827e81a3201c02b82b506060d3c12e80430e564fe47f394af03fa056c31c863106020a7c97081490f5a12bc24194d90375026e04d800501aa001403883bd09ce09ac0688035033217c40418749114e22ac4568f5f11663fc486390190e5226f47668d83288e3d444a385971eb6060c30e87cd1d4a1b3408382b904a903460028071077a09ac79a8f1d1e7617c4346872923123b246e9821b1e620a1c79b818301a23a7a135c005284a066404388af113e353ca1286831e3a0fe4172898883333cd43a48f58821f001c935409b800a0ef406a800500e20ee4087874901363d7c1f98ea503323d6c97981431d9906661358041234a03fc02b819906061d4c0c183511d9a3d8c93e85f5115a237c13f43f3820e143c0d08947001e18746a1409b800a01c43a492c7055a189c456809f11be154c287854b1d4a09fc04d8ecd03063d6a087c3b9021e00121dcc00500e2139c78e82e52b02003c0ad814907710ef679c87491eb9026e0388179000a139c34192c7055a189c45788a7013e1774459894f0a72026c35486e10b8d0dfe7db8eb52aba0ab419843599f6e3b8c963955d055a22b404f88df0aa6152c13f43318a1e027a191cfb71dc60ed475a427b9eb23b342f880832036524a0ebd339001d06de3ee946127dd01c60eb800501020234038801b1e2206dc77a945d2b02003a0ebc1b7000a0204046807100360ad46f48f1104ba1ca49d241b7800a006ca6a827a8267146458a40db8b02426c6e44005836e139c00281d70a160c8c2f880db02660cc426e813f1bca0bac34088ff1c0d0cc6099832301b617c428584e71c121a0c17581c1827e3792099c32301b6142c2c482b3003614646ef811705de2eec822850b0be22f4401d8e09026637940a2800f0fba07045eb83f5122a2f32191c01b01b637a20ebc005036e023406280db09ce380c0ac81471bbe379400482e51be5036e00d82f4800b06dc6e8800503ae385472a95a101b60d6c7244285928a250c44f901920460a141f9859683af06dc002808d023e006c71485f10a16041c72a95a108020d4c3e68322800b3744046811f003638a42f8850b09ce395c34182eb1c3a0014724805713c638e40ee82e503ae0b6e0a0800e83af47ec14c93b912c1001672a8e570d0606dc6e8825d0086023408f850b003638a427380750dae38548468e531c92015c1ad84e9261a38e481c80f105ca001408c82db001d06de1bf84e7036e0cc40eb83591bde04fc0ab8de5077a003a1acc50b260e2d940ab800f1e6206347cd4331836e0dfc18187530036139c03a81d70b12142c28c83310be20d646f78d011bbe045c1778bd10c02181c39683ef1c120aec26e8dfd123e))))) (q (q (q (ReplayFast.packedGroup 6 0xb40278005009201ac13e825d021e3b647a8816f24fa0a6c45788a7115a227c7f888df01e1043e087805725ae48e47718f5d01fe49f414d88af114e22b444f8ff111be1eec13f800f0be2056c05b410f84ba0014773816f24fa22bc45388ad1ec2227c7f888df053603c63dd9227001e242c4a3406b805a013c3a980051c1637dc7038dfd1a0237946f9825f0e46193c7fd862f24fa0a6c33e943f115e229c9af889f1fe21eec007402d809e001403580c504fa0014027806b018a07bc12e810f01e23abc7cc8f51020e143c584926b005a1c8c7ca8947115602ac006857b0c3a431c911867f01960f341a9813523b64cf2078c10f03de015c96b923922823ad47ae80ff01e2143c584926b005a04644a388ab115a02ac00680b70c3a431c46f92230af60df406583cd001e0456a3d8134821f07bc01b8753000a3ae46e08fb91f3a041c2878b0924d600b402b826b115a02ac0068fab1ec23ecc46f92230af60d441e68fc1026a17d48f840c59c1637dc7038dfd1bbe097c391864f0a1e045433c406b800a01ac09081751ea2031401b810e82eb00dc96b81411eba003c0a18fa70be2142c0db4121806e3d840a18fab021f17c428580dd836e0b6a035c04f1bee050c087404f80d6013c09080dd13324b1c9b58359115a152c2a992d711be09fc76c40dd800a3cf406e8ee6824337bc6f280dda58e4dac0b788ad0a96154c984406b800a01ac06e899926d60dfc287811fa5ae3aba06eceb91d863cf2035cdef29024daa027c04f000a55c4035804f018b050c05bc1211f4d01ae0a18faa809f0014285936b0a123cf2016c5f1020e2c24286960d115a237c80c81c5037e0ba4942859707462fdc0bb90d2804b17c475789271db1006e2c485f102d206fc208946e800b006c0128005011a00b406283d91df500b636b8005011a0bec027806b016e00b42c480250036139c03a8efb0b1a14647848e9d0076143477a868d007e01ec36b805701ba0b0461f908d05163c3c00784e9028a3b142b480af123622f410280cf01c30d4cac840dd9dea00fc77786d50ac608d478740b78dae001404682fb009e00b42c4802500363a7477d858d1e263bd42868713051e02dc28c8c3f00760af4007825b0ab2073a05bcefb1dea3c4c6fd8eee813303c4a24406b804a006c6f4402d809e00b4012801b09ce3bd40ab800f065e04fc762404f805a009400d83d91c5100b6012800500363bea012c6d7000a023417d80b701ba020404c82dd009e00b4012801b09ce0384035823b0c6a0b040ae8e3b13be086a070cedf00123ac205bc0dd0102026416e804f005a001400d86d7011a02dc28c82511d61037604c804f011a047c0ea959d005a3a9204cc099011a00b400284e71d5216340048ed28133013c0468099023e00b4012869b000a02dc755822f1e8e041c0a287f7038e003a05bc04f011a051c08f4099805a0014273808d1d522c2493588a7000e0e9a027c08d000a142c01685890a321b5c17d858d16b900b600286d7011a00b40ab804f01320bec0ac8f7505ba02340078edf08be0f5a04cc6d7000a023417d850b0be216240278025005a055c00d84e700ea003c2c680b708be02646a08d3d1d9a1a341458f8916b6159c2b2849526ea2c7c0bb817501ba08f41608c3f188240d4070888507c630e462483f118750376346803d03be4f54142889f2042128c45c89070c52188c809833912d6228205bc4e71e8a06b4769404f827e00b604680dd009e047cace802d1d9a0374046804f023e050416e800f08be0a8c93e88af1dda0c6412181431c060de47ca404f816e013c06e85f10a160264071c1411c3902de02780dd0be2142c04c959d02823b32027c0dd0be2142c04c804f1c3a17c428580992b3a3784765804102fd013e06180dd016e013c16e800500361b5c0468dd11a2a3444007845f01c6394c17d8b5b0262123c1df9244809f142c16e803724fa22bc45388ad128e3bb4459901920264a54895804f02d6158409a83cd001e117c15193f506be0c6206ec00501ba074c0ad8f7483a7023406e811f000a074c00741ad8d1a0baa06ec50b0be203740028e41136e04bc7bc8f771ede3b4c0cdd5e7030503760028df6804b139c0d682dd004a03740cd81591d6e00240a38ee4833700940d682dd000a006c36b808d0336146413182511d79098e012819b26fa146406e81ad05ba001400d86d7011a17c404c8263028a094474d4263833600940d6800f1d6e117c2f8803b2a0a236c46c88bf11660ad20cdc0251f5206b42f8850b01320374012813f1dc9037601281ad011a03742c4811f2b3a066c0ea8ea6833706b404680dd0b12047c016802502863b9206ec025035a023406e819b023e3af40ead27d24d6229c00395cc8337009406e8519035a0b74002801b0dae023417282511c31037601281ad011a037408f959d1ec9037601281ad0be2142c04c80dd1c42567476740dd85b6142c2f881ad05ba001436b808d07ce117c17d82cb004230fc6208c3d01ba222c1c8409b96920dbc5a14025835a009404d815d001e1c4c34182dd09ce117c152911925422424483817902ee289445989530d5636fc8019013055226c430f804f283243b4324409b804a06b40cd809b03a90946083850f04cd075628c82dd000a1b5c046825905e63cd40ea800f057a0bec1318f588137) (q (ReplayFast.packedGroup 6 0xd8c00c842b07ca263c4f086a2817313bc02b80d3104e01041e2957301720e7c32b8705046608dc06c915681730e1c089801906060bdc4c7958b1685025e277805701a6085c4138097008e02e408985b48173011c277805701a6006416440978852015c06980411122025c3d6874d0ef20e7c32b8705046608dca7182c8812f010408983c700cd01d6010809300e200240168303011a426403a92d70172036c05e8445012d02f63908827112e025c1ca844f017901d604680212132024c01680ef00ea3e62077cfa70be20c0c303909716fa072c2328fbe80eb01c402b802d01263e9c2f8802102ca0f9c002883d104e0624227844b00ea03ba0c4c0090042023404b40ef97322dcc0778b5e82f32ca458d83171645059e39084d10afa089432586470fda1e8421e413181ea43a43af855b1b22029207bc1130f4a09b41b1847f0795036e0688f9f212e453a05ec1b70cd61c1205cc093001200b4181808d0c0e172c2e68721012e0e5422781b70e0a099433582c9131e0a8204bc04101ee069a03ac5cb228101c60108093011a01c40d48601004a2c9a010c009027e01d40048093005a0c0c04680970042034430380b880430c0c04b807f09be1a8c0a0800f00420b2c22f8f9916921c8409895fd091e37241c3826d217206d204bc07f09be1a8c277830325ae3e9c2f880970282181c007880f092a036c1f087c4812f01fc26f86a30606050400780210596117c5a78b4902622214afe848f076e126a03ac009027e024c3008009005a0c0c03a80d1012e4b5c05ccf9f08ca2df40a08494812f0c0c05e80b9012e1c5c7db40758126137c0168303107a064404b8faf1f32015c275860100fe17ac0bc8b2700ea0d1c234407589ca05e427580750d021bc437a84af16be148c16a8f911eb1024e0b38dfd005a059c0048189039e06b4706809302de37920d6c08d0aea13bc1ae85f7069a24ec2958525034e0e3422781c72b461c8470340939c12119438b80931be5062601683030b12073c0c485eb0bea3ebc0c88fb483030b2c0108b4882cf059c0ac800882cf06fc7cd808d005a00240d681bf039e06040e18f9f08ca1c5c0b3830f012638e20b3c71708ca0a9c08888af1dda059c19041c3811a06b40e781bf001200b407f818103a6070c2fa8f9e83a705bc76c41c39f3e11940e188db22a204447244181860624ec0ad800f26ea060488541cf828600220e5c30301723eec232871716fd06fe0d6802d00124b5c7db814309de015c06992d7037e17d47dd834d0a561784046834d127614940d3838d089e111422581c72b46152c2ab81cb280e21ec0ad8a508397209c4498a0d1716169c9e441c78aea13bc26a84c10d2e0d2a0dfc05721fe4b5c02b8303000a042c0a19141037e02e46168e55054e3eec232871716fe2e4c5a98495083e4b7c26241bf811a20f42fb893b104e069c5cc844f088a112c5af8b7d16e60b5422f870a836f069c2278445014906b600481ad0b12050c0c485eb1f2d06b62c4800925ae050c0c485eb1f5d062604681a900e200b40028b270c0a20f404b883d011a01c40d48b27110e2204446887516562cb45918b2f0eca117c22c8ce0823f0f3c0074103a63a12c46ea407b8c022c5c012c5eb0be23e92004c0250012377a012c1030013143c0048117004a146499d40258012045c28781070496381c6fe8ef917522c642ab85a1162d002603d802d0012047c96b8f9b25ae143c0838f95004a17c41d7817f88be5232090d28f001a4482004c11f25ae01ec0168f5105aa051c76c816f039a002475188bc823f01ec08f84ef007e40347cc411f8a1e00ec1358fae80f701ec6ef802d1ba22c2493588af114e00340038e09113e22cc15391d11be501ee03d8103823e3ad203dc1070a1e01ec96b81891612251c7cd936b115618744cc90c704ca3fdc51780ca80f700b40c48b0924d622bc453800d000e227c4598fb7054e47447ae402d805a01ec04ec0051ef901ee0168df7020600b6016807b024202720bac0051c15048600282d902b2051c7de8eb91e7a0ed4773402d80f600b40ba407b813a05fc090807b09b61a8c0ac81ad022e051c704815d001e0f8c0db8def0782377a0dbc2ef056637cc46b81f8835b0b640ac8147036e53840d641b7835a4b5c76c8eaf076a3cc2090c09d02fe056404e817f0242051c19b412185b205640ae8147001e04840d692d71db23cc41da8f9a835b0c8c79c417f805a05de0c48dd082433a9475b8e9f1d32072c75940f18bd617d47da409d800a02747be80f1013a040a078cdf7013b00b4002809d1f5602dc078409d805a03c4090809d000a3e745b28fb8813b02740bb8157001e142c0c682f51331027604e81779f362d947db409d8a1617c417a8999013a250c80c91fb2926003c0a2832325ae3b62090c02d024205d60028e58824300b40c480f19c0600146e88e0b0a1617c40788e090242003c8fd896112b2227c7f88df30ee60702090c15701e3142c2f881170a3238241778ddf17a2181c39283ef17a637cc6f782b317761a8414c817b001e05146f240e382de038a062cde5036237ca027c4b113523ae2024d085010d00b6002802d1f7a3e6c7db92d71c1100b6002804f005a012407880c4821f3aa493d8ed281e3001403580f125ae3abc93d8ed881e33b8c93d8eb480d73ae493d8ee68093) (ReplayFast.packedGroup 6 0x4e42108de4816f029c0a58e48814f003c05b8f351c5e3c9c09c814b1d923a7c0c780a6816f003c05b8e5102724d940a58edf1f4a3ac46c68f58816f003c0008dd102724d940a58de50096377c6c680a789da017409c93652a8e3b347ad8e35095e3a9427185e302d625b204ec00f0762029c04e911b115e227c9ea8f6e814f00046f7409d801e13b402e82970d1a446c457852d113e4f548e18ed305a247ca04bc635017d0256110937e80cb0f3c105400988be1f741ff40078c4e05ea002c097000a002400380651d7200048d3819680cb00140048065000e025479e8001260e39642028fb8812b00042128fb880cb019404b8001000d019600480051f7a00240028e0b012a001c0a58095000e05440328009000a0c147d58eb9001e0c9479e406580ca025204bc00902e902560048007000a3ef472c811b0123000470540098026024470480910012001c01f80011b6e36e460f8fb681271f1c20384688123001c0488303000200240a98e030a16024c00782a50fba025409b8de50ad216544ac8df305aa55da04ac3030002054c701800f0fba142c6ef81391bca15a42ca89591fe2235c8c24093800e05440044091800e00240318091029605440078153012604e404a8097013709640c6409780c61d4c6f78d63007e307a04aceb106da3cd476f8259007a0d9ca2940939f4e003c3ee8f3901260c9475240938d0e096420c4091800e052c15981510836377c0a98df3001e143c28c8299169502363878717030901960a9800680c700046fb404b80023812004c00702ee00240008e091bee012c01b937b115e227c6f990cf026e235c63a404b800e00046fb8e071bfa253477c864f0096148c6f982a71bbe143c04f861f0c4a00dc9bd88ab2082514c70388a7116622bc44f8eed0bba22c467d8cff000e0b546ea929104520254272800d03c213dc0b58e051342383438b94f906e64f5c3e7894a801305dc0038231000e0f6c00387231bb5001e00280071e2a00240038de8805701fc2bd846880131944003c06302ea01940468009260e00ac0ab8063000e0014773800f1efa3eac0b7845f0be245b4741408d82b200aa032c0630056001c0028ee71cb205bc93e88af114e22b444f8ff120323a0c7d58f6101da243a015c06302ea018c003800500ca00ac004930700c6001c0ae809d000a3ae4773800f020e05bc22f81bd11b622fc0e640659d723eac4f98ee68057018c003800500d63962003c007027e018c0ba8009000e018c0a2802b260e001475c8fab1efa003c12c81070be21dac46d88bf127e19c4065917f1e7a0d4c30e8fb905824562015c147000f018c0ba802b099212ec031800700c900ae0158007800e018c0028e591f5600dc28580cd1f3a3ee40cd8fb28057018c00380090d36001472c8eb91f56096493e81070be23e34b068f9d115622b42b3930d12aa237c80c8523038a00ac2cb40078332018c0a18009000a396475c8f610a1e49ac5848107052e003400388af114e22ac44f88b3218e3ee48e8866f1efa19b479e4065800a396475c90f31f3a51347d9406380260022023c11716f62d74183830b16962cec208806500c6391ca528b04805b03ac87880bb08690026004802d000a3ef40468fab012617c400780bd1d72011c7de800f0fba45f472c408d811a0564046800500123ef40168091001e3ae405c81471dcd02360028009005a024404b8457060602347de800f054a3d8416582d50135025e00280091f7a00b404b800f016e3eac2f880a7017a3ae4023c13f008e3b9a05ec5f1020e14340bf40b7814e00b404b800f000a00247de80b71dce02e40ac8eb8817300140b7845f020e06f446d965f1ec102de0a380a7805a025c007845f00e9025e0488093801200147d580931dce27cc75c8157000a00242f880211cb1024e00280091f56051400280091f7a17c40168e5902823ae40818f6081230574004800502923b9c7de802d1cb20a9c08888af114e227c9ff92911ec101d6181818080e312549ba893a80af17c4010c50b025d006601a80848013024c00480190042015c0ab8e031c1217c4062800e80af380c2f88dd10a1604bc6f240218032024c0048021001e04fc7018dd11c121f748be40218282002200cc02101260024016801902ae003c02b92d71f3602dc2f880471db1015e004801902ae003c0108093005a3edc7d385f11dc6011e4b88ef703d500660108093005a059403a801925ae02dc2f88ed902de2c9c303804700e201d400c8721014e0024010809302ca03dc413802d016e4b5c6cc84df09de0c0c02b83c502ce177c234869501220e548628097131e142c5a5409784ca0da410f81790c3a0354071409181ea01044c58131005e0e64085809103d9015e39092d706060b2413281d302f1006603a8021012605940168fa70be23b8c0b78b271f32181c00c804782de2c9c22b841d111a4e8458e830916510066038882700ea00b40108ee302de2cbc41e80931f4e17c459381650b6200240618303000a2c8c00c845907260e1440f89cb1222011c58e831506220c1c5948b1b163e220413884490df5011e2148423165a04ac590401980e213bc02b80d3001201d410b8827005a024c010816509be16c4181808d012e02e40238881110e00641cf95f3131e2d645a48b5701f22d5200cc04709de015c06983030226))) (q (ReplayFast.packedGroup 6 0x3822034c069027601a400d82b909020c0c3a9803100f246849b281a305da34041078f9880f300c46ef8e0b1bca37cc70292f90d1a138c7fe40698036003c03c937100d202047244069a3420bb40344081a6e200c47a882971bbe45c470240798036003c0188dd10062020403c91a0810302047aa8f51052e020c75c91711f65020e14b81d91d3245c4770408180624b5403cc2d11bbe379419d8df2803700c4216801b0572009618187530062381c6fe87291cf1006e0078031026e382c0188dd11bca36ec6f940038006006c04080791c0600fc7868f750a32002c12c84dd282e04248d8800f0c0200940d5845f1979020603c8e031eea002c7868fab02ae0424007813f1eb23e94a4f8ede80f703443038bd080f3002c03d80811f563c3475881071ca23dd412c927d1156431c7d380cb06a605a4ac8807880f73c340408eb1020e045c03d40819c0602047d581411ca200dc02889e303ba3dd400782a3010622bc44f879f1eb102067ba8e511c0601040408fa9054e044445780b91ca23c347ba8edf1f52044445688df115e3bb41538fab0e26003c88c82d1016a3bcca63816b1fd23e9205ac45f00a200947f4816b1de206f2040ce031e1a39447ba8fab010202d47d6871508ca01dc7ac40b5a4fa22bc44f804100a2369c7d58da300fa1ff47ac82d7051a1e7c96c919303ba0f3415f8369005e565c9ce80b508e502067288edf1eea49f4457889f016e003a03ccf3520be3d6200dc0030016006c0408ea900f202f4a0b8e411df636146c08f7d0a3202747698f450d1a0e747bb85811f1a49f42588f791ede22bc4cb80f8817b006c6fb4081803601e477d81571c82015c10a401b810202fc05e807901ea505c72c94171c2a027470e8e390216067c2c08e551c2a027470e801b27aa38bc15f809704f2564200dce15013a387401d810711f623f4863904111be44848bf934f0156187472d801b1abd042e70a8e39073a394a07ac2590a3217c408b82ef17a2381c30387fd0e4e10c45e980f517760b0c6e840f5862a0c4c1848bcd1762305c5e3409d839a49d474140818102014405f85f1017a01e47c684b70ac615a407a809d1d723d847738b0924d60a343d888af001a0b446c5409d817a02fc085927d115e3ad47ae889f24d60a3404e410b80f202f405f85f11f1a158c04080f509e20c6c2b080ef00fa042c15f8043012e099431a96091476357c93186071fd2176c93f81ba821701e405e80bf0be23e342b1808101ea0c6c2b48561096e12c407785191436020c457899701ee03e4081cf5120be3cc207cc0510f6249fc168819f26d2359432286530c9a1ba4377951705f252f43878815070a04d4a0481190d3e0e5c30340f781ee3b3207ac5190c023ecc7ad828d20be096479b82bf18c5020605f8081017a045c177807b80f6058406dc4f11b2502fe03c80bf1c520b0c26e91b11bd102fe05e8e9d1e2a304c8cd9171114e3c3c6f48f111e123fc42788261261a35947f4852b0ca63bd417c905f070a3bbc08c835a817b01e405f80db02ae02f472c80f506d2564472a40f59c72142c02885f11c5e4f5447e90192926392470e87751ac902f62f880bd0042082205ec0bd06d20504ac880f4817b17c401b850b0042050405e80f7a0be3b2207ac5f100423b8a077d0091b39036e05f80db00f103ae1468b0e81b7055c6e885f1006e142c01080cd1bfa3794069c2411c0902fe03c8f1502ae38a460980370a1602fc51a81411d8902fe28581571c52304c2f78f17013e18747888d5f057e3bd405dd05f1ddd01e600580bb00fa02fc7be8d811c823bec6c280db01a600fc08487eb02523ddc7aa8f450ac601e4071c68d1f11036e05d80bf1c823bec7be800f01a60424822813f1eee3d1479382951da5034e6fb80bf801e02fc2f8845f01a6036c0b484dd236200fc08481ab0c02146412c8cbc81b702fc069811705de096409940d3801e02fc22f85f101a6010406d84dd2362042430081ab16f9036e06980bb1c92010469640d39c1602fc05d800f1ba2034c1458df281a737cc346813f1be6379446b856911a63a0a05fc0bf017638a46a68d5100fa37a401f87eb02523c2205fc0bb1c52003c6f48f15021204fc7878ef51d8a138c19740bb810205a400780bb1bee3bec7b78f45052e021c45385f11efa102c0108f7707123b4a05dc00f01763c247ce8dfd1ea217c4028804105ae05f205dc2a3006e02144569019288e01f402e8d65017655cc02080bf13c63f8c11c89cf031609a4787802505a205f205fc2a3006e021445690190a1602f405f8ee71d063c5205fc2d71b763b142f8817c817b09ec77a40bba88e37a47028e8304823792001c003075502e644f8fab1eb20b5c8c983690171000e001800a81730b5c38985dd1dda227c801831d0f3e18748a3406380fa26ca001c00300c6054419f40638002382c00180b900c6053415f80010a32377c6f9828d1fd618746fe8e07271a357c1ef40b980c600046f7905f1be5000e001800a816f28647ac409d801a1e7a001c09d208a000c19f40a7917e23e494380c88007000470180011c16003c00080031bee377c15191711c0a003c0008dfd1c0e359496a86531be60be46dd84511bca4e34a044003800237dc0078df307f60b5c9ee80030dcd02760008e0b013a029c7ca800f000202dc6e88df71bbe) (q (ReplayFast.packedGroup 6 0x5c7398047008609746928d2107ce0ac410382d11cea4a3c140800d03ba07843da821d06a6052406380cf1cca0404082876f07a22394a62406f800a011c2ee80071c261ab40328e5d134e1f740078e75000a1c3c00b8e7304ba081c1688045000e384c0328e5d233622ac8638033113e0482032c005000e384c04d806f00ca0b3a05bc005039102d696b8e8480cb0014032409b800a00b2037c005113e050c732892d002e39cc023825d000e384c0228d271a4602d41ca83931cea01bc05b873d1d1a003c1e7809b0502481409182d11d2a05ac82385f71056434422a85d909d2468c1f140b7800a050c73280171ce6011c12e80071c260114037873d016e003a05ac047016902de1a483cf013502d6002889f0286399405a806f1ce902d6002815b001e227c0a18e650bba005c739825d000e384c0228d271a4a34846918e750c860f3c04d8283024600340f081e302da05c409285710ae627b405a898b07420d94490922b0e8618743ed86ac816b001400b8e7301b248e2037c1dd0506056c08f401780de227c00b406f800a001c70988af258d005e00b8005000e353c7094017800a23a42ee80071c26189c01a82ad002e00140038e13055a00d41818e75000a23a42ee86270d0e077c715928f1a064bb435681ff074a10dc11587b50ee2093447688ef1206259491782e680cb1b5c0014047800a352a00bce750d0e077c1964007800a005c73993071d22001c007806f1cba189c73a800502b23a2c3ee8065008d01be00280171ce64c1c7488007001e0aac0228355064a3a2c0a38e651cea02bc1e781df21f24bb2003c005002e39cc9838e91008a055c0ae81451cba3a2c0038e64802f001401f825d05b20acc7459611002e01bc106861d043a03fc0ab835327fa3972022c005008a419c7394045800a39c405a8e91011e055400280b51d22003c00293071c26023c002814f008a397205ac005016a02dc0028e8b001e046c1928e130296397205ac00502a602d205bc151016b046c709408381063eaa02bc0311e89013e0028013009e3994773803101ee3b4a027c005007a004c0b98057249e13842718f55009e02ac749805d008201f41ea802e812b00140478e091bb2002c7018df3016a377c05e80b722fe251449e8943113e3fc480c80951bd205eca4a8de51c0a02fe1208c56812b04e46f28095061902de0028dd9011e002c704861d0c4e02dc70340bd800a3764005842d1bd202e6aa78080816b00140478df31bb2002c70380b5085a37a48618080816b00140478e091bb2002c70180b50c3a189c05bcdef0b46000a05ace0902ae003c14c87dd0d0e1ab44c18ff1204202540e0409d9c1a1c9c703409b91a2233c44f88ad10de4bb2047c0050026000a041c0831eea001470180311d15020e00283030dae005203dc2a3141501e64a3918b019501a638a80c080af17ac93e9183114e253c2a385c2804b0004007927d115e22b444f88df004a0b7c7d98a191eb500961d68f148007015c01280031d16055c72e8151028a39c404e8e6480af009400a8003001e3a2c02b80691d22026c73983051bb101a69838dd880af003c6ec93071d22052c73a813f1ce239942f881b0805b0a6c73a40258006384c00a8e8b0a1600940168e5d00ae39c42f8810700d23a449b58e8f1ce60354b0681fd0eb901a6001802d1c26009402b81691d1e005415c80031d1639c42f882451cb9015e00180151bb2015c09d800e80af046c7488e5d008a39cca758e8e808b100c747402d804a000c70980371d16142c00a802d1d22046c73885f101ba39d2016c0250006005409b81411d16384c6ec8041001e00b412e8e851d1e4694b0095a0805b37642858e73149a3a340c18e84804b000c7458e13002a3a4c732802d1cba0274738811b1d2200946ec94cd1d1d00967098e8b004a3992016c0031cca3a2c02b8e71029a000c7458e651d2600960078dbb1ce9005600a80031cfa3a2c749850b004a397428c80691cca00b473885f100f23a4402283ae80f3397473e8e93028a003c03c8e730582163417d89c7187d01e62f8829e80d302740168e70804b000c00a8025008f04fc7324045a3f63f24a594025800600540168e8b1ce217c4285949312c2227c73e8e9302ae0092016c0011bb10096007801b943239d200ac00300360054742401b80063a2c7098e5d0a1a39f428c8dd9000239c41288f8d1a1604b40b0816905a21584746802d008d00560018e8b1c26142c01b8dd9000239c42f880cd00423a3c746819b1cc9000e00181870006006c62b8031004a06cc2f8804505de045c00a824100f1005601880250366011408b82ef0be2017427695af20120c0c3a980150a320964034800f00f6381c300872d0346095c15b404582ae003c09f8015804a005401885f1018a3822012c02504e638d40b5805d006204e48948ddf1bca38142f19534804b00c40a58de8802b00c46fe9243008a096428c80150576137418187530062402401281b30be20bbc08b80691c0e01ec0fb8600804b0aec01880251bd1006e00d8002810300c470483431c15006e00d8c5680f31804034c51904b22f4200dc01b0062374200dc079003609040188de91c1601cc702856300d101e60188dd1003600c46f480571bc901a627180e31be5006e00d8069006201e49b28dfc80f300c46e88031011e) (ReplayFast.packedGroup 6 0x18145e685270231014e01e8e1d000e00c40008e291cb61c5400482d700a638540e695cb1189014e01e8e1d1cb61c540038031000238a40ad94f5001d01360108007007a35a472c82d700620004714828927aa408448380531ca64aa40264053807a0a249ea88fb11ce395447e88cf218e001c6b48031000238a427180531cb61fec39380611c3a527c939800f02b63852030c1ef000e00f46b48031000238a40a181491c2a003c52e861d0325015627180538e2a0182026c0090752396a024c0070062000478a80ed0dce0d240b582d11fd23eca01ec005000e00c402280150052011401e8f3d000e35a478e80311e4e00047779417001e051c0268ec9293e3cda01ec0071ad2505c00780450062000401e8f451efa011c0ac8147009a3aa47698d8d1eed00f600280070062011400a80071ad2505c00780310002011401e8f1508be3d844e2828702b2051c0268eb91dce3ecc1aa83cf04020d2201ec0071ad2505c00780450062000402481df27aa23ec86388e7008e05640a3804d007a3a7474c949f1d6500f601e80071ad227141439417001e00fc028835503f6090c03380ff0a1e032a024c03f000e00c40008d69138a06aca0b800f008a00a477a845f00a63a941aa8049028e020c28883331921014e00280070062056400a4049800e35a476680310002505c02280c302c601340248f5a809b00c43b34049800e00c400088cd1de9011e0108045800e00b60098d68805357940034021800a001c01880148037006c5de8c6b0aaa318200dc01b17761524633401b8a7a14ec5e140178146004c7db87171ef1002672084651cb5001e0028007000239c400b8e1300363a2c2f8800900423992004c0051ce23a2c2f880030026002470980291d1a342c0a08e5c805300147098e7d1d220a9c04388ab218e22bc44f85f10b02050472e8033020e4c7489080491cea12dc055800d02d64a32004c0051d16384c7388e7d1d220a9c04388ad2032237c457892d001e0134779800912e202340b583cd01fa399200dc005003639940a180050052004c7498007000239c400b8e13005a003c73e82a308be39740198107010a22bc45588ad113e431c46f9505269e17ac74a8e8d2552141c064800d0f3e39d2014c0050036399400380011ce2005c709802d001e39f4151845f1d22021c45788ad1dda237c0a18e5d020e54140de934f0bd605ac74a8e8d12763a4ca868e748037001400380011ce2005c709802d001e39f422f811d24fa22b446f82df1d1a00a400d8e91008a3a4c0388074808b001400380171c2649f445785dd1cfa45ec0938e72803700140078e7d24fa22bc44f801300363a4a016c005000e000400b8e131ce20524732815b24f6397200bc005002e3a2c01681471cc900b6016800f000a005c0ae8e8a805b001401680171d16001c0008e711cea001473e8e73053a117c1e781591cba041c01c8355015e24a41fe402d800a005c7458159000a001c73e80011ce2005c745815d001e117c72e81070052143c01d80b71d26163473a89c705f61a340538909005a3a441608635187a38ec24a402d800a001c0008e712b8a39f2014c0051d1d005e0028e8f000a162405a8002800f001400b8e910026001c7098045005239cc001802d1cba00140ad800f00263a4c0a18e750a5a3992016c0051d1e041c28781a1001e350c30e8e750526027a014c00520cd005e0168005002e22bc00380871c25005e00280171ce609740038e13008a019472e802d2336014c455861d218e01bc014922b06a61972014c00500de005c7398065005a014c30e8e75008a001c7098e5d233622b446f88ab218e00cc44f804704ba06cc02a802903ba0a0c1e680c12462032c7328353043e0ac400783e900fe3a2c2bd944480ff16240b4406f805a12840294055800a005c7398065005a014c30e8e75008a001c7098e5d233622ac86388a71fe200cc496889f00860974a11822305620d4c0078055005e01fc73280af079e0cac9db80c680ab001402280071c26019472e802d233622ac86380530c3a00cc00b8e7304ba041c936402d800a001c0168e1280a700140328e5d0bba011c0038e13008a466c4d386ad115a237c0298e9510b6216406081c480a7001473a800500ca39740038e13008e269c2ee86ad00de026c0078045233622b446f889f0366014c01481dd05060f341f6955302d603040de4053800a019472e80071c26011c4d385dd0d5a01bc04d8e8b00a602f40608054817b001400b8e73008609746938d2308ee122497d4055800a003c02280071c26019472e919b115a237c45590c70f9a1c3c019889f008e015405e8283001a031c1fb8bcb038a409445b40bd87da0fc45e44055800a01140038e1300ca39748cd88ab218e1c3c0d98055000a0f24022800700ca005c73980430366057c03f855080ab001400787cd1c2639740198891113240942fb81af2aa602ac56f80c701920fc41fb8ca90a7632ba029c005002e39cc0328e5d000e384c02389a70e1e177435687cd00de026c05e919b1156431c019889f008609746938d2306a6086450080c1018e49b4006802f251e015402982d1208e0cf2060c107008902f6002800f1cba010c12e8045284608743c38bad24f2422c4489025020e0eca04dc0051d1620f402280071c26019472e919b1156431c3878033113e)))) (q (q (ReplayFast.packedGroup 6 0x2972011c07b1c820a2c71c40198032006e0238094803306cc00c8007000a00c400d8159028e00fc26d85ab011606ac1f381ef000a2a2c0038a3107ba4fdc050401b8036008c00380051ad21364289851500a201f40208f251a2a483c72484ed0b3a11a201ac07d0e75008e002801b0a2a144c003805100fa01047928d69002600c401181ef00ae00ac0818f9c80571364028807d1e4a13b4804906f0736131c32682e28047001c6b4803100fa36147bc8f6f09da41bc32684c680370f9c0f780051516001c018804d058a008c015801b002600d475480531d4900d688d88ab218e041c169401b87ce06cc75b801b1ef500ae003869b1ad1008e02683e703663854720801b86aa07cc22f80e91899006600c801b0016005200dc0191c120aac6f981df0d0e006c6f288d7050623ec44f90c7115e008c6e8815905de41b46ef4023806a4fba00dc1430af637cc00c8e09055600540f783e703660bbc08b8ddf028e0d5401c8dd101020b349f784f3176a22bca0283771516227c00d80230e960cd43c94019802a136400c806918ae13b40a1802b05de377c6f981471ba2034c340829103be00e41f381b303ae22bc45588ad113e431c46f82831c4e4ef41e680ab02d6554a034cdf70032004c7058df305ae1a34034815904063742034cdf7053a07bc1f382ef1bbe051c1aa82c524dd00660098e0b1bca01a46fb829d08be37cc9ea8769113e0d544578ddf02b200646e84069802a315c2768de509b201f41f38df311ae024c14880691ba20aec5a34069802614b470540578026483c6e08d751b0a417c68a404d87ce16e414e8e40807b002c178808100150096003801480430f3408a4005800e00b40044003800a000a00ac0051bb10026002800700620054010800f004a002401e8007006200040288ef51ec238e403d8d6924fa22bc4568eed11be013475281431d9a015c7ad84f125523d8c38a85f513d5015e003803100020b7c77a404d800e00c40008025007a002471c8021001e01ec77a804d1eb617ac1ba404d804200f400380310002030c0af8025001238e46b48f61001e014495487b11ec60b44034402180120084026815b1d490136004805700420524026927d1156431c0e68ecc80af002401e8e38809b001c01880011de900960048057000d00260038031004200241c78f7d0d1a00947bb84e3009a052476991af02b63aa2026c007006200240128f771efa1a3401e8e41006e0e3c010800f052e021445788a7115622b444f9543218e237c76981431d5217ac91d81070a1e0034065828307d25412012c021000e00c40048d69007a390401b838f0002014427892a91efe009400789df052e021445788a7115a227c7f888df00923b4c0a18ea90bea5412024c6e701ca03b2012c021000e00c4004803d1c820e3c0a48ed302b649ec75440098042001c01880010012013478a8025001e05240ad806a804b00840128575000e01346b484d900fa13c42348681001200c40008f15051a021c4538ff1115e227c01b805100923b9c0a187b11d720b44033d023009f003493540258012001c0188001009a3c540128fc100423ecc03780b30bda003c773814300cd01360038009051a00940188001009a3c5c04388af113e1e7c00692d90042013c0078819028649ac75d404f800e0a3401880011e2e021c45590c70292056c77481cd1d750136004871507161c5416b804d00860094004828d0042001c01880011ad200dc13789af00ee22bc455890913be227c863831d057e056c3cf82431d3a00340ee850f015a033a026c009000e00c4000804d004a00241468021000e014403e804f09e215d40388f3d1f8235a4043846509b222bc4568469113e237c34091c305a202a40b5954480e31a3416b807104063cfa038c715071501be7d98fc1016606e2032c07720be1c5479f404f804a0024146803d000e00c40008605009e277c24a82c501e23162027c061001200840a4804e804b001c6b48021004a15ec004828d000e00c4000805109b21fec0a181490b5e003c2f0806500ce3a74287809f0c3a3c4478482650e4e13b4254835b013219fa033c00700620004032828d08be0dd475c82d700860a340038051135e01dc46d8909103901961468a1b009a021445688df0ed63a7c029d05f1d7100960048021000e00c4000806125520094032804f80a63cf40278fb280cb3c547778ec51e1e138c12940258012001c018828d004200040128f151d8a3c3c34682d709c60844372800f02b63a72012c009000e00c4030802100ca3b9c035815b004901961468087115e227c77688a7006e010c003805100fa0b5c3cf800d03ba49ac01780651d32056c007845f0632036406b82431dc618d49a040658d1a1b9caa1800f02b63aca030cd69000d014e93e88af113e229c34680f72a860dea026c0bb1e29002601e8e55000e00c401e804d1c5e396416b868d1ad20004714802100121fec9548727126e394c21882870bd6003ca4f8e1d0286385401d81070a1e029c46d876a8013001c018803d009a38bc72c82d7000238a4010800900c2014c0a181491c2a1254083850f179a31eca8e927f04aa0be2030c007006200f40008e29001235a431a82650086136468a8d1100a201f4143828b012e087c007955f06d20dac1b0880712f23d4c70a920f0b5e47f4083850f0a0a) (q (ReplayFast.packedGroup 6 0x742474047803a1252022c01d058901060288024807f13b4012403d802220ec3e088f0807735940124039a69a009200fc01f007100c600f80310073036c0124031804a004c005801f817e009200ec0250062001a008c07d0049001e01280070022002a00ac387077e153a003c011000e374400282311bd1004600880051bd100466f980131c161a34001802f09c600440038dd1001e0a5c0398003005e025409e8de511ae15bcae3401182aa0252003c095000a054c6f440038006000400a4003a6ca00e4001801d1da2004401c84f10346468c003401d80720f4c001401180221d4c181838d0039004600884f10072000c2ba93df003b00e40ca84f1255e1b8a008c5fb032a13c401c800321aa208c0a9857500760044a96807d26ca12340aa813d03464de487494a1001e3f7c5c7875b25521a6416684690b5a0d12008c01d002200ec27c8517029e204a00ec01100764d94a5081950bf654b4278874d26f1004601d81950bf654b401c84f122520074008801f00ba016c02c800321d215d4954874b0eae1d6c3af93df0916018c00591a1049e4afc34c83bb006a48ac10e85ad0c760c9c109403b8bf60654951803a807300e401dd213012900e6889807d0a3e002a019ce0d000a000478b402980660b5c3734007906a06940144001800e0002017c04b000e3812006c01300060564004d045005e004c016800d007a00e478a8ec51dde3bd401d8e1f06aa23ec86388f30a0e00246f4403d801a3a7401cc01302a6000a006c00d005900be0a3808e805b0b84047402ba58a20ec014c4511df9008602e81da800f00c400340198076403a002c019000e00b40018019000a16742d085a90b5600340078149000e00840148061005601ac0178eaf1d4a3ad49a6905f01e6564474f402fa4fa22ac8638019000a141c006800f020e073406580f701c23b8a015c0070062043a010c00d001e0084001815d1c9200640038021000600a4002800d001e4d344098e390f12052400c800709da35a472c80311c82385403e8051001a003c70e81cd118a227c9ea8e2f0086564410240298032003400780071ad2004c0ad80028043011400cc00d001e025400a80190042057405c4021802a002c00cc095001a003c0ae800d001e008400c8df71ba237cc04a80131c160a3482f8def057e056ca408b4a8043381c0d9800d001e006401080951be6141c6fb80131c16136400a8d0119fa00a4702803513360bbc08b8ddf007600ac6f793d511f6431c9189496805737dc04a815d057e03ac6e84029805202546f98df70026382c26c8807002a01f42d8802b1bde057415f89371ba23834113828d068100ae6f98df70026382c14493d500aa227c70688af1abe0b0c0438dd0805302546f98df70026382c4038015099213c407d89791c0a37bc02a809c8043141c30e8019012a0034007815d1bee374404f828d1be5006604a800d001e056c0108019002a315c02e84ed012a136403e8cfd001a003c0158785005209d428e402b812a350c70340298d261a443c2823f049218fa010c095001a003c0ad8095001a003c0d980191bde37cc15c8ddf02ba0bbc08b8dd10a1e0a4c5dd4019812a003400794571c0d003600680150052025400c8def004237dc16c803d001a37f400692d5002900a600680211bee00646f78015012a136462b82771be613b402e8dd1052e00dc04288af114e22b444f8ff111be01246f281431bbe00a416890f70f6205ac9de8e048053003404a80211bee005400c8def0026315c27684d904ee374401b8df300ba0a5c04288a71fe222bc44f80491bca050c6ef8e0b0d1a019a010c00d002a0c0c00580131c16025400c8def1be60a2c16b95db00421c547038e0d1c760b046e8803724fa1b9c4578de5113e050c3cf804f1bbd008600680150606002c0098e0b05ae117c04a8021028e526c6f24021802a0c0c00580131c1601dc6e8400d8032001c0238d690072008422f80290086001c002850700fa01441f38013005601040068e151cb200ec71c868d05ae395431a826500da03fc06f80a7044625bc48481e9063e1c3cb01867917524d340e8400d8072004c0068f61007200340d9802124fa22b446f88ab218e01040028507013e18744538037033a01cc015801308be00a4021800700a200c41f38f5d04ca01b46b98ea501fe01e491880c9019607140de926d03ce3b34058835702d6554c34494bd0f6202a47ad84e10b65003601080410056117c93e88ad11be22bc44f8eed00260014003800d0f3e3ae47ce8fb9020e13b4123930d04ca1c3c5d49602801b010c003807d00a2001400681dd24d600bc75a84fd007d010601480070062008a01fc0430c6a0994b2982228057001400384cd01de266c0038013000a144c28a804300a200ac7fb8f988043010c00384cd000a00c46c280610026008428a8513133600ac7b7402180c2136401480070062390400285071d5200fc2ba803500463d14340919b115e22ac456810724d6227c86388df019602ac00680af05060084769403f800e00c40028f6f1ef24d34827835a8073001c028803107ce3c9c78e89cd007205640a384db1d3e3b248d883cf015e0b1c0098f3d05ae1a34a4f9303256e3cda01cc00700623c9c4e68f1d08be0f9c717800700623c9c00285071ad2027c009861d1e7a019403b87fb0e1e) (ReplayFast.packedGroup 4 0x1eb41c283c323b9000e3fd80031cd2011c00a8fbb082a00ba001c0130b4a1fec3f78003002a39fc01f87fb00261fbc2d28003002a39fc1e380a50021000e00794211f7600442308017021a330c41985f500063c4200ac4d90002004c00480230ff6007c00a85fd03ea00f44474015803e008c3fd800f0002002400984d9002a1b4436586350089005626486930d22014401082fd112218d490586b3002a014c024401f800200240098003003e057a011c00f0002002400984d90096000c01a804700aa1a44011805116921acc17e404b804e00ca01ec22d007a039c02287de8093012447b8344807f0e1c1c2804a800f00fc00340438086001a00ac3c3002901660008a02805700ac008402f800600ba027c0011c2901360008e9c80830004757403f808201b2008c007000a0162000c011000200760028f0880230044000804d0016006c26c8013007e01740a1804f003a07c42e880350b9614944cd81e5241d0006000800680230044003402b982638a2012d55926b500860158024803b0074010802480bb03bc0124023803a008a01ac0350049016e00e809080b300741c74057803a297200bc01d002d015600e89de80a724e40124011802255ca028c01d2a920092005c025003a002a027c01d26160092026ce350049012e00e82f88093))) (q (q (ReplayFast.packedGroup 3 0x2554784861d007200ec02b85230cd6010c2af80ff000d00667dd85fd1e21005e00780010012004c008801f0006005c00a8415001e008c00882a3006e0214455904109b204f420a8013000200cc02d87a10042009443885af0c3a18b42bb801900b1009600085071752027c01c861d1db2010436586810dc9008e00080091e2e00945d480391e11007e72c804f1c5204f470e80891c71005e20a85b10026000c7dd8017003e1d1c31c822d11361e8cae1401f8026000426c801f00423e1c11640218eae15e4aca401fac0a004c00084d9113222543d68383070a017c41d90d70b5d005e00080090026015c694822d0ef2) (ReplayFast.packedGroup 2 0x55400083e7005a0014714802b009a000c77789ab0c3a0cc2001c0131e2a000477a868d00220b5c1f3802d040638a2000c0050026000c00080110012003c0178e29009a3c3c78a8ef5005200c47624003802e17842d88003004e006400a80070bfa00ca003c79d00020024714802b009a49f428788ab013e)) (q (ReplayFast.packedGroup 1 0xbc2718011001a000c3878f990e4e00cc40b8007010e22bc4cb89571ea1001e008800d00060a347a840058026014400e40038026014472440018002) (ReplayFast.packedGroup 0 0x6c005801300a20014000801300b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42861 : (runProg 6 (evenMask 217) (s42861,get4 s42861 0) p42861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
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
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h72 h78 h85 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u35 := (R u44 (R u36 (R u34 Z1820 34) 36) 44)
  have u40 := (R u44 (R u36 (R u34 Z1829 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u4 := (R u44 (R u36 (R u34 Z1833 34) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s42861 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3201,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z910,(R (R Z4026 u8 8) u72 72),Z910,Z910⟩,⟨(R Z1525 u14 14),Z5338,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R (R Z6852 u4 4) u35 35) u52 52),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨Z247,Z3304,Z247,Z247⟩,⟨Z1066,Z4456,Z1066,Z1066⟩,⟨Z1646,Z5555,Z1646,Z1646⟩,⟨Z2700,(R Z7114 u52 52),Z2700,Z2700⟩⟩,⟨⟨Z566,Z3525,Z566,Z566⟩,⟨(R Z1200 u85 85),Z4722,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2106 121),(R (R (R Z6000 u4 4) u40 40) u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2851,Z7432,Z2851,Z2851⟩⟩,⟨⟨Z742,Z3792,Z742,Z742⟩,⟨(R u27 Z1377 27),(R (R Z4856 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2317 101),(R (R Z6462 u40 40) u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2978 121),Z7675,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3239,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z932,Z4088,Z932,Z932⟩,⟨(R u78 Z1542 78),Z5382,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2548,Z6929,Z2548,Z2548⟩⟩,⟨⟨(R Z347 u72 72),Z3327,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1108,Z4526,Z1108,Z1108⟩,⟨(R u36 (R u34 Z1726 34) 36),Z5635,(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,⟨Z2766,(R Z7215 u85 85),Z2766,Z2766⟩⟩,⟨⟨(R Z640 u14 14),Z3579,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R Z1227 u8 8),(R (R Z4771 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6137 u40 40) u104 104),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2890,(R Z7500 u85 85),Z2890,Z2890⟩⟩,⟨⟨Z766,Z3835,Z766,Z766⟩,⟨Z1394,(R (R Z4900 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u78 Z2368 78),(R (R Z6605 u40 40) u104 104),(R u78 Z2368 78),(R u78 Z2368 78)⟩,⟨Z3089,(R Z7782 u35 35),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3266,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z985,Z4246,Z985,Z985⟩,⟨(R u91 Z1580 91),Z5424,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2592 u98 98),(R (R Z6974 u40 40) u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨Z455,Z3415,Z455,Z455⟩,⟨Z1140,Z4608,Z1140,Z1140⟩,⟨(R u101 Z1892 101),Z5723,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2795,Z7296,Z2795,Z2795⟩⟩,⟨⟨(R u78 Z703 78),Z3635,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1254,(R (R Z4796 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u44 Z2229 44),(R (R Z6263 u40 40) u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2925 57),(R Z7567 u85 85),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z3876,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R u91 Z1426 91),Z4962,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2402,(R (R Z6624 u40 40) u104 104),Z2402,Z2402⟩,⟨(R u121 Z3142 121),(R (R Z7817 u40 40) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3282,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1029,Z4360,Z1029,Z1029⟩,⟨Z1621,Z5473,Z1621,Z1621⟩,⟨Z2674,Z7053,Z2674,Z2674⟩⟩,⟨⟨(R u78 Z504 78),Z3473,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1162,Z4664,Z1162,Z1162⟩,⟨Z1958,Z5820,Z1958,Z1958⟩,⟨Z2815,(R (R Z7372 u40 40) u104 104),Z2815,Z2815⟩⟩,⟨⟨(R u78 Z719 78),Z3747,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1344,(R (R Z4822 u8 8) u72 72),Z1344,Z1344⟩,⟨Z2276,(R (R Z6371 u40 40) u104 104),Z2276,Z2276⟩,⟨(R u121 Z2945 121),(R (R (R Z7610 u40 40) u85 85) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z842 1),(R (R Z3990 u8 8) u72 72),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1496,Z5206,Z1496,Z1496⟩,⟨Z2435,(R (R Z6766 u4 4) u85 85),Z2435,Z2435⟩,Z3180⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3205,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z916,(R (R Z4034 u8 8) u72 72),Z916,Z916⟩,⟨(R u78 Z1529 78),Z5345,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u57 Z2490 57),(R (R (R Z6860 u4 4) u40 40) u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3308,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1096,Z4470,Z1096,Z1096⟩,⟨Z1650,Z5583,Z1650,Z1650⟩,⟨(R u37 Z2712 37),(R Z7144 u35 35),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z592,Z3546,Z592,Z592⟩,⟨Z1205,Z4730,Z1205,Z1205⟩,⟨(R u44 (R u34 Z2119 34) 44),(R Z6050 u85 85),(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨Z2856,(R (R (R Z7453 u35 35) u40 40) u104 104),Z2856,Z2856⟩⟩,⟨⟨Z752,Z3814,Z752,Z752⟩,⟨(R u91 Z1381 91),(R (R Z4872 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2329,Z6488,Z2329,Z2329⟩,⟨(R u121 Z2982 121),(R (R Z7706 u40 40) u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3246,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z936,Z4100,Z936,Z936⟩,⟨(R u78 Z1546 78),Z5389,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u34 Z2561 34),(R (R Z6938 u40 40) u104 104),(R u34 Z2561 34),(R u34 Z2561 34)⟩⟩,⟨⟨Z352,Z3373,Z352,Z352⟩,⟨Z1112,Z4540,Z1112,Z1112⟩,⟨(R Z1813 u100 100),Z5655,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2776 u38 38),(R (R Z7230 u40 40) u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u78 Z645 78),Z3601,(R u78 Z645 78),(R u78 Z645 78)⟩,⟨Z1232,(R (R Z4780 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2211,Z6145,Z2211,Z2211⟩,⟨Z2898,Z7506,Z2898,Z2898⟩⟩,⟨⟨Z772,Z3854,Z772,Z772⟩,⟨(R u27 Z1398 27),Z4921,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u78 Z2373 78),(R (R Z6609 u40 40) u104 104),(R u78 Z2373 78),(R u78 Z2373 78)⟩,⟨Z3100,(R (R Z7805 u40 40) u104 104),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3270,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1011 u52 52),Z4288,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u91 Z1590 91),Z5429,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2618 u35 35) u52 52),(R (R (R Z7001 u35 35) u40 40) u104 104),(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩⟩,⟨⟨(R Z481 u14 14),Z3441,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R Z1144 u85 85),Z4620,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1896 101),Z5737,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2799,(R (R Z7312 u40 40) u104 104),Z2799,Z2799⟩⟩,⟨⟨(R u78 Z707 78),Z3661,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4802 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2233 44),Z6304,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2932 121),(R Z7575 u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z806 78),Z3881,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u91 Z1430 91),Z4980,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2414,(R Z6657 u52 52),Z2414,Z2414⟩,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3291,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1033,Z4396,Z1033,Z1033⟩,⟨Z1628,Z5484,Z1628,Z1628⟩,⟨Z2680,(R Z7069 u85 85),Z2680,Z2680⟩⟩,⟨⟨(R u27 Z522 27),Z3495,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1180,Z4670,Z1180,Z1180⟩,⟨(R u101 Z1995 101),Z5849,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2829,(R (R Z7376 u40 40) u104 104),Z2829,Z2829⟩⟩,⟨⟨(R u78 Z723 78),Z3754,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1350,(R (R Z4827 u8 8) u72 72),Z1350,Z1350⟩,⟨(R u37 Z2285 37),(R Z6402 u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2949 57),(R (R Z7635 u40 40) u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z3998 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1501,Z5257,Z1501,Z1501⟩,⟨(R u44 Z2441 44),(R (R (R Z6785 u4 4) u40 40) u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3209,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,(R (R Z4042 u8 8) u72 72),Z922,Z922⟩,⟨(R u78 Z1534 78),Z5356,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u121 Z2516 121),(R Z6892 u35 35),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z318,Z3312,Z318,Z318⟩,⟨Z1100,Z4488,Z1100,Z1100⟩,⟨Z1654,Z5599,Z1654,Z1654⟩,⟨(R u101 Z2732 101),(R (R Z7149 u40 40) u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z603,Z3564,Z603,Z603⟩,⟨Z1212,(R (R Z4737 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u34 Z2135 34),(R (R Z6070 u40 40) u104 104),(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨Z2861,(R (R (R Z7464 u40 40) u52 52) u104 104),Z2861,Z2861⟩⟩,⟨⟨Z757,Z3820,Z757,Z757⟩,⟨(R u91 Z1385 91),(R (R Z4882 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2351 u14 14) u38 38),(R (R Z6504 u40 40) u104 104),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7710 u40 40) u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨Z35,Z3257,Z35,Z35⟩,⟨(R u91 Z964 91),Z4116,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u27 Z1558 27),Z5400,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2574,Z6956,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z415 1),Z3380,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1132,Z4548,Z1132,Z1132⟩,⟨(R u37 Z1879 37),Z5661,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2784,(R (R Z7266 u40 40) u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u78 Z651 78),Z3613,(R u78 Z651 78),(R u78 Z651 78)⟩,⟨Z1242,(R (R Z4784 u8 8) u72 72),Z1242,Z1242⟩,⟨(R Z2220 u108 108),(R (R Z6202 u40 40) u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2907,(R (R (R Z7531 u35 35) u40 40) u104 104),Z2907,Z2907⟩⟩,⟨⟨Z776,Z3861,Z776,Z776⟩,⟨(R u27 Z1402 27),Z4943,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2382,(R (R (R Z6614 u40 40) u52 52) u104 104),Z2382,Z2382⟩,⟨Z3105,(R (R Z7809 u40 40) u104 104),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3274,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1018,Z4320,Z1018,Z1018⟩,⟨(R u91 Z1597 91),Z5441,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2627,(R (R Z7010 u40 40) u104 104),Z2627,Z2627⟩⟩,⟨⟨(R Z485 u14 14),Z3447,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1148,Z4640,Z1148,Z1148⟩,⟨(R u101 Z1901 101),Z5750,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2803,Z7332,Z2803,Z2803⟩⟩,⟨⟨(R u78 Z711 78),Z3670,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4807 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 (R u36 Z2237 36) 44),(R (R Z6320 u40 40) u104 104),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u121 Z2936 121),(R (R (R (R Z7597 u35 35) u40 40) u85 85) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z813,Z3886,Z813,Z813⟩,⟨Z1461,Z5022,Z1461,Z1461⟩,⟨Z2421,(R (R (R Z6723 u4 4) u40 40) u104 104),Z2421,Z2421⟩,Z3166⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z3296,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1037,Z4408,Z1037,Z1037⟩,⟨Z1635,Z5492,Z1635,Z1635⟩,⟨Z2688,(R (R Z7074 u40 40) u104 104),Z2688,Z2688⟩⟩,⟨⟨(R u91 Z548 91),Z3510,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1184,Z4684,Z1184,Z1184⟩,⟨(R u101 Z1999 101),Z5869,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2833,(R Z7411 u85 85),Z2833,Z2833⟩⟩,⟨⟨Z727,Z3773,Z727,Z727⟩,⟨Z1355,(R (R Z4838 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u37 Z2294 37),(R (R (R Z6418 u40 40) u85 85) u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2953 57),(R Z7657 u35 35),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z887,(R (R Z4006 u8 8) u72 72),Z887,Z887⟩,⟨Z1507,Z5312,Z1507,Z1507⟩,⟨(R u44 Z2448 44),(R Z6805 u4 4),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3232,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z927,Z4060,Z927,Z927⟩,⟨(R u78 Z1538 78),Z5366,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R u121 Z2532 121),Z6914,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R Z323 u8 8),Z3316,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1104,Z4508,Z1104,Z1104⟩,⟨Z1658,Z5618,Z1658,Z1658⟩,⟨(R Z2748 u85 85),(R (R Z7180 u40 40) u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z614 u108 108),Z3572,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1222 u8 8),(R (R Z4748 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2165 u98 98) u108 108),Z6113,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R Z2881 u52 52),(R Z7489 u85 85),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z761,Z3825,Z761,Z761⟩,⟨(R u91 Z1390 91),(R (R Z4888 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2356,(R (R (R Z6570 u35 35) u40 40) u104 104),Z2356,Z2356⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R (R Z7772 u35 35) u40 40) u52 52) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3262,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z977 91),Z4206,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u27 Z1565 27),Z5418,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2585,(R (R (R Z6963 u40 40) u85 85) u104 104),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z441 65),Z3388,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1136,Z4594,Z1136,Z1136⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z5704,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2791,(R (R Z7270 u40 40) u104 104),Z2791,Z2791⟩⟩,⟨⟨(R u78 Z699 78),Z3619,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1250 u72 72),(R (R Z4788 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u44 (R u36 Z2225 36) 44),(R Z6241 u85 85),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R Z2911 u104 104),(R (R (R Z7542 u40 40) u52 52) u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z787,Z3868,Z787,Z787⟩,⟨(R u91 Z1422 91),Z4955,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2391,(R (R Z6620 u40 40) u104 104),Z2391,Z2391⟩,⟨(R u121 Z3132 121),(R (R (R Z7813 u40 40) u52 52) u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3278,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1025,Z4342,Z1025,Z1025⟩,⟨Z1614,Z5457,Z1614,Z1614⟩,⟨Z2641,(R (R Z7014 u40 40) u104 104),Z2641,Z2641⟩⟩,⟨⟨(R u78 Z496 78),Z3469,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1154,Z4656,Z1154,Z1154⟩,⟨(R u101 Z1939 101),Z5798,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2808,(R (R (R Z7362 u35 35) u40 40) u104 104),Z2808,Z2808⟩⟩,⟨⟨(R u78 Z715 78),Z3742,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1327,(R (R Z4812 u8 8) u72 72),Z1327,Z1327⟩,⟨(R u44 (R u36 Z2241 36) 44),Z6354,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 Z2941 121),(R (R (R Z7606 u40 40) u85 85) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z822,(R (R Z3982 u8 8) u72 72),Z822,Z822⟩,⟨Z1477,Z5029,Z1477,Z1477⟩,⟨Z2431,(R (R (R Z6740 u4 4) u40 40) u104 104),Z2431,Z2431⟩,Z3175⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3300,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1044,Z4436,Z1044,Z1044⟩,⟨Z1642,Z5512,Z1642,Z1642⟩,⟨(R Z2696 u100 100),Z7107,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u91 Z557 91),Z3519,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1196 u85 85),Z4710,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2093 121),Z5946,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2839,Z7423,Z2839,Z2839⟩⟩,⟨⟨Z733,Z3784,Z733,Z733⟩,⟨(R u27 Z1362 27),(R (R Z4847 u8 8) u72 72),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u101 Z2310 101),(R (R Z6433 u52 52) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2974 121),(R (R (R Z7663 u40 40) u52 52) u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z901,(R (R Z4018 u8 8) u72 72),Z901,Z901⟩,⟨Z1515,Z5320,Z1515,Z1515⟩,⟨Z2465,(R (R Z6830 u4 4) u35 35),Z2465,Z2465⟩,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3202,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z911,(R (R Z4028 u8 8) u72 72),Z911,Z911⟩,⟨(R Z1526 u14 14),Z5339,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R Z2485 u104 104),(R (R (R Z6857 u4 4) u40 40) u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3305,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1067,Z4460,Z1067,Z1067⟩,⟨Z1647,Z5556,Z1647,Z1647⟩,⟨(R u37 Z2703 37),(R (R Z7120 u40 40) u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u44 Z569 44),Z3536,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1201,Z4724,Z1201,Z1201⟩,⟨(R u121 Z2109 121),(R (R Z6014 u4 4) u52 52),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2853,(R Z7435 u35 35),Z2853,Z2853⟩⟩,⟨⟨Z749,Z3810,Z749,Z749⟩,⟨(R u91 Z1378 91),(R (R Z4857 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2320 101),(R (R Z6463 u40 40) u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2979 121),Z7676,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3240,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z933,Z4092,Z933,Z933⟩,⟨(R u78 Z1543 78),Z5383,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u34 Z2551 34),Z6934,(R u34 Z2551 34),(R u34 Z2551 34)⟩⟩,⟨⟨(R Z348 u72 72),Z3339,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1109,Z4528,Z1109,Z1109⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z5636,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2768,(R (R Z7218 u35 35) u85 85),Z2768,Z2768⟩⟩,⟨⟨(R Z642 u14 14),Z3589,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨Z1228,(R (R Z4773 u8 8) u72 72),Z1228,Z1228⟩,⟨Z2170,(R (R Z6138 u40 40) u104 104),Z2170,Z2170⟩,⟨Z2892,Z7501,Z2892,Z2892⟩⟩,⟨⟨Z768,Z3837,Z768,Z768⟩,⟨(R u27 Z1395 27),(R (R Z4901 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2369,(R (R Z6606 u40 40) u104 104),Z2369,Z2369⟩,⟨Z3091,(R Z7796 u35 35),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3267,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,Z4250,Z989,Z989⟩,⟨(R u91 Z1584 91),Z5425,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2593 u98 98),Z6979,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨Z459,Z3417,Z459,Z459⟩,⟨Z1141,Z4610,Z1141,Z1141⟩,⟨(R u101 Z1893 101),Z5734,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2796,(R Z7298 u35 35),Z2796,Z2796⟩⟩,⟨⟨(R u78 Z704 78),Z3637,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4799 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2230 44),Z6269,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2929 57),(R (R Z7569 u35 35) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z802 u8 8),Z3877,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1427 91),Z4963,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2404,(R (R Z6625 u40 40) u104 104),Z2404,Z2404⟩,⟨(R u121 Z3143 121),(R Z7845 u52 52),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨Z175,Z3283,Z175,Z175⟩,⟨Z1030,Z4364,Z1030,Z1030⟩,⟨Z1622,Z5474,Z1622,Z1622⟩,⟨Z2675,Z7056,Z2675,Z2675⟩⟩,⟨⟨Z509,Z3475,Z509,Z509⟩,⟨Z1163,Z4666,Z1163,Z1163⟩,⟨(R u37 Z1972 37),Z5840,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2823,(R (R (R Z7373 u40 40) u52 52) u104 104),Z2823,Z2823⟩⟩,⟨⟨(R u78 Z720 78),Z3749,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1345,(R (R Z4823 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u37 Z2278 37),(R (R Z6372 u40 40) u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2946,(R (R (R Z7611 u40 40) u85 85) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z849 1),(R (R Z3992 u8 8) u72 72),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R Z1498 u85 85),Z5211,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u44 Z2436 44),(R (R Z6770 u4 4) u35 35),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3181⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3206,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z918,(R (R Z4036 u8 8) u72 72),Z918,Z918⟩,⟨Z1530,Z5349,Z1530,Z1530⟩,⟨(R u57 Z2493 57),(R (R (R Z6861 u4 4) u40 40) u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R Z296 u72 72),Z3309,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1097,Z4472,Z1097,Z1097⟩,⟨Z1651,Z5587,Z1651,Z1651⟩,⟨(R u37 Z2714 37),(R (R Z7146 u40 40) u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z593,Z3550,Z593,Z593⟩,⟨Z1206,Z4732,Z1206,Z1206⟩,⟨(R u44 (R u34 Z2128 34) 44),(R Z6052 u85 85),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨Z2857,(R Z7458 u35 35),Z2857,Z2857⟩⟩,⟨⟨Z753,Z3816,Z753,Z753⟩,⟨(R u91 Z1382 91),(R (R Z4873 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2332,(R (R Z6501 u40 40) u104 104),Z2332,Z2332⟩,⟨Z2998,(R (R Z7707 u40 40) u104 104),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3247,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z941 27),Z4108,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1548,Z5390,Z1548,Z1548⟩,⟨(R Z2563 u52 52),(R Z6946 u85 85),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z406,Z3375,Z406,Z406⟩,⟨Z1113,Z4542,Z1113,Z1113⟩,⟨(R Z1814 u100 100),Z5656,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2777 u38 38),Z7232,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u78 Z647 78),Z3602,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨Z1234,(R (R Z4781 u8 8) u72 72),Z1234,Z1234⟩,⟨Z2214,(R Z6181 u85 85),Z2214,Z2214⟩,⟨Z2900,Z7509,Z2900,Z2900⟩⟩,⟨⟨Z773,Z3858,Z773,Z773⟩,⟨(R u27 Z1399 27),Z4939,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u78 Z2374 78),(R (R Z6610 u40 40) u104 104),(R u78 Z2374 78),(R u78 Z2374 78)⟩,⟨(R Z3101 u108 108),(R (R Z7806 u40 40) u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨Z88,Z3271,Z88,Z88⟩,⟨(R (R Z1013 u4 4) u52 52),Z4292,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u91 Z1591 91),Z5431,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2621,(R Z7004 u35 35),Z2621,Z2621⟩⟩,⟨⟨(R Z482 u14 14),Z3443,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R Z1145 u85 85),Z4624,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1897 101),Z5747,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2800,(R Z7321 u85 85),Z2800,Z2800⟩⟩,⟨⟨(R u78 Z708 78),Z3663,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4804 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 (R u36 Z2234 36) 44),(R (R Z6317 u40 40) u104 104),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u121 Z2933 121),(R (R Z7579 u35 35) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z807 78),Z3882,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1446,Z4991,Z1446,Z1446⟩,⟨Z2415,Z6665,Z2415,Z2415⟩,Z3155⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3293,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1034,Z4400,Z1034,Z1034⟩,⟨Z1629,Z5485,Z1629,Z1629⟩,⟨Z2682,Z7070,Z2682,Z2682⟩⟩,⟨⟨(R u91 Z541 91),Z3496,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1181,Z4672,Z1181,Z1181⟩,⟨(R u101 Z1996 101),Z5850,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2830,(R Z7394 u52 52),Z2830,Z2830⟩⟩,⟨⟨Z724,Z3756,Z724,Z724⟩,⟨Z1351,(R (R Z4831 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u37 Z2287 37),(R Z6405 u85 85),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2950 57),Z7638,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4000 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1502,Z5261,Z1502,Z1502⟩,⟨(R u44 Z2442 44),(R (R Z6793 u4 4) u85 85),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3187⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3210,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z924,(R (R Z4044 u8 8) u72 72),Z924,Z924⟩,⟨Z1535,Z5360,Z1535,Z1535⟩,⟨(R u121 Z2523 121),(R (R Z6893 u40 40) u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z320,Z3313,Z320,Z320⟩,⟨Z1101,Z4492,Z1101,Z1101⟩,⟨Z1655,Z5601,Z1655,Z1655⟩,⟨(R u101 Z2734 101),(R (R Z7150 u40 40) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z605,Z3566,Z605,Z605⟩,⟨Z1214,(R (R Z4738 u8 8) u72 72),Z1214,Z1214⟩,⟨Z2150,(R (R Z6071 u40 40) u104 104),Z2150,Z2150⟩,⟨Z2863,(R (R Z7465 u40 40) u104 104),Z2863,Z2863⟩⟩,⟨⟨Z758,Z3822,Z758,Z758⟩,⟨(R u91 Z1387 91),(R (R Z4885 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2353 u14 14) u38 38),Z6509,(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7711 u40 40) u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3258,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z967 91),Z4120,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u27 Z1559 27),Z5401,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2578,(R Z6959 u85 85),Z2578,Z2578⟩⟩,⟨⟨(R u1 Z424 1),Z3382,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1133,Z4550,Z1133,Z1133⟩,⟨(R u37 Z1880 37),Z5662,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2786,(R (R Z7267 u40 40) u104 104),Z2786,Z2786⟩⟩,⟨⟨(R u78 Z654 78),Z3614,(R u78 Z654 78),(R u78 Z654 78)⟩,⟨Z1245,(R (R Z4785 u8 8) u72 72),Z1245,Z1245⟩,⟨(R Z2221 u108 108),(R (R Z6203 u40 40) u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z2908 u104 104),(R Z7537 u35 35),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z777,Z3862,Z777,Z777⟩,⟨(R u27 Z1403 27),Z4952,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2386,(R (R (R Z6615 u40 40) u52 52) u104 104),Z2386,Z2386⟩,⟨(R u57 Z3106 57),(R (R Z7810 u40 40) u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3275,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1019,Z4322,Z1019,Z1019⟩,⟨(R u91 Z1598 91),Z5443,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2630,(R (R Z7011 u40 40) u104 104),Z2630,Z2630⟩⟩,⟨⟨(R u78 Z486 78),Z3449,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1150,Z4644,Z1150,Z1150⟩,⟨(R u101 Z1902 101),Z5751,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2804,(R (R Z7335 u40 40) u104 104),Z2804,Z2804⟩⟩,⟨⟨(R u78 Z712 78),Z3703,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1307,(R (R Z4809 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u44 (R u36 Z2238 36) 44),Z6325,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u121 Z2938 121),(R (R Z7599 u35 35) u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z815 78),Z3888,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1469,Z5025,Z1469,Z1469⟩,⟨Z2427,(R Z6732 u4 4),Z2427,Z2427⟩,Z3172⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3297,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1038,Z4422,Z1038,Z1038⟩,⟨Z1636,Z5493,Z1636,Z1636⟩,⟨Z2691,(R (R Z7087 u40 40) u104 104),Z2691,Z2691⟩⟩,⟨⟨(R u91 Z550 91),Z3512,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1193,Z4688,Z1193,Z1193⟩,⟨(R u101 Z2000 101),Z5870,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2834,(R (R Z7414 u35 35) u85 85),Z2834,Z2834⟩⟩,⟨⟨Z728,Z3776,Z728,Z728⟩,⟨Z1356,(R (R Z4842 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u37 Z2296 37),(R (R (R Z6419 u40 40) u85 85) u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2955 57),(R Z7658 u35 35),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z894,(R (R Z4008 u8 8) u72 72),Z894,Z894⟩,⟨Z1509,Z5313,Z1509,Z1509⟩,⟨Z2451,(R (R (R (R Z6810 u4 4) u40 40) u85 85) u104 104),Z2451,Z2451⟩,Z3194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3233,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z929,Z4064,Z929,Z929⟩,⟨Z1539,Z5370,Z1539,Z1539⟩,⟨Z2537,(R Z6923 u35 35),Z2537,Z2537⟩⟩,⟨⟨(R Z324 u8 8),Z3317,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1105,Z4512,Z1105,Z1105⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5621,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2753,Z7185,Z2753,Z2753⟩⟩,⟨⟨(R Z617 u108 108),Z3574,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1223,(R (R Z4768 u8 8) u72 72),Z1223,Z1223⟩,⟨(R Z2166 u108 108),(R Z6117 u85 85),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2886,(R Z7490 u85 85),Z2886,Z2886⟩⟩,⟨⟨Z763,Z3828,Z763,Z763⟩,⟨(R u91 Z1391 91),(R (R Z4890 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2358,(R (R (R Z6571 u35 35) u40 40) u104 104),Z2358,Z2358⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7773 u35 35) u40 40) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3263,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u91 Z979 91),Z4228,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u27 Z1566 27),Z5419,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2588 u98 98),(R Z6968 u85 85),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u65 Z443 65),Z3390,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1137,Z4596,Z1137,Z1137⟩,⟨(R u101 Z1889 101),Z5707,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2792,(R (R Z7271 u40 40) u104 104),Z2792,Z2792⟩⟩,⟨⟨(R u78 Z700 78),Z3620,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1251 u72 72),(R (R Z4790 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 Z2226 44),Z6245,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2915 57),(R (R Z7543 u40 40) u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z796,Z3873,Z796,Z796⟩,⟨(R u91 Z1423 91),Z4957,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2392,(R (R Z6621 u40 40) u104 104),Z2392,Z2392⟩,⟨(R u121 Z3136 121),(R (R (R Z7814 u40 40) u52 52) u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3279,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1026,Z4344,Z1026,Z1026⟩,⟨Z1615,Z5460,Z1615,Z1615⟩,⟨Z2642,(R (R Z7015 u40 40) u104 104),Z2642,Z2642⟩⟩,⟨⟨(R u78 Z497 78),Z3470,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1156,Z4658,Z1156,Z1156⟩,⟨(R u101 Z1940 101),Z5799,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2811,(R Z7364 u35 35),Z2811,Z2811⟩⟩,⟨⟨(R u78 Z716 78),Z3743,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1329,(R (R Z4815 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u44 Z2242 44),Z6357,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2942 121),(R (R (R Z7607 u40 40) u85 85) u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z3984 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1489,Z5033,Z1489,Z1489⟩,⟨Z2432,(R Z6742 u4 4),Z2432,Z2432⟩,Z3176⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3301,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1047,Z4442,Z1047,Z1047⟩,⟨Z1643,Z5533,Z1643,Z1643⟩,⟨(R Z2697 u100 100),(R Z7109 u35 35),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u91 Z558 91),Z3521,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1197 u85 85),Z4714,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2096 121),(R (R (R Z5997 u4 4) u40 40) u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2840,(R (R Z7426 u40 40) u104 104),Z2840,Z2840⟩⟩,⟨⟨Z735,Z3786,Z735,Z735⟩,⟨(R u27 Z1367 27),(R (R Z4850 u8 8) u72 72),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u101 Z2311 101),(R Z6438 u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2975 121),(R (R Z7664 u40 40) u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z904,(R (R Z4020 u8 8) u72 72),Z904,Z904⟩,⟨Z1518,Z5325,Z1518,Z1518⟩,⟨Z2471,(R (R (R Z6831 u4 4) u40 40) u104 104),Z2471,Z2471⟩,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3203,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z913,(R (R Z4032 u8 8) u72 72),Z913,Z913⟩,⟨Z1527,Z5340,Z1527,Z1527⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R (R Z6858 u4 4) u40 40) u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3306,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1068,Z4464,Z1068,Z1068⟩,⟨Z1648,Z5568,Z1648,Z1648⟩,⟨(R u37 Z2708 37),(R (R (R Z7137 u35 35) u40 40) u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z577,Z3538,Z577,Z577⟩,⟨Z1202,Z4726,Z1202,Z1202⟩,⟨Z2112,(R (R Z6016 u4 4) u52 52),Z2112,Z2112⟩,⟨Z2854,(R (R Z7436 u40 40) u104 104),Z2854,Z2854⟩⟩,⟨⟨Z750,Z3811,Z750,Z750⟩,⟨(R u91 Z1379 91),(R (R Z4858 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2322 101),(R (R Z6464 u40 40) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2980 121),(R (R (R Z7697 u35 35) u40 40) u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3241,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z934,Z4094,Z934,Z934⟩,⟨Z1544,Z5385,Z1544,Z1544⟩,⟨(R u34 Z2558 34),Z6935,(R u34 Z2558 34),(R u34 Z2558 34)⟩⟩,⟨⟨(R Z349 u72 72),Z3341,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1110,Z4532,Z1110,Z1110⟩,⟨Z1811,Z5637,Z1811,Z1811⟩,⟨Z2771,(R (R (R Z7219 u40 40) u85 85) u104 104),Z2771,Z2771⟩⟩,⟨⟨(R Z643 u14 14),Z3596,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z1229,(R (R Z4776 u8 8) u72 72),Z1229,Z1229⟩,⟨Z2207,(R (R Z6139 u40 40) u104 104),Z2207,Z2207⟩,⟨Z2894,(R Z7503 u35 35),Z2894,Z2894⟩⟩,⟨⟨Z770,Z3839,Z770,Z770⟩,⟨(R u27 Z1396 27),(R (R Z4902 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u78 Z2371 78),(R (R Z6607 u40 40) u104 104),(R u78 Z2371 78),(R u78 Z2371 78)⟩,⟨Z3096,(R (R Z7803 u40 40) u104 104),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3268,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z990,Z4280,Z990,Z990⟩,⟨(R u91 Z1585 91),Z5427,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2594,(R Z6983 u35 35),Z2594,Z2594⟩⟩,⟨⟨Z475,Z3418,Z475,Z475⟩,⟨(R Z1142 u85 85),Z4612,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1894 101),Z5735,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2797,(R (R Z7299 u40 40) u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u78 Z705 78),Z3639,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4800 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 (R u36 Z2231 36) 44),Z6285,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u121 Z2930 121),(R (R (R Z7570 u40 40) u85 85) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z3879,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u91 Z1428 91),Z4964,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2406,(R (R Z6626 u40 40) u104 104),Z2406,Z2406⟩,(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z181,Z3284,Z181,Z181⟩,⟨Z1031,Z4368,Z1031,Z1031⟩,⟨Z1626,Z5477,Z1626,Z1626⟩,⟨Z2677,(R (R Z7060 u40 40) u104 104),Z2677,Z2677⟩⟩,⟨⟨Z512,Z3477,Z512,Z512⟩,⟨Z1164,Z4668,Z1164,Z1164⟩,⟨(R u37 Z1973 37),Z5847,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2824,(R (R Z7374 u40 40) u104 104),Z2824,Z2824⟩⟩,⟨⟨(R u78 Z721 78),Z3750,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1347,(R (R Z4825 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u37 Z2281 37),Z6377,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2947 57),(R Z7620 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z852,(R (R Z3994 u8 8) u72 72),Z852,Z852⟩,⟨(R Z1499 u85 85),Z5218,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2438,(R (R (R Z6771 u4 4) u40 40) u104 104),Z2438,Z2438⟩,Z3182⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3207,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z920,(R (R Z4038 u8 8) u72 72),Z920,Z920⟩,⟨(R u78 Z1532 78),Z5350,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u57 Z2499 57),(R (R (R Z6862 u4 4) u40 40) u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨Z300,Z3310,Z300,Z300⟩,⟨Z1098,Z4480,Z1098,Z1098⟩,⟨Z1652,Z5591,Z1652,Z1652⟩,⟨(R u37 Z2716 37),(R (R Z7147 u40 40) u104 104),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z596,Z3551,Z596,Z596⟩,⟨Z1208,(R (R Z4734 u8 8) u72 72),Z1208,Z1208⟩,⟨(R u44 Z2130 44),Z6058,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2858,(R (R Z7462 u40 40) u104 104),Z2858,Z2858⟩⟩,⟨⟨Z754,Z3817,Z754,Z754⟩,⟨(R u91 Z1383 91),(R (R Z4874 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2341,(R (R Z6502 u40 40) u104 104),Z2341,Z2341⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7708 u40 40) u52 52) u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3251,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z945 27),Z4110,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1553,Z5394,Z1553,Z1553⟩,⟨Z2568,Z6947,Z2568,Z2568⟩⟩,⟨⟨(R u1 Z408 1),Z3376,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1114,Z4544,Z1114,Z1114⟩,⟨(R Z1815 u100 100),Z5659,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2778 u38 38),(R (R Z7240 u40 40) u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u78 Z648 78),Z3603,(R u78 Z648 78),(R u78 Z648 78)⟩,⟨Z1236,(R (R Z4782 u8 8) u72 72),Z1236,Z1236⟩,⟨(R Z2217 u108 108),Z6185,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2903,(R (R Z7514 u40 40) u104 104),Z2903,Z2903⟩⟩,⟨⟨Z774,Z3859,Z774,Z774⟩,⟨(R u27 Z1400 27),Z4940,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u78 Z2375 78),(R (R Z6612 u40 40) u104 104),(R u78 Z2375 78),(R u78 Z2375 78)⟩,⟨(R Z3102 u108 108),(R (R Z7807 u40 40) u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3272,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1014 u4 4) u52 52),Z4300,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u91 Z1592 91),Z5432,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2623,(R Z7006 u35 35),Z2623,Z2623⟩⟩,⟨⟨Z483,Z3445,Z483,Z483⟩,⟨(R Z1146 u85 85),Z4628,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1898 101),Z5748,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2801,(R (R (R Z7324 u40 40) u85 85) u104 104),Z2801,Z2801⟩⟩,⟨⟨(R u78 Z709 78),Z3666,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4805 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2235 44),(R (R Z6318 u40 40) u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2934 121),(R (R (R Z7580 u40 40) u85 85) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z809,Z3883,Z809,Z809⟩,⟨Z1447,Z5003,Z1447,Z1447⟩,⟨Z2418,(R Z6693 u52 52),Z2418,Z2418⟩,Z3158⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3294,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1035,Z4404,Z1035,Z1035⟩,⟨Z1631,Z5490,Z1631,Z1631⟩,⟨Z2684,Z7071,Z2684,Z2684⟩⟩,⟨⟨(R u91 Z544 91),Z3508,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1182,Z4676,Z1182,Z1182⟩,⟨(R u101 Z1997 101),Z5851,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2831,Z7399,Z2831,Z2831⟩⟩,⟨⟨Z725,Z3757,Z725,Z725⟩,⟨Z1353,(R (R Z4834 u8 8) u72 72),Z1353,Z1353⟩,⟨(R u37 Z2290 37),(R Z6406 u85 85),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2951 57),Z7640,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z878 u85 85),(R (R Z4002 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1504,Z5264,Z1504,Z1504⟩,⟨Z2445,(R (R Z6797 u4 4) u35 35),Z2445,Z2445⟩,Z3188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3211,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z925,(R (R Z4046 u8 8) u72 72),Z925,Z925⟩,⟨(R u78 Z1536 78),Z5361,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u121 Z2525 121),(R (R Z6909 u40 40) u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z321 u8 8),Z3314,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1102,Z4500,Z1102,Z1102⟩,⟨Z1656,Z5604,Z1656,Z1656⟩,⟨(R u101 Z2738 101),(R (R Z7151 u40 40) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z608,Z3568,Z608,Z608⟩,⟨Z1216,(R (R Z4742 u8 8) u72 72),Z1216,Z1216⟩,⟨Z2162,(R (R Z6072 u40 40) u104 104),Z2162,Z2162⟩,⟨Z2868,(R (R Z7466 u40 40) u104 104),Z2868,Z2868⟩⟩,⟨⟨Z759,Z3823,Z759,Z759⟩,⟨(R u91 Z1388 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2354 u14 14) u38 38),Z6525,(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7770 u35 35) u40 40) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3259,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z971 91),Z4196,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u27 Z1560 27),Z5415,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2580,(R Z6960 u85 85),Z2580,Z2580⟩⟩,⟨⟨(R u65 Z434 65),Z3384,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1134,Z4552,Z1134,Z1134⟩,⟨(R u37 Z1881 37),Z5691,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2788,(R (R (R Z7268 u40 40) u52 52) u104 104),Z2788,Z2788⟩⟩,⟨⟨Z670,Z3615,Z670,Z670⟩,⟨(R Z1248 u72 72),(R (R Z4786 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2222,(R (R Z6204 u40 40) u104 104),Z2222,Z2222⟩,⟨(R Z2909 u104 104),(R (R Z7540 u40 40) u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z783,Z3864,Z783,Z783⟩,⟨(R u27 Z1404 27),Z4953,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2388,(R (R (R Z6616 u40 40) u52 52) u104 104),Z2388,Z2388⟩,⟨(R u57 Z3112 57),(R (R Z7811 u40 40) u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3276,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1021,Z4324,Z1021,Z1021⟩,⟨Z1603,Z5450,Z1603,Z1603⟩,⟨Z2632,(R (R (R Z7012 u40 40) u52 52) u104 104),Z2632,Z2632⟩⟩,⟨⟨Z488,Z3463,Z488,Z488⟩,⟨Z1151,Z4648,Z1151,Z1151⟩,⟨(R u101 Z1903 101),Z5789,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2805,Z7338,Z2805,Z2805⟩⟩,⟨⟨(R u78 Z713 78),Z3706,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1324,(R (R Z4810 u8 8) u72 72),Z1324,Z1324⟩,⟨(R u44 Z2239 44),Z6340,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2939 121),(R (R Z7602 u35 35) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z816 78),(R (R Z3974 u8 8) u72 72),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1470,Z5026,Z1470,Z1470⟩,⟨Z2429,(R (R Z6735 u4 4) u85 85),Z2429,Z2429⟩,Z3173⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3298,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1040,Z4424,Z1040,Z1040⟩,⟨Z1640,Z5495,Z1640,Z1640⟩,⟨(R Z2694 u100 100),(R (R (R Z7099 u40 40) u85 85) u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u91 Z554 91),Z3515,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1194,Z4692,Z1194,Z1194⟩,⟨(R Z2009 u104 104),Z5871,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2836,(R (R (R Z7415 u40 40) u85 85) u104 104),Z2836,Z2836⟩⟩,⟨⟨Z729,Z3780,Z729,Z729⟩,⟨Z1357,(R (R Z4845 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u101 Z2304 101),(R (R (R Z6420 u40 40) u85 85) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2956 57),(R (R Z7661 u40 40) u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z896,(R (R Z4014 u8 8) u72 72),Z896,Z896⟩,⟨Z1511,Z5315,Z1511,Z1511⟩,⟨(R u44 Z2454 44),(R (R Z6817 u4 4) u85 85),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3234,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z930,Z4068,Z930,Z930⟩,⟨(R u78 Z1540 78),Z5371,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2541,(R (R Z6924 u40 40) u104 104),Z2541,Z2541⟩⟩,⟨⟨Z326,Z3321,Z326,Z326⟩,⟨Z1106,Z4520,Z1106,Z1106⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5624,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2758,(R (R Z7194 u40 40) u104 104),Z2758,Z2758⟩⟩,⟨⟨Z618,Z3575,Z618,Z618⟩,⟨(R Z1224 u8 8),(R (R Z4769 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6125,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2887,(R (R (R Z7493 u40 40) u85 85) u104 104),Z2887,Z2887⟩⟩,⟨⟨Z764,Z3830,Z764,Z764⟩,⟨(R u91 Z1392 91),(R (R Z4898 u8 8) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u78 Z2362 78),(R (R (R Z6572 u35 35) u40 40) u104 104),(R u78 Z2362 78),(R u78 Z2362 78)⟩,⟨Z3052,(R (R (R Z7774 u35 35) u40 40) u104 104),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3264,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u91 Z980 91),Z4240,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u27 Z1571 27),Z5420,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2590 u98 98),(R Z6970 u85 85),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u65 Z447 65),Z3412,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1138,Z4600,Z1138,Z1138⟩,⟨(R u101 Z1890 101),Z5718,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2793,Z7280,Z2793,Z2793⟩⟩,⟨⟨(R u78 Z701 78),Z3632,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1252 u72 72),(R (R Z4792 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2227 44),(R (R Z6261 u40 40) u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2918 57),(R (R Z7544 u40 40) u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z3874,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u91 Z1424 91),Z4958,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2398,(R (R Z6622 u40 40) u104 104),Z2398,Z2398⟩,⟨(R u121 Z3137 121),(R (R Z7815 u40 40) u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3280,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1027,Z4348,Z1027,Z1027⟩,⟨Z1617,Z5462,Z1617,Z1617⟩,⟨Z2644,(R (R Z7045 u40 40) u104 104),Z2644,Z2644⟩⟩,⟨⟨(R u78 Z498 78),Z3471,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1158,Z4660,Z1158,Z1158⟩,⟨(R u101 Z1941 101),Z5800,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2813,(R Z7367 u35 35),Z2813,Z2813⟩⟩,⟨⟨(R u78 Z717 78),Z3745,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1330,(R (R Z4817 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u44 (R u36 Z2243 36) 44),(R (R Z6369 u40 40) u104 104),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u121 Z2943 121),(R (R (R (R Z7608 u40 40) u52 52) u85 85) u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z830,(R (R Z3986 u8 8) u72 72),Z830,Z830⟩,⟨(R Z1494 u85 85),Z5038,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2433,(R Z6743 u4 4),Z2433,Z2433⟩,Z3178⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3302,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1063,Z4444,Z1063,Z1063⟩,⟨Z1644,Z5538,Z1644,Z1644⟩,⟨(R Z2698 u100 100),(R (R Z7110 u40 40) u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z560,Z3522,Z560,Z560⟩,⟨(R Z1198 u85 85),Z4716,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2100 121),(R (R (R Z5998 u4 4) u40 40) u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2841,Z7429,Z2841,Z2841⟩⟩,⟨⟨Z738,Z3787,Z738,Z738⟩,⟨(R u27 Z1368 27),(R (R Z4852 u8 8) u72 72),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2313 101),Z6449,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2976 121),(R (R Z7665 u40 40) u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z906,(R (R Z4022 u8 8) u72 72),Z906,Z906⟩,⟨(R Z1521 u14 14),Z5326,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2477,(R (R (R (R Z6848 u4 4) u35 35) u40 40) u104 104),Z2477,Z2477⟩,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3204,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z914,(R (R Z4033 u8 8) u72 72),Z914,Z914⟩,⟨Z1528,Z5341,Z1528,Z1528⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R (R (R Z6859 u4 4) u40 40) u52 52) u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z3307,(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨Z1095,Z4468,Z1095,Z1095⟩,⟨Z1649,Z5569,Z1649,Z1649⟩,⟨(R u37 Z2710 37),(R Z7139 u35 35),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u44 Z578 44),Z3545,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1203,Z4728,Z1203,Z1203⟩,⟨Z2117,Z6044,Z2117,Z2117⟩,⟨Z2855,Z7439,Z2855,Z2855⟩⟩,⟨⟨Z751,Z3813,Z751,Z751⟩,⟨(R u91 Z1380 91),(R (R Z4869 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2325,Z6469,Z2325,Z2325⟩,⟨(R u121 Z2981 121),(R Z7702 u35 35),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3245,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,Z4096,Z935,Z935⟩,⟨(R u78 Z1545 78),Z5387,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u34 Z2560 34),(R Z6937 u35 35),(R u34 Z2560 34),(R u34 Z2560 34)⟩⟩,⟨⟨(R Z350 u72 72),Z3372,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1111,Z4538,Z1111,Z1111⟩,⟨(R Z1812 u100 100),Z5649,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2774 u38 38),(R Z7224 u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z644,Z3598,Z644,Z644⟩,⟨Z1231,(R (R Z4777 u8 8) u72 72),Z1231,Z1231⟩,⟨Z2209,(R (R Z6140 u40 40) u104 104),Z2209,Z2209⟩,⟨Z2896,(R (R Z7504 u40 40) u104 104),Z2896,Z2896⟩⟩,⟨⟨Z771,Z3841,Z771,Z771⟩,⟨(R u27 Z1397 27),(R (R Z4903 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2372,(R (R Z6608 u40 40) u104 104),Z2372,Z2372⟩,⟨(R Z3099 u108 108),(R (R (R Z7804 u40 40) u52 52) u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3269,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1000,Z4286,Z1000,Z1000⟩,⟨(R u91 Z1586 91),Z5428,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2616 u52 52),(R (R Z6984 u40 40) u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R Z480 u14 14),Z3420,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1143 u85 85),Z4616,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1895 101),Z5736,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2798,Z7302,Z2798,Z2798⟩⟩,⟨⟨(R u78 Z706 78),Z3641,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4801 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 (R u36 Z2232 36) 44),(R Z6300 u85 85),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u121 Z2931 121),(R Z7572 u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z804 78),Z3880,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u91 Z1429 91),Z4970,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2407,(R (R Z6627 u40 40) u104 104),Z2407,Z2407⟩,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3288,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1032,Z4388,Z1032,Z1032⟩,⟨Z1627,Z5478,Z1627,Z1627⟩,⟨Z2678,(R Z7064 u52 52),Z2678,Z2678⟩⟩,⟨⟨(R u27 Z518 27),Z3491,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1173,Z4669,Z1173,Z1173⟩,⟨(R u37 Z1974 37),Z5848,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2828,(R (R Z7375 u40 40) u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u78 Z722 78),Z3752,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1348,(R (R Z4826 u8 8) u72 72),Z1348,Z1348⟩,⟨(R u37 Z2284 37),(R Z6401 u85 85),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2948 57),(R (R Z7629 u52 52) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z3996 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1500,Z5221,Z1500,Z1500⟩,⟨Z2439,(R (R Z6784 u4 4) u35 35),Z2439,Z2439⟩,Z3184⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3208,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z921,(R (R Z4040 u8 8) u72 72),Z921,Z921⟩,⟨Z1533,Z5352,Z1533,Z1533⟩,⟨(R Z2511 u33 33),(R Z6871 u4 4),(R Z2511 u33 33),(R Z2511 u33 33)⟩⟩,⟨⟨Z317,Z3311,Z317,Z317⟩,⟨Z1099,Z4486,Z1099,Z1099⟩,⟨Z1653,Z5596,Z1653,Z1653⟩,⟨(R u101 Z2729 101),(R (R (R Z7148 u40 40) u52 52) u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z602,Z3563,Z602,Z602⟩,⟨Z1210,(R (R Z4736 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u44 (R u34 Z2132 34) 44),(R (R Z6069 u40 40) u104 104),(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,⟨Z2859,(R (R Z7463 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨Z755,Z3818,Z755,Z755⟩,⟨(R u91 Z1384 91),(R (R Z4876 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2350 u38 38),(R (R Z6503 u40 40) u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7709 u40 40) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3252,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u27 Z954 27),Z4112,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u27 Z1554 27),Z5399,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2571,(R (R Z6951 u40 40) u104 104),Z2571,Z2571⟩⟩,⟨⟨(R u1 Z411 1),Z3378,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1115,Z4546,Z1115,Z1115⟩,⟨Z1817,Z5660,Z1817,Z1817⟩,⟨(R Z2779 u38 38),(R (R (R Z7257 u35 35) u40 40) u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u78 Z650 78),Z3604,(R u78 Z650 78),(R u78 Z650 78)⟩,⟨Z1238,(R (R Z4783 u8 8) u72 72),Z1238,Z1238⟩,⟨(R Z2219 u108 108),(R (R Z6201 u40 40) u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z2906 u104 104),Z7519,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z775,Z3860,Z775,Z775⟩,⟨(R u27 Z1401 27),Z4941,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2376,(R (R (R Z6613 u40 40) u52 52) u104 104),Z2376,Z2376⟩,⟨(R Z3103 u108 108),(R (R (R Z7808 u40 40) u52 52) u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3273,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1016,Z4308,Z1016,Z1016⟩,⟨(R u91 Z1596 91),Z5436,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2626,(R Z7008 u35 35),Z2626,Z2626⟩⟩,⟨⟨(R Z484 u14 14),Z3446,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1147,Z4636,Z1147,Z1147⟩,⟨(R u101 Z1899 101),Z5749,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2802,(R Z7329 u85 85),Z2802,Z2802⟩⟩,⟨⟨(R u78 Z710 78),Z3668,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4806 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2236 44),(R (R Z6319 u40 40) u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2935 121),(R Z7585 u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z810,Z3885,Z810,Z810⟩,⟨Z1455,Z5021,Z1455,Z1455⟩,⟨Z2420,(R Z6696 u52 52),Z2420,Z2420⟩,Z3160⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z3295,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1036,Z4406,Z1036,Z1036⟩,⟨Z1634,Z5491,Z1634,Z1634⟩,⟨Z2686,(R Z7073 u35 35),Z2686,Z2686⟩⟩,⟨⟨(R u91 Z546 91),Z3509,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1183,Z4680,Z1183,Z1183⟩,⟨(R u101 Z1998 101),Z5852,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2832,(R (R Z7403 u40 40) u104 104),Z2832,Z2832⟩⟩,⟨⟨Z726,Z3763,Z726,Z726⟩,⟨Z1354,(R (R Z4836 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u37 Z2291 37),(R (R (R Z6417 u40 40) u85 85) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2952 57),(R (R (R Z7652 u35 35) u40 40) u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z883,(R (R Z4004 u8 8) u72 72),Z883,Z883⟩,⟨Z1505,Z5297,Z1505,Z1505⟩,⟨(R u44 Z2447 44),(R (R (R Z6798 u4 4) u40 40) u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3219,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,(R (R Z4048 u8 8) u72 72),Z926,Z926⟩,⟨Z1537,Z5364,Z1537,Z1537⟩,⟨(R u121 Z2529 121),Z6911,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z322 u8 8),Z3315,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1103,Z4506,Z1103,Z1103⟩,⟨Z1657,Z5606,Z1657,Z1657⟩,⟨(R u101 Z2740 101),(R Z7168 u52 52),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z613 u108 108),Z3570,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1219,(R (R Z4744 u8 8) u72 72),Z1219,Z1219⟩,⟨(R (R Z2164 u98 98) u108 108),Z6090,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2874,(R (R Z7467 u40 40) u104 104),Z2874,Z2874⟩⟩,⟨⟨Z760,Z3824,Z760,Z760⟩,⟨(R u91 Z1389 91),(R (R Z4887 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2355 u14 14) u38 38),(R (R (R Z6569 u35 35) u40 40) u104 104),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7771 u35 35) u40 40) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3260,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u91 Z973 91),Z4198,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u27 Z1564 27),Z5417,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2582,(R (R Z6962 u35 35) u85 85),Z2582,Z2582⟩⟩,⟨⟨(R u65 Z437 65),Z3386,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1135,Z4592,Z1135,Z1135⟩,⟨(R u37 Z1885 37),Z5692,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2790,(R (R Z7269 u40 40) u104 104),Z2790,Z2790⟩⟩,⟨⟨(R u78 Z698 78),Z3616,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1249,(R (R Z4787 u8 8) u72 72),Z1249,Z1249⟩,⟨(R u44 Z2224 44),Z6225,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R Z2910 u104 104),(R (R Z7541 u40 40) u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z784,Z3866,Z784,Z784⟩,⟨(R u91 Z1421 91),Z4954,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2389,(R (R Z6618 u40 40) u104 104),Z2389,Z2389⟩,⟨(R u57 Z3118 57),(R (R (R Z7812 u40 40) u52 52) u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3277,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1022,Z4336,Z1022,Z1022⟩,⟨Z1606,Z5452,Z1606,Z1606⟩,⟨Z2639,(R (R Z7013 u40 40) u104 104),Z2639,Z2639⟩⟩,⟨⟨(R u78 Z491 78),Z3465,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1152,Z4652,Z1152,Z1152⟩,⟨(R u101 Z1904 101),Z5793,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2806,(R (R Z7345 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z714 78),Z3727,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1326,(R (R Z4811 u8 8) u72 72),Z1326,Z1326⟩,⟨(R u44 (R u36 Z2240 36) 44),(R Z6350 u85 85),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 Z2940 121),(R (R Z7604 u35 35) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z819 78),(R (R Z3976 u8 8) u72 72),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1473,Z5027,Z1473,Z1473⟩,⟨Z2430,(R Z6737 u4 4),Z2430,Z2430⟩,Z3174⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3299,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1041,Z4428,Z1041,Z1041⟩,⟨Z1641,Z5505,Z1641,Z1641⟩,⟨Z2695,(R (R Z7103 u52 52) u85 85),Z2695,Z2695⟩⟩,⟨⟨(R u91 Z555 91),Z3517,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1195 u85 85),Z4704,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2086 u33 33),(R Z5902 u85 85),(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨Z2837,(R Z7418 u85 85),Z2837,Z2837⟩⟩,⟨⟨Z732,Z3783,Z732,Z732⟩,⟨Z1358,(R (R Z4846 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u101 Z2307 101),(R Z6425 u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2973 121),(R (R Z7662 u40 40) u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z898,(R (R Z4016 u8 8) u72 72),Z898,Z898⟩,⟨Z1513,Z5316,Z1513,Z1513⟩,⟨Z2464,(R (R (R Z6821 u4 4) u40 40) u104 104),Z2464,Z2464⟩,Z3196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3236,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,Z4080,Z931,Z931⟩,⟨Z1541,Z5372,Z1541,Z1541⟩,⟨(R u34 Z2547 34),Z6926,(R u34 Z2547 34),(R u34 Z2547 34)⟩⟩,⟨⟨Z346,Z3326,Z346,Z346⟩,⟨Z1107,Z4524,Z1107,Z1107⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5634,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2764,(R (R Z7207 u40 40) u104 104),Z2764,Z2764⟩⟩,⟨⟨(R Z639 u14 14),Z3577,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R Z1225 u8 8),(R (R Z4770 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2168 u98 98),(R Z6133 u35 35),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2889,(R Z7498 u85 85),Z2889,Z2889⟩⟩,⟨⟨Z765,Z3833,Z765,Z765⟩,⟨(R u91 Z1393 91),(R (R Z4899 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2367,(R (R Z6585 u35 35) u52 52),Z2367,Z2367⟩,⟨(R Z3074 u52 52),(R (R (R Z7775 u35 35) u40 40) u104 104),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3265,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z982 91),Z4242,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u27 Z1572 27),Z5422,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2591 u98 98),(R Z6973 u35 35),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u65 Z450 65),Z3413,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1139,Z4604,Z1139,Z1139⟩,⟨(R u101 Z1891 101),Z5722,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2794,Z7295,Z2794,Z2794⟩⟩,⟨⟨(R u78 Z702 78),Z3633,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1253 u72 72),(R (R Z4795 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 (R u36 Z2228 36) 44),(R (R Z6262 u40 40) u104 104),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u57 Z2923 57),(R (R Z7545 u40 40) u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z3875,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u91 Z1425 91),Z4959,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2401,(R (R Z6623 u40 40) u104 104),Z2401,Z2401⟩,⟨(R u121 Z3138 121),(R (R Z7816 u40 40) u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3281,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1028,Z4356,Z1028,Z1028⟩,⟨Z1620,Z5463,Z1620,Z1620⟩,⟨Z2646,(R Z7049 u52 52),Z2646,Z2646⟩⟩,⟨⟨Z501,Z3472,Z501,Z501⟩,⟨Z1161,Z4662,Z1161,Z1161⟩,⟨(R (R Z1957 u98 98) u104 104),Z5811,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2814,(R (R Z7371 u40 40) u104 104),Z2814,Z2814⟩⟩,⟨⟨(R u78 Z718 78),Z3746,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1331,(R (R Z4819 u8 8) u72 72),Z1331,Z1331⟩,⟨(R u44 Z2246 44),(R (R Z6370 u40 40) u104 104),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2944 121),(R (R (R Z7609 u40 40) u85 85) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z836 1),(R (R Z3988 u8 8) u72 72),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R Z1495 u85 85),Z5039,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2434,(R (R (R Z6756 u4 4) u40 40) u104 104),Z2434,Z2434⟩,Z3179⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3303,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1065,Z4448,Z1065,Z1065⟩,⟨Z1645,Z5552,Z1645,Z1645⟩,⟨(R Z2699 u100 100),Z7113,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z565,Z3524,Z565,Z565⟩,⟨Z1199,Z4720,Z1199,Z1199⟩,⟨(R u121 Z2102 121),(R (R (R Z5999 u4 4) u40 40) u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2850,Z7431,Z2850,Z2850⟩⟩,⟨⟨Z739,Z3789,Z739,Z739⟩,⟨(R u27 Z1371 27),(R (R Z4855 u8 8) u72 72),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2316 101),(R (R Z6461 u40 40) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2977 121),(R (R Z7666 u40 40) u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z908,(R (R Z4024 u8 8) u72 72),Z908,Z908⟩,⟨(R Z1524 u14 14),Z5329,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6850 u4 4) u35 35),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3200⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42861 ok42861)
