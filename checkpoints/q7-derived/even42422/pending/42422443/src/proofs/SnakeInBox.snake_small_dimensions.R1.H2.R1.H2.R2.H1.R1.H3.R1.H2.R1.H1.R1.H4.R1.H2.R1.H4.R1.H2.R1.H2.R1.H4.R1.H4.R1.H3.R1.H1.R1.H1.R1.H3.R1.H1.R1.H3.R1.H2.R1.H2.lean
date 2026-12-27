import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s22672 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359079) (lf 57349) (lf 57349)) (node (lf 88255274378863047984037892) (lf 891787497708085256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9445602264933595545760) (lf 9932406804) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 70926084202545)) (node (node (lf 900812293645844612) (lf 1116999920441557020) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61026184060943) (lf 103358119960612) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695943) (lf 140748226822176) (lf 1695943) (lf 1695943)) (lf 16980599003)) (node (node (lf 7895918115861830975622) (lf 1144039662764933220) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515687) (lf 5682263782215928414216) (lf 1515687) (lf 1515687)) (node (lf 15101239453) (lf 140753461313646) (lf 15101239453) (lf 15101239453)) (lf 141304359002305)) (node (node (lf 1302559) (lf 5829873772398985314328) (lf 1302559) (lf 1302559)) (node (lf 106115557187765) (lf 96766418878476) (lf 106115557187765) (lf 106115557187765)) (lf 15503777959) (lf 3424553))) (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (node (lf 31339370061833) (lf 891811141905858572) (lf 31339370061833) (lf 31339370061833)) (node (lf 11953940565910645915652) (lf 846761396367818778) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2023635)) (node (node (lf 1171471) (lf 1116999921515298860) (lf 1171471) (lf 1171471)) (node (lf 26941189365801) (lf 11812134960) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107603027) (lf 1071960072789655588) (lf 6107603027) (lf 6107603027)) (lf 16980599021)) (node (node (lf 828750302635278472) (lf 102264782405656) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120639541) (lf 720650709586149384) (lf 8120639541) (lf 8120639541)) (lf 105785658228184424664121374) (lf 3514795)) (node (node (lf 122608365609119) (lf 9371657643955939688476) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100905906333) (lf 6936642382528994508814) (lf 139100905906333) (lf 139100905906333)) (lf 136354878521512) (lf 3473719))) (node (node (node (lf 9463472261) (lf 3441021) (lf 9463472261) (lf 9463472261)) (node (lf 15772115119) (lf 98416223092756) (lf 15772115119) (lf 15772115119)) (node (lf 8486466154191170060422) (lf 8707755000186771390490) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7852564533)) (node (node (lf 14161240211) (lf 954870335869190202) (lf 14161240211) (lf 14161240211)) (node (lf 97318457409704) (lf 13288529990) (lf 97318457409704) (lf 97318457409704)) (node (lf 14295802005) (lf 107763951239216) (lf 14295802005) (lf 14295802005)) (lf 69827243663455)) (node (node (lf 1286173) (lf 10604118046) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 7305757404690416893960) (lf 1531963) (lf 1531963)) (lf 1843361) (lf 3211535)) (node (node (lf 53328528777241) (lf 9298023798844391161900) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341855) (lf 8707583856803861233678) (lf 8523341855) (lf 8523341855)) (lf 1941613) (lf 3227973))) (node (node (node (lf 10134610055) (lf 13087801408) (lf 10134610055) (lf 10134610055)) (node (lf 59927477723149) (lf 1153057304628690970) (lf 59927477723149) (lf 59927477723149)) (node (lf 647179) (lf 8191147090228696973344) (lf 647179) (lf 647179)) (lf 2040055)) (node (node (lf 7822122132367603810436) (lf 1135017070347386952) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93091568025198314593337364) (lf 5460866824533992112136) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8255168603) (lf 129755526299716) (lf 8255168603) (lf 8255168603)) (lf 70927023743041)) (node (node (lf 86322065875085) (lf 138550143057966) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311931) (lf 8781713103371979554824) (lf 68723839311931) (lf 68723839311931)) (lf 13134604253569890156580) (lf 3277083)) (node (node (lf 1008911880453079196) (lf 1112466082901360648) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 35737953509409) (lf 122055320911886) (lf 35737953509409) (lf 35737953509409)) (lf 1957999) (lf 3539285)))) (node (node (node (node (lf 155655) (lf 3178861) (lf 155655) (lf 155655)) (node (lf 3154452519) (lf 12013600776) (lf 3154452519) (lf 3154452519)) (node (lf 1597507) (lf 96766955749396) (lf 1597507) (lf 1597507)) (lf 958547)) (node (node (lf 106507) (lf 954870333990141982) (lf 106507) (lf 106507)) (node (lf 11879702671) (lf 108856349188132) (lf 11879702671) (lf 11879702671)) (node (lf 14966972615) (lf 9445795903220870905888) (lf 14966972615) (lf 14966972615)) (lf 17114816699)) (node (node (lf 31337759285257) (lf 1144040762276560998) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466535) (lf 8191020976244990836744) (lf 1466535) (lf 1466535)) (lf 138553499271324) (lf 141304224751809)) (node (node (lf 52229017165851) (lf 9371648634557661675544) (lf 52229017165851) (lf 52229017165851)) (node (lf 103916399665325) (lf 107761535320076) (lf 103916399665325) (lf 103916399665325)) (lf 15504023721) (lf 3178801))) (node (node (node (lf 873787397950718084) (lf 3539315) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10920724719606218145800) (lf 1062947927746248716) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1026930679425286276) (lf 1062934181702828058) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1859763)) (node (node (lf 9961593105864873598986) (lf 107214061568046) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 35737416605737) (lf 12616958003) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 1062957271447273508) (lf 14295916691) (lf 14295916691)) (lf 17249050869)) (node (node (lf 32437673631771) (lf 123155503644696) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639529) (lf 9445453616455050592264) (lf 8120639529) (lf 8120639529)) (lf 140202833862815) (lf 3211529)) (node (node (lf 122606218043535) (lf 8265105201110486532124) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401632412) (lf 693632410356760590) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 7315742819) (lf 3440955))) (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (node (lf 128655344107682) (lf 1112496870032703508) (lf 128655344107682) (lf 128655344107682)) (node (lf 180324806475784) (lf 140747824168986) (lf 180324806475784) (lf 180324806475784)) (lf 16712114389)) (node (node (lf 29139004497941) (lf 1135014320964337722) (lf 29139004497941) (lf 29139004497941)) (node (lf 434227) (lf 1153057307581481030) (lf 434227) (lf 434227)) (node (lf 1761367) (lf 130853695766576) (lf 1761367) (lf 1761367)) (lf 9445881521099733975230)) (node (node (lf 15944730714125) (lf 117659019165736) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819341499) (lf 8707745983091911983112) (lf 12819341499) (lf 12819341499)) (lf 7181475939) (lf 3326223)) (node (node (lf 10625756967207516225564) (lf 9298023803242437673012) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114341567) (lf 891790796242845710) (lf 17114341567) (lf 17114341567)) (lf 68726792429613) (lf 3162439))) (node (node (node (lf 13356032135) (lf 15033983072) (lf 13356032135) (lf 13356032135)) (node (lf 15906250925) (lf 135800423743520) (lf 15906250925) (lf 15906250925)) (node (lf 1925327) (lf 107762877497376) (lf 1925327) (lf 1925327)) (lf 13872528070710259515448)) (node (node (lf 7822230220957885309060) (lf 1135023667417153620) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 846777897163571348) (lf 6936606350433440595976) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 2056411) (lf 9445795923012080205892) (lf 2056411) (lf 2056411)) (lf 70926889590849)) (node (node (lf 10537361549) (lf 138551351017536) (lf 10537361549) (lf 10537361549)) (node (lf 68723570860077) (lf 7231790286609372577804) (lf 68723570860077) (lf 68723570860077)) (lf 16443613413) (lf 3178785)) (node (node (lf 6644080675) (lf 806229004821676040) (lf 6644080675) (lf 6644080675)) (node (lf 96718788228421268288241696) (lf 693635708891643924) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 110620845065368920025317422) (lf 3162463)))) (node (node (node (node (lf 548883) (lf 3309933) (lf 548883) (lf 548883)) (node (lf 15503532199) (lf 999897532694511624) (lf 15503532199) (lf 15503532199)) (node (lf 1614019) (lf 8707745989688981749780) (lf 1614019) (lf 1614019)) (lf 111830139851395718072385586)) (node (node (lf 1206980094170578948) (lf 107213658914856) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 131404458762415) (lf 122052099334180) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966972559) (lf 891809487940616228) (lf 14966972559) (lf 14966972559)) (lf 70926889607277)) (node (node (lf 84122774184073) (lf 1135043458626453624) (lf 84122774184073) (lf 84122774184073)) (node (lf 2023615) (lf 6493947543058389352456) (lf 2023615) (lf 2023615)) (lf 53332690034775) (lf 1157564759124213952)) (node (node (lf 52231030448159) (lf 711652311524687896) (lf 52231030448159) (lf 52231030448159)) (node (lf 139100906021021) (lf 129751768203276) (lf 139100906021021) (lf 139100906021021)) (lf 16711983305) (lf 3375413))) (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 12416589993) (lf 135799215783950) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821735768226848834) (lf 7231970438291049119770) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 8389599349)) (node (node (lf 113261375774854) (lf 878307492533633076) (lf 113261375774854) (lf 113261375774854)) (node (lf 11215908654132681343016) (lf 13154803780) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1744981) (lf 15838576676) (lf 1744981) (lf 1744981)) (lf 17249050813)) (node (node (lf 85232590957988797898440714) (lf 139648178307096) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416622745) (lf 9127100424) (lf 12416622745) (lf 12416622745)) (lf 1843297) (lf 3326217)) (node (node (lf 8191210140627843104910) (lf 6641602578033813061672) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592315) (lf 84671925010446) (lf 4362592315) (lf 4362592315)) (lf 15906726115) (lf 3326269))) (node (node (node (lf 4764803079) (lf 13087473688) (lf 4764803079) (lf 4764803079)) (node (lf 26941055082509) (lf 1112518860265586708) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646791) (lf 891800691847495712) (lf 1646791) (lf 1646791)) (lf 16980549813)) (node (node (lf 83417800140907063963435012) (lf 1008913531800387648) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482931) (lf 16577822828) (lf 1482931) (lf 1482931)) (node (lf 122609976631495) (lf 108864268189756) (lf 122609976631495) (lf 122609976631495)) (lf 70927023841401)) (node (node (lf 33537319477269) (lf 123156845821996) (lf 33537319477269) (lf 33537319477269)) (node (lf 138001394393243) (lf 9445624753240890982408) (lf 138001394393243) (lf 138001394393243)) (lf 8634112179769926238370) (lf 3277077)) (node (node (lf 123705863954585) (lf 9298023806540972556346) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819226783) (lf 1152999578522648590) (lf 12819226783) (lf 12819226783)) (lf 13429788193594314358828) (lf 3408201))) (node (node (node (lf 9740205143286557491204) (lf 16644595832) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103915728511117) (lf 1112492472791433248) (lf 103915728511117) (lf 103915728511117)) (node (lf 128657491869890) (lf 108862389141536) (lf 128657491869890) (lf 128657491869890)) (lf 2056315)) (node (node (lf 5838725143) (lf 1026943873429831776) (lf 5838725143) (lf 5838725143)) (node (lf 1098981675319574676) (lf 8707493781512778776584) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14967070875) (lf 140750776959046) (lf 14967070875) (lf 14967070875)) (lf 70926621089889)) (node (node (lf 10805813397) (lf 138551887888456) (lf 10805813397) (lf 10805813397)) (node (lf 68723839311917) (lf 84671790792716) (lf 68723839311917) (lf 68723839311917)) (lf 1099008066820260036) (lf 3178789)) (node (node (lf 55528088969251) (lf 74770213535752) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115557171377) (lf 720657306655916052) (lf 106115557171377) (lf 106115557171377)) (lf 1144045712696983758) (lf 3342687)))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 1112519958971924488) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 130851816718356) (lf 1613893) (lf 1613893)) (lf 2007251)) (node (node (lf 10470137988) (lf 878300894926897196) (lf 10470137988) (lf 10470137988)) (node (lf 16040583343) (lf 882803945067020336) (lf 16040583343) (lf 16040583343)) (node (lf 1687752) (lf 891816085010481188) (lf 1687752) (lf 1687752)) (lf 14020102025499227619388)) (node (node (lf 101715631349897) (lf 86871619387416) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653869361316282518) (lf 84671522357256) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 69825364451415) (lf 3195139)) (node (node (lf 88521357615247) (lf 1143997876692451352) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472877) (lf 9445795892225754628108) (lf 139101174472877) (lf 139101174472877)) (lf 136354878750920) (lf 3506485))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 12550791341) (lf 16577052686) (lf 12550791341) (lf 12550791341)) (node (lf 98531217821735768159698950) (lf 8191237158922709663770) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8389566565)) (node (node (lf 1812111379) (lf 1116999922052169780) (lf 1812111379) (lf 1812111379)) (node (lf 97318524526761) (lf 1153029268759904324) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295916741) (lf 1153052355081388068) (lf 14295916741) (lf 14295916741)) (lf 16980484285)) (node (node (lf 981871590655615122) (lf 10469900316) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711688377) (lf 8191147077034557440008) (lf 16711688377) (lf 16711688377)) (lf 15101321377) (lf 3260685)) (node (node (lf 18144022470681) (lf 9297969755648862617644) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228341807) (lf 6936696425724523053070) (lf 4228341807) (lf 4228341807)) (lf 16846282987) (lf 3522881))) (node (node (node (lf 9597689991) (lf 13087637548) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416781) (lf 891797393312735258) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490495625) (lf 1071944679626670112) (lf 13490495625) (lf 13490495625)) (lf 991351)) (node (node (lf 83418980840616371656237060) (lf 1116999922857476160) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1482805) (lf 16577839214) (lf 1482805) (lf 1482805)) (node (lf 1108007568553853078) (lf 130854501072956) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 70927023808625)) (node (node (lf 88521223397525) (lf 102266258800686) (lf 88521223397525) (lf 88521223397525)) (node (lf 1548349) (lf 140746616209416) (lf 1548349) (lf 1548349)) (lf 64328745918501) (lf 3522841)) (node (node (lf 123708011454617) (lf 1135043453861691504) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738222010417) (lf 107761669537806) (lf 35738222010417) (lf 35738222010417)) (lf 130307833233580) (lf 3293515))) (node (node (node (lf 9740205152083657170948) (lf 1116999920173121560) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1062952877965025420) (lf 16577200160) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5302181903) (lf 9445624766435030515744) (lf 5302181903) (lf 5302181903)) (lf 8523833403)) (node (node (lf 10671546515) (lf 1144037463741677664) (lf 10671546515) (lf 10671546515)) (node (lf 319511) (lf 78074452492296) (lf 319511) (lf 319511)) (node (lf 16980386011) (lf 130856782774366) (lf 16980386011) (lf 16980386011)) (lf 116061638510497148122693696)) (node (node (lf 10537312397) (lf 17046683760) (lf 10537312397) (lf 10537312397)) (node (lf 95509714830349899919687724) (lf 882782497342259212) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 13208400238163494748198) (lf 3309861)) (node (node (lf 55528894308389) (lf 846751500763291656) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115288670369) (lf 9445453623052120358932) (lf 106115288670369) (lf 106115288670369)) (lf 1144045712428351662) (lf 3375461))))) (node (node (node (node (node (lf 155653) (lf 3408231) (lf 155653) (lf 155653)) (node (lf 88255274414894044026257412) (lf 891811141637423112) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9445602264933595480224) (lf 1062930883167944724) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 70926084186161)) (node (node (lf 7379454317793297612932) (lf 1135014318951071772) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026049777679) (lf 135802302988324) (lf 61026049777679) (lf 61026049777679)) (node (lf 1827023) (lf 8707863089876363362336) (lf 1827023) (lf 1827023)) (lf 16980598971)) (node (node (lf 1253401) (lf 126456924340326) (lf 1253401) (lf 1253401)) (node (lf 1515671) (lf 666607514057605128) (lf 1515671) (lf 1515671)) (node (lf 16980385949) (lf 8781713150650979549278) (lf 16980385949) (lf 16980385949)) (lf 141304358969537)) (node (node (lf 18144022454295) (lf 6420169582758764707864) (lf 18144022454295) (lf 18144022454295)) (node (lf 106115557187757) (lf 7231970430594467725324) (lf 106115557187757) (lf 106115557187757)) (lf 131407143297191) (lf 3457321))) (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (node (lf 10920724719606218145828) (lf 9395658764) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 125908377215173) (lf 882790193923653658) (lf 125908377215173) (lf 125908377215173)) (lf 2056403)) (node (node (lf 9961448981879698046982) (lf 1135014320024813612) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 35737416622121) (lf 16577331248) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933395) (lf 891820483057057828) (lf 5704933395) (lf 5704933395)) (lf 139105067180221)) (node (node (lf 828750302635262088) (lf 105563317338136) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4362543145) (lf 6936696422425988169736) (lf 4362543145) (lf 4362543145)) (lf 123710025195735) (lf 3547567)) (node (node (lf 87421577519247) (lf 6641611578635998052380) (lf 87421577519247) (lf 87421577519247)) (node (lf 7084401006900703232156) (lf 81373390077966) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 136354744303784) (lf 3506487))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (node (lf 102266259734690) (lf 81371846705172) (lf 102266259734690) (lf 102266259734690)) (node (lf 8486466157489704943750) (lf 122056126218266) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7852433461)) (node (node (lf 1220629) (lf 1008913531397734458) (lf 1220629) (lf 1220629)) (node (lf 105564995961004) (lf 16577511494) (lf 105564995961004) (lf 105564995961004)) (node (lf 16443416725) (lf 108863462883376) (lf 16443416725) (lf 16443416725)) (lf 115457138711704186634747966)) (node (node (lf 18143888236565) (lf 94569274638376) (lf 18143888236565) (lf 18143888236565)) (node (lf 11585104751533025091634) (lf 103363220307976) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 17248821409) (lf 3244303)) (node (node (lf 53330676293657) (lf 7084387492795500675124) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575611) (lf 792711602964299790) (lf 12953575611) (lf 12953575611)) (lf 68727060930661) (lf 3260741))) (node (node (node (lf 11208351879) (lf 13423370312) (lf 11208351879) (lf 11208351879)) (node (lf 11068532865974057410596) (lf 87964353069088) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 12175328519692063621130) (lf 103364830920736) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 2089207)) (node (node (lf 7822230220957885309074) (lf 1144024269602144328) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93091568007182266614972436) (lf 5682227753418909384712) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6376087579) (lf 130855037943876) (lf 6376087579) (lf 6376087579)) (lf 70927023611969)) (node (node (lf 103914386186389) (lf 109963242962996) (lf 103914386186389) (lf 103914386186389)) (node (lf 33539064504365) (lf 9445795890026731372552) (lf 33539064504365) (lf 33539064504365)) (lf 15906676963) (lf 3293467)) (node (node (lf 1008911880453079192) (lf 806222407751811080) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 70922862469153) (lf 129751902421006) (lf 70922862469153) (lf 70922862469153)) (lf 69826572574823) (lf 3359063)))) (node (node (node (node (lf 286727) (lf 3195245) (lf 286727) (lf 286727)) (node (lf 6912548903) (lf 9127780360) (lf 6912548903) (lf 6912548903)) (node (lf 565315) (lf 7231970434992514236436) (lf 565315) (lf 565315)) (lf 958515)) (node (node (lf 122891) (lf 107212987826206) (lf 122891) (lf 122891)) (node (lf 16040468655) (lf 1466404) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 9445804910420125663264) (lf 16040714439) (lf 16040714439)) (lf 16846119099)) (node (node (lf 31338296188937) (lf 136352529055856) (lf 31338296188937) (lf 31338296188937)) (node (lf 1466519) (lf 8707529810309797806088) (lf 1466519) (lf 1466519)) (lf 138553096568988) (lf 141304224555201)) (node (node (lf 18144022421519) (lf 6862900447727854010392) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100906021045) (lf 9445615748240659480588) (lf 139100906021045) (lf 139100906021045)) (lf 16711999689) (lf 3211569))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 10920724719606218129416) (lf 1153057303689166860) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1026937276495052932) (lf 1071941381091786778) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1728691)) (node (node (lf 81605370723245044522893318) (lf 1116999921649516590) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 62125695672361) (lf 12617932860) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698602707) (lf 13288128548) (lf 14698602707) (lf 14698602707)) (lf 141304224719037)) (node (node (lf 85231410240267290920763402) (lf 10201464856) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120639513) (lf 846751500763168776) (lf 8120639513) (lf 8120639513)) (lf 9371954918371161194702) (lf 3227913)) (node (node (lf 122608365592719) (lf 9371909845535072895004) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298010295745849426076) (lf 6936669404126758780942) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 8255283307) (lf 3178813))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (node (lf 128655344124066) (lf 9932529684) (lf 128655344124066) (lf 128655344124066)) (node (lf 13490512069) (lf 8781650062872800903194) (lf 13490512069) (lf 13490512069)) (lf 16712114357)) (node (node (lf 46731190542357) (lf 1144021520219095098) (lf 46731190542357) (lf 46731190542357)) (node (lf 483379) (lf 14898937907) (lf 483379) (lf 483379)) (node (lf 52232641470535) (lf 140749300564016) (lf 52232641470535) (lf 52232641470535)) (lf 9445881518900173848766)) (node (node (lf 33537051025429) (lf 98967589650476) (lf 33537051025429) (lf 33537051025429)) (node (lf 105016045559963) (lf 108860778528776) (lf 105016045559963) (lf 105016045559963)) (lf 6778806307) (lf 3178773)) (node (node (lf 10625756967207516225560) (lf 9371954894725486215220) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12819325103) (lf 9529753614) (lf 12819325103) (lf 12819325103)) (lf 13429734148749317144620) (lf 3211591))) (node (node (node (lf 1122313) (lf 15302418532) (lf 1122313) (lf 1122313)) (node (lf 12684992653) (lf 792721498770374688) (lf 12684992653) (lf 12684992653)) (node (lf 1794243) (lf 8191237162221244547104) (lf 1794243) (lf 1794243)) (lf 1693419988264583224)) (node (node (lf 1237015) (lf 1144030866671910996) (lf 1237015) (lf 1237015)) (node (lf 1098981675520925874) (lf 7305541231908302716936) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1794203) (lf 122059079008326) (lf 1794203) (lf 1794203)) (lf 70926889525345)) (node (node (lf 12684861595) (lf 139650862661696) (lf 12684861595) (lf 12684861595)) (node (lf 35738221977645) (lf 81373255860236) (lf 35738221977645) (lf 35738221977645)) (lf 15906676933) (lf 3211553)) (node (node (lf 10699552943005363372067) (lf 1112473779482869768) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 96718788228421268019740704) (lf 7231817312605183361044) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 110621361578709332567638062) (lf 3211615)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342701) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503581351) (lf 999873892053663752) (lf 15503581351) (lf 15503581351)) (node (lf 1630403) (lf 108861583835156) (lf 1630403) (lf 1630403)) (lf 2023669)) (node (node (lf 1206988890263601156) (lf 1116999921246863400) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 131403519221903) (lf 140749501890596) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040714383) (lf 11811553316) (lf 16040714383) (lf 16040714383)) (lf 70926889492541)) (node (node (lf 88520954929289) (lf 1144050657881211000) (lf 88520954929289) (lf 88520954929289)) (node (lf 1368215) (lf 6936669400828223897608) (lf 1368215) (lf 1368215)) (lf 69825498701911) (lf 1157564758855778496)) (node (node (lf 52228882915343) (lf 9371657641756916432920) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557138605) (lf 130851279847436) (lf 106115557138605) (lf 106115557138605)) (lf 16711983273) (lf 3391797))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 11879653513) (lf 9529876494) (lf 11879653513) (lf 11879653513)) (node (lf 98530627489893313900199942) (lf 103364428267546) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8121131109)) (node (node (lf 113261375897743) (lf 1008913530995081268) (lf 113261375897743) (lf 113261375897743)) (node (lf 11216124826914795126824) (lf 13154312260) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 46734814781461) (lf 15972810788) (lf 46734814781461) (lf 46734814781461)) (lf 16980549869)) (node (node (lf 85232590957989897410068490) (lf 92369446043676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622837) (lf 1062924286098178056) (lf 16711622837) (lf 16711622837)) (lf 70925010329633) (lf 3178765)) (node (node (lf 8191210140627843072142) (lf 6862999537914772619308) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592303) (lf 9445426598155821203470) (lf 4362592303) (lf 4362592303)) (lf 16846266603) (lf 3350935))) (node (node (node (lf 1543626759) (lf 13087506460) (lf 1543626759) (lf 1543626759)) (node (lf 59926672416805) (lf 806232304564568090) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512009) (lf 10737713184) (lf 13490512009) (lf 13490512009)) (lf 16443547861)) (node (node (lf 83418980732527781374738436) (lf 1026927930309902400) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1532083) (lf 15972810803) (lf 1532083) (lf 1532083)) (node (lf 1108007568553951430) (lf 8781541995173441486908) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 70927023841393)) (node (node (lf 33537319477261) (lf 11543642156) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819325083) (lf 122054918258696) (lf 12819325083) (lf 12819325083)) (lf 1876069) (lf 3375385)) (node (node (lf 123708011454623) (lf 1116998268758130752) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325167) (lf 96766553096206) (lf 17114325167) (lf 17114325167)) (lf 139104127639781) (lf 3162443))) (node (node (node (lf 9740205152082650513412) (lf 16913031292) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130304812916909) (lf 891800691847618592) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695823) (lf 8191246169420499304480) (lf 1695823) (lf 1695823)) (lf 8523849851)) (node (node (lf 10671562903) (lf 123158389456992) (lf 10671562903) (lf 10671562903)) (node (lf 466995) (lf 8781280757807751200776) (lf 466995) (lf 466995)) (node (lf 14698569883) (lf 8781650087062056714310) (lf 14698569883) (lf 14698569883)) (lf 70926621089857)) (node (node (lf 103914654638221) (lf 139651399532616) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570810925) (lf 8707556834106585333772) (lf 68723570810925) (lf 68723570810925)) (lf 1892455) (lf 3195173)) (node (node (lf 55528357404707) (lf 98415417786376) (lf 55528357404707) (lf 55528357404707)) (node (lf 106115557171361) (lf 7231844334202947633172) (lf 106115557171361) (lf 106115557171361)) (lf 1144045712696983726) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 1153019920025387016) (lf 26940786663433) (lf 26940786663433)) (node (lf 55531042054213) (lf 140747421515796) (lf 55531042054213) (lf 55531042054213)) (lf 2007219)) (node (node (lf 11543879812) (lf 878307491996762156) (lf 11543879812) (lf 11543879812)) (node (lf 16040452239) (lf 891809487940640816) (lf 16040452239) (lf 16040452239)) (node (lf 1835214) (lf 12616957988) (lf 1835214) (lf 1835214)) (lf 141304224768237)) (node (node (lf 720660063086346376) (lf 92369177608216) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362543157) (lf 8191047997842755108872) (lf 4362543157) (lf 4362543157)) (lf 52232909938719) (lf 3227907)) (node (node (lf 105014166282395) (lf 7895918118056491204636) (lf 105014166282395) (lf 105014166282395)) (node (lf 103915996946589) (lf 5682263785514463297550) (lf 103915996946589) (lf 103915996946589)) (lf 136354878750888) (lf 3522869))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 15772016813) (lf 999897533097164814) (lf 15772016813) (lf 15772016813)) (node (lf 8486466157489772093634) (lf 8707745992987516633114) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 8389566549)) (node (node (lf 10134659219) (lf 1135014320561684532) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783085) (lf 1153057307447263300) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916693) (lf 7231970450385677025328) (lf 14295916693) (lf 14295916693)) (lf 9445872513900345131196)) (node (node (lf 981886983952629915) (lf 139648446742556) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416524441) (lf 8707655911099364409352) (lf 12416524441) (lf 12416524441)) (lf 17248821471) (lf 3293453)) (node (node (lf 35736342749213) (lf 7084387488397454164012) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228341791) (lf 7231844330904412749838) (lf 4228341791) (lf 4228341791)) (lf 1958123) (lf 3547567))) (node (node (node (lf 10134560903) (lf 13087653934) (lf 10134560903) (lf 10134560903)) (node (lf 33538124849165) (lf 16577151002) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490495625) (lf 1153009474127298592) (lf 13490495625) (lf 13490495625)) (lf 1040503)) (node (node (lf 117108257235091) (lf 1135014321366990912) (lf 117108257235091) (lf 117108257235091)) (node (lf 33538661720085) (lf 17181335680) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798001593970114710) (lf 140750105870396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70927023808609)) (node (node (lf 88521223397517) (lf 105564793733166) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738222026805) (lf 8707863076682223829000) (lf 35738222026805) (lf 35738222026805)) (lf 59930162274341) (lf 3162395)) (node (node (lf 864779649745649816) (lf 1144050653250650224) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 35738221944865) (lf 8191237152325639897102) (lf 35738221944865) (lf 35738221944865)) (lf 138554371817644) (lf 3342667))) (node (node (node (lf 110512261243017) (lf 1135014318682636312) (lf 110512261243017) (lf 110512261243017)) (node (lf 1433647) (lf 999887084515123232) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 122056528871456) (lf 7449862223) (lf 7449862223)) (lf 8255266875)) (node (node (lf 14429642899) (lf 125357412712548) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123072213014) (lf 8190993954647226564616) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101288605) (lf 140752387571806) (lf 15101288605) (lf 15101288605)) (lf 116061638510494949099438144)) (node (node (lf 12684861589) (lf 138555109113976) (lf 12684861589) (lf 12684861589)) (node (lf 95509714830349899919687708) (lf 9395535884) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 16040911075) (lf 3326245)) (node (node (lf 55528894341157) (lf 846775145363636232) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197630113) (lf 846758097832935444) (lf 141300197630113) (lf 141300197630113)) (lf 9372022478413690945710) (lf 3391845))))) (node (node (node (node (node (lf 286725) (lf 3457383) (lf 286725) (lf 286725)) (node (lf 88255274414894044227608580) (lf 891787500996575240) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9445602264933327044768) (lf 1071938082556903444) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1657395039200722992)) (node (node (lf 900812294652502150) (lf 878300893987373086) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11142328850567662002214) (lf 107764152565796) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1958095) (lf 8781650066171335786528) (lf 1958095) (lf 1958095)) (lf 17114816747)) (node (node (lf 18143619768329) (lf 1117019164512288870) (lf 18143619768329) (lf 18143619768329)) (node (lf 2023609) (lf 6936642379230459625480) (lf 2023609) (lf 2023609)) (lf 138553499271380) (lf 141304358772929)) (node (node (lf 18144022454287) (lf 6641530511643681980440) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557187741) (lf 103363488743436) (lf 106115557187741) (lf 106115557187741)) (lf 9076870067985174806694) (lf 3391789))) (node (node (node (lf 1597587) (lf 3473779) (lf 1597587) (lf 1597587)) (node (lf 10920688686960707141640) (lf 12013633548) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1026937276696404162) (lf 891797393312612378) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 2056371)) (node (node (lf 9961593097067773902854) (lf 1144021519279570988) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 62125695688745) (lf 1112496872717058108) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430150867) (lf 13153894436) (lf 14430150867) (lf 14430150867)) (lf 16980598973)) (node (node (lf 1269787) (lf 109961363914776) (lf 1269787) (lf 1269787)) (node (lf 8120705081) (lf 87970057289736) (lf 8120705081) (lf 8120705081)) (lf 140202833862871) (lf 3383707)) (node (node (lf 105014032031887) (lf 7084360458003596869660) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401697964) (lf 8707529813608332689422) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1925227) (lf 3522871))) (node (node (node (lf 13221568645) (lf 3359103) (lf 13221568645) (lf 13221568645)) (node (lf 128654538801314) (lf 135799618437140) (lf 128654538801314) (lf 128654538801314)) (node (lf 1646665) (lf 129752707727386) (lf 1646665) (lf 1646665)) (lf 16980582645)) (node (node (lf 15944596496403) (lf 107214866874426) (lf 15944596496403) (lf 15944596496403)) (node (lf 105564995961000) (lf 999907975236206643) (lf 105564995961000) (lf 105564995961000)) (node (lf 134704470204565) (lf 122057602613296) (lf 134704470204565) (lf 134704470204565)) (lf 9445881521099734106334)) (node (node (lf 18143888236557) (lf 98967321215016) (lf 18143888236557) (lf 18143888236557)) (node (lf 94905178124558541550665754) (lf 8781496930589865377800) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 17248821409) (lf 3260687)) (node (node (lf 10625612834976808796184) (lf 9297996781644673400884) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953575599) (lf 846754799298052110) (lf 12953575599) (lf 12953575599)) (lf 62129722662957) (lf 3293509))) (node (node (node (lf 13355835527) (lf 14228676692) (lf 13355835527) (lf 13355835527)) (node (lf 12685025453) (lf 98417028399136) (lf 12685025453) (lf 12685025453)) (node (lf 1695939) (lf 8707709967489032486944) (lf 1695939) (lf 1695939)) (lf 2023655)) (node (node (lf 7822230218758660702340) (lf 116561319690324) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447573) (lf 630578717038575624) (lf 103916265447573) (lf 103916265447573)) (node (lf 1827035) (lf 140750642741316) (lf 1827035) (lf 1827035)) (lf 70926889590897)) (node (node (lf 10537361557) (lf 12885819456) (lf 10537361557) (lf 10537361557)) (node (lf 33539064504349) (lf 9445804897225986129928) (lf 33539064504349) (lf 33539064504349)) (lf 15369789637) (lf 3326235)) (node (node (lf 1008911880453062808) (lf 1112470480947937288) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 96716463925156082222497824) (lf 130851414065166) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 62129856897071) (lf 3408215)))) (node (node (node (node (lf 548871) (lf 3244397) (lf 548871) (lf 548871)) (node (lf 6912598055) (lf 16577003528) (lf 6912598055) (lf 6912598055)) (node (lf 581699) (lf 103364025614356) (lf 581699) (lf 581699)) (lf 1007715)) (node (node (lf 221195) (lf 878307491728326696) (lf 221195) (lf 221195)) (node (lf 97318524477583) (lf 974884) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893165199) (lf 846773490995822628) (lf 13893165199) (lf 13893165199)) (lf 9372081034554964132026)) (node (node (lf 10330428900450345598996) (lf 138551552344176) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564839) (lf 8781316786604770230280) (lf 1564839) (lf 1564839)) (lf 138553499222172) (lf 141303956119745)) (node (node (lf 52229017165847) (lf 7084261376612771282968) (lf 52229017165847) (lf 52229017165847)) (node (lf 103916399599773) (lf 108861046964236) (lf 103916399599773) (lf 103916399599773)) (lf 16711999657) (lf 3309873))) (node (node (node (lf 872488965) (lf 3375481) (lf 872488965) (lf 872488965)) (node (lf 11879653543) (lf 806229005224329230) (lf 11879653543) (lf 11879653543)) (node (lf 1630279) (lf 7231916395095520575514) (lf 1630279) (lf 1630279)) (lf 9224480056518695862450)) (node (node (lf 113811198828687) (lf 1144021519413788718) (lf 113811198828687) (lf 113811198828687)) (node (lf 62126769446957) (lf 16577429564) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134419) (lf 999907975236206628) (lf 14430134419) (lf 14430134419)) (lf 17249050861)) (node (node (lf 85232590831888008332066826) (lf 136349643374616) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526453) (lf 882780298319003656) (lf 12953526453) (lf 12953526453)) (lf 8265145767599913156766) (lf 3260681)) (node (node (lf 8191075032088930599054) (lf 9371954881531346681884) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9298023808193998979228) (lf 7231817309306648477710) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 8255299691) (lf 3277117))) (node (node (node (lf 1105927) (lf 3277185) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 12013699092) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 9445804907121590779930) (lf 13490512069) (lf 13490512069)) (lf 16980549861)) (node (node (lf 46732801155093) (lf 954870336271843392) (lf 46732801155093) (lf 46732801155093)) (node (lf 417827) (lf 16577708126) (lf 417827) (lf 417827)) (node (lf 12618104422856248672278) (lf 107764756545596) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9408965512754617893054)) (node (node (lf 33537051025421) (lf 105564659515436) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107355) (lf 8191246156226359771144) (lf 12685107355) (lf 12685107355)) (lf 106993846205060452603936802) (lf 3195157)) (node (node (lf 10625756967207516209176) (lf 1144013269855240244) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819325087) (lf 999877188910350350) (lf 12819325087) (lf 12819325087)) (lf 13429788193594314407980) (lf 3227975))) (node (node (node (lf 40134926082057) (lf 15436636262) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906349229) (lf 846764694902824992) (lf 15906349229) (lf 15906349229)) (node (lf 1925315) (lf 8781532972581023940640) (lf 1925315) (lf 1925315)) (lf 17249018041)) (node (node (lf 2080579607) (lf 117660831318102) (lf 2080579607) (lf 2080579607)) (node (lf 9002857885867424759956) (lf 76974940848136) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967070931) (lf 129755660517446) (lf 14967070931) (lf 14967070931)) (lf 70926889525313)) (node (node (lf 88521223348365) (lf 125357748158536) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738221977629) (lf 693631310845132812) (lf 35738221977629) (lf 35738221977629)) (lf 16443547845) (lf 3277089)) (node (node (lf 1859747) (lf 720650710592782344) (lf 1859747) (lf 1859747)) (node (lf 106115691421857) (lf 84672327663636) (lf 106115691421857) (lf 106115691421857)) (lf 110621361578709332299202606) (lf 3277151)))) (node (node (node (node (lf 1106053) (lf 3211631) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 1112511162878771208) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 122055723565076) (lf 1728707) (lf 1728707)) (lf 2056437)) (node (node (lf 1206988891270258698) (lf 1135014319756378152) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11745419407) (lf 140754065293348) (lf 11745419407) (lf 11745419407)) (node (lf 15034073288) (lf 1062946276330831908) (lf 15034073288) (lf 15034073288)) (lf 14020102025499227619436)) (node (node (lf 88520954912905) (lf 1144052856904466556) (lf 88520954912905) (lf 88520954912905)) (node (lf 2023591) (lf 7231817306008113594376) (lf 2023591) (lf 2023591)) (lf 53332690001951) (lf 1157563659344150720)) (node (node (lf 52228882882575) (lf 7084360455804573614104) (lf 52228882882575) (lf 52228882882575)) (node (lf 139101174472885) (lf 140746884644876) (lf 139101174472885) (lf 139101174472885)) (lf 15369576617) (lf 3424565))) (node (node (node (lf 1409392645) (lf 3473785) (lf 1409392645) (lf 1409392645)) (node (lf 12416524425) (lf 12013649934) (lf 12416524425) (lf 12416524425)) (node (lf 98531217785703672605851654) (lf 7305793443383040573466) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8121131093)) (node (node (lf 927837191354310790) (lf 1026927929504596020) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11216124835161333678124) (lf 16577495108) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1531287650685304900) (lf 17180917796) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 139104664527037)) (node (node (lf 120409073901723) (lf 94568469331996) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526441) (lf 1071931485487136776) (lf 12953526441) (lf 12953526441)) (lf 1585337444088922144) (lf 3195149)) (node (node (lf 8191210140077751713934) (lf 7084360466799689891884) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 720654008121032718) (lf 4362592287) (lf 4362592287)) (lf 1941739) (lf 3375425))) (node (node (node (lf 2617368583) (lf 13087522846) (lf 2617368583) (lf 2617368583)) (node (lf 33538393350157) (lf 84665818185754) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490512009) (lf 999887084515000352) (lf 13490512009) (lf 13490512009)) (lf 16443547829)) (node (node (lf 83418980840616371656237074) (lf 1035935129564659776) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1466531) (lf 15973376110) (lf 1466531) (lf 1466531)) (node (lf 1108007568553951382) (lf 122058407919676) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 70927023841377)) (node (node (lf 33537050976269) (lf 136350985551916) (lf 33537050976269) (lf 33537050976269)) (node (lf 16845856923) (lf 129751499767816) (lf 16845856923) (lf 16845856923)) (lf 59930162520133) (lf 3408153)) (node (node (lf 123705863938201) (lf 9298276011418640646208) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114325151) (lf 8707655914397899292686) (lf 17114325151) (lf 17114325151)) (lf 139104127590573) (lf 3195211))) (node (node (node (lf 79791760605869319544422404) (lf 17047249022) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304007577741) (lf 10737836064) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 8707755003485306273824) (lf 6375989319) (lf 6375989319)) (lf 8389615707)) (node (node (lf 10268893319) (lf 1117015865977405536) (lf 10268893319) (lf 10268893319)) (node (lf 466983) (lf 9445363544462503018504) (lf 466983) (lf 466983)) (node (lf 16846119067) (lf 8781713137456840015942) (lf 16846119067) (lf 16846119067)) (lf 70926620958785)) (node (node (lf 10805813389) (lf 16643981424) (lf 10805813389) (lf 10805813389)) (node (lf 68723570810909) (lf 87970325725196) (lf 68723570810909) (lf 68723570810909)) (lf 61029808365639) (lf 3227941)) (node (node (lf 29140078370853) (lf 135798813130760) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557105825) (lf 87970862596116) (lf 106115557105825) (lf 106115557105825)) (lf 1076488969238724782) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 31339370061861) (lf 1153057303420731400) (lf 31339370061861) (lf 31339370061861)) (node (lf 11953868501719538221060) (lf 87971265249306) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 2056439)) (node (node (lf 11544002701) (lf 1026927928967725100) (lf 11544002701) (lf 11544002701)) (node (lf 8781505959783715618958) (lf 11811577904) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1835208) (lf 999902477677985828) (lf 1835208) (lf 1835208)) (lf 17249050875)) (node (node (lf 828750302635278484) (lf 94568200896536) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3825639465) (lf 8781343808202534502408) (lf 3825639465) (lf 3825639465)) (lf 69825364451359) (lf 3252619)) (node (node (lf 88521357582479) (lf 8264852999531353325596) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100905971885) (lf 5903624714399380570126) (lf 139100905971885) (lf 139100905971885)) (lf 126459139653800) (lf 3359031))) (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (node (lf 12550774947) (lf 806229005626982420) (lf 12550774947) (lf 12550774947)) (node (lf 7896134315035445444742) (lf 8781532969282489057306) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8389566517)) (node (node (lf 10403094675) (lf 1144021519816441908) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783081) (lf 13288128563) (lf 106114751783081) (lf 106114751783081)) (node (lf 117112149942421) (lf 103365904662576) (lf 117112149942421) (lf 117112149942421)) (lf 2089087)) (node (node (lf 981886983818403986) (lf 98966650126366) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711622825) (lf 8781442887394336833544) (lf 16711622825) (lf 16711622825)) (lf 15101321377) (lf 3326221)) (node (node (lf 35736342749209) (lf 9297996777246626889772) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341883) (lf 7305631307199385174030) (lf 8523341883) (lf 8523341883)) (lf 1925347) (lf 3178821))) (node (node (node (lf 11208302727) (lf 13087703092) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723173) (lf 999897533902471194) (lf 59927477723173) (lf 59927477723173)) (node (lf 1646729) (lf 7231916398394055458848) (lf 1646729) (lf 1646729)) (lf 974951)) (node (node (lf 117110136316053) (lf 1144021520621748288) (lf 117110136316053) (lf 117110136316053)) (node (lf 93089501971846011145191444) (lf 17181892736) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1794139) (lf 108864805060676) (lf 1794139) (lf 1794139)) (lf 70927023808577)) (node (node (lf 103914654638235) (lf 11677859886) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738222026797) (lf 8781650052977196253192) (lf 35738222026797) (lf 35738222026797)) (lf 13134604257418382426180) (lf 3195163)) (node (node (lf 1008894837821505688) (lf 1144052852273938544) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 70922862567473) (lf 8707745986390446866446) (lf 70922862567473) (lf 70922862567473)) (lf 1135037413930598572) (lf 3391829))) (node (node (node (lf 756688309476966532) (lf 1144021517937393688) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26941189316623) (lf 1062937480976498720) (lf 26941189316623) (lf 26941189316623)) (node (lf 6375989263) (lf 129753110380576) (lf 6375989263) (lf 6375989263)) (lf 17114833147)) (node (node (lf 10671546503) (lf 1117018065000661092) (lf 10671546503) (lf 10671546503)) (node (lf 1515699) (lf 8707502788712033533960) (lf 1515699) (lf 1515699)) (node (lf 16980336853) (lf 130857722298476) (lf 16980336853) (lf 16980336853)) (lf 141304359002361)) (node (node (lf 12684861581) (lf 139654620758136) (lf 12684861581) (lf 12684861581)) (node (lf 95509714816837451367415836) (lf 1062926485121433612) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 15504007367) (lf 3375401)) (node (node (lf 88253503491431971867082756) (lf 1112492471180820488) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7121298999747529801888) (lf 882786895388770324) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 70926084202605) (lf 3457381))))) (node (node (node (node (node (lf 548869) (lf 3539303) (lf 548869) (lf 548869)) (node (lf 2751782947) (lf 9127223304) (lf 2751782947) (lf 2751782947)) (node (lf 9445602263833815416992) (lf 7231916391796985692180) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1007733)) (node (node (lf 900812294652502148) (lf 878307491057238046) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12819243183) (lf 135802839924772) (lf 12819243183) (lf 12819243183)) (node (lf 1695887) (lf 8781713116566119088160) (lf 1695887) (lf 1695887)) (lf 17114816731)) (node (node (lf 18143619751945) (lf 1135033563021803622) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564851) (lf 81372987424776) (lf 1564851) (lf 1564851)) (lf 123159933780124) (lf 141304224751841)) (node (node (lf 34636831121435) (lf 7084252369413516525592) (lf 34636831121435) (lf 34636831121435)) (node (lf 139101174472891) (lf 8707709956493916209164) (lf 139101174472891) (lf 139101174472891)) (lf 16711999717) (lf 3359023))) (node (node (node (lf 1597603) (lf 3506547) (lf 1597603) (lf 1597603)) (node (lf 10920724715757726105608) (lf 16577036300) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 954873085387358340) (lf 10335059994) (lf 954873085387358340) (lf 954873085387358340)) (lf 1859795)) (node (node (lf 9961593105863866925062) (lf 878307492130979886) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 62126769446959) (lf 891816085010481203) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698586323) (lf 999906875724562468) (lf 14698586323) (lf 14698586323)) (lf 141304224719085)) (node (node (lf 17044376608787) (lf 116558433779736) (lf 17044376608787) (lf 17044376608787)) (node (lf 3825541145) (lf 8707583853505326350344) (lf 3825541145) (lf 3825541145)) (lf 123710025162911) (lf 3178761)) (node (node (lf 122606218076303) (lf 7822284264148849655836) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808194401697948) (lf 9445399576558056931342) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 7449976939) (lf 3359035))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 128655344124076) (lf 882803943187972116) (lf 128655344124076) (lf 128655344124076)) (node (lf 40136939708425) (lf 130852219371546) (lf 40136939708425) (lf 40136939708425)) (lf 16712114405)) (node (node (lf 46730922074131) (lf 1116999922454822970) (lf 46730922074131) (lf 46730922074131)) (node (lf 105564995944616) (lf 1153030364848504883) (lf 105564995944616) (lf 105564995944616)) (node (lf 1098995421161226388) (lf 129754184122416) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9445881521099734106302)) (node (node (lf 33537319477275) (lf 109962437656616) (lf 33537319477275) (lf 33537319477275)) (node (lf 11585104751532957909018) (lf 107761266884616) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 6913040483) (lf 3293455)) (node (node (lf 10625756950164884652056) (lf 7822284277342989189172) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575583) (lf 882783596853886990) (lf 12953575583) (lf 12953575583)) (lf 68727060930605) (lf 3342661))) (node (node (node (lf 13355901063) (lf 14362894422) (lf 13355901063) (lf 13355901063)) (node (lf 11879686285) (lf 87968916471840) (lf 11879686285) (lf 11879686285)) (node (lf 1794255) (lf 8781496943784004911136) (lf 1794255) (lf 1794255)) (lf 2023639)) (node (node (lf 7822230220957683957892) (lf 1117009268907638868) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702859493557) (lf 6493884492663606050824) (lf 134702859493557) (lf 134702859493557)) (node (lf 1794259) (lf 8707863109667572662340) (lf 1794259) (lf 1794259)) (lf 70926889590881)) (node (node (lf 103914386186381) (lf 136352327729216) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860085) (lf 78074720927756) (lf 68723570860085) (lf 68723570860085)) (lf 130307497681093) (lf 3490077)) (node (node (lf 1335331) (lf 693629112828510216) (lf 1335331) (lf 1335331)) (node (lf 96718788228421268288241712) (lf 140747018862606) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 110621361578709332567834702) (lf 3490135)))) (node (node (node (node (lf 286739) (lf 3260781) (lf 286739) (lf 286739)) (node (lf 11745435815) (lf 999873890375589896) (lf 11745435815) (lf 11745435815)) (node (lf 811075) (lf 107762072190996) (lf 811075) (lf 811075)) (lf 1007667)) (node (node (lf 1155085) (lf 1008913530189774888) (lf 1155085) (lf 1155085)) (node (lf 105015240155279) (lf 2023460) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040845519) (lf 882802288551657508) (lf 16040845519) (lf 16040845519)) (lf 2072701)) (node (node (lf 10330428900450345598984) (lf 139651063988336) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564823) (lf 693629111821877256) (lf 1564823) (lf 1564823)) (lf 1826911) (lf 1157564759124410592)) (node (node (lf 52229017165839) (lf 8486213926217247342616) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100906021037) (lf 122055186694156) (lf 139100906021037) (lf 139100906021037)) (lf 15503794345) (lf 3326257))) (node (node (node (lf 1409359877) (lf 3408249) (lf 1409359877) (lf 1409359877)) (node (lf 11342766217) (lf 1112477078420455438) (lf 11342766217) (lf 11342766217)) (node (lf 56630687899719) (lf 96767358402586) (lf 56630687899719) (lf 56630687899719)) (lf 2007157)) (node (node (lf 113260302033030) (lf 878304193998700596) (lf 113260302033030) (lf 113260302033030)) (node (lf 62126769446953) (lf 13153894451) (lf 62126769446953) (lf 62126769446953)) (node (lf 8043744303020015894674) (lf 14898937892) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 141304224653501)) (node (node (lf 85232590957989897477251082) (lf 138548666662936) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416622761) (lf 891787497707962376) (lf 12416622761) (lf 12416622761)) (lf 9371954918371161129118) (lf 3293449)) (node (node (lf 8191210140627843104918) (lf 9297933719155262193694) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564735) (lf 7305604285601620901902) (lf 1564735) (lf 1564735)) (lf 16040960235) (lf 3309885))) (node (node (node (lf 1006706695) (lf 3309953) (lf 1006706695) (lf 1006706695)) (node (lf 33538393350181) (lf 9933086740) (lf 33538393350181) (lf 33538393350181)) (node (lf 110514274869385) (lf 882793492458536992) (lf 110514274869385) (lf 110514274869385)) (lf 16980549845)) (node (node (lf 46732801187861) (lf 963877535526600768) (lf 46732801187861) (lf 46732801187861)) (node (lf 417811) (lf 15839158380) (lf 417811) (lf 417811)) (node (lf 12618104419007622332438) (lf 8707746011679214305340) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2105473)) (node (node (lf 18143888187405) (lf 117659287601196) (lf 18143888187405) (lf 18143888187405)) (node (lf 16845873339) (lf 8781541966586139164680) (lf 16845873339) (lf 16845873339)) (lf 15504023779) (lf 3227925)) (node (node (lf 106113677910169) (lf 9372062981116543303732) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325179) (lf 1062927584633061390) (lf 17114325179) (lf 17114325179)) (lf 13429788191944845590572) (lf 3375433))) (node (node (node (lf 9740061028098481635332) (lf 1597552) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15906218125) (lf 846775146974248992) (lf 15906218125) (lf 15906218125)) (node (lf 1925339) (lf 9445615759235775758368) (lf 1925339) (lf 1925339)) (lf 1153058410315284664)) (node (node (lf 5838675991) (lf 1135024766928781398) (lf 5838675991) (lf 5838675991)) (node (lf 1098979476296319124) (lf 8190984947447971807240) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16846151899) (lf 130855172161606) (lf 16846151899) (lf 16846151899)) (lf 70926889394241)) (node (node (lf 103914654638229) (lf 13422690376) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311925) (lf 7231817308207136849932) (lf 68723839311925) (lf 68723839311925)) (lf 134706081079493) (lf 3457315)) (node (node (lf 24741763391523) (lf 806232303356608520) (lf 24741763391523) (lf 24741763391523)) (node (lf 106115691323553) (lf 9445426601454356086804) (lf 106115691323553) (lf 106115691323553)) (lf 140203773452463) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 1112518859460280328) (lf 26940786663461) (lf 26940786663461)) (node (lf 1859779) (lf 129752305074196) (lf 1859779) (lf 1859779)) (lf 2007267)) (node (node (lf 9887652997285959254020) (lf 1144021519011135528) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16040452263) (lf 846773490995847216) (lf 16040452263) (lf 16040452263)) (node (lf 15034073288) (lf 882808885621522468) (lf 15034073288) (lf 15034073288)) (lf 114852675792889672658419772)) (node (node (lf 101715094446217) (lf 85772107743256) (lf 101715094446217) (lf 101715094446217)) (node (lf 2023575) (lf 7305604282303086018568) (lf 2023575) (lf 2023575)) (lf 69825498701855) (lf 3162371)) (node (node (lf 52231030431759) (lf 7822284261949826400280) (lf 52231030431759) (lf 52231030431759)) (node (lf 106115557073053) (lf 8707863078881247084556) (lf 106115557073053) (lf 106115557073053)) (lf 16711753897) (lf 3473717))) (node (node (node (lf 2483134469) (lf 3539321) (lf 2483134469) (lf 2483134469)) (node (lf 828759099802173576) (lf 9530433550) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 98531217821732469624815622) (lf 107762474844186) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8121131061)) (node (node (lf 1204243) (lf 107214464221236) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333661736) (lf 1062957276212330564) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1531287650685304852) (lf 1071978764487606308) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 16980549821)) (node (node (lf 837756402579759250) (lf 105563585773596) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526425) (lf 96766150443016) (lf 12953526425) (lf 12953526425)) (lf 1843423) (lf 3244301)) (node (node (lf 1318945) (lf 7379508371979579588652) (lf 1318945) (lf 1318945)) (node (lf 8523358271) (lf 6493974567954688507918) (lf 8523358271) (lf 8523358271)) (lf 16040943843) (lf 3440961))) (node (node (node (lf 4764852231) (lf 13087604776) (lf 4764852231) (lf 4764852231)) (node (lf 59927477755949) (lf 882803943590625306) (lf 59927477755949) (lf 59927477755949)) (node (lf 1646789) (lf 1062937480237711392) (lf 1646789) (lf 1646789)) (lf 16443416757)) (node (node (lf 83418980840616371454885892) (lf 107215269527616) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466515) (lf 15972884590) (lf 1466515) (lf 1466515)) (node (lf 1108003719927611542) (lf 129754989428796) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 70927023841345)) (node (node (lf 10478020867438799962132) (lf 139649520484396) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 9224227824150620029082) (lf 130851011411976) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 64328745918533) (lf 3490073)) (node (node (lf 123708011454621) (lf 1144037459111051360) (lf 123708011454621) (lf 123708011454621)) (node (lf 1581121) (lf 103363622961166) (lf 1581121) (lf 1581121)) (lf 138554371817700) (lf 3260747))) (node (node (node (lf 9740205152083657170950) (lf 107212585173016) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 130304812884109) (lf 12013797408) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449731143) (lf 8781541979780278698016) (lf 7449731143) (lf 7449731143)) (lf 8389615675)) (node (node (lf 14429659287) (lf 1135030264486920288) (lf 14429659287) (lf 14429659287)) (node (lf 417831) (lf 6493893499862860808200) (lf 417831) (lf 417831)) (node (lf 15101288661) (lf 129757271130206) (lf 15101288661) (lf 15101288661)) (lf 70926084087873)) (node (node (lf 12684894365) (lf 16912449648) (lf 12684894365) (lf 12684894365)) (node (lf 95507501207548606221221916) (lf 846753699786424332) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 13208400242012121219110) (lf 3260709)) (node (node (lf 55528357437477) (lf 1112485874110955528) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197728433) (lf 8707583860102396117012) (lf 141300197728433) (lf 141300197728433)) (lf 1144045712696787118) (lf 3342691)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 26940786647049) (lf 1112496869495832588) (lf 26940786647049) (lf 26940786647049)) (node (lf 11953940559313576148996) (lf 8707583863400931000346) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2023651)) (node (node (lf 94568470126724) (lf 107213927350316) (lf 94568470126724) (lf 94568470126724)) (node (lf 1450033) (lf 12013928496) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 1062952873400696868) (lf 5839167571) (lf 5839167571)) (lf 141304224768189)) (node (node (lf 828746454143238280) (lf 98966247473176) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825639449) (lf 9445426594857286320136) (lf 3825639449) (lf 3825639449)) (lf 69825364418591) (lf 3326211)) (node (node (lf 105014166282383) (lf 711654510547943452) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100905971869) (lf 666610812592488462) (lf 139100905971869) (lf 139100905971869)) (lf 1117019166727536808) (lf 3424567))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 15772115117) (lf 81367283302420) (lf 15772115117) (lf 15772115117)) (node (lf 8486430125394151096454) (lf 108861986488346) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7852564565)) (node (node (lf 10403111059) (lf 878307492936286266) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912544936) (lf 13289021510) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16443416773) (lf 8707709976285125509168) (lf 16443416773) (lf 16443416773)) (lf 70927023726687)) (node (node (lf 981886983952621714) (lf 105563719991326) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711622809) (lf 7231970428395444469768) (lf 16711622809) (lf 16711622809)) (lf 2105569) (lf 3162383)) (node (node (lf 35736342732825) (lf 8265006130714777223212) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228243487) (lf 87970459942926) (lf 4228243487) (lf 4228243487)) (lf 2056427) (lf 3195205))) (node (node (node (lf 13355786375) (lf 13087752250) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 1153019921233346586) (lf 59926403915789) (lf 59926403915789)) (node (lf 745551) (lf 96767761055776) (lf 745551) (lf 745551)) (lf 974935)) (node (node (lf 6641530511650192507012) (lf 109964249923656) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337380) (lf 1112519964743286878) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376087635) (lf 122058944790596) (lf 6376087635) (lf 6376087635)) (lf 70927023743073)) (node (node (lf 10805813403) (lf 136351119769646) (lf 10805813403) (lf 10805813403)) (node (lf 35738222026781) (lf 9445732839631948070920) (lf 35738222026781) (lf 35738222026781)) (lf 13134604257418382426148) (lf 3244315)) (node (node (lf 8265006124671624773784) (lf 806221308240166920) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862567457) (lf 108861181181966) (lf 70922862567457) (lf 70922862567457)) (lf 138554371768492) (lf 3490133))) (node (node (node (lf 900803497552822404) (lf 107212853608476) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 34637904994319) (lf 96760446189604) (lf 34637904994319) (lf 34637904994319)) (node (lf 7449731087) (lf 130852622024736) (lf 7449731087) (lf 7449731087)) (lf 16980599019)) (node (node (lf 14429708439) (lf 1135032463510175844) (lf 14429708439) (lf 14429708439)) (node (lf 1564857) (lf 8781289765007005958152) (lf 1564857) (lf 1564857)) (node (lf 16980386005) (lf 140753327095916) (lf 16980386005) (lf 16980386005)) (lf 141304359002337)) (node (node (lf 6936696433977169445004) (lf 139654889193596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 95509714830349899516968988) (lf 7231916387398939181068) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 16040911047) (lf 3408169)) (node (node (lf 88255274414894044227608610) (lf 882803942382665736) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9445602264933595545776) (lf 891794094777729044) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 62129856946225) (lf 3539301))))))
set_option maxRecDepth 524288 in
private def p22672 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x84e33282128b0b19942c24d098c823422220c413088110f6209843c8aa3105c2a8442588221092215c411085510a620884289a0f199c68344d38cce134a26dc66709b5135633384d49b7310446dc4dd7890e375a72ac4b10a0d1fb640b87ec9b2702240a480b91b26025a11ec023047a04f2729c7bf0e5138d62748e349ca3119c283428d851a0c6240cc7ef1031393e2b2856d0c59372e2498dca814f015c045840d0e521d043e5807100e60294053843301de0efc104879a9c9b00e412f855b0e39392e34182489c8f016c7234e4984ce0272723c05d06311e6e6e48071064e1e6a6b6cd6d044539166b085ca9c8705d4720c04101311cc63d98730810f08cc042c085002a021a71fc64d0d7538f62dd828b048938ee29f849a9c7301446e44e3783460c6271ac4e70c5908d611a83188f4b0bec3dd87a48ebb20ec3ae4e338b4616842a785849c6312ec31644278822109a717c7290e6b20ec39a4e2d87c62592715c41508e138a61f18cda9a1b0b4c6864e2789ca141a712c01d015d388e34386c889b3199c03084d89c27142428386830c9e384a1abc2d3079a0d5a710c2d306ad387e14d85bb0489135e33384d69c3b18b4700841708e1386e3b681c49c330f6c15a4e17847e11c23c7c7b30f1d208e41186109bfb0a6c2dd8dfc9c2b0b6406f47ab9a361eaa709c4bb1c2338343164db581e636d23a6c72900f320ec3a6407780f2000403b4e0f88ae12520e7c0f3039d035e06b874f90561d3a3f9c8310fe5383620b85bd08e1382e2df8e098b7a18b2703c10708c21d6e0e2875b10721da2702c29b1bc1380e2388e018b7216dc3164dff87b607226fec24b003e02d26fdc107005e37e605c80d09bef150424b4df5804a11c26f9c10301c137c620b862c9bdf0b641024d998a8a126a230c46108be36626f6c11500fd37ae00b813c9bd3104422c8db89bcf13c409f4de580b2344a3d6c8170f591cf63d9873c8edb205c3b64de38b7609e41234de18b7617da6efc015015d37762dd84709bb7193c35d4dd9817a101a6ebc059015d37562dd824a9ba705d404c4dd1805a024a6e7c6670cc614aa6e6c17703c9372e14980b09b9300b4039413b869a04ea3b0c1451b6e02e46c946ab902e1d8234fc69f0d5618b21a7c34f0d19371e12f8bca9b8b37040494dc385ae0b540144dc19a2e17326dfc21f03f936f614d80b08f1b1fbc3c64d8f8072363a6ddc235022e020a6dcc04b0982109a6dbc089006a053c0484db5810201fc19d811c833b06740cf83189b67082c6824db1806a025c6d7cd170b9520463f788109b5b0cec0904dab88d211bc2964da981f613526bac663079e35d2364c6630d91369e038873f8e7e20e43934da586060bfc0da47db8fb6118a395c82b0e5536062588504908b36044224da38e82202e41d880a9a7b198469e4da1867e34f21a2c2cb0689367e42388449b3b138c0c9812c9b37075c2014d99817204b26cbcd8d012536563a087bf90761efa6c9c12d1b23346c3994d8f812210746c6c73d0f661f1a6c5c7cd10561d0a3dcc7b90f76210a3cac8330f29362606682e08f4f211c3d34d878ac618b2693c1b105c11d563aa82e0861f1964190830e8fc7196431a8d110cd636043f1479b84460bec693877c8e471c8c3cd42e185920b826c2c6630cfa1b123eec83f0fb9360e1688395065a19441764d81908e20b23c1c81f0f0535fe3db8831906620c2178c2d105e135f633e86ba9af71e0c40f88349af30ca432c82c90c6e07d4187c66b05be06c63c9882e835b06b418781b09aef071c410c73510761daa402c81f10091d563aa810c8e4b1c9441086108eab1d543c9c83f0f2535d634486c88f3b1c943ce82fa8f0320cc3c04801908e20026b9c10d05f6349c3a9481d903e20723abc65505dd0f963da83e48e431c843ab42eb85a20e4c1754d7185a6198c344862c9adf0b4417542ef85a20bba1a1c2cb068535b640088470ef9276e42387e293b319f43634751902e1d42203c4eb02710ba616882e887d7199c07b84a509a9048e1d983eb05f6349c3da411b82460c0c08d4403880e0bfc20149d393a6276436b89da9ad705c426085069ad302f409c4d6782ea359602480988e0b1c141e486c89ac7048408f816d82da011c04c41cf866e073c0904d61901a1f0641587c09abf0c341ff4d5d808e05e404c443f882610fa6adc0490135356607b81209aaf0acc6aac73510761e2a6a9c28b0be91c7604987370e3a1f0420f4d518816156c20f4d4f8816156c01f841e9a9b16d42384d4b8b5e11c26a4c03f0816107c1018d478f8a1de63f7877886970d2c0cd81369a8b0a0469b4d43890e126268ac0371a2a024e04480929a83006469a4d3f807e087c223805100e534f6322866e9a77006469cc26f013534de04580a69a6b099c04d4d33851202c2698c01f003234be11980809a5b0cf411b47c990721f22695c5ff0b9534a617d87911a4f211c3ce4d25888e33c2691c057014d348624284989a1f0f5433e8d0e9a3f1ccc68ec8390e7d044e08983189a3720e43ad4d198eba20ec3a04d1790221fbc39d4d1584021cdc3bac82b0ee9344e24380b09a23127c2664d0f8cc614a437f86c89a1b0f3c34483568bdf198c2f7821384261612685c5470abd342618d82c903f60dac16f4d0781ee1352116c231045a0c62682c5470aed) (ReplayFast.packedGroup 6 0x2e408c4f45806a024a7a1c1bb05693d0668e87888b03160418c4f3f9a3a3ca279ec4f103653cee2d785f69e731ef46f94f378e921f6a79ac03308f2111c6d98d95083d3ab62dd8eac9e67002c0394e53888e00cc72947a184a6169c3d08f109e63351c1004f2f842a0b020d4c1a9015d394e69f855b1ca53c6e2778f1a8f4320443d04f2d807e156c2104f2980ae3ca2795c47f01493ca623c80a49be700cc20e8071096237ca05bc421096202da766c45b1d993c9e14080a89a8b11fc6a24f2582d202623c0c3210cb108a63c082289e471424283864f0cfe18b2790c4b108391a2605c8e94879f1a241e786c69e3f0f3409e4f1d84ea026a78dc5bf08e13c660c2847f015217a478bc8190e8d3c560278ef09b6b36d403f4f13830a36ca788c55b1a553c3e2d384dd0f3d34ae2d38d2a9e1b01646994235845e08d2785c4e51a990a36057828d01610bb619882ec9d7b12ec75e428d87a20a32784c4ad09ad3c1e0b28f05817a04f2781c4e50a093c0639487351c0912be26884ae816f02dc00780e705b2080a77fc79105bd3bf617f81ae9d2b0624271812c9c6f053c74a8ede8fbf069471b47d58fbe1f526b6c20b1ada1fd23f2c49f099a12dc3ee87e49df7045c7234ef99dda3bde0e38ef58eda1d12776c47d1dd93bce08d89169de30614230c46101493bbe05c80d29ddb063c0524ea78b6a3a9a775c05708f206140a28ee9814a347c0484ee78b4e17942e54ee58d66130c2854ee3809e01c2770cec101213b7e08380709b1710d46c580a49dbb0914124820f07960a72423c48b108d3b6e2bf859c9db309bc04f4ed784de027276ac27501393b4e04887510e713b4612880929d9f07b42a84ea38c963a8a412c19310493b362b58e569d973afc6914ec988fa064c0544ec781be195c070410f8f3a1d4c0874dbd892636f2762c5430a113b0e0498ec19b1a107a75fc7410e6a024a75ec5b30b6218b275dc0df01c2195c6b74eb98caa0bc275bc0b902921ff275ac6ad0bb53ace21a827b0ae617d26f7c4b1083637bc0714eb18e7a1f6a074c0e903f93abe71a862d0b6611c2756c29b04953aae2a9841e8fd71e8c3f54ea9882211c2753c2690bb13a9672e873f00dd3a4623e8e909d470ccc33740e985b2038e074801701c53a86128821f1ba238bc6e44e9f8b6a09a41224e9d849a024a2e9c5670ade108c71a850b0ba611c274dc4f30c593a662eb8e2b8d661a8471a8e2b0c593a5e0a48e6c9d2b38bc0484e9384a234fc7178dd09cf71d043a187350f7e1cac73d8dd09d23064c0524e8f8b6a39de1348e769d1b347c6914e73808a39ca745c6ad0bad3a2613a8d5a9d0f1ccc04b4e859a3e025a741c67d0d99361e2b48d86900b11a42ec476f900a1dba740c0af00c20c6273fc4a509a9397623f8e5c88c71aac23147658aa6176208cc4e30fb61d9409641138232044a73ec733012139ee01c84471c7207dc20f4e798796388273bc56b0bb139d602380e69ce7113c02f807e86af1a2c1ab4e7181f203f40144e6f9a3a0292736c0b9025939ae263850a9cd31a3c2e741eb8aaa07aa733c01d00fd189e31385709ccb099c71e4e638afe10ea729ce53083d39861988d6e9cbf099c6ad4e5d809e351272dc7f7100539660ac8d689c9b0a2405940b5891a019413d80b49b1f05646c74e13821201ba703c0b90261381601680909bfb012c260842a9b77138c4124db3809e02926d8c2591ba136760278d369b3311a41224d93891a019405a4d8f817a03820f5c1eb0edd34461408d229a0b064c3fe884f80120292426c5a7050217aa423c57f087d20fe2468065015d20ee02787331a3a34da41cc341092637f23cdc02d0f3520ce1698e12905702246c74761811a1d82414c1431c0d209e0448db08e3b00e438e4825806a364a187c637061d208e2058e4c903f12146cc4817808636ea3fec08d1b391fd632e8db28f77197468245798cba15e22bbc65d0aed1076205841c8843102c210441f8816107a1a3c2cb068d133632f84cc8cd3197c68846598cb219a2335c6590cd5133e32f84ce8d87196c3614439881a10e2099c08d026504ae046812a82630234098412f811a04ba218c40d086110de2068436886b103421a412d811a04b2054c08b01510b7616482dc85bf0b2416f42e385920b8a051c08b014502ae04580aa814b022c0524433881a10ca048c089012102560448094812f022404b47b3892638123acc7bb0eb11c6641987188e3f1ecc38f47b18f661ec23bdc7b30ef51d963d987648e931ecc3a447a390761e8a009c83b00251dce41d87728fcf1fd43f347df8fea1f7a3b3c7f50ecd07ae40f81ea8ff7207c3fe47f7907e208a3f7c83f0ff51e1641f87848f0f211c3c347e98fde213a3d7c7ef0f5d1f6640b884c8e3720ac38d47cd90561f323cfc8390f3d1c5e41c87168faf20e43f44611905218423eac8270c211f4e41286108a9b1fdc2a644638fae118a3d1c7d508c51e863ec84628f3f1f4c23142fb8f460bea3b7c7a105f51c663cf82fa83d71dbc0f540138e32004a38fc71f00251c6e38d80128e2f1c5c0094d2388f2022c6914e57808a10a26d0c6611b4136a62568da893b3198c4ec47058cc61c12221c413088510ee209843a8d8b198c36246cd8cc61b32363c6630d8d12be20a84ae8d97198c365466f8cc219ba176c2d105d9)) (q (ReplayFast.packedGroup 6 0x1bc00582009aa7104425c84f71c0517ce13d8f2e8b7316ec6a945298bea17cc1ea85b90a521b22814c5530849356e1378d5a8853115c2b58428a04f16d412243578902353209ac13506ad3cc6798841e9f0b111c7c2502588fa0292811c4830935408622c8d20a03b094404b4ef9831e3be27f2c4831fc917e614087fc8be717e423485f2836340740d88780a03f19dc34c42ed8c820b8206ec65701ba0bb27acc5cf1a2e0252086c0ef02191e9e3d387908f730c8c31b86f31eb11a5e31e82e087d30c9431883610cee0fa43dc8696a03b18dc16f501b865a40663288d6ea02f1c2419c8d3ca02b1bd43c0501383b20b1a737c3d30d9538167378e048bd711fc2f54f6780723d9c6c68f2ca0233d44049500f8a16154c2588420a01b063c6214f01805a013c7808072a017154c65f5007a00e04b2804c4791d651eb63d68738a00f117c052500584f60b12801c14d02a63072800d001028a05245fa500197da053c60e46af8d5e176a7ffcfff177e06245f04fff8326061463d4ffd8d72176a769ced301a13fee209841501ed21a643480289b6b1bf469e40fd87a201fc04080fd1b6a045c10783189ff30ad46aa80969fef000c0964fa3808604723f8c7490fe11ff60c987fd1a323e8a7fac397080502a60548f4105690ace159832305693fce1278e189fe300dc7684f7389d63dca7f7c6b70c593fb627284831fd904ee275816b02753dd610f8251056d058e0b18f749fdb14dc2974feb9cba0a047f44829829606141ed810710513ece23e8fb29fd33d041594fe784d60272414c829038a3bd46d94fe58a7a125a7f1c33105d117ee2dd85fa8bd717ac69b4fe186aa04fa7efc05f010136661338d989eab3d5403845eb8e8e20642f5474d8902114c02f843e80eb01d43a680d09fbb090c011813c9fb7010404d4dcd87ea37327ecc1691c813f5e19782e89fab02ec08880e487770b2c1dd87a48af3082c2a385789beb0d34123435189ea0d446fa44c988f21322759c0571a3a1f247598d369b330a2404d8015003236640584fd384ee02727e8c26b01353f3e01c841c9caf116c72b4e5b889610923c3c5470b56396c3dd44c98f92347402b8f85014a13243c3443580a210d27e6c537092d3f2e12c80929cab050472a4fc98a7612527e3cd91012119a607886689f8b192c1998d6e9ebb05a47ae4fad892a12047d64fc3839a20846db4fc1809210aa4e3c051088e01c24d3c49f096d26564d38995019603244e34995932a261a4c2c2db1309265e0fb8c56932b265406789969f7f051478a4fbd80ca123421e4e638916398a171c2e30f2620bc7b64fbb866e100207bc0f709ad37d66fa813c9f7311e47c249a7930e269406689a69f6f014438b4fb581721ff27d9c1931b653ec60aa80909f5f096c04b4c9582ea02725c3c17b01c5270629483d50d9526f60be809e9377013c7aa80728d5702e401a86ab026126e664a8b86936b05dc1d449b3936627044dc835b137926ce4d989bb06ce26d24d9c36106de26ca7d6cce119da111c5aa4fab81e21f8a7d0c0f3036939d601c80929b4f013c6d38d3685330b4416b8e74852f0a5c14c83189dc31ac42864c9584b23252682cd1b1a3a11f46824d47883e351c1024c118ac638d25eecbdd182202e461d4aeb809e015c5754cbf80723b820f6c2d503da38d2355c6ab0e72025a646c26104be323264acc9f197e096c64a4c9f84aa094464f4b879f422e1c1278b7c8d531aa4329850c9f53013c0514fa787a20f346ea4fa5854608240914fa380ae11e40554fa184b2094c12b8b768f0318dc3c048438e46210a7cfc7a710793e7601c8d9708393e6e33286630be13e5e027807299cf11bc04f80190491333e033843e97bb2f7461d471d88161c725eecc11199e339c7cb8bdc9f3302e47cbc14b1d913e5615a8f411a453b267648f939a321ff27c8c485092939be0278e6f0e65213e12c85ff0b991e1e0c0852c8efb213c096428584460a143c3877c9f1f015c21a4789856a1e2c3c487351a3a024c00080a29e330a0478c4f8d88de04d4125435586a60d5436340fd81fa03cc03f4f8b890e125a7c4c6bf0a4109c60be827101393e1e39e881a9b83370404b4f8580ae10ca7c1c26f1f0316d41244f7f805a013c6ce80a51b9201c41df80ed054208243cd4f7d8e761d1c049800101493dee09e802304913de602884329e2b00e404840d3820e050c05c80d30e96347468d8f149eef08546e44f75817a3dce1a6813c8e0b1b2c36282ff0c2a19ba340c67d0a4a1c1233fc67f0d0211c20cfc19f01653dc622a805f108d3dbe2a0849a9edb18dc33543458cf20d1279bc065091a02c2310c6130c42131a6a8c5af0bb51f2e33e86c88f0b022c0c984e31e6e02923bfc7370e6a1f046a887cb083d098e11182630f0a1dfa7b5c4e5091e11c27b4c0371ecf097c0494229845221027b2c3d50d993d8e72d85769ec3141c28684dd0d1e1e7c40485cc9b5711a46d5852b07aa1b1a3e5c0510e521f2c0388073086a0c9c6b64f1f9e3e35a23f7c2230fde157a7afc15f1ebb13ac28347ef8fde1dfa7adc46f0a0d3d6632c8d7f07cd3d5e0238179013d3b7e0178ede9eab39bc3934f538cc2166a7a8c71b0e6d3d3e35685430a123d3623785d69e970fec163477b8ef6204a7a4c0511c6f00b471b4f47805a172c68b80928233) (q (ReplayFast.packedGroup 6 0x2e1a769c0f30631386612b8e188203044405d81009d9f06246ff4e6d82f6141a40bc5a70ec9160622a88170b0210fa05ac2b5030202d26ffc1471bfd110e24684429c070b6c1bb4deb828639b23d8c7b110251d8e08386890ec61d7c3bc872b1c051e8620587a083930f8c29981c88ef705a4275850a840300fc2ad8f110ef60802673c151039909ae04684e308c61a220b3c26b069a059c6738deb013d27b604689ec9d030f340d745cb8ab6094c2e54e2590163c426c6c3e3056d2a6e2758f06952f0f7c0e441a980c206a2548c46f0bb50a36031828c88871994333806508852a0604b8d8d083929fe139906494db2fd40aa8c6294d709cc7fe49f988ee3de24f6c4e30f3d1eb62718189025d0eae16882d307550df616b82d30279035e06b8a33090e3dbc17b824d0072024c39d837d04da1ebc3d6437d94aa0bdc4fc82f704da27b40a9837c93f309a453549ed84d22a5a3d6ca7f05ee093401c80930e761de454d89ed0f5a37644fc437d85ee093401c80930e761ebc16582c90b6a09a454b837d0d1e29b42eb42f781ae0bdc51947ad80721eb253ac4eb02c506660af81991c4a101a17bc2f714ab121c7b742f78072295476990310aa60bdc53a80910e761ebc53f4a7594ea154c17b8153150129fe53f8a8094ab3b3c83285530d722a7417b8ef10072298c52a81451d0202440c4873715221f0429b84e51b0336042104ef18aa60bdc35c803909d60d2c25884210f8e1cf45318db702c628fa4f6cdd913d93a6e27a8e9a9da73b3c54e4a7fa082298a536c553152e29b453f4e79849239e412247ad84aa41043d680929d9f035c7678a329d030b3c1658039028a3f1c095419d833a3a02768c6651ea53b3e2da8289048a3a7600f8d129c8b1c5c3934dd9890e36fe22e84989b531afc4ab4d2f8d7e25e264fc4871e19323601f8f3082b305646ec4ac786463e923c2c47d0f092aa60a18ef08f730abc3dc43e98dd20fa2412c4e310491aae0a486aa909b17fc4264aa788ba34ba54dc0311b7d2a2623c8f8483630c840d84a73807a3ec2069c02f01a5296612c8c8c8a9b096464f440f881e1532187c2c9061d27c622e8d3093cf010c7ea497f88f23e3a4bec4831f911dc61908f6c868b0ef41a247659c8a107a38dc39520351a5602484268c1f16f4767460b8cce36a21bcc4690bb5035e06b835784da16d47fe42f780723b42179c97d12d61ba44bf422987ea0b1a06bcaa901ae00e4205808b059e0b3438d822905e609340498aa70e66104c38b804f13ce13ac1ab42f3845216d43b88aa90072102c04582cf059a3a74049873b0e661de438b804f0eca27c2114c06b0e3616d43b88aa901ae170401c8ac7049a024c39d87790f5e08a482e824d14b22a6c5448a7302be413c2a982cb0592175c7a7837884530bcc30782f70c160b2c16682c902a641041be837714fe0f7c0fe82290d292b1e38d85b50ee22aa401c8e9d01261cec3bc905d1d3a2a243b2c765209d0de63478ac707ba0de274ec25504b629fa6c8c47f1b392b2e222849c8e372aa406b80390816022c16782cd00ae11e438b871b1ea21ccc3a1814102aa024c0528a4b04b606046ec8a548ee309a43b84ac588a241a2553c0390816022c16782cd14022a24027825b20211dc6554877101ae16d42ec855314da29545448a7b89d6416a536c03904b6417c04947718072102c04582cf059a015c38b87331d3a2aa401c840b01160b3c16680570e2e1ef43b8837b0b6a00e416682c90bb2154c20f844720aa27c21bdc23308ba021424c82c1058e127404381df88d20f147dd870b0bb5035e06b814d155104c6241853d0935035e78a87331a0a035c7858aca81af0b3c1658f150e66346c09884dd02560604682873b0f5e022c2058f51009e015c53682c9154e2804562853901ae292c08a817103be14241eb868f06f5035e16782cb1e2a1ccc68d813109ba04ac0c0873b0f5e0b2406b8ed30962040c282868f06f60f5c0f14a6d859e0b2c5368a7b030a3c546c8812a94f7102c0458a7b202629ca53dc48108263c543998d0514f529b60a2814d14d93c2e24484131e1541b62a985dca0d713ac0af850881af00e416782c901ae3c52834c4810931419e1f182b494f73c2c53d429d878a0a72832c5b520c71ae42ee50618bfe17a2768ced104a2417e39d8779209d417624084530931416e2098356a0b30fd40f05057888a3482820c2552081415612d8202a0a7010c03f4f398e4e3ce2809c0571ea30b3c16680391ea23c52043c45d010e08cc809849c87df066c1f781e0a0a314e4283504f859a0b2401b820281af035c39b4e559f9e395478a504d881620aa825c049013d412608380d0a08f05946ec50458a7e12526dfc2cd059236fa820c2cb0592054c82050438e0e3682820c3db06ed3b4e16782c9006a3b4a788c2531e210d2e275816b0a1505760ae834a869309941a48287048520ce2418537106537b60218deca07f19bc30b8647207b16142ce503b867e19ba22dc04508b634ba81cc481087940de1408ec8a06b09bc7ed4f2b809e3caa819c4f908e140c62da85d8a05f013c776502d9a2602cc16082c300c20f1c116483d89be1c9441e86989be310546f8502b82d213ac2438099013a005c00d8e179c2e04f2344c1430d113bbe08381431ddd4026240844b09313cbe80487269c07) (ReplayFast.packedGroup 6 0x28fe69e866f0c92142a175c2c1058a0f1c0d784eb1c2d073e0e782151b5a385410241cf85820b140e780df1d8e0cb417545e788a20ee624090448703170c4b8412f807204bc04987370e563e74258871d0aa6208c06d8381090e0a2468980b3003a0054026806300c23724038821502063b4416283c718a638dc1dc80e518010ee61689010870300e409780930e661f2438e85531046036c14f808908160e041dc8fa5009e3c047a882150bce16742b9897f053e2a34655879b0cda32ca3bfc28b1ba9179e01c8451151a32ac3cd877e877300e404987331a3a05040a98145029e0ee41328bc51506179c5fd43b9829e054c1dc828517f50ee60a28153028200e404987331a3a0ee45e28a830bcf308402784eb15363bb44198c9c877300e404987331a3a2ea48428f3903723caa1c0c0db053e00e45318a67176a41e462c877f0cda3142121c483077104be8578261049a208c06d812f090e0a2468980b3003a005400f804d00c2090c71b83cd05a60b041618231045a0484541838114890ee629b8451092904be8578261049a208c06d829f007204bc5e5804f1c6e2fec51f8a43050a024484a877f180a19b45ff4285948a29040a0814517d20d3409d84eb027a008c05f80c1069209240d985bd0a6e3c8a097d0af04c20934411829f00723e9402785e7025e3284242866d0b7638f464c8023003211e43bf8eb301221c9c3de8df2825f0a7c85785e7009e093441180391e723c0404887330e6e1dfc68e8d1b0e563bb4771810b025e0a1485a8163051613c465b4285985619b4612412f9e26061422f812f1f5208241dc82849e7305040a28a75009e30ac242866d0b7638f46128023003211e47598f388bcf098441185e72172326a2f3c5a7009e208c01c808908163d440488cbf0b8a179a85cc145216f29d46134ba9828a29d45d445e78e7620643cd847f0bcd37861458de087030e041c280dea16b058c2378df4a167071c4108090a163036c4118b20a15f208c06d8c52a15b1b440d84eab8f7e3aaa855c69307be0dfa854c2d305aa092a853c1411b8142963478a80a1131a4c84450a396a6111c67550a18bfa34ba7c7c55b1f1d036e52a80da9a4b34945ac509f84ca38f22cfc5710b3d427600f801900fd036e06d909b888a425a231c08909c6118c75b444180be110284ac79b01213dfe2a085089eab013c7aa4dc78e521d047bf40db8072371c06d824d04be021c2e683f505860b1c13d82151662013c6e487290e4e1efc68e841f1a461714655845112dd1736130825f1935036e6e380db1e42425414f85cca133117484bc5410939425641190930bc20a7c5988dd10efe19b4655509388ba3482790c82319693b6e2288eda8b9b15047b7849d08e6119c240845d15021a3c84980390112102c2fe85a70b9a370440681410f823c847b0509396ae3744677877f80721dfa848c4e50991423e2fe85a72115371e6e380db007242345f38bcb0ab6205c5f2508d890a3dba845c69302aa3702844c5fd1e61421e2a08f6f02e2394240bc5fd102d1dfe23c877ea10b37447178ee2a0f31e6c6e84ec38aa63b0a389c6610cc61c4a0f1c1e3049a0b1c161821504f641e23cdc47f009e1ccc39b8d1d0e56029469b879b00e1420e84181e4a0f3013c7808dc902821c9c0f08d1d20f1078e01c8dd1009e1ccc39b8d1d0e5601c40398103042a078a841c0f303c1036e06d908188ba41ea06dc0db20fa111483d507f84be2cc283ec823166141ee2a2849ca0ef117424e4fdf88aa3f7a802c54f0c9a168a2a7c5a30b42153c2b841e383c60b140c0827b1f511e6e07683bf05061e6a7d2c823179519b6245857f0b71036e1fd8545093a111471d847308ce036c336881f8e6a1efc72a466d809e1ca43a08dc91b3a085480240db8a8a12741fd80db049a097c13082c70b2e3e945e240db9c76120c233881f0a8a1274222806b00722a0406d8141012e1cdc3e0907681b71a741fd81e103ca141c7b280f30e2619b42cb811f058a0b1c06d83d1047204f47d050798302028a83bcd4f179541d6232849aa0e714fc7c84de5828a06240e44a818072141428484b102822a022f3c65b0cba179a6ebc4eb02d6142207ec0591bca03f46eb4f038a6e3c0a074c00b01d141c60a48fd51d0d41be12882591961419e1288cb09dc305ec7704e3982e214326c9c4471c71031e063807093db11d44f647df8fbe364a82fc3e30399072e29983e3039516b6301906689c316b4270879ea0ab13ac09f504f828a3a52820c1bd0569406e3268570908b21143614d579aae3f2a809c1770a19404619683189fab11ec4f64fc98f7a353a7e3cd4f166108d611a81130109378e6868de29f771c044ec4fb1875a08e41d34fa58d621c527c2c3c507fd3526019810705b605447c28d489bf3051c08382db1bf13e3e20f8d610b9d3e1600780d08eb706243ad86889e67169c23b879e8f47169c23b87a2991b00cc6a7855b04a6087c3e38c8d0e623cca41cc18110713db64b289791ea70f243654f4f8312138c2904d598c16039c07083311ab1269e1f186bf0df11f5624f87d5134d3cc62d385cc818f031c38b4f0582c23c126f9c1411be517ee24986630cca0a6c2fd4f0d8b4e17fc3b24119811a0462785c55b19251d9601f855b04a61d92783c17d19350446021811101760382778c11705ca)))) (q (q (ReplayFast.packedGroup 6 0x117456284991a4212740428469018a093476181ee823b0c4c180811c83df175c82185a2818b0b0440283790ac6410c10985a0814706e401c81f30e2207c40dc80a3018a3a9c2a98cbf175205544b185b8818b093409780390816022414f804f105638dc0aa87570aa6107c3e387311f2e3b8c08480c50e3e07bc10382628eaf29fc4028f6f14d91c460dc803903e606e4051871117521d5a388c039014606e47538553083e1f1c3988cbf0f7e07c406b8f9717521c4412d815314862fc46e3908d08fe3062388c2150e2107c60dc80a3007207cc0f88ba91d4e154c65f8155128e258e4f887108b7316e40aa8b22905700e4205882a928f053c0aa8bb88eaf2c1412d8b0283e32ea45d0825b173d06e6051812f037208cc59581f108ba00e404987330e6e1f243e0841f0aa616742b9897f0be72b1467641f184660934163845d010a0cdc1eb849d0a62040c0978419128e07c42f9814f1f8517ce22e896f04660b0416383c5010a0cdc043849d0a7e14dc6908a4519121b2c4b886d312e507c660181f703ea25b43ab896283c70d347ee41b9825e2d5405181b91656013c0978a411c6e31f20dcc0a3025e0a7c59581e316aa00e42058089210a374402787330e6e3e7439587c100e6107c193863f0372305a0f1c12f16aa0934097803908160a7c5208f6f0a8211cc0f185f307ea107c20e8cd702aa27f20dcc0c703e206e2415ccbf105627f604887370e561ccc31f8089009e3c0477180c703ee27f2520c12f182d27f608481b893f7060409d49f58f7e27ce065841c936b13ac0bb834d136a04f435286b7004603047048248932f017c2298dec824f392c73c40a3814600e47618ea7024d1fbe241853721210efe6d0901703c90d2613485da85ef13940b89050857f14dc81141f381261cdc3e081f2843311bc2854127824e045e021823308ba2a9c7ef808500ba045c0efc49d150614fc690903f1c6506e6103854b0fdd049e0518b2b024e04bc7ce81b9007242147ce8dd10e6634743e487370f821cac7cb841f0c7e154c02780c3081602240ef8f510432041477687e51f7208b667b824319d908661938215009e315c53e8c51043234dc05280ed077e35ca0efcf9d096237443998d1d00724214081804f0282038c63e8eed02a633dc66b853709ca08b20dcc4b1210d049e0978b548147049c0518359049a0dec05181270372054c61541b9824e0934051825b179616d475385db0ac615a40dc89f513e62c8484386a11c6106e601c81271d4e154c20f87bd1a3a1efc2da824d05ee028c12d89971482299c5328a69204e371c71a802708e611c2093c0a304b62c3a051ca6f0692049c0db824d014608cc22e82c1058e021424c81df0939028e5378349024e30ac5eb824d028a00e42da8ea70bb6154c2b18569083e1ef43e38d1d0e62028c4fd89fd162638d435090471be206046a68f2909022d02051c1411dc6028c08181b904f60afc813871b0046006406f4a6f86922fa24ddc47d1ea90d261a48ba9025e2d540978127165629d46228145197e3c040fb8cb08cdb14dc7134127849a049c33689bb14e229bc119845d05820b1c1e285cc93770934043466d824e04bc01c89bb042a2c9c5918bb90cda3192593cbe91d4e27c62ca90969377049c388c24d17d22b1438849978072421c7b784b108e617cc20e4711858209ec01c8ea70e22154c20f87bd1a3a2f5c4cb84791b3a2d0a4cbcb411b22334a093c1270693010c126823308ba27c45538fdf058e0fc41a4466d97f63e5a0f9c41f0aa63a9a093cba9180a04bc093814102de19b2093cc05049a04bc0938997042a3c045938a7503e5265e126812f045219b65938f01132e32fa093cc05025e00e40448a75049a07cc593812718ad07ce1fa85411ede0b0c0f08dcd09060a1c7d04127983e049c23c847f18ea19b46434127809e102c0f9841f0f7a1f1c68e8731014a3e5c09381ef0e3d07ce0fb81f31375314623c847f18ea3b6c6434c2ba0163a9a602c12f17522f8a5fdc7291d563a9a0b1c4f102c52fa60978cd68be71ef43e38d1d0e623e5c2f98d9c975316d45354b2b825e2f8a15fc04f1f5201cc13d8215057d2c3e0978cb094c711fc27181931f1126ee02789bb00e6049c72245cd8086020477d808487ef0cfc08e43cd879217da1c0c3cd036504be097845d07ee04bc11985c108320e021fbc3f70b99171e0b5813d071e0d2a1fbc12f0b8e170420c845d04660e0624e808514c60e021a4c05d04662a0c1328e3d06920b1c7198e4707ee186c3374a838cca19842d043818e3a0e044b74a63a08640122e3c12f083209342e0845d04660b1c1f883f7148a25bc2e38970948b34f4802471185160b022dcc14f02a62c12175c16b1ee50a1669185e512fd08b6540839f0a0d073e29f8710825f298c142812f01b600e45228a831a9e1f1c39e80970282054c0a78487051202cc689801d002a007c01080611a9e1f143bc855b1c760bac24c822d0b1e205c2dc81cf161908b650d8a1d045a336a541c12f166108b61328349045a0b02522c487049a097c4fa89f3051240b2142ca63148a04bc01c8285012e1cdc3e08fc6850b04bc06d815310462cac132828494c704bc8584a45825e41fa142cb21028a053c1428a75161d028e0278ee30372028a520c27b176a3674145847f18b10bae24d853705d5) (q (ReplayFast.packedGroup 6 0x153c302849d010a26b42a28fa28c0b18a4184845d04663f7c81e43bd8efe2a7a1beca9f06fa1164804830905fa08cc0ef437d9516282422b909714da29dc54f8d7b1bae115c1be830b060e389c0d983bd14750df60a08a53028a0df46dc8a3c877b115c29884951bae0c24185848105a60c1c71381b30c4a3e4436686290b0a28b452e898b1322263c4c983bd0cf21b7c3024a3b806e28ec52ec4571b7229fa51dd0b3145b28ec0c78189165628b251dca3b030a2cac52e4e2788ae36426ebc4571a85365e68f8c869af7397c512483b90763742683c0db144926a601689a9012526b630d82fd0cdd26ae140847f1c4d26a67178d9293433acc399434386861a624cdc0391b2e108210cc2191ff91fce1e486c88e970f24381840488c734743a5431588fa118a146c315051914d63f98534824301ac09043299af6089e1948209044d145668385148047008c125470f878e06ba28fc6610cc61c3a0f8c1d9024104de0f881368a2b266c28a89a90a3e26b228ac5170a2a26aa4cdc99d1336144c4d0472786521f8a1a1cf9f0685132626487268883375c2204f838a02125a29dc53b1c1d26ee0c789ba9f03347c7764ebf80723afc77641b989ca06e27b9c4eb10393b060198ec11ba13d060c7843c9e7f18cc32c4f3d8d0a1b1279cc44b1695352e2498d4a9e67115c69044d9907e13640574f2f9ffe30748068bb0848f35d41ea81ad0366388c07c813c840b16d412341ff806201ba002c205000a07fa345c68b1cf13cae0238d34909700fc7c7481d8826120423846058bc61b0c302881d10953c9e1378f569e4705b46404eb7a08e2a6c0b2806707013abe0a28d050e663efa2e9c4670ba5346675b8d191f653a0e011813e895312a4253813c9ce735d46ea4d7f865e40624e1c3d31d050dce619818918c50da61b983691385271631b8d270f01113e1f38d7f0f010d761ae837106d62712220c05f089e0114739808107d6162422045678822159c7574f1f808a113c02f808294d30d9c5344f09890a126a4f6c40d13d90fa61d883e8909b11fc4264f01817a3c7a529c14f14a50d0e1de83428eaf00e43ab410180b6040207dc0fb1e11029e23c80a69067139441947878aae1e1a6f7c03f1bdd174e20885d280eb00bc03a4efb88de3c8a771c68508e13b1e4e08e6f01653b163998f149b1f1d0439a8ff09ad7208478a41d189d6012c26090471ad607446c74ec388a212722c0c05f0b013ace2068f329d5700c410f8072948b158c5224e6d892639b269fcd3f088e3cba427c5a7109d3a7e23485d69d2b017402d808507ee38ca73fc4571f2139b66de85bb0536007c0108471016604d46ea4e6988a23e4270dc4571b7110f623f8f26880f386c3a240bf888a14c424b406780ce02fc21e80ff080d399e21d8ccf1cfd066624381989cab005c73341db822a05bc0ed4e4784b2097c6494e459d46037a718c037012535ce264873293bb0e1412449d5819a303a1e5c3cb0491274e670825f19490bce17989d513a627746b949d58db21b8436989d493bb1bcc36e86e913b918ae185862b09a9389e7f48d369c2f18046974e15888a04ba704c4eb02ca141a6f9c6ad1d8937b67e0904b0baa142a063c02f018d26f613b89bc9bcf011c76c4dd78912017c21f85890101372629b8e6c85ef130417b4dc788b236423cdc7331a3a39743cd4da182fa3f9a6c8c4831f991c3619c86470e1a19ba07ac0f504aa094464b40f59976096c64740f381e603d40574d738da225a26a8c4871c75352605883d1015d0d0e33c834299a71ab46a84ca182d2392264ec4870935321e027902498cb19243374c5187920f0c346477f8efe2b52615c065091a10fa60fc75d0259304635c901282e705cc7e94c0582be299a601c5af1ed52fee2b585d697e33d041584be984da0b5616a82d31f012e861ed886091370f6c44d4b419e823862596c2d505a63e0a14cc4c105312cae16982d720a9201601d88048eff0b54169877e964f041c48c4b23961e2a7a1d5c17b07550df6183830b05a60b5c09b8f3d06f92c8679f873294e329c45084b0f85aa0b4c1348f8094a705040a48a6714a529fe0838a4c87571ae41d54a7d82d2299a14cc179053129c60c08de694df05ac5334a6d85fa0c2c0904a698c7a407a533c4eb06f92996070833101cd29162b48eae802305140084a43828a2c62520c5531cd21412008cd1b1faa004474a49fd84c242220f1c26503c522762b48c10901f00dc59647d984ea227237cc69321121be43ec880e93e309ec2ca82c08ba3054416d825d0d2617424b9c5b51d5125c62b584248f6306246dd440f888e3d220f4c1e9081d174685587b10ba1088e19482228f87353c3e187510ab609746a441e389d605ac0f1496f8ca20bc24b6c0371f5d258e2818378913b11a475a4899913207e444e49478c461aea415c03b02a20b6c068480585b6080a3e3c75716d200ec5bc4757806e00d45fe41a9892206a2398c2891d3d1c7e23d826a8e233f8c04246a581e63aea103c2071ca2188c30a84c68c3f0fec2a181e48c2703cc0d745b98d72375a2d1c6b11bad16862d388268b3f1a947f744538cc21994309861f0b3d098e1328244840f119c7288ddb0a1107ce0278ede83e33cf409e41ef873603920dcc7ef0a6e1ccc3de8e54818b017c2299038814700e40dc80a30466) (ReplayFast.packedGroup 6 0x3124235813e9743104467280211742119463c8499088a37aa142cd1d0f920a12718c4650931369e02b8ebe9a6b00b46d34ba19aae100c6658cdb1742316a108c2110b0934a643685e310e931e65ca8bf997f209bc00d809a97f334d45fc8d570036026c04c8ff510c1316e6ab8c8097f338c46ac8d57082634d46658c5b19b60f6c5fc82571911316e00d8fd097f3332c1ed8c7919122ca462d8bf90066111c2ad8d2897f33c8c5fc4e3188ca36fa69ac01b1a6938be00d809b072e026270ec85d06b6217a708c5d90bb6392c6c34e01882633c24e2c46d04e627126f5cd33014530f623584110c2a30f26edc2811d9535662088ce49aaf11947b749ab801e002c68d8d1d135525b60aa896c9a4f139420884bf097228f24a3c619128d04fe0128139071a04fa685c34d04da3dea61ec6230d4239aa4d5c185200d15162a28c9c906f336c12a8cca8eab03940f78fc48047008c09e40018bfe09644d582810002355a1e8cf811b6d0cee19d83d08dfb19f432286fd0d750f1e1e383c501650ed607683b50f390dd618f80c90c7a0dd43aa423585be08d468545218fd614823acc11319791d4e1ce8d7e83f707ec0d842e3820e0b8a304c4e50a11133619586db01de04343a9875913b620dc26686090cb130ee8008b88986b0ce433743bb81da0eea616c6370192349c3b84b21806e096c0494a3d9e363842510c4bb09863872022c045084d17e605c85f884c70a2c1314847948a352a0a4c46b02910f4610783d08e2b00e47e542198d720862333c8471cc600546ac42199ffa28f410c45438a861c522a7c4b10a9d15be22c849c801b34742d3879f001a35122b3c4dd1efd052652285d680e7053c0a48c1d0a8241dc0a48b19029e052460e807314aa2ec2039c14f029230740aa8141184e01cc3338567186615040278c45188e27a423f87331a3a35140528c2f030241622b3c5b518662fa413686b920c63dfc2b7846709ce296c2b34667829e05248468c1c80e705040aa8149006a053c60e8c270a82013c3338b21186230b4128821f144230f461a8c3b13d21cdc3958073188311147c84c358b7630d2510ca2106ae30ea61ac26d1ff92c860a4814f183a309c2a0804f185e3a4c7f88c3f0e6639a468e8d45188d199e2a086671bb60fd40f081811d8602845908c3b036a3102590c0db13d22c8461a46678b6a29ac089443b8cce199421d4ddb9862036c66b44e99f96347c6a2443f89ce13a47278425097e119c2378e350afa154400f843e9b2b38d425c8e011d5135ee18182ff0365354e06782e083df07bc0704a4589ce119c52249dd93ba027a6a3c3c3078a3752694c2db043e351a683c46d004e0f0c55fc3c50495271635185da8d6b0b6400246a78642271234dc69b0d4e37c2351c6a30d6a37c239fc21f00621cfa220c67f1bb5088e10482a504450dce1ee824f0569044e2208ccd0226335c1b98b8501b6318c55f8cd51a0e2f5c64d825f1d7e013c02b8b4320ba3342683c11319ae11046668373170a307e0978b2b888a350a55fc441199a0dcc5c2811319ae04bc38fc4451b210dce1b982bf19a90dce0898cd70882333464d855b1e56303401e840b1c9205a40ba8c3306e6318c2718deb0ebe1f0420f84451a4233641bdc5a70e3d044e1bd8b851e3a0064089437b86f626b45eb437b86f611142208ccd155b0284051437b9a860dec8348cd086f7110466680a3088e0dec5a14441957e2d0c22c9097088127be29f849c88832afc5a184591cae01142138441155a36e44f74abf957e375c5eb4abf957e3ccc66c4abf957e397c5c24abf99363a3c66b85a7157e097c4f485530e663d1c68e85fd19b6115c83d8c63205e25f466a4b23896240a255fce571686013c23f84571936097c71887331a3a029484b8c63031e364466a480984b234ac40488131a3a1cf46a280011f950dee134837a9557059427590471e0206ca22ac45d00fd020e02f845501051106022844094ff094c10f8a2094fb049c2ed416182c2379a381c7030d8d29c67c98fb294db3ecc0c984e30172297660f8740927315a449c85da94a709446294a3d88de3b9475e4a3b88fa0a0435f85ec8b0735240d7406980d2160c21f473f809e3e5c39f8d44945b15fc7334a218bfe3faa501c5af14d527be81082331d2a116a4f4c25f1ba1278e25f8d5293bf350473249ad8e620a2474e49398d4618b249bc93312720abc49b499385920ed4694836e931f0f0c385838708010f461e88ed286df18f41b782de8cd7192481d43958e020e541ff464b8c960ccc17746338c6619aa3edc3950e120ffa11ac7fb0f2d08be79e8d850bb5044e2da8275013a176c0b48126810305f47e9407f80fe017402d823480ff01fc040822f02251dfe1be8ab1026f04dc5918ace8a9f154c4cd41b5888e028a09bc3bd158a04dc2a78a08826f0ef45048a9f026e0c2c1de877f05fa358c0da8f2b04e229345458a770f862aaa0dac307061604c453e81750a8206d40ee477f953e366409bca9f026e04bc51241378efe0ef422287db131e153c5018d4313de00e4183830b05a60b5c4f18eeb00ae27a409b81411e2a1ccc68e8eed14e23ca24c7c9df088e28824c5cdb31b2a3cb23edc44520d11dfe6838a9e8c0b169c23f87da8a9f111c55f43bd953e2c3c1be86290c3615c454f83bd0bc20bf4185845d0466))) (q (ReplayFast.packedGroup 6 0x3f4373846b0d1a0f2420281b703b2074c0e3890d116e21dc43f888b01da0dd216ac46d0bb60bd409f80fd0822006c2328025060a0bf419b832d1be203d41cb827707e60d440fac0df1876228207ac0fd0dce006c0128d9b01be30f204dc13f01fa104400d80f506aa07d418282fd0d46026c41b41f585ea1c6c17c807b027e10442ae889f116e0a840fa88a9150a2a1c16a435581ea01ec17c83550abb0aac42c435585ea0ce4330871b05f201ec09f8411113e22dc15081f511522a1416ac6a31f0903d617a813f08da009c1cc82d5067203d216ac13f05ea0e6450d807b042a1754768846d082e1194209859b06aa161479d82d51f090d5603d82150baa3b4417a8399027e11b420b846507920b541ff42f586aa2182115c1291861089611582f5044907de44c81f503ee22d217cc13f05f10d5609f835505f114961cd859111bd0d5603d82af10dd0c86374887085f3104466042ed953227fc10f8a8480f70d5403d866108da105c2328d3d05ab0bf4715407b85aa0d5419085c101fa11b420b841305f219a42f783d30bb2166c2cc87cb04721d4c287807b064a1bd437988f31a1e149444588ed01e21f8c0eac4ff11c901ee47e890b120a231c45c86f70a8e0c6c1ad864111ea15743ff872305da01ec27f88e680f7030c0668d5310f2220403d81d5023519a607e82d5154a226a17cc2d5154a03f444d83550baa15a42368417004e10546b8824885ab0d5455280fd08da105444682f914c21dc4331867d0bb20b546c34633885e33722e3c32b0c650be6552888d06aa03f446b82f9110e171a17ccaa506aa22343a988b10baa234c32088d70642170407e8417082617bc1e988d513b21f2c2a385e10aba1fe4400857705ea0be433488d9110f0cf469e46698a1e1bc44688525119e1f8c27f88cc86ab0d5407e8aa5163e0e6a1aacaa501fa19a44464321954a0c8444680fd08da42a4443835511221bcc449488781fa19a644a86ed11210d56330846d082e1194715432188da105c23290a9064219842c98e9886432874236802704962a9407e8417082a19a446c87711a1a35d46b883550a1e2c3c46b8d7f0c9e1bc445888cd11a20c846878525110e3eac46747718b8e235a334caa5114e03f444d8a1d08da009c125813f01fa105c20a8d0d1aea35c41aa850f161e35fc32788ab116e242c47286f511e61dc46878525105a222c47689db0cd122ae23584110de61bdc15388b911ea32ec6478d0f15720b6c72c8c06914f28742368027049603f423288a716fe22b46868355115217d4379858d11552dfe37088a896530f544ec4b1f88da164c2eb4ab987ba0f7c62e4aa5827e11b40138857066a03d4552826d15712c3e23684650bea16242eb4ab988da176a552c857066a04fc23680271a0e2a4e1ff8a69870e0e641244a6188da164c2ec4a5f88da009c07acf8501ea0ffa50fc26d07fd2876236802704da091207ac3c30495026e04d80f494370c046af49c58a4a134a48ac663122319f46f8436f86360dba3cac0cd17f903d607a8b8316fe093c5bc413f81fa04fc3ca8be913891e5623682730bb6198433187950b8e243c48586dd11ad1e561c38794906f11b420a85d9106e19f46c348b388da11ac19c8c5108010e6e1cd890d12161ba446b48a58042119415d80b08dcf1b9c47a88f70dca23ca450c88310fe1b9444046e78dce243437889108dcf1bac373890a9137171c48786dd1215210645986e3117904fe07e8841161e04fa420c01b1e3a10443308663143e2a1c552825b04d220de452889f0db222823cac46d004e09a412445c78b8e1b843798912827f09a409f47318e621b8437689148e63243c36b890c8b8f237436c88d887370e6c46d86e511b10e6e37986ed12210e4637988f483df03f40e3c8710dca21ca09fc46d004e105470840fd88da10440138415027e07bc07e8ab91576384467440fd83de33fc63c80391c0203f409f8d5708da105c20a85d90aa60e441cd87370f82107c2238b29143a286c49c81c6873731e41c88ccb08da04fc2ed80391fe2024c5498a950d4620da1c8c39118f203f42098d431a4a028a1c8cc79004e111439880a2871b11e402b818f1dd107be63c841119ca03f42098d251e4103f62098cf100360084553846d027e009c12482d3199631e46ab8411003632046728add038e00e41a68c49028a3bac5f380fd10b2214c2228259072232fc8368cfe838f20dc665813f1aae336c201889a827f2fe45ca8ba108d600940e3813f0962171a09fcd59049a39d439b87c11f9e11140f781c7027e2e846ab801b14de2b7407e41ef9ab2104c6928ba1038e07bc50d8a1d049a35647ce84b1082e10542cf834a83df2e847008c5b049a356473a87370e5600e400d8025088e103c4e38f9d020612c40f78c1a838f071c700813f1ab209346ab801b071a3e7443184b10736117458f439b838e380462d824d1ab239d439b872b00722e8400d8025081e271c5f7810303dd0e365308a5f088a111c07e8b1e838f09346ac8e750e6e1f040e384b11f9e111462d814508ca3e0c42941c798b6051409f824d1ab239d439c876d17420d64235802108ca02bc429886503020e841cd8397071a1414439885d10c2217c298863b063629a40e388410f2a362209fc41319e22f9c62d824d1ab239d43998d1d00722e847758f290302) (q (ReplayFast.packedGroup 6 0x3f4376807b08da11944e081bd0252161c2fa41bd88ca162c2944129813e237a07bc8e31202106c47540f5813603f2065c0fd013601f406540e18a02074a065c2d501fa1bb420b841510fe1cc4454888b0a0209141d988e511da197c07880cb11f6164c3238891207635c41918209054621dc46281bd05960d841da83e4819703f4376807b0836237c2cb88911d460c8c10488b703f2264a03ec0fd07ae01f41cd814100360094065866b1d46039a065c14100360094722409f91f6106c472407d828203f41eb809f073501ee07e80cb00f61cc4176407b80f6191403e866101ee050423584170822006c20a8025147e026417e8df10b3e1a0c09e80e100e62e0c0a58b6e81c3302c5f5814d16d101f603e807b01ee050400d802501c1032e03e807b01ee050400d802501960386073866b01bd032e065807b01ee050404f40cb80f603dc0a0846b0c8a245417e8a3e813f11ac20884150a161924263409b85ea1bb437788f280fb3a8c03dc07d01fa0e6c07b80fd082207d404d82d10ca22454070807b0dba076417784ff10fa23ac0658c0e80f7194407b8141003601ec04f839d05e101ee03e80fd05a2194448a88dd0db6234401280f7028211ac03d82f9027a10442a08c3a81c301ec17c80f700fa03f41688651122a00940a0846d004e006c07a88dd0db6234427f80e103ee398207ac2d10ca2245401281410036076427f80e10662089204dc0f7028201f407e801b004a026c073864f09fe03d437a86f311e503d620888d10db62ac455a891111b9026e03e809b116203f403d807d01ee04a407a88dd0db6234427f88cd019e1044607412988222adc46b86030efd03d633e8663028211ac20b8411082a00942cf8df10c9e233428380cf1a1e302c09c83651a1a22fa04dc0fd0822105436e86f301ea03dc0a080fd08d61044283809b0252302c1ef836d06be2fcc45e88af0a7235d2094c14108d6104401282bb1a1e04e46868129045622bc06788c084570d7c1154129910a033c444409b88d6050428384170822105401286b701360aec3318d0f1ae2167c09c8a57111604a446242bb91d6033c45e409b882e104420a8a49013507d607b814100fa03f420b84110036105401288d903ea13fc47382bb1172039c1b680cf1492291c18d42bb81fa03dc03e88d903ea13fc473807b082e104420a82d105f2231c1af82bb05de21e40658a490637167c60542ef8ca20cc417742bb8282006c01282bb01c10be6328868307161aea15dc3310ca208966b7846d004e07de1ce824883eb07d447a40f790a603dc0fb8fc502f6192a0fbc0f705da214c03d80fd10e21ba443980fd0a060e7c3288d7d03b103de03e80fd01ee0e6c07b82ed10a603f428181f5072223ca0fac6f70dea242a0ecc1d911f21b7447a41d98dea1b8c48940f781ee0764429850305da03f444388910dee223a0ecc0f70c8a214c28181d90aa60bb403d80fd082207d43128a850d760e840fb41f58c8a198420b8411082a167c6f886fd0d0621040fc8c9706b6230c37188ca81ef0764176885300f603f4208822511760aec07b889503f232a42088413112a07e46518553082e0084398890d0b3a1bdc2e285ef11ee228c689850103ea150429b8bc70206313c65380571df103de32082ed0636214c07e8417082a0be428088e90e620914477849f096a1f843918d09114603dc81d8d7110f623241ad8d8885f303f417ac8f70dee243215dc2bb0b2e225215dc2ed063601ec07e841103f232a42c5890d120e0abc2fe8d6c844b0aec07e807b0822338434981d90b920bb4429885d0c721044204841303f2328c64b836f02ee05ec0b5817d0f2e313c5fe8c230f8e2de43fd878307c6023405c80970ac20894399854b1f6d0aee17680fd0dde1bb420884130e6223cc448824511da0aec66e41d985da214c03d80fd05ea105c208850303b2406c47886f511f907660ec88f10dee23ea17ac86b00f6076443880fd05da1ba443942ed80fa218216ac32101f90aee2cb858d11be10bc4814245882a104c4e242138caa15c207bc4110036009432488e901ee21ec3aa89d481ef104420a841301ee165c2c688ef11c218cc48341f590f6104400d802511d21d543ca41d9882e1044323857083a703f423584110036105401288830a161ba4440866b1d4619240e3c0df098d03d632784c680fb355c03e409b948e167a03ec86f00fa11b4013809b01ea071c0e982bb114a41d415f8503049611ac01283c30d0638844c78d7b0271074e03d846d082e009c2098245049238f415e82130d0638fc2cd41c7813604fe236802714d103d680b809b81fa026c0e340ed88da11941e283cc81370ce43378c650c2a3c0c3f9809b1c62162c694841119c5026e23684650be2162c24c407d81fa11ac208801b004a100c03e8ff507260e0c1cc813d0136101419c83371142037c7178c3a813711b40138abe80fb11b4013807d080a0f14122407d8806026c236802700f9026e201801b004e0cb419b833901fa11b44ee846d0822009c00d802504920e141a681f480fb0e1c124407b85ea11b404d85d70ad230d4236809b0bae15a42ed82f5027e03f420a86e705aa01ec03e8d870622287a03ec0fd0dce03b42018d6f03b203d203dc2f500f6085409f84110036008418382ed080a076403e40ed88da176c1c183970726) (ReplayFast.packedGroup 6 0x1f618f8c2c80f70a04013c0391d9500867968d610b95006e01080fd003601f4430886f004e1bcc4388645122a0bf46da4027804203f400d886110de1b8443a4021a0ea01f420b84150d9e1bfc01080dd0ae604fc192802705a2194403d886f10ea34a41db80e107ce0d64076869b0c5a19c4361884910623cfc04d40ed860a4062070c7b51b3e1edc4188021076e04fc19280dd00fa41d436786590c0e18d436185e303a901ee013802100fa006c0764027a0ea01f437f8875027e03742b9802120ea01f437f86cf076e0384013807b0cf221bc42e8d290641038609f86cf038e2174070884910621e02070c021076e04fc19280dd0ae641d403e86ff0d9e21bc694885f0d861e04227860d105a0dac40088590aee08e407041c780420edc09f86cf10ba0c941ad844e827f41d403e870710e1037683a807d0e0e21c4437886d0cca037409f802120ea01f437f86cf082e105443a885d10ae0edc3c087b9106a0dac70e878310b20b4c34182390c5a216c32681f9044504fe06e813f0cca008483a807d0dfe1b3c2368417082a119410885890bee1dfc34f81c710ba21ac42c836b03f5071e01082390572387465e413f804241d403e86ff0d9e006c1948027042201ec43a885d0bc20ec419140ed86521d4c01340dd80fa19943288417082a0b4434e862c8137084c435407b90be21bc11c82a710b5009e42c82ad10dd009612b8c7c8043218400dc07b013601f4013801b0042009443282ab036e04fc0e380dd1b060cb41768851018621d468382df07fe21c4385886901da133418e8866838f04fc03e809b10ca01ec00d80270042009427f8869038e0af417f8a5e838f009c012801b004201f404d8865055613fc434885d036e1b3c380887501da14d40e342bd827e01f404d88650c9e01ec07e83ff05fa0ce448a88710db621d209fc13f00f90aae03e809b10ca193c03d846d004e29a420b841508061a74155862d05fa0d42155c30506220ff203dc01b013601f4236846b082e009c20a802108ca009414f807b0e021c2c3bf886510d221d4437864f01da1a7431686651f36373c15e407b853e01f403d81370556193c48a831a8557026c43241c780fa03f43c0870910e1026e04d807d082e009c00d8415004200940e380fd0656198c33e83c906aa21a443782ab0de218b4322887086ab21bc03e832b1a1e2154340886701e20f240e387cb0a1e19f4331809b082e1054155862d0c8a1c9c43842ab80f601f417e8137053e0aac1ff839910b10cae0e3831b81fa01f443a886f0db2405c43841c7838e01f215ecd2915bd03b618d832a813712c403e88570136091443a886f01da071e385907481db03f403d86d910e2165c2c981c68137215c258846d08ca026c2f8858f0931026e076809b066a01f423680270e022a4a04dc07d08da119415e85f70bea1c042c4858f01350d4618383fc866733047858cc68637143c289831b10cd07e642b885d03f221aa195c51710a90ca642b886f055e2182109c4170822084a03ec87308ca38ec03e43238cf20c8642287808423105c2098210863b11ac20a84650826134c26b80ff0a5d0c6e20a841301fe136a186c46f1b5507de13081f685f705144d542f98b6a342a17ac033138d0bbe3218d5285db0f241ca42df86661f6a16ac4591e710436195810c83e30cdc0f842cb86e20da215dc4e51b91075e01a81d684c7120c29d404588b20112034c48b00d109161e48fba80fb1a3c03e40a7805a029a11ac02d0f3508ae0178762844b00d4838420d8b4e1e1a100cc05136907de01a908a83eb102c7a841ef950638ca0ecc02f2091075e130908e83a711ec2704129806237e207bc1430eb503d620687a281df094c100407d81de01f40f7890a813f171c03683288137071c03d407d8252026c03e83390cc203d404f807b082e104c0eb88b308020c1c18683c9078603b46f88ea3117a232c2c2862f0c8e0d9c07b859703a5075e03e833901ea027c236802706b238c42cb858b0b223a8c337862f0c2a074c1e4874b04c61c0a0e9c90f112e242448088bd0b860c740fc8234838f21ac431841b10c904a607e8027003600840128128837b064c60e40f580fa03d423590750136075c285412990de1bac434407d80fa218207ac87101df03f4372886e81c3083442d409f813e21cc07e86d110e1032e29381ae813f01ec07e80cb01c2026c07a8ea3013e22ec321870d11fe106c07788e0813f03f4070809b01ea18ec36980cb00f61c3404f88df01df165c2c580ee81eb23a436988e481df1af4232846d0be203f407788ff121a22ec44a890703f2178c65940ef8cb61b4c33988b711f6224448182c9063a07e42a380ef1ff623b424f87250f221fe416f86930abd03be45b84b1003600940728877019a3002070c0e10da61b5447940e1921a1b7c47b40cb80fa03f446d86d311ad01f603e88728137104400d8415004a19ac3248c650a020ccc0e3407d81fa026c065807d05aa038407780fd0dda01ec20b84130e62239447d809f048a17bc31d88df11da240c2cb865f093e151c4488ea3116e0b240fc836f0f221e5c39287fb0d22157a077c0fd0dda0f5c20b84150b26191c2c3903b0e6223944488877120609146b883230cba082c47688c5093e03bc16583b105f61f9c267842f0a49032e03e82d501fa032c07a80e10e62))))) (q (q (q (ReplayFast.packedGroup 6 0xfd40bb8dcd03c2420c728811f0c4206cc6d2414b8a82127422b8f6f08d2119c15f8ec30bc20f045bd846d172a2dac5c68113171e1afc16d814b16e2057c1f7906b082e1b2c1df89cd13961bc44e7414b822602e40a587fd1d4e09a44f8446d9d161ab42c884b487832e447b78473057e15042d38b7b022609742368b8916e20f04425446d824a169c5b58b89171e11b4205859c8bc7156c12e88168bbf05c42eac66d097603f2244c48909ca0bb22e9cb290a5517466f984671edd172604e849912c612722e3c4e509060c42161c3fb1e961c4c16145c594e6326a2e1c1851dd1166e275859a8af7138c2bd459d832604622cdc1690a11164e329801a8b1f284c57d8a0f0ac22c22006cd1d00191636129825916f5162e27882ec8b1330640838c7e8b0f15fc2458e63199e13522a7cfbf030a153a2a5c251166503a61ee854a816b02d40e24077843e3aac07480768b0b094465945838cb619742f6457b8116169c3f58a62895f156c2e8414d829a2c620cfc28f033d113663d82ad18c510fe6d08e6c8567113421d843f05650ea62718b188637041c60042878b3e0ea2132c6ad069106ce1fa81b284031de41014017889a1224693831b084e109400b84af1c9d03e609d82eb050e03e20d9c265040103e607c81b28af306f464340758172052c16d807489e7182c26a84f302710d262da83488aef13c4188420584d208122b8cf111b4610f205bc03f016d0dae2ff836a8ac30004256455f894a14122aec2db02aa03422a8c2591335024e12c80010125153e68f843c80031cec00087328a97095401a81551ff10f661ec821d056110ae520842a82df04540b74543806e407229dc18102b114e605c814b206d04460b2811082df05bc0f2453598be2cdc0838c088a5f169c1124529820e303a269c3db09a5149e016880e80031e3440c8d1d0001147614d8de30f6512b612c8f44895706f4052444188fa138c0a384411bfd00862d38020822335a4780811103650a964d482a5004d11c620584711e8104f625584ad0279003628e800c81c318f4070451d909a147421e40f7820e03da115c253045514960a8898487831a3c83540e9820603a2159ce0b1d51000612c85ff0b4e0a0423f8809000235144268d11087a0acc2f4820b0af2014c1e0876e8a2f10f4238c74908e1144e23f8f128a1737944108fbe89db063c8178ef50835138679e86c50d0e0bb226dc0391cea3c5412681410bbe2a4480744d3820e339a139c27302e5133e23581531ad50dce5908d5506e50ece6cb8dd0873709a41cd43ab9f661fc4531430988861f7a10cc4ef076503f627280fc821718dc0854173875608620adc17302b509262378248851b0c2414641f5811207d2257c4ed095d13362b1893885c7197c3ea400d81160032085c10b05c508660bd8218841b1974106443f889a10fa25ac3fb0a85123e3008a3a88e3022c302428d86260a32236cb7102962daa1eac3d517b631ac0c28c3887ab06f45dd818917590d761ae83d50dda1bcc4bd43d592ce1b944b44363806600f401c8ae086bb25dc4ba86e912c90b2e1ea81c685570aac4d982cb13920d8c4e842ab87ae0d744d9429985320aaa235c18f02a6106a232c04d1a6d113e2c180ae88831dac3b4875d1a3a1df2218c4bf1b2900a6021802887fb0c041fe442f885e2f1412a8bc2885f096c1288cbc82b709bc1d8815b01390a5e14b8dd4883714cc54b4003859a34140018e86882f0bc432b86b30a15105613b8ffc882709bc76c8019057106f60c781bc8823175c2a7850486ff12c47af434780ae3a42151c21d05461c641bb837f0f5219dc1a3433b806a053c7428eec805302f401442c383c2079419d82c288133a346db440189863af21ffc4ab09a50fce2da826d1be90fae52e8f2887cf197c21c439b873640c21f2c2db02aa03521e6c2db19ad0f2605c82cc878716e465e43bb85f2326a1dbc3bb0c210ed627186ab107236ea1d9c4ed1c9e395a15cc5b51ffa0ae2166c05705990ec613785b5074334ec53e439f89260c92153c4930b5e3e6c153439b913a0c4217cc4eb05f10e5e275831085f305ac17c4395820e2e8a1c8c4eb06490e2e2d78e8a863b16ec18e43878976130c705438586ca332c1ef8cbc87073b345ec437589ca1244176400f801e20121b8c65d0cbe10c21b7c10713750dae688828116810da67668b8886cf00cc01f8b3086cb0f6c71443618682380a1afc48f06350d560a58c1c85230a446a382c486a315b42b28e350649006e00d8a3c8657006c2204329803640ca192c01b1bb90c8e00d8dc28643006c33f431d80363daa18dc01b1e350c4600d8d4c85db006c2384029803600a216fcfd70e210a9e00d85af1a960a9c52286170af607b42a842cf8036300a166cf931d2109263458248857b372c00f909f1cd90ae62da8a7c855b052c53642ab9b7213040bc8dfd0ba637b2153c01b0b5e124c4238e98847b16d41254223859a0b3c38b421394a639d2108c0c50e9a395c022858907d63c7a0fcc1791eae13ac0fc41fb806610820fcc01b017a011c09c8f01036608f473840d98a0213fc1d640d581b2000c06a41d59af61a940d941c78036388c77186c8827f00d4039809681fb006c241853708e238346e78efa81db19b42418d2681c31a64421869681bb31f40838c1681372fd45f681471819) (ReplayFast.packedGroup 6 0x300418d8167192606dc1e28c9a808f016c03c80471e56386c0698fd102560a047ab824d02f206dc0ec821f0e7e39741cd84450e8e1e346c882b11e5e06b40df8365038614fc4ce41d982f22c641d581850ae2379c5aa412b9e5605e459b8c2f1982013c289840b0e821efc6f38cc70b4e3cb4258878503b1034e7ab824d02f2011c6138c9301a63f4464d40d38502061423f83db015217fc6f38cb080f301e4095817d04e2034c5838c0914fe104c60b40d381a60aac14085e11412283458c80b902863b245a984e5090614dc33682ed0a1216f477d86b1094a0912069cb37185e02e40a180d314e212c40ecc66d198904ae09581d9160e30341a78c0883b3076414282ab820e0e6a142c1d9050211fc5a18b1907b6093c7cc818501522d4c2ff84e509060c445aa41d9966e30bc3ac812908c6144a095c1b702362b141b58113057e3cbc0d68941123204ac5838c0f1826026c60a8447050a13b43de8c1b1a9e38ec3ec8c168257041c0a88b1916960f245a94079984e300459881850a26041c05c80d302861d043a28a71096201e43ae876d195e076409581c50cda0d6c783405b836e1784020905d08ba39047ec805b1b2235740a0817d1e5e06b416f83ef087a24f43a0875d1a720fd41b4836705560f3460b436988ba0da21faccaf184e1a2460043ef9aba30246628cc3079230ba14ec15105b60f6c4d2829d13450f760fc8f05090614dc6e78832878b0f6c0a8898713060a7614e83c507f90f568228cca87570a047ab824d08fe2c5459f818507b602a479385ff16910e6e018804f043e3a92178c2f10ca2195c3bd436b88ae0da6161849c85570aac66a818f08e215c42718c20855717fc140836b1c320aac712878a86cf0a040db81ad07aa2f742ff8940869f0a0410f8e5d07b6093c5f842ab9922309464c8cad0a722ffa123c1811fd905d617982ab19b5052e29f85a2822f00ac08b8b6702ea2bb45c08b7b009e052c72e821f088a1d0c39581ff020e2dac6dc8ac500e1090e22b8499093a15ac12184ff1d3d05d60ba8b668487115c4b8417582ea2894513824309020e6a121caed171a171c5c78e8f1712063c75385531e6905d65b381b70bc205d4121848108a21254822853115da2e445c78b95075617f435f8b711d6e138408d8b6b020e2662121c17515da2dec5c88b8f205e1d043df824300e2353c5c4424395da2e3c0c78aeb036e115c70d811b16d6041c4f78b950a6617f435f8ef9132226640a0824682eb090c6c8844508ae2dec5c88b8d17121fbc7e441178056045c5b3845d02ea36441a78481018a1d3421d862b03dd0d3e0ba8b81050228945138b7b06d22e3401f8d230e821d1c3df878d0b6a0d5c5c28ff30c022e5429f86ad1d16154c44e8d8083df15f40e7c5b50622227474c417597020a040ba8a25144e2dec5c88b8d0b4e17fc02b836b039e17ac5c280451cae15b435e84b90aca18b47058e350b3e0d3a0bac28108fe117424080c50e9a05d4822843b0ae615f40f78367173218041ee8b971e823c5c24743dd88fe28a414085370912134477d85a50bd23c6440d8b730f1e05ac7f98cd686cf169c12985ff0bd2205440d880b0f1e172c2d68b8a83df0a0423f8b7d0b4e17fc2f481ef10361e3c3a48e19087a27ec5bb41cf8bfe094c2d3828100ae348c1b58f950bd61d041eb83e30d7a202c2e58b8317161ac40e741ef96fa2db42d38f18822313ac0884117822e07ba19fc5370c1107be01581b70bc2117482e8233010a04740efc1ef067e077a195c53f0add084622c804509fe1272015c02b158a084215cc5370cda0cac3044025804a4222010c5ff004108465ba8211177e0fbc1b38b2518be31c4634844705710d9e1b38d911aba01246b28f2507b90fbe1b38d911aba39047ec83dd8282307462f8c7117ea17e463d4367888a11745928c5f05731cfc629421196ea0afc2f082b9093a016c161836704222c941e0cc71088e31a21b3c2750b910b0e34a85011ac9016e79580410466016c55342b9857e111422e84570422006613a8f1d013a00640b482b8842331c41388c6918a631ec63e8c6306ce353c2d3825d0bc61ef44258c8113da1a3c29f859b183905d622b8d91042102ae22b823308b6016e042805d00b60fdc0f7402ba13600aa038caed1712111c5c6402ba13202ac64a826f1ace0afc08f802b17a62f2c5f185a70bfe1d945ec402b992a09340ba80990056150423f83c105020b0c0278e5d0e7e1d0c3958071020607740f2818107ae02a42ff8cb0858705d464a824d1ace2cc45a382c316a90f0615f811f02ea359c6498c95049a330466382c388fe022c2d3840b1a9e212c3de868f0ace1e7a08fcd6702da15040ba82711ede328408f8206856b0f7430082b4823f05d41fd861f03c2420c6d28d6281572d9c08f909901562bb2122c5d30a5902ae0a58171057e0efc2a0829f0efe3dbc24e908708ce115c25884bb1efe289c5c78b8d171202ac5c886a1078102ae0198f6f08ce3dfc347804f08fe022c2a085e1083a1f143de88111a3a1f24759897f1ef2146c16185110a3202ac12285e513ad0f066c38ea6858711fc1fd82c303c209340c08f310bca02aa08fd099023e2d9c0a58aec877f12042288df6848b15047bf8b29048a07820a5cb810e7e2dea08fd0990a823dbc15f849d08ae047c0a58b66823f)) (q (ReplayFast.packedGroup 6 0x2dd4242835316e237845bd86bd1a9e02fc7a7402780ae11e401c840b011609647e58f9d0e3a009c399863f0aaa09f43e4822306e23ee44bf849f0f7608344018dc50f3e19d43fb412788f2015c6c5409b824e26ba034c069059e078404d80690b5e12146078cdf03d634641e68c3683d7026c60781e100d22e240ad81ea83c3026c8498b46813701a4167820100d216bc242809b182a07848468bf483c33abc1e68bec813708040f08069182a2dac0ad8bf500d212142d783cd073610541c88c0d013613b460d420183c208040278069090a16bc1e680731e2a1ccc68e8d1b211a0284797828508c2310a100c4851ede07840f5c0a100d212142d783cd1e5e06b4035811b03d608041cd84150722100c13f8107070a263213fc44d183908065938b7483d712142d783cd14d6044c1f28b8f055a2dc20f0c1e121262c1a0f0d08d03c20b3c03441e183c201a424285af079a07ac1008b2516a63abc58c420184024174638420180d212142d783cd1ee207ce6758eaf187d07ae03484850b5e0f340f583dd15d907ae03483ab1ee22e320f0c06900ae11e401e84850b5e02841e68f2f03c201cc77441e1814212142d783cd1e5e3ca43a0875d03c20eac1768b25163213741f541e1971e2dd43448b7080d30c7403441c3899207ca09ec1c303c101a60348c0f211a0804034802f18d2337c82b836e80d30afc0348c1700d2080484680331a42111463e836f19ed03c622381b880d30afc03480f1211a30545fa8eaf06a62fb2078c20100d203c4063813d0a8207ac7348cea83d715040638e69052104f6063813d158a33aa09ec03307b23f2a078d08d00d20804078804f00d602846628c7b0146041c0a78db7088a428c399873920e63e4468e8d1b0eda33ec2988aa9039a310c1ef813d02d6044a078c20100d2013c68c83d10839031e0198fcb0e6e1cac39987c91a3a0964027808b08f2009c7948a8904fe09f407880330816088c3e48259088e3a4c4d48ec11f3a0dc4063822103d501a6100806b056a10c4229829f00d2304a229c201056a10c47298c008863080415a8431053e01ac846845300d233aa229c29f006601ac0348c7106de072c222907319e110c610082b51ca632bc2238033059a0dbc846841c8397041c0c7902f1dea072a166c44708f200cc05c8fb303260b343a089f51ea90ad6100843108b60ad46628b81198642340508c5f205e1d043ae8689185e05a409e42b5a11a0ad45c78d2104e211142298cd4856b277c23e908d090a00cc0508b8d16ea041c0c7902f06de1d04222875d092a1a242988b71056a050409e4431840210c422dcc0913be2daa218c431198a4234019844706de317a218c447211a10c45c782710eb2114e63d87c3195d10c6223803306de277c8468b74885311146b98db68847015c1f7cb5307a22c92100c31d212608045a59093160e015c8498b5307de423459243ef9dda1d043ae868906a62c621f5c0b9028606141f5429184b220941a98c3e84033dc45a38f7116aa0fbc7b8875709162c1c59880690ab6097c05080a301b611146c88495164a2d4c2988db7029e063c75f8f6705221cec00580cd040110761a98c1c882f063c0e443ef882e3dc44ef806980d211446c883ee882f3dc4576435582a20d52209c457090237da1fece0b07990fd6242854107e90fde22c8df687eb3d7c1e685b70861070e0e181e487df161c30c862680d31144034857f1db634b42cc43e587363b521eec39b08250f663998d1d06a615e21e6c4eb05d90f262428324878b0ca42eb43918d5a14fc28483911e990e2e1c586ad0a7e41cc211850c873716bc242839b05d90eae2d7848505da39041cdc4fb1e110e46284850d0d52129c263438182ca175212bc29f14b2095c574436b89ee0c921b3c4a9098d04f624284510b0e398c033813d070213ca1b2c4510cce12142288a2c86b7424c02e4353890a0e4218dc45d1f210a466bb8094846711741198d3108a60a442e6430180960752062cec306360312164c1410ba903460a78035050211fc2ff8259095a13a418087370012160c3a780d1059215821a7c45d20890c6e291905a8623012c2144301902a206c40c87350f1e3df47a1809485e3120c2c541d594ea411c54d80bd02ca0d4c2ea81d485bf0a04529883a83c704dc4ff40fd82d60bac07c80c101f903e607c81e28573054c13086931b81047674d881c80bb017408e42b59dee36ca158c4830aed0aae12a82b4854716d41378d3b1cf10a862d39060853b2b2c05142098542082203bc03100ed0a3624182b8850b11f42554247849e0f620ecc53303b1091614f89b884230c04146420984120a8a0efc4cd0bb1076630089a6810f09a4043405d80862a9c119845d20ba01740ef80848387040c0c0802d1ea9034e0c09047037900367e5873b0e66206468e847f109a003421e86bd048e163a007c25b12da1cec39b87790e9e0f94591800f01a504ae0eb8cbc823b08cc22e905d010a12740ef85410239034e01b855c80f308441a4405b84c2025a023c02b022e06dc02d804702d213ac1ee8ca100f2059c0b485e105e2034c140812b043e39741cd8747020e1e3460683db049e0ac2095c0d3036e2d0c14e8b0681a706dc08d8535181214943ac407989d605a40db8a8f00f207e44198f0480f32cc46508c93050205a40db85e10236) (q (ReplayFast.packedGroup 6 0x381207dc12700ae0f4467c40f580ba053c01a8dc7204233e41c68cee80bb03d402e80351dd6015c61b84eb07a2337c24185370852364207ac05d19b903466778ac1157a024c6764013824e004c07a80d101f60a0420440fb829e00d46758f410e821cd404b82511955004e06880f500ba00d407d8ac1157a024c00940fb8a6e13942418dcf029e00d402b8eeb1a2213a43a08735012e095407d85c7159e1534622816b01d903ee61b8ce10b72333207ac0d1029e03d4677812b0e6603ea07ac0f501a200d46778cf91a02015c775833b188e09540a58cd881eb0344677814f00ae03d407d873319f204ae38f87ee81f700d42c2809681eb105c77a8eec81a3034407a8ccb00ba00d46648cc319823bac617853709ca120c6e78a9f12e603b4663816b025503d602e80d104c63302068ccc300ae0f44662405d81a20174661805d01a2015c1e88cc50832000c6db873301a2017468e8f29030200d4775848309ca14dc0dc8fed0a5a111461780fb208a3f82074c71f014501766db87331a3a106400180a101d2028c222805d169636448178cea81d3015c20780a1014611146c8800d06b60fba068c419000636dc3998d1d01a204cc0d9813104f61cec3d7803501d23bac794818119fa053c2e380f518960f6c0cb40f58b8e32dc625825109d6065c1b080f48367063c7948cee81d303a467a41979a060fcc66a413d8cba0f9a099c13304b2369c20c800301a233e409e813282bf16a42d58f62827b1c7c0dc41338832000c0688cee826303446db87331a3a10640018d2319dd03466db87331a3a34447a0854f01a20964128813319d903466db87331a3a10f42a78f411a221cec3c68131026633b414085ff20820342099c5b5195a0bc461241318a9e36dc3998d1d1e82344439d88111e2233b461f82b119d5048e0a780350b85043e0918ac71c2503d6741823c81d3171c67940c79eda25e41eb8d850e0a0d72053ccf701b6337a038c34d19ad014e6d98c8708fe33e2006c541093a115c0388053088a0034061800319c2338c55a847f0466150415f8f6f19be346461b815f036604f41fd820680e3014c0068541088a02840518419000601c42288cc919fa031c6774071888a11fc0388281088a0284051808b08a2331c6618a9d1542208c05380f509ba207a029c445001a013c050805308ae000c671808719923a8465940878a820a72029c45700a501c601a8d9d1a6a1d0439a87bf13e63c52029c445001a1144029808701ae01c4546823506ae1712038c00d0e7e330c0dc8e7b0a820814038837f2099021e660873f1949014e2f0844501420a7c09880a304d20d247538cdf194a165411482c11e961d644e18ce504b636a2006c05308ba03a4006805303e6015476680871981015683d8fe500aa17040db8281021e3d4c73787051b0a0f3c4ad896112be0fa44ac410fa0f63f947668cdf1c2e3392074c00d00a601540f98ecd19c50156810800280a709fc00685b51cee09f40298b4302aa09fc00680351412283459b8b5704aa025c24287331a3a0fd41678df7089604ca029c27d050a03a45a1847f04fe06dc01a8155166e095414080970e761ccc3c68d1d1a2210f469b82d5140a28045a8805500a625f45978b4d001e091c0cb810e81d303a41408b3681d309f45a18b370c0203a2142c41304ff07cc5a3427d86ae0036093800d03e62d5c6718459212d00360f99099168e115c006423399822acc5578560801b00d406180a116aa003459b8b550b4e02840618035001a150483d8fe5092e12045068b5916a62d2c0eb840d0eb20c540d98b18841b049c5ab41f3a1362ab484c81f3166d08160398155078507ce0f990991662094403d83bf16950806050829c83e71064001909916ad07ae2228fac83c309ec1844075843e01d203bc1791b721304222807682672d4c5a583471631049e799800282032c1c2118b4a817f12141fb40b7828a3812038ccc51f6630ba034cc7d19ee3abc622403f9e5a040c6f74003958a423400140138b8e33b2001c31d0026028401f800318fa31a463d8c7100ae0d4c797847d00720a14774874120061cd43df8c630d72136a001c03f00260d4c05b80a11e5e3ca43a2876d0e821cd4034807119c22ad466f8c37028a000c126817319a633342358ce480e33efc78a8e75188a296c801824d02e630ca01fc0130b820d4c0388c6918f631c402b803f18be084c68f828480e302841a98f2f0026121403880b783e63372038cf290e821cd47b4832509ba309c79487410eba3bac0a28ff6807f29dc63480690142028c22382331649004e18e803f002602fc5c78b75171a2e045c8818f1e521d143b685af171212141cb8b7106ae2e140a38b7b039234fc5ca834f15d9004e009803f9aba01a2009cb8f171a015c5ba80bf17023bb43a187cd0e56063c5c4840b144612140508353035a2dc43c2832507fe004c0388aed024e3ee40198f971e6a132c10d820c80272e3402b8eed0e82138c0c780690202004c5c284410a620c6a009c06900861efc3b9875d1712102c5128a27011605ec5bd803f04a6156c79680b70962004c0998ef103ce0d0414b40bf890a01a47958b8f16ea2e3405f8b9100ae3bb43a0875d072e280c5b88b85028e1eb41a0828b040902fe0348f2b16ea2e3c0c78b8d1e521d143f687410f7e01a47958b8908fa) (ReplayFast.packedGroup 6 0x311a014c1e705f600a4623405d80aa001c035805d198e019c216874d0ae6331c2d38aa1153a11fc20c840b0116391c64983331cea3d9c411873b0e661cf422488110f3e07a43e785cf0cea128431d872480cf001c66180390816391c033806918be3bac6d38c2f02c63312034c45d15460ef423f8043022a01fc8408e5502ba0fb46658c2f03b605bc0d085310af63312033ce47000e11742d38aa3077a010c01c875900ce045403f90811caa0bfc6658ebb0bfa1a4c85340678072028462f8eeb03aa30ba02ec0390832000c02e806701a2419c03d406780ba2b3c02180a1132e31f42a781d518890176140847f00721064001825900ba01ec2b9874d01a101560038039001a015460b8a4f1496024c604405d8e2a3e1c1504007800e01a2022c00319c5001e0068067000e01147668cdf08ba3642022c00d00ba395c02285531012305c5678ad119ee12f424182190b2501760068aaf156633840008f6900b9001e006800700cf33046f48c0880ab049c60c4007800e003402a8003181e31a467181710a82045414081dd03ca06041eb806700e217fc12c878880cf01540018ce3000e31a40068c0f02e2150408a81e507ae07740c0828108fa17440338ce50c0202a202ac007001a395c2a980a5101201c402a8de917e9015622c8054814b37a460c80bf17e9001e0038069824e00346718de91831001e034906f1e821d1c40c878d0e82202c39a8281031e11f400680710bfe20247e5884f1c32213415085ad0b06154c00386390d82151c72b8517155e20f2038cc171bd23382034c00d1e821d0439a805d001a150c0a281531d9a303c6668a75186d019e006825100bb30046f48ca480a732d464d85b50d5d00d6029803516a6282c503800d160e01745a3803900ce2d540498b3701b62c947578b1914ea2d0c59884cf1ece2d64258853f1c11019e02e8b47141a003458380670e821cd473a824d02e62cc412d8b4280cf01745a3800d160e11fc050806700ae2d2c24083971632064c757843d164a021c59b4067814a3a440c09047163101760068e1b160d014e01a85e100ba019c0348e1b009e337c6e887331a3a014c7488181208e30da034c03500ba01a40338e1b13a501a601a805d00ce0c44652806919822ea4038825b199901c61348cdf0bc20994672822f1b5101a672e87410e6a3fc46524067801a303c0068c1500ce305c600800d009e27a439984571a3a425c7768bf480cf00340338e8f1811019e72e87410e6a00347f88c0080bb106401a847f001a028402e8c1500ce331403480a7036a028c63d8ceb088a120475b8c431e5e02da034c05d006a019c6628acd001a305423f80a1010e31ec1398cd502a638140c090471e5d019e23f828110760944657405d806a11fc006805d050220ec1288c01006a017423f82811076094412a802d009e13a4034806715360eec03840699cba1d0423f82811076094412a87bf005a013c274854f14a632c4126802d1936013c20587850b4a1ae48318553084212c42a08e3880cf42dc619405d80ce06040c9818f00d2034c823805c80d3003405080ab1811019e01a847f001a02847028067181201a460681530157021c5fa4069801a02845d48c1701b603e48004067806a1784029874108fe38141d980ab0eb203ec03483b3049a05cc033406981420c5c53c8aab1d5e296a033c47f1c0a05041d980a101fa06d40518445020201a46768aab0902019a080c3b30816013c2d3825f0f0a42da07dc7bf049a150407d820101fb391c66340fb8a82304425890650aa607ea055c25b02a6314c0508087192501760508087185d00d6006820d024e306467c803519b201741d9825b196501760c08193208e311a01ac20d024e00d46718cf900ba311c0c98eaf076631fc0558585199102ae06d8ba919f90176093800d14ea306201ac20d024e33e401a8cfd00ba311c7d987410e6a27a4659405d95aa003460c80a103a20c0201ac00d0622306200bc5af090a000c784832917f50036562800c80271204225843b002d003601a8013001a01740558f33001a004c01a8c7e8157000c636405d806a004c0068419000631fa01ac47f00ba004c006803505be02aa01ac03500ba004c0068c7d1d1e028463881b518d102ae009800d18bd00d602e8035009e13a4009800d18be004c0068c7100ba004c00680a1036a03ec0558c5281f7115c63440ab80ba013c23f89e90e661f2409e8d1d1b66097c41d82830e6e1cac206808b006a088c759873b0f5e204405081b509d2004c0068d911e5e31a463d80f903a6137c28d819518c610e40aa81d705b6003c2ba8ee7021e04242ac83b706ed0176009800d164a004c006805d01560d6c62f40ab801a02ac07ac12718fd02ae0068a53006a376a03cca5300f50176009800d18e1004e00680c30026017407a85e1026201e402b80aa80f303f409880fb01ea0174009829f001a030c3ac807903ae0f44080832b19f501e6009813101f601741e88b5300f233da07ec05d02460284009829f06fa003407e412381ea11fc09180fb07a2310a098c107009e03ec07a847f00260a7c02e837d029e00340508e371c0a0f442228f2f01fa1d640078cae815702ac5a540fb9c4e017207ac0f501f6120c27285370262049c5ab871f038504c60938cee81f703d40a7812701f633cc5a7847d031e)))) (q (q (ReplayFast.packedGroup 6 0x5c0938de900ba2d5a00dc01700a605b400d81791c81006e02980170a1e000c09380a1168e2d5c03481f9075211c200bc05d00ae005c00d814b00a632847ec8035024e338c6648b5719b201246e9804518fd015e02980170a7e006c2cd8f5d0c9e12c42758fd902d211f400181270002028420c84c7018204e402380550302262c5ab404587b6054402f401b800202840238017024e311c00d85e719dd006e2718053006a049c1f580f51ace390c02282cd16ad005e02980171942006c13880350006049c00080a10226011c02a8151188e340416d825d1f6a1eac855401b80a6005c13880670a1e000c09380a1035a06f400d85a50b4e31646338c8b04ba1a4c6a082670135006e03381bd00a6005c13880350036102c23e805718c5005e02e8127199201e40c7801b00ce014c01a850f0006049c050807b08060e1403880170396180c7208b35095e2d0a03dc07900a605f40b380531c82006c01a812700f6072c5ab407b8006049c65c8b65189a156c10f822a80f3019c07a4071831e019c02980350a1e049c0508cdb02a2005c02f8e4116c9006e03380530006049c00080a10036011c68080f5199201c41f186031fb639047fa89648037014c00080a1008e006a038c067006a049c5ab8d0101ea072c664406780a6049c6b3806719c6049c02a806700e2014c2878e430006049c2e080a1023e33241df8e5319dd019e0db806680e3014c72181b700d3049c00080a100562d5a02fc18f020e101c8174057983a0d5408c4053824e00040508117172500d6093805d1831005e0b481ad127d004e00080a1008e3322001c017002605a402f903500a601a402f801701020284000804719b2357460c82db000606dc08d8b5700ae162413a8035123d004e00b8ed700bd000e0508001008e017c00b800300be004c00b406980be005c001c39b1aca000a033c001014200aa02fc0010142049c0238cfc802f00045c880010142045c00b8b92800f001c4d8405d80020284023405798fe2d5c66c8c19188e20a4664405380a632c4167805480a700045bd80531962015c0248dd3137a32bc5478c9300aa314c64d8299073612141d585af07b630041c583cd166203dc0e58c4880af000c02ac0010142011c65940538002028465880471d12000c659404b861a009c29540359fae0ba419682c6804f13bc34282ec8037397c022401382b631fa006c6bf018d001e4b78eb90bb9000600080070b8e00d2000c007006a02840008013198e14dc0068ce103d6028a006c013001a386c60b40138026006c2d38001000e00d40138dfd0982154c781866d05761a3c0a0875904c23d62013c0130002001c01a804b0efe014c01385df18d1014e3bf85df18bd012e00380350906004c000801b08fe02840258185028a381459b81e3168e028c7df85d5088a1cec0bd90451022044c4fe8b588097004c0008007006a014c09b804b07022c62029cab1070230da025c007006a004c00081370592004c000801b08fe001c01a80a11c0a060482380e9185d004e003803509ca003424185371b9e2934583802d0096303c07680130282304c048812b0e65012e000800d1812009e0038035014203a2000c01b08fe001c0068281004e096441d8b07004e006c40485531bfa006c23f828104b220ec14f8007168e000438a4029812a345c4274027800e2d54013801b1cba1d0439a8007006a386c5678ce105923c52013c00d182d000600d8007140e282c0008b368037049c00d8ac519dd006e02a80530142006c6718027036a332200dc007006a00a4029802d1dd6311c2788ad9001a306456a84830096131425e801a8097003460c804b08ae109a02ac00d00aa3064022831119f90156029800701e200d2029c00716ad00a60038b57000e00d40068029183231fc17b80448053001c01a8c7f0a7a3b0c003803501e233ba013c447004e0964152400786b6001c0298029185e01746628eaf2132317a014c0290562014c55183bd00aa010c02b8c5f02b2066c22a405780a6331402f8cc300ae001c20c8003199211fc55183bd00aa00a401c80a1036e063c6d38ee9049a054c08884010eb212ec0ef405f94f600a2029c0550052001c20c800300a616d402f8c4705e233e465982511fe21ccc68e80671ee633ba033c0070832000c6d38f290a7631fa02fc0070832000c029805500ba33e4757819318fe265c6778cb31b1e3ca202ec5c70051014e003802900aa010c029854f00ba3fc43998d1d087a094403d81b70142017c61f80c51e5d017e140847f000e015402180530a9e01747f887331a3a34dc0268323036e02840ea405d836e028454581d5184d014e014800700a629e453b807918e21d3424081ee80a700a42da8007050201540218997022a01746558a8f151601ec126825500a6180422e807f12ba42741e5405d80aa0454140847f1fe21ccc22e8d1d08ca414a02ac0070832000c0068c1918123004128807b158a304a014c0550086001c01c8419000601ac006805d15a62b6456a8ad7199233f48378fcb0e761ccc39c87790eda32cc2ad8f67104612c4222806918fe019c677805f090200a468a8203042a085c10e82d90c86112404189e70f9e1f4408185810f260ebc170879d07b6054c0c581c480d3010c08a8e55010a039410a86b480cf00e420c800315aa028463f8eeb03aa) (q (ReplayFast.packedGroup 6 0x121c03f8e97013e06048278b250a82377c215407b817204fc3998d1b0e76204404484dd013e413c592845700f5027e03f8115021e2ce45ae8eb31a5603545a6409580e6121c19284dd1632381c41c8e9680ff034408884b100fe2d1c08482591f3a019c03f811d0212034407b8089022202547e58733013e2c1c5048a0d16ae130c25d811f1d65027e09180d100fe03dc0888109088a01ec5928fcb0e66346c04f86891631047e26e811e813f04545a9809516ae13ac068844500f62c940a7807f01ee04440848fcb0e721db439d87e90f1a20445a384b11ece15442438259023a10b42ff884f0d1e01a469286bf07c614cc2d682b70df6027c0e6407f80e22d5403f80950b4e2d5a03fc09516ae01c45aa80670222034412c807f097212fc260811d081a121c5048a0d160e0894093407f897212fc260811d01a202240888095022a01c403f8b5b142228545ae8b09090e096470583cd1d5204fc26e89a0823f382c074411d969604741df8b24823b04545a9811d023e2d1c240844b097212fc08a80671f7a18ac159412787fa2c6208fc06701a211ec08884b1022a04242d385ff04b21c547ce873b0e66111440c801118563ef458c85730c56129426a85e906060c4c0f0411d96ae0256068811f09824234592811d022a0d4c52180950e66346c5a98b190d122c1a091c11516a5047e25880d1168e121408e8f9d088a0dac7c8411d821e01c483f854b167504663018d8c822f0454087807116762d6c2858b62822b02045768d9108ae2d1c222907d0211044e3018dc482232cdc087c07116aa020457680671bae307c5a340e9890e0bb2068caed010303446cc8081166d034604080e913be0342040cb31021e019c088829f011e02041618f8a8223019c222843f0222115c5a341119e1a2d5a087c01916a902065a38aed166e0204084c07116a902060338da11cda2cc45ab8b2b1e1901c608885b500ce121c176810f00e22bb41378d3b049101c60408b4700ce04241448b3705362d5c087827b168609540a68039012e1cec3c6807105562d62038c06702120a240878081168e16d424382ed09ce2cdc0338545164a2d0c12a814d0072025c39c876d1632121c1768a0d14123a2c6c384ef00e22d4c2988ece8223019c2da848705da139c13685b5141a28240ef410f80ce16d424383cc821316d4033848705da042409a8e9d0479042603384870165040e04981019e2202aa07bc0390a4d03d612c90a51b8903be4a3855e81cb32040838c1a81ab154c72d40d181a2001407a40d1800e03da065c065107e3ef46a480ff01950336037839e814f02140538b0102a2368458940a7810a050c0a38da1160902165218ae302862b82040cdd700cd01ee2438df680e33274033406f853636f4059801f00c23e9c7c681ae80131b1c0d5800880d314fc82284451501017e2438ec680ab120c023404987a6071a00cc0190b66001c024848705da13d41d840498b661894311861d04ee077a00cc007010240ac151400b9eca1b34004c3d30165001e00385af090a0f341ee8007812600640058013000e16d403782f102ce0584596800904de17642b485630bb61a3c0248055043e250c127808a80ab029c054805f023a041c03482f50e5e1fa475a81d900e101262da826f0bc234ec76e400780de059c0b0815b0b6a2cb40058009002609bc042805501a217642b485631d720474024807700f6087c16d8447000e16544db406f8b6a09bc1ab83a0809302141278076801709bc03740099ab6020a002c0ab000a040406a808f0056019c00980830092115c70d8fd10d2a026c04584b100110016080808f0056035403380130bfe3c342228447000a0ee405f40058ab6169c0108253043e172c25880ef101a204c005872b0eea1e3c0ff8005056e040c06682d907c60e145c380e48203023c0158e5f1e56328456282bf015903561b48e4120ba023c0bc8169005611746c880ad8b4e020c05f809b008e03ec205847704d501be7ed8066807709643d8402394ce13ac1a6813b1c16008c05683cc80130b6c0a8803b049e087c083800901aa07f43a8800b0e5a01ba004c1070eee1de43a8872f105600240ff400180020e5207ec001085d03ee0008bb081f300045d940f780022bf207ac00115fd03c60008bd481db00045e040e980022bda072c001174d037e0008ba481a700045cd40d180022e72063c001175503160008bae817f00045ef40b780022f0a055c001179502a60008b9e814f000451840a580022eda051c001177d02860008b66813700045d1409380022f92045c00117ad02160008bb8810700045ec407f80022bea03dc001177901e60008bce80ef00045da407180022f42034c0011791019e0008af880bf00045e6405d800228da02bc001147101560008a2e80a7000451a404f800228ca025c01d002a037a023c00117c100a612c80288063006c018849c808b00041c1403f80022f8a00bc6ad002d00d60008be680631804000853f17cd006e6a18012802f11a42338379049a1042009c00117a5000e02582ec800300040508047024e000c15f8cf88007000c093847d002e006c027801300a605b40bc8f5701a609346d987410e861dcc3df872b00ba015410f8eab006201dc037803f19c5004e0298017024e3cac009401b802e006c02981791e56390459b401b8036) (ReplayFast.packedGroup 6 0x5ec1b2899f0bfa024a007c023007e020c00880a11b621cec40881030106008c01f8d21088a003a008cd5d0001003e64680aa800b0a2c7398de08003005c00084851cfe115c0298057000a0d442124005890a014c02b89e2800300a405180050126006c04d808500560284011802f002e115c00082bf008e02ac01f800f0022022a015c243002d004605080290046000404985a7002203ec0b58ef28037026c0a780850141001600b8e570aa611640498029083200140518085008a0d6c050803f0156006c018814f04a21682002c0171cae154c22c809306b615ac054801b0062037c12980050b4e028401b8daf1f9500a600b8457212d005e01e8083002e001c05080870051005e041803d002e00ac4ef804f014100ae041803d002e00ac027c073007d00ae0158092807b020c0098017007a01dc03c803f009e028c84c82bf0046024c0238541007217fc2d38dc50d1e41ac6d887330112102c23d8fd50f3e034c26e807b1efe111c0bb80c5018e12040eb806901f1013e00b803d00f200fc03b82bf0136028c24285e10a82424c6fb8e69004611146d88ec11f3a1ccc2ab84b109661f247af804f017e017402380fb08ea26a421a89ed0436057a03cc03d014200fc00b8005014642340494077849a025403c80a1192a03b4129807680f3025412c825100f1025612680a501e23254050825f016d00f6009803d0046001c05080951d2602aa04ac0170146150476180be807b005c22e9097014500a605180178136020c0db82bf002e046c01480930046041c01e8047010a02840a7840f017e024424087331a361a2407d84eb20b600fc2289045006a13840eb86bf011605ac4c44085800e001401f4029802e008c08381b702360afc0238353035a3cbc07d84e302861a244c0875f0e9e1d84050817d011604a40554017a126020c01e82bf06b600a400380a1029e035c02e8093008e004c048873b0e661ce43c687af1a361db434480fb08ba005c018803507c607240c8818d05f202ac07e808b06e60adc16d820880530afc01480a120ba3f6404980ad007d00a61ad82bf0106117400d806b081602240a78f150e761ccc408878d0fd201740278093007e011c01885a703a63c4412c802908f61e7c413863909be15543e98783010200d41f185ad0a661afc15b82270df5020622e89ee8023004473e407f838e0bca00bc53f002e125203dc5a701e901ce06d80a280cf02ac0418e93036a004a02dcac5017d008e01180668077180c0fb402394aa00ec011807b090e0454087807101022c9402d85310a7e017c1c2840300e601fc5788ae715e62bd457482570bfe1afc37c407f8a7e01cc5a3810f00e203dc03f8b4516c22cf45b2850b0c060ae458c85a5079901fe087807100fe2cec65e8ccb0b4e17f415c407f821e0e14038807f16c61afc4b5407f8bfe2592039c115021e01c40408aef16b62ce466a8b5d19f603dc2d385ff0571016e01d805b00fe14143478507028203440878b57166e01c40148b5480b72c9401d802300f6121c04084dd09d62c64039808500b62bb4592803b004601ec5a3807101ee05142a680970e662d5c20580711faa169c5aa405b811a2d1c205810f00e202045738b3b197a2cf407b81450b4e11ec758805a810b023408a810f00e202045778b5b16722d7407b81450a9a025c3998eb3208a11445a64073964a13ac58c803b004601ec5a3809f022201cc5928b19010202e45764073822a043c0408aef1672335467d8b5d028a1a4c014403b9cda008e243811500e6150406680730a822c9404a807b168e01fc08a80230696029c58c803b02122d4a01dc11500762d72011cb570d1e01cc2a08b25012a045408780710102008c5778b5b16722c240a7802880471adc03985030a82025403d8b47010a2c6417580c1141a008a042cb25024a029c0844073812a01ec5a3848700fe020406a81170a1a3d6c283868f0d621adc1e684dd03da047408f807314aa2c9458c8085021101ce243807f1eb60f34087807101022d8459e8b0d163a01cc579411f9c3e0e3c7564073890e01fc7ad83cd00e6141c273850d022a09643d88dbb076a2c940c08d850a2a077208ec08106c60454087807115de2d6c59c8b0916362d7c03982590c061aac6e083410b4e3ab45ae4117822a2d4c0b58177164a2c640a0807b168e020404a8363021e01c40c481090076045c5788ae715c22b94344855b0ebe346c3e08769083e0724222907315e9045e271818900e21d845858b031882208a01dc10f00e202045b08af3167a00ec5864109964a102c038808102122bc41bd8ae08213138c592818900e204242d38761161504262058fd51d89035604a807b168e102c03f8115021e01c404089e1142e17ec50c8a1513ee279404485a70bfe11ec12c8f61044a05ac4f5409594aa034403d8b4700fe02545928a75163204540878b3716a602e62858b58813f01c4040811715e1025629f8ee080f7386c583807b0102042483f8aec80f701c45aa848700fe01ec0cc8353079a2c942d280d1029e025405c8826812b043c04a8b3d0bfa115c1ea40958bfe180c5b2853f1c1d01ee0688089027e1cec39988111a36025408e83a901aa01ec04f40d580fe043c58e8b111d6634ac06a8b16823b01fc08a810f16722d7469580b98aa6115c212409f81d2169405c8d1b0112))) (q (ReplayFast.packedGroup 6 0x600880a3093a27bc6c880650b6a01040568001008e0ca405b82f30bae2b7444e40118072011c02080110a7e1ab428f806f039d0046228802f0022006627c80be8023010405685370002028c032803f002200f41798019017e031454a8abb14563a4c034406f8ac6183a01cc6650072011c02081ce807316c43328629018a02da006c2bf014600e40068c8300f2315401f8ec31d2631ca006c00d014601e46428f0d18a900e6051853718f5009605182130e76204452985ff1e621a3c2d38f9d09621ccc2058fd50072307429f834b19020094631403980720224205807b08f63c3a033c06f0791016e054806080af02a402d40438a6200ba020c02f0146189430d830705fa0c2c16982d1008e14dc29f86c90cde01840218057008202bc2758a6714de02fc281805d0105010e17e8307014614fc030861b0cde14dc3bf830b05a20b5c023812114ee2b6c1f1807f0a0613fc02189951499010602b80410645010e07180e70242010a031c06300ce013205cc6031c59026e197805881170cdc0904085888a029a01bc02f008e14dc29f802b011614fc5ca8537171e2e4c35f80370c0200044bc406b80d6046a02cc06b00b1008e22e80228083010401140438086008a02bc057004501ee2ff807a81070e940ba407f8d9e01fa012c5c1004902060428a20806b00d4013401d817a0072004c00909c101c60a18dfa8093012405c406f88ce01ba01fc03f00e101ce2418dce80d3026c564405b866a018202ac52918d1009e56280108017011c00585bf0d0e02da00ec01d017602ba004c0270011004600880731aba00da008c0a300b601dc040844700a2004402a8069028a3efc0fa904d197e1ccc39b863f1a361f243958d9305ea031c19381050fca27e4219843708be197410587f51006201c3ee87a5096e061c251812c80ab011c1cb8077088e015403b4073810201ca02ac08310460152063cd1b0c7e11d44f687ad0866152433d82e28103031c15f8080818f031c02d40cb808e38ea063c0c700ee00dc20780a30021031e0288077088e028c0088edf0e521d74344809700d101de01e8076818b11bc023889d078a126a05fc5b5016d017e6d88d550231001e15f8c14800b0014003400180be000205cc0cb0001002e005800080df01bc00040098012000205bc0e9000102d61da800081670dd400040b1816a0002057c44f000102b61538000815700141c240a9878e0002053cd430001029626c80008147295400040a19cda000204fc0f30001026e2218000812f40ac00040959f160002049cf370001022e3d98000810f02c4000406380c60002042c4930001020e0028cc6810300146624079800a318203bc005198101ce0028c0880d300146174067852a0002032c00508050186002840480bb001413c405b800a330a02cc005046d015e02c800080ab0014649405381660002027c0af000101366898000809312340004047890e0002022c14f20bd00fe6ec8000806f00145c0403584a2250a018c00100c6083c689402b80020b2c02480b2805310fc000401198be001600089ad0002001414f877f090e084401b80290022036c01e8ab5033a0fe401a40058002375c0008d51000200a40088c1f000a30dc0008011193e008c0168c6919ca051404887330fae0afc66f80310056338a01ecdd7000100a600080291bae3382014c001090e38ec67f8005188a00447b782bf093231f467b84451f7e1ccc39b87d70e5600c4014829319f900c623d86bf0a663d3a014c001090e004464f8023016200a40268f768023004401880378002121c0cf4031802200c41fc8001006b0a2411882c480630004008829f0efe121c108819d1b32289a015c2bd000100a60008487000a00a2008c01100560afc5c7402b8002121c002850f0056019441f844f01fe11447de402b80222e340088b750002004423a840d0062138c0468487031238ec24d8b950a62000428782bd00562e4c2d286bf0a4100c6008800516e100ae0008487000a0a2469980b3003e0184740824a8053344c16280b300c21c3a00dc3031df900466cc8000800b00046a880010022006c2438dcb003e001200dc01b0002327c2438031093607c40cc811b1b5a2a6c1628239058d006e00080350036375c01580110d9600a464f802303323284562803719ee31f467e8b9119da338435f840f1262305c0b2893b02a606fc66b83f112d500de0008d43088a00dc8508b8f025e337a01bcb93025e338a01ac0011bae00a46728cff1942350c70a8b9480370004243801b0063000403081a3015d006e00080290056375c01884870422327c011831908862b445618ab5088e04bc00d4031853e1dfa017cc9d000100ae0008487051e06940594029935a000200dcca1144d005e2c485ff01b9004e4958923055e246a008c001034e1244726400f8b7631fa001cda1000206a46c88537092213942288e3b000603bc26b400d8002423424980cc800f1474000c0012126024c003850f000211741ad80310102003401a4007800201546df40018046003c000831100b6001c03380a0801f000470d80112126003a008c03f0126020c00880a1001e0d6c00987150e762044080400f807e020c00880a10002008c0078013025e036c05181b5088a02fc2408d911d6e41140238f2f01f606b401a8fbf028a1ce43b6841b0116) (q (ReplayFast.packedGroup 6 0xc01e80a30022002c5c48d5d02fa01ac02a80cb0069003e00280a3002235740358034801700f40008ce1002200b40028077000600f412c8db10e661cdc68d874f001605ec0b58c37181e1a247778cdf096202cc78185a50d1e1ac40898ce48017004403b803d158a3334001800b02ca30dc66e8051001e33944f784451d423292007c077002236c439c876d005a001401e8de50c06337c006c2b90b4a02ca005c03d181e011c001808f014605fc1e685a500ee0044002803d001a333401d8ce519ba002c7a4400d807a333403b80111b621ce43b6800509a614c47614005807a028c634803d014600440078005088a0f040248094800b2b14051800f183a0044019840b004e000c0a080010032030c6ae817b006e0244006904d197e1ccc31f80150042155400d800518ed006e3e4808d0022014423a89ed044610cc2d582e28033028c0078c1d0022009c0018001003200dc0be801b18ea2fdc66b80dd18ae014403a401b8146006401b802918fe004401380a31e1a314a00cc0a3001e3074008840b004e0004529800d057e31f45fa80b50031003e00880270006011c051800102d20f3401b801b18fa0084007401b808e0f342d280a30022000c0b4803702ca05ac013803d00020f0463e8bf518c6179c01d8c80800f041c003401998fe2fd42978c7a802f039417a8cf0802b028c0008c7c8027305c63e804519fd002e22289ee8007028c008800300d6011c15f801d013e048419883050082002c1e68a9b070e09040738015010d002e0518011000601ac0238013057e0074005809f02420c1402080af002a007c5328249070e02da009c00b000600440518047013e048419882ff00d6022c02083a3075a175453a801d015e184c00a805314ca0904009400b8016000c00880a3008e027c090833105fe022c03580410baa29d400c8613003a00540298a6504763ec4009c4fd05d9002e0018011014601ac6ae800100b9000e0098003002e002c05080130006005c00580410146019c272853705760d7c0398080802f00440518589057e019a001c0130022000c0838027008e028c00085e10016005c00380cb001234bc072400b804600046ae805d019601042ea800b14ea018c0088d5d006e000c011802f0036012c071804d09ee08ec05b401b804e0e7404d83931d460bcc49b81451891000e01180030036028c01b8025057e019c63f40258022009c0518001004a008463e4025807a028c6344021804a003200dc03d008e028c008844507820254049804904760f32001c01300460044013803d008e028c0008d5d013200a40318da101ba16246348015012e000c026804f0032307400d823b01d603fc046805905d20bb426e8c53043e00843d08945129224cc32180cf08f61f92009c023008e000401583210026247c1ce865101961aea009c9170146004c1ac836d1246032c0324013805600e401180a318c6032c00880270732248c0428925006224b42cb801280630044013803d0146000449586f318de322464681b0805700e4011892f067e032c02380a3002200ac498803f124600c4032403f81461b5c64040398046004401380470146032c01a8359008624a429b802b126200c449183e3007e24bc339803907123a8c490892d0c620d0a01cc0cb008e010c4948537005624c401f892f0ce6004401380a3004600d4018892307c20f8c1ac8917123e0384067892709ee00e405b403f807e004401380a3008e008c0658035008624a429b802b126200c449183e306b2245c1ce8d3d09fe247c4968927019e1a9a01fc9170022028c0238023019600d402189290a6e00ac4988031124606ec48c802707c20d6400d8125007e0e3c1ce84ff1242247c49383450f4e0bba01fc047008624a429b89170022028c01180cb006a00ac4988031124606ec48c801b079a00f41a5803907120b9417383668073032c0238043125214dc01589310022028c0118035006208fc1d3403186b2009c02b805b06720e4c1cc891b125a247c497821f2159008e0088027000202740118031048a247201ac0650156248a018c0230022028c013809d000200dc2a68935007e00c44a580cb00ca25341b68c628063032c00880a3004e027400080370a9a24d401f804700ca0a34751894d005625544ab86dd1901008e04e8023007224d40308011006e00c401f80a318a500c6013821f006a00c404d4061802202740118037004e00e449a83591296032c030821f006a00c402c833d00fa2552030c0a3013a008c01c8935007e252c0648359063e0b743cc876702ae04943c9882f0e4200dc030894d075a1adc034866f12aa40544a880d901c64002034c94d1296011c051801100d2250c19e8955021a40544a789510a6e006c0524069929a009c157895280c3011c051805b06720c3c4aa403f8022009c02380a3037e07044a68951015214fc02b806112860ce4196821f12aa042c4a540238046247201cc03700020044837802680470d640088027008e028c01182a9124600e4065805a8073009c154892306720cb44968d79123d008e04e8011004e163448d8917013a00dc051800118fa0044013814f04a205146148041008e028c00084eb02960bac1a68a751c1a015c0608a51050d006604380af047602ca008c023014d00061ab80110082000433085b5029202da008c019005d) (ReplayFast.packedGroup 4 0x880a30006050400580cb001205f40bd80371e2a1cdc3958001158a005a000c00b000a004400a8003028200240be80371e2a1ce43b687370e9e1cac39d878d02d605ec1ac83e30002096402f8603043e088410d800d020e001c2858bec801b00cc17a81c5016230fc0c1818715822af460980710f3a3bbc3218efe80030054002800b0022000c0a0800902fa00dc78a87390eda1cdc395817b0196028c00080dd00260bd4299822c8013032c0088015001600040048cff158a33c47298cb48013002c00880030282002401b8f150e6e1cac000800f05ea17cc002800b002200540018141001200dc78a87390eda032c055800f039a14cc39b872b05ea1cec3c680010a9a00cc30180b119a20034675400f802200540008009006e1534002801b00be01b410f80190a62003c6578015001200dc008800b006602cc27285bb00f632ca00dc00500060044007800b002a050400480371e2a1cec3c680cb0156000467b80b30b7633f43008f7519610066002800f002a002401b80010a9a032c0518065015602e467b853700ba26fa007c001002a002401b80cb0146019400580050006004428580b901ba059462240098196028c0328005015600440238d5d001e00a40728007001225ac35f8588802b009c008400b800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22672 : (runProg 6 (evenMask 217) (s22672,get4 s22672 0) p22672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h38 h44 h72 h82 h85 h102 h104 h108 h110 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u46 := (R u110 Z2329 110)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s22672 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3784,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z906,Z5993,Z906,Z906⟩,⟨Z1655,(R (R (R Z7208 u44 44) u82 82) u108 108),Z1655,Z1655⟩,Z2868⟩,⟨⟨(R Z190 u72 72),Z4180,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1158,(R Z6357 u82 82),Z1158,Z1158⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R Z7473 u44 44) u108 108),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R u121 Z3137 121)⟩,⟨⟨Z560,Z4692,Z560,Z560⟩,⟨(R u91 Z1380 91),Z6748,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u110 Z2368 110),(R (R Z7832 u44 44) u108 108),(R u110 Z2368 110),(R u110 Z2368 110)⟩,Z3294⟩,⟨⟨Z724,Z4904,Z724,Z724⟩,⟨Z1527,(R (R Z6975 u44 44) u108 108),Z1527,Z1527⟩,(R u116 Z2630 116),Z3510⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1006,Z6066,Z1006,Z1006⟩,⟨(R Z1737 u38 38),(R Z7309 u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2937 121)⟩,⟨⟨Z300,Z4360,Z300,Z300⟩,⟨Z1202,(R (R Z6467 u44 44) u108 108),Z1202,Z1202⟩,⟨(R u57 Z2070 57),(R Z7520 u82 82),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u110 Z3192 110)⟩,⟨⟨(R Z616 u108 108),(R (R Z4739 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1398 27),(R Z6779 u82 82),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2406,Z3337⟩,⟨⟨Z760,Z5072,Z760,Z760⟩,⟨Z1546,Z7042,Z1546,Z1546⟩,(R (R u116 Z2698 116) u120 120),Z3577⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1083 85),(R Z6178 u82 82),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1815,Z7367,Z1815,Z1815⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z450 65),Z4480,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z6575 u44 44) u108 108),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u110 Z2161 110),(R (R Z7645 u44 44) u108 108),(R u110 Z2161 110),(R u110 Z2161 110)⟩,Z3225⟩,⟨⟨Z671,(R (R (R Z4780 u8 8) u72 72) u120 120),Z671,Z671⟩,⟨Z1447,Z6830,Z1447,Z1447⟩,(R u110 (R u104 Z2476 104) 110),Z3384⟩,⟨⟨Z790,Z5462,Z790,Z790⟩,⟨(R u27 Z1572 27),Z7079,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2753,Z3635⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4008 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1115,Z6292,Z1115,Z1115⟩,⟨(R u37 Z1881 37),Z7429,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z507,Z4584,Z507,Z507⟩,⟨Z1330,Z6714,Z1330,Z1330⟩,⟨(R u37 Z2290 37),(R (R Z7751 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3273⟩,⟨⟨Z702,(R (R Z4824 u8 8) u72 72),Z702,Z702⟩,⟨Z1504,Z6881,Z1504,Z1504⟩,(R Z2565 u52 52),Z3446⟩,⟨⟨(R Z827 u72 72),Z5956,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1623,(R (R Z7153 u44 44) u108 108),Z1623,Z1623⟩,Z2806,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3810,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z941 27),(R (R Z6002 u44 44) u108 108),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1659,(R (R Z7231 u44 44) u108 108),Z1659,Z1659⟩,(R u57 Z2917 57)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4220,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1177 85),(R Z6365 u82 82),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1995 101),Z7487,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z579,Z4708,Z579,Z579⟩,⟨(R u91 Z1384 91),Z6759,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u110 (R Z2379 u102 102) 110),Z3303⟩,⟨⟨Z728,Z4920,Z728,Z728⟩,⟨Z1531,(R (R Z6994 u44 44) u108 108),Z1531,Z1531⟩,(R u116 Z2677 116),Z3545⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3841,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1014 u52 52),Z6090,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1761 u102 102),(R Z7317 u82 82),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z324 u8 8),(R Z4408 u120 120),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1212,(R (R Z6505 u44 44) u108 108),Z1212,Z1212⟩,⟨(R u121 Z2100 121),(R Z7528 u82 82),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u110 Z3196 110)⟩,⟨⟨Z621,(R (R Z4744 u8 8) u72 72),Z621,Z621⟩,⟨(R u27 Z1403 27),Z6792,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2418,Z3352⟩,⟨⟨Z768,Z5165,Z768,Z768⟩,⟨Z1550,(R Z7054 u82 82),Z1550,Z1550⟩,(R u37 Z2706 37),Z3593⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z6196,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R Z7382 u44 44) u108 108),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,(R u121 Z2975 121)⟩,⟨⟨Z471,Z4508,Z471,Z471⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6600,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2170,(R (R Z7671 u44 44) u108 108),Z2170,Z2170⟩,Z3260⟩,⟨⟨Z676,(R (R Z4791 u8 8) u72 72),Z676,Z676⟩,⟨(R u85 Z1475 85),Z6845,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u57 Z2493 57),Z3390⟩,⟨⟨(R Z801 u8 8),Z5606,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1586 91),(R Z7086 u82 82),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2771,Z3642⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4024 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1125 85),(R Z6296 u82 82),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1896 101),(R (R Z7446 u44 44) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z3074 u52 52)⟩,⟨⟨Z511,Z4616,Z511,Z511⟩,⟨(R Z1354 u82 82),Z6720,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z7767,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,Z3277⟩,⟨⟨(R u110 Z706 110),(R (R Z4857 u8 8) u72 72),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1509,Z6907,Z1509,Z1509⟩,(R u116 Z2578 116),Z3469⟩,⟨⟨(R u1 Z840 1),Z5966,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1629,(R Z7174 u82 82),Z1629,Z1629⟩,Z2829,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3816,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z971 91),Z6010,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7254,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u57 Z2929 57)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4300 u120 120),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1183,(R Z6381 u82 82),Z1183,Z1183⟩,⟨(R u101 Z1999 101),(R Z7503 u82 82),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z3160⟩,⟨⟨Z593,Z4724,Z593,Z593⟩,⟨(R u91 Z1389 91),Z6767,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2383,(R Z3314 u120 120)⟩,⟨⟨Z734,(R Z4933 u120 120),Z734,Z734⟩,⟨Z1536,(R (R Z7019 u44 44) u108 108),Z1536,Z1536⟩,(R u116 Z2687 116),Z3563⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1033 116),(R Z6116 u82 82),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1786,Z7343,Z1786,Z1786⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z4428,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R Z1222 u8 8),(R (R Z6542 u44 44) u108 108),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2117,(R (R (R Z7549 u44 44) u82 82) u108 108),Z2117,Z2117⟩,(R u110 Z3200 110)⟩,⟨⟨Z643,(R (R Z4750 u8 8) u72 72),Z643,Z643⟩,⟨(R u91 Z1423 91),(R (R (R Z6799 u44 44) u82 82) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2435,Z3359⟩,⟨⟨Z774,Z5314,Z774,Z774⟩,⟨(R u27 Z1554 27),(R (R Z7061 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u101 Z2732 101),Z3604⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3976 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1107,Z6224,Z1107,Z1107⟩,⟨(R u116 (R u104 Z1850 104) 116),(R Z7402 u82 82),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,(R u121 Z2979 121)⟩,⟨⟨Z480,Z4528,Z480,Z480⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6644 u44 44) u108 108),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2207,(R (R Z7698 u44 44) u108 108),Z2207,Z2207⟩,Z3265⟩,⟨⟨Z683,(R (R Z4806 u8 8) u72 72),Z683,Z683⟩,⟨Z1483,Z6855,Z1483,Z1483⟩,Z2537,Z3417⟩,⟨⟨Z810,Z5661,Z810,Z810⟩,⟨(R u91 Z1596 91),(R Z7094 u82 82),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2779 u38 38),Z3653⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4040 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1135,Z6308,Z1135,Z1135⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R Z7454 u44 44) u108 108),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,Z3105⟩,⟨⟨(R u27 Z531 27),Z4652,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1358 u82 82),Z6728,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u101 Z2317 101),(R (R Z7781 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3281⟩,⟨⟨(R u110 Z710 110),(R (R Z4866 u8 8) u72 72),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1515,(R (R Z6925 u44 44) u108 108),Z1515,Z1515⟩,(R Z2592 u82 82),Z3488⟩,⟨⟨Z887,(R Z5973 u82 82),Z887,Z887⟩,⟨Z1643,(R Z7188 u82 82),Z1643,Z1643⟩,(R Z2853 u120 120),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z992,Z6024,Z992,Z992⟩,⟨Z1712,(R (R Z7276 u44 44) u108 108),Z1712,Z1712⟩,(R u121 Z2933 121)⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4320,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1189 85),Z6454,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120),(R Z7513 u82 82),(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120)⟩,(R Z3181 u46 46)⟩,⟨⟨Z608,(R (R Z4734 u8 8) u72 72),Z608,Z608⟩,⟨(R u91 Z1393 91),(R (R Z6772 u44 44) u108 108),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2394,Z3319⟩,⟨⟨Z752,(R Z5053 u120 120),Z752,Z752⟩,⟨Z1541,Z7035,Z1541,Z1541⟩,(R (R u116 Z2694 116) u120 120),Z3569⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1070 85),(R (R Z6144 u44 44) u108 108),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1791,Z7357,Z1791,Z1791⟩,(R u57 Z2951 57)⟩,⟨⟨(R u1 Z411 1),Z4460,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1228,Z6566,Z1228,Z1228⟩,⟨(R u110 Z2148 110),(R Z7566 u82 82),(R u110 Z2148 110),(R u110 Z2148 110)⟩,(R u110 Z3204 110)⟩,⟨⟨(R Z666 u69 69),(R (R (R Z4764 u8 8) u72 72) u120 120),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1427 91),Z6824,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u110 Z2465 110),Z3376⟩,⟨⟨Z778,Z5441,Z778,Z778⟩,⟨(R u27 Z1564 27),Z7071,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u101 Z2740 101),Z3619⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3992 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1111,Z6257,Z1111,Z1111⟩,⟨(R u104 Z1857 104),(R Z7409 u82 82),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z485,Z4544,Z485,Z485⟩,⟨Z1307,(R (R Z6648 u44 44) u108 108),Z1307,Z1307⟩,⟨(R Z2221 u108 108),(R (R Z7716 u44 44) u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3269⟩,⟨⟨Z698,(R (R Z4814 u8 8) u72 72),Z698,Z698⟩,⟨Z1500,(R (R Z6868 u44 44) u108 108),Z1500,Z1500⟩,Z2559,Z3439⟩,⟨⟨Z822,(R Z5869 u120 120),Z822,Z822⟩,⟨Z1617,(R (R Z7130 u44 44) u108 108),Z1617,Z1617⟩,(R (R Z2802 u102 102) u120 120),Z3668⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4112,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1147 u82 82),(R (R Z6324 u44 44) u108 108),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u37 Z1971 37),Z7460,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z550 91),Z4672,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1374 27),(R (R Z6741 u44 44) u108 108),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u110 Z2358 110),(R (R Z7825 u44 44) u108 108),(R u110 Z2358 110),(R u110 Z2358 110)⟩,Z3288⟩,⟨⟨(R u110 Z715 110),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1522,(R Z6949 u82 82),Z1522,Z1522⟩,(R Z2618 u52 52),Z3495⟩,⟨⟨Z898,Z5985,Z898,Z898⟩,⟨Z1649,Z7201,Z1649,Z1649⟩,(R Z2857 u120 120),Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3786,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z908,Z5994,Z908,Z908⟩,⟨Z1656,(R Z7212 u82 82),Z1656,Z1656⟩,Z2874⟩,⟨⟨Z191,Z4184,Z191,Z191⟩,⟨Z1167,(R Z6360 u82 82),Z1167,Z1167⟩,⟨(R u104 (R u101 Z1986 101) 104),Z7480,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u121 Z3138 121)⟩,⟨⟨Z565,(R Z4696 u120 120),Z565,Z565⟩,⟨(R u91 Z1381 91),(R Z6750 u82 82),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u110 Z2371 110),Z7846,(R u110 Z2371 110),(R u110 Z2371 110)⟩,Z3297⟩,⟨⟨Z725,Z4907,Z725,Z725⟩,⟨Z1528,Z6982,Z1528,Z1528⟩,Z2639,Z3512⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1011 u52 52),(R (R Z6073 u44 44) u108 108),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1752,(R Z7310 u82 82),Z1752,Z1752⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z321 u8 8),Z4364,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1206,(R (R Z6468 u44 44) u108 108),Z1206,Z1206⟩,⟨(R u57 Z2074 57),(R Z7522 u82 82),(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3193⟩,⟨⟨(R Z617 u108 108),(R (R Z4740 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1399 27),Z6782,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2409,Z3339⟩,⟨⟨Z761,Z5102,Z761,Z761⟩,⟨Z1547,(R (R Z7046 u44 44) u108 108),Z1547,Z1547⟩,(R (R u116 Z2699 116) u120 120),Z3578⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z6179 u82 82),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1817,(R (R Z7378 u44 44) u108 108),Z1817,Z1817⟩,(R u57 Z2956 57)⟩,⟨⟨Z459,Z4488,Z459,Z459⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z6576 u44 44) u108 108),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u110 Z2162 110),(R (R Z7653 u44 44) u108 108),(R u110 Z2162 110),(R u110 Z2162 110)⟩,Z3233⟩,⟨⟨Z672,(R (R Z4784 u8 8) u72 72),Z672,Z672⟩,⟨(R Z1469 u21 21),(R (R Z6832 u44 44) u108 108),(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R u110 Z2477 110),Z3385⟩,⟨⟨Z796,Z5587,Z796,Z796⟩,⟨(R u91 Z1580 91),(R Z7083 u82 82),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2764,Z3637⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4012 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1117 u21 21),(R Z6293 u82 82),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7437 u44 44) u108 108),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z508,Z4588,Z508,Z508⟩,⟨Z1331,Z6715,Z1331,Z1331⟩,⟨(R u37 Z2291 37),(R (R Z7752 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3274⟩,⟨⟨Z703,(R (R Z4828 u8 8) u72 72),Z703,Z703⟩,⟨Z1505,Z6882,Z1505,Z1505⟩,(R u116 Z2568 116),Z3447⟩,⟨⟨(R Z828 u72 72),Z5958,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1626,(R (R Z7155 u44 44) u108 108),Z1626,Z1626⟩,Z2811,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3811,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z945 27),(R (R Z6003 u44 44) u108 108),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7238,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4240 u120 120),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1178 85),(R (R (R Z6374 u44 44) u82 82) u108 108),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1996 101),Z7488,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z582,(R Z4712 u120 120),Z582,Z582⟩,⟨(R u91 Z1385 91),Z6761,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u110 (R Z2380 u102 102) 110),Z3306⟩,⟨⟨Z729,Z4925,Z729,Z729⟩,⟨Z1533,Z7000,Z1533,Z1533⟩,(R u116 Z2681 116),Z3546⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨(R Z1015 u52 52),Z6100,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1763 u102 102),(R Z7318 u82 82),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u121 Z2944 121)⟩,⟨⟨Z326,Z4412,Z326,Z326⟩,⟨Z1214,(R (R Z6506 u44 44) u108 108),Z1214,Z1214⟩,⟨(R u121 Z2102 121),(R (R (R Z7532 u44 44) u82 82) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3197⟩,⟨⟨Z639,(R (R (R Z4747 u8 8) u72 72) u120 120),Z639,Z639⟩,⟨(R u27 Z1404 27),(R Z6795 u82 82),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2429,Z3353⟩,⟨⟨Z770,Z5171,Z770,Z770⟩,⟨Z1551,Z7057,Z1551,Z1551⟩,(R u37 Z2708 37),Z3598⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z6205 u44 44) u108 108),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u104 Z1845 104),Z7390,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u121 Z2976 121)⟩,⟨⟨Z472,Z4512,Z472,Z472⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6633 u44 44) u108 108),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2181,(R (R Z7672 u44 44) u108 108),Z2181,Z2181⟩,Z3262⟩,⟨⟨Z677,(R (R Z4800 u8 8) u72 72),Z677,Z677⟩,⟨Z1476,(R (R Z6849 u44 44) u108 108),Z1476,Z1476⟩,(R u57 Z2497 57),Z3412⟩,⟨⟨(R Z802 u8 8),Z5637,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1590 91),(R (R (R Z7088 u44 44) u82 82) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2776 u38 38),Z3644⟩⟩,⟨⟨⟨Z141,(R (R Z4028 u8 8) u72 72),Z141,Z141⟩,⟨(R u85 Z1129 85),Z6301,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1898 101),Z7448,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z512,Z4620,Z512,Z512⟩,⟨(R Z1355 u82 82),Z6722,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u110 (R u101 Z2311 101) 110),(R (R Z7777 u44 44) u108 108),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,Z3278⟩,⟨⟨(R u110 Z707 110),(R (R Z4858 u8 8) u72 72),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1511,(R (R Z6910 u44 44) u108 108),Z1511,Z1511⟩,(R u116 Z2579 116),Z3470⟩,⟨⟨(R Z852 u21 21),Z5968,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1631,Z7178,Z1631,Z1631⟩,Z2830,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3817,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z980 91),Z6011,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7258 u44 44) u108 108),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u121 Z2930 121)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4304,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1184,(R Z6398 u82 82),Z1184,Z1184⟩,⟨(R u101 Z2000 101),(R (R (R Z7505 u44 44) u82 82) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z3173⟩,⟨⟨Z596,Z4728,Z596,Z596⟩,⟨(R u91 Z1390 91),Z6768,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2388,(R Z3315 u120 120)⟩,⟨⟨Z739,Z4936,Z739,Z739⟩,⟨Z1537,(R (R Z7020 u44 44) u108 108),Z1537,Z1537⟩,(R u116 Z2688 116),Z3564⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 Z1034 116),(R (R Z6141 u44 44) u108 108),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1787,(R (R Z7346 u44 44) u108 108),Z1787,Z1787⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z4444,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R Z1224 u8 8),(R (R Z6543 u44 44) u108 108),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2126,(R (R (R Z7550 u44 44) u82 82) u108 108),Z2126,Z2126⟩,(R u110 Z3201 110)⟩,⟨⟨Z644,(R (R Z4752 u8 8) u72 72),Z644,Z644⟩,⟨(R u91 Z1424 91),(R Z6803 u82 82),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2445,Z3372⟩,⟨⟨Z775,Z5431,Z775,Z775⟩,⟨(R u27 Z1558 27),Z7067,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u101 Z2734 101),Z3613⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3980 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1108,Z6234,Z1108,Z1108⟩,⟨(R u104 Z1851 104),(R (R (R Z7404 u44 44) u82 82) u108 108),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u121 Z2980 121)⟩,⟨⟨Z481,Z4532,Z481,Z481⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6645 u44 44) u108 108),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2217 u108 108),Z7703,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3266⟩,⟨⟨Z685,(R (R (R Z4809 u8 8) u72 72) u120 120),Z685,Z685⟩,⟨(R u85 Z1487 85),(R (R Z6864 u44 44) u108 108),(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2541,Z3432⟩,⟨⟨Z813,(R Z5747 u120 120),Z813,Z813⟩,⟨(R u91 Z1597 91),(R (R Z7111 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2784,Z3661⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4044 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1136,Z6313,Z1136,Z1136⟩,⟨Z1958,Z7456,Z1958,Z1958⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z544 91),(R Z4660 u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1362 27),Z6729,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u101 Z2320 101),Z7789,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3282⟩,⟨⟨Z711,(R (R Z4867 u8 8) u72 72),Z711,Z711⟩,⟨Z1518,Z6929,Z1518,Z1518⟩,Z2594,Z3489⟩,⟨⟨Z890,(R Z5974 u82 82),Z890,Z890⟩,⟨Z1644,Z7192,Z1644,Z1644⟩,(R Z2854 u120 120),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z995,Z6026,Z995,Z995⟩,⟨Z1726,(R (R Z7277 u44 44) u108 108),Z1726,Z1726⟩,(R u121 Z2934 121)⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4328,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1190 85),Z6457,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120),(R (R (R Z7515 u44 44) u82 82) u108 108),(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120)⟩,Z3186⟩,⟨⟨(R Z613 u108 108),(R (R Z4735 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1395 27),Z6774,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2395,Z3321⟩,⟨⟨Z753,Z5065,Z753,Z753⟩,⟨Z1543,Z7037,Z1543,Z1543⟩,(R (R u116 Z2695 116) u120 120),Z3570⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1072 85),Z6150,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1812,Z7359,Z1812,Z1812⟩,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z434 65),Z4464,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1229,Z6568,Z1229,Z1229⟩,⟨(R u110 Z2150 110),Z7633,(R u110 Z2150 110),(R u110 Z2150 110)⟩,Z3206⟩,⟨⟨(R Z668 u69 69),(R (R Z4767 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1428 91),Z6826,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u104 Z2469 104),Z3378⟩,⟨⟨Z780,Z5443,Z780,Z780⟩,⟨(R u27 Z1565 27),Z7072,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u101 (R u85 Z2742 85) 101),Z3620⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3996 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1112,(R (R Z6268 u44 44) u108 108),Z1112,Z1112⟩,⟨(R u116 Z1860 116),(R Z7410 u82 82),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z489,Z4548,Z489,Z489⟩,⟨Z1324,(R (R Z6650 u44 44) u108 108),Z1324,Z1324⟩,⟨Z2222,(R (R Z7717 u44 44) u108 108),Z2222,Z2222⟩,Z3270⟩,⟨⟨Z699,(R (R Z4815 u8 8) u72 72),Z699,Z699⟩,⟨Z1501,Z6875,Z1501,Z1501⟩,Z2560,Z3441⟩,⟨⟨(R Z824 u72 72),(R Z5870 u120 120),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1620,Z7132,Z1620,Z1620⟩,(R (R Z2803 u102 102) u120 120),Z3670⟩⟩,⟨⟨⟨Z187,Z4116,Z187,Z187⟩,⟨Z1148,Z6329,Z1148,Z1148⟩,⟨(R u37 Z1972 37),(R (R Z7469 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z3123 57)⟩,⟨⟨(R u91 Z554 91),(R Z4680 u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1377 27),Z6743,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u110 Z2359 110),(R (R Z7826 u44 44) u108 108),(R u110 Z2359 110),(R u110 Z2359 110)⟩,Z3289⟩,⟨⟨(R u110 Z716 110),(R (R Z4901 u8 8) u72 72),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1523,(R (R (R Z6952 u44 44) u82 82) u108 108),Z1523,Z1523⟩,(R u116 Z2621 116),Z3496⟩,⟨⟨Z901,Z5986,Z901,Z901⟩,⟨Z1652,(R Z7204 u82 82),Z1652,Z1652⟩,Z2858,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3789,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z909,Z5995,Z909,Z909⟩,⟨Z1657,(R Z7213 u82 82),Z1657,Z1657⟩,(R (R Z2884 u40 40) u52 52)⟩,⟨⟨(R Z192 u72 72),Z4204,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1170 u21 21),(R Z6362 u82 82),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z7481,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R u121 Z3142 121)⟩,⟨⟨Z570,Z4700,Z570,Z570⟩,⟨(R u91 Z1382 91),Z6753,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u110 (R Z2376 u102 102) 110),Z3300⟩,⟨⟨Z726,Z4908,Z726,Z726⟩,⟨Z1529,(R (R Z6985 u44 44) u108 108),Z1529,Z1529⟩,Z2646,Z3528⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3839,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1012 u52 52),(R (R Z6074 u44 44) u108 108),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R Z1759 u102 102),(R Z7311 u82 82),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z322 u8 8),Z4368,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1208,Z6496,Z1208,Z1208⟩,⟨(R u121 Z2093 121),(R (R (R Z7524 u44 44) u82 82) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u110 Z3194 110)⟩,⟨⟨Z618,(R (R Z4741 u8 8) u72 72),Z618,Z618⟩,⟨(R u27 Z1401 27),(R (R Z6786 u44 44) u108 108),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2414,Z3341⟩,⟨⟨Z764,Z5116,Z764,Z764⟩,⟨Z1548,Z7050,Z1548,Z1548⟩,Z2700,Z3579⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z6180 u82 82),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1818,(R (R Z7380 u44 44) u108 108),Z1818,Z1818⟩,(R u121 Z2973 121)⟩,⟨⟨Z460,(R Z4500 u120 120),Z460,Z460⟩,⟨(R (R Z1252 u72 72) u120 120),Z6581,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2163,(R (R Z7668 u44 44) u108 108),Z2163,Z2163⟩,Z3258⟩,⟨⟨Z673,(R (R Z4786 u8 8) u72 72),Z673,Z673⟩,⟨Z1470,Z6837,Z1470,Z1470⟩,(R u104 Z2481 104),Z3386⟩,⟨⟨(R Z798 u8 8),Z5596,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1584 91),(R Z7084 u82 82),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2766,Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4016 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1123 85),(R Z6294 u82 82),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1894 101),Z7441,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z509,(R Z4608 u120 120),Z509,Z509⟩,⟨Z1345,(R Z6717 u82 82),Z1345,Z1345⟩,⟨(R u110 (R u101 Z2304 101) 110),(R (R Z7753 u44 44) u108 108),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,Z3275⟩,⟨⟨(R u110 Z704 110),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1506,Z6883,Z1506,Z1506⟩,(R u116 Z2570 116),Z3449⟩,⟨⟨(R Z829 u72 72),Z5964,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1627,(R (R Z7156 u44 44) u108 108),Z1627,Z1627⟩,Z2813,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3813,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z954 27),(R (R Z6004 u44 44) u108 108),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7241 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u57 Z2923 57)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4272,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1180,(R (R (R Z6375 u44 44) u82 82) u108 108),Z1180,Z1180⟩,⟨(R u101 Z1997 101),(R Z7501 u82 82),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z3155⟩,⟨⟨(R Z588 u44 44),(R Z4716 u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1387 91),Z6762,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u110 (R Z2381 u102 102) 110),Z3309⟩,⟨⟨Z731,Z4926,Z731,Z731⟩,⟨Z1534,(R (R Z7002 u44 44) u108 108),Z1534,Z1534⟩,(R u116 Z2682 116),Z3550⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 Z1022 116),Z6106,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1765,Z7333,Z1765,Z1765⟩,(R u121 Z2945 121)⟩,⟨⟨Z346,Z4420,Z346,Z346⟩,⟨Z1216,(R (R Z6508 u44 44) u108 108),Z1216,Z1216⟩,⟨(R u121 Z2106 121),(R Z7534 u82 82),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u110 Z3198 110)⟩,⟨⟨Z640,(R (R Z4748 u8 8) u72 72),Z640,Z640⟩,⟨(R u91 Z1421 91),(R Z6796 u82 82),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2430,Z3355⟩,⟨⟨Z772,Z5177,Z772,Z772⟩,⟨Z1552,Z7058,Z1552,Z1552⟩,(R u37 Z2714 37),Z3602⟩⟩,⟨⟨⟨Z88,Z3890,Z88,Z88⟩,⟨Z1095,(R (R Z6206 u44 44) u108 108),Z1095,Z1095⟩,⟨(R u116 Z1847 116),Z7397,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u121 Z2977 121)⟩,⟨⟨Z475,Z4520,Z475,Z475⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6636 u44 44) u108 108),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2193 u44 44),(R (R Z7690 u44 44) u108 108),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3263⟩,⟨⟨Z679,(R (R Z4802 u8 8) u72 72),Z679,Z679⟩,⟨(R u85 Z1481 85),Z6851,(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2511,Z3413⟩,⟨⟨(R Z803 u8 8),(R Z5649 u120 120),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1591 91),(R Z7090 u82 82),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2777 u38 38),Z3645⟩⟩,⟨⟨⟨Z161,(R (R Z4032 u8 8) u72 72),Z161,Z161⟩,⟨(R u85 Z1130 85),Z6305,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1899 101),Z7451,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u116 Z3096 116)⟩,⟨⟨(R u27 Z518 27),(R Z4636 u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1356,(R (R Z6724 u44 44) u108 108),Z1356,Z1356⟩,⟨(R u101 Z2313 101),(R (R Z7779 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3279⟩,⟨⟨Z708,(R (R Z4862 u8 8) u72 72),Z708,Z708⟩,⟨Z1512,(R Z6918 u82 82),Z1512,Z1512⟩,(R u116 Z2581 116),Z3472⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5969,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1635,(R (R Z7181 u44 44) u108 108),Z1635,Z1635⟩,Z2831,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3820,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,Z6012,Z989,Z989⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7273 u44 44) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4308,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1186 85),(R Z6400 u82 82),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u120 120),(R Z7509 u82 82),(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120)⟩,(R Z3179 u46 46)⟩,⟨⟨Z602,Z4732,Z602,Z602⟩,⟨(R u91 Z1391 91),Z6769,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2389,(R Z3316 u120 120)⟩,⟨⟨Z742,Z4980,Z742,Z742⟩,⟨Z1539,(R (R Z7021 u44 44) u108 108),Z1539,Z1539⟩,(R u116 Z2689 116),Z3566⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 Z1035 116),(R (R Z6142 u44 44) u108 108),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1788,Z7353,Z1788,Z1788⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z352 u69 69),Z4448,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1225 u8 8),(R (R Z6544 u44 44) u108 108),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2138 u44 44) u46 46),(R (R (R Z7551 u44 44) u82 82) u108 108),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,Z3202⟩,⟨⟨Z660,(R (R Z4753 u8 8) u72 72),Z660,Z660⟩,⟨(R u91 Z1425 91),(R Z6804 u82 82),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R (R Z2458 u44 44) u46 46),Z3373⟩,⟨⟨Z776,Z5432,Z776,Z776⟩,⟨(R u27 Z1559 27),(R Z7068 u82 82),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u101 (R u85 Z2736 85) 101),Z3614⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3984 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1109,(R Z6237 u82 82),Z1109,Z1109⟩,⟨(R u116 Z1854 116),(R Z7406 u82 82),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z2981 121)⟩,⟨⟨Z482,Z4536,Z482,Z482⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6646 u44 44) u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2219 u108 108),(R (R Z7713 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3267⟩,⟨⟨Z688,(R (R Z4810 u8 8) u72 72),Z688,Z688⟩,⟨(R u85 Z1493 85),(R (R Z6866 u44 44) u108 108),(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2547,Z3433⟩,⟨⟨Z816,Z5750,Z816,Z816⟩,⟨(R u91 Z1598 91),Z7115,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2797,Z3663⟩⟩,⟨⟨⟨Z165,(R (R Z4048 u8 8) u72 72),Z165,Z165⟩,⟨Z1137,(R (R Z6321 u44 44) u108 108),Z1137,Z1137⟩,⟨(R u37 Z1969 37),Z7458,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u91 Z546 91),Z4664,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1364 27),Z6730,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2322 101),Z7794,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3283⟩,⟨⟨(R u110 Z712 110),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1519,(R (R Z6939 u44 44) u108 108),Z1519,Z1519⟩,Z2606,Z3491⟩,⟨⟨Z894,(R Z5976 u82 82),Z894,Z894⟩,⟨Z1646,(R (R Z7195 u44 44) u108 108),Z1646,Z1646⟩,(R Z2855 u120 120),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1000,Z6028,Z1000,Z1000⟩,⟨(R Z1734 u38 38),(R (R Z7300 u44 44) u108 108),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u121 Z2935 121)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4348,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1199,(R (R Z6465 u44 44) u108 108),Z1199,Z1199⟩,⟨(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),(R Z7517 u82 82),(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120)⟩,(R u110 Z3187 110)⟩,⟨⟨(R Z614 u108 108),(R (R Z4736 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1396 27),Z6777,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2398,Z3322⟩,⟨⟨Z755,Z5066,Z755,Z755⟩,⟨Z1544,Z7038,Z1544,Z1544⟩,(R (R u116 Z2696 116) u120 120),Z3572⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1073 85),Z6170,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1813,Z7360,Z1813,Z1813⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z437 65),Z4468,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1232,(R (R Z6573 u44 44) u108 108),Z1232,Z1232⟩,⟨Z2152,(R (R Z7636 u44 44) u108 108),Z2152,Z2152⟩,Z3211⟩,⟨⟨(R Z669 u69 69),(R (R Z4771 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1429 91),Z6827,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u104 Z2470 104),Z3380⟩,⟨⟨Z783,Z5452,Z783,Z783⟩,⟨(R u27 Z1566 27),Z7073,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u101 (R u85 Z2745 85) 101),Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4000 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1113,Z6274,Z1113,Z1113⟩,⟨(R u116 (R u104 Z1863 104) 116),Z7424,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z501,Z4552,Z501,Z501⟩,⟨Z1328,(R (R Z6652 u44 44) u108 108),Z1328,Z1328⟩,⟨Z2276,(R (R Z7734 u44 44) u108 108),Z2276,Z2276⟩,Z3271⟩,⟨⟨Z700,(R (R (R Z4822 u8 8) u72 72) u120 120),Z700,Z700⟩,⟨Z1502,Z6876,Z1502,Z1502⟩,(R Z2562 u52 52),Z3443⟩,⟨⟨(R Z825 u72 72),(R Z5871 u120 120),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1621,Z7134,Z1621,Z1621⟩,(R Z2804 u102 102),Z3708⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4120,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1154,Z6339,Z1154,Z1154⟩,⟨(R u37 Z1973 37),(R (R Z7471 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z555 91),Z4684,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1378 91),Z6745,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u110 Z2361 110),(R (R Z7830 u44 44) u108 108),(R u110 Z2361 110),(R u110 Z2361 110)⟩,Z3291⟩,⟨⟨(R u110 Z717 110),(R (R Z4902 u8 8) u72 72),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1525,(R Z6956 u82 82),Z1525,Z1525⟩,(R u116 Z2623 116),Z3508⟩,⟨⟨Z904,Z5988,Z904,Z904⟩,⟨Z1653,(R Z7205 u82 82),Z1653,Z1653⟩,Z2861,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3792,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z938 27),(R (R Z6001 u44 44) u108 108),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1658,Z7228,Z1658,Z1658⟩,(R u57 Z2915 57)⟩,⟨⟨(R Z193 u72 72),Z4212,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u85 Z1176 85),(R Z6364 u82 82),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z7486,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R u121 Z3143 121)⟩,⟨⟨Z576,Z4704,Z576,Z576⟩,⟨(R u91 Z1383 91),(R (R Z6757 u44 44) u108 108),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u110 (R Z2377 u102 102) 110),Z3302⟩,⟨⟨Z727,Z4910,Z727,Z727⟩,⟨Z1530,Z6989,Z1530,Z1530⟩,(R u116 Z2675 116),Z3536⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3840,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1013 u52 52),(R (R Z6076 u44 44) u108 108),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1760 u102 102),(R (R (R Z7313 u44 44) u82 82) u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z323 u8 8),Z4380,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1210,Z6497,Z1210,Z1210⟩,⟨(R u121 Z2096 121),(R Z7526 u82 82),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3195⟩,⟨⟨Z619,(R (R Z4742 u8 8) u72 72),Z619,Z619⟩,⟨(R u27 Z1402 27),Z6790,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2415,Z3351⟩,⟨⟨Z765,Z5139,Z765,Z765⟩,⟨Z1549,Z7052,Z1549,Z1549⟩,(R u37 Z2703 37),Z3589⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z6194,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1822,(R (R Z7381 u44 44) u108 108),Z1822,Z1822⟩,(R u121 Z2974 121)⟩,⟨⟨Z463,Z4504,Z463,Z463⟩,⟨(R (R Z1253 u72 72) u120 120),Z6597,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R Z2167 u108 108),(R (R Z7670 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,Z3259⟩,⟨⟨Z674,(R (R Z4789 u8 8) u72 72),Z674,Z674⟩,⟨(R Z1473 u21 21),(R (R Z6841 u44 44) u108 108),(R Z1473 u21 21),(R Z1473 u21 21)⟩,(R u57 Z2490 57),Z3388⟩,⟨⟨(R Z799 u8 8),Z5599,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1585 91),(R Z7085 u82 82),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2768,Z3641⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4020 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1124 85),(R Z6295 u82 82),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1895 101),Z7442,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z510,Z4612,Z510,Z510⟩,⟨Z1346,Z6719,Z1346,Z1346⟩,⟨(R u110 (R u101 Z2307 101) 110),Z7760,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,Z3276⟩,⟨⟨Z705,(R (R Z4856 u8 8) u72 72),Z705,Z705⟩,⟨Z1507,(R (R Z6894 u44 44) u108 108),Z1507,Z1507⟩,Z2573,Z3456⟩,⟨⟨Z830,Z5965,Z830,Z830⟩,⟨Z1628,(R (R Z7157 u44 44) u108 108),Z1628,Z1628⟩,Z2827,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3814,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z967 91),Z6009,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7250 u44 44) u108 108),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u57 Z2925 57)⟩,⟨⟨Z247,Z4288,Z247,Z247⟩,⟨Z1182,(R (R (R Z6376 u44 44) u82 82) u108 108),Z1182,Z1182⟩,⟨(R u101 Z1998 101),(R Z7502 u82 82),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z3158⟩,⟨⟨(R Z590 u44 44),(R Z4720 u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1388 91),(R Z6765 u82 82),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2382,(R Z3311 u120 120)⟩,⟨⟨Z733,Z4932,Z733,Z733⟩,⟨Z1535,(R (R Z7017 u44 44) u108 108),Z1535,Z1535⟩,(R u116 Z2683 116),Z3551⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 Z1025 116),Z6112,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1773,(R (R Z7336 u44 44) u108 108),Z1773,Z1773⟩,Z2946⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z4424,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1219,(R (R Z6541 u44 44) u108 108),Z1219,Z1219⟩,⟨Z2112,(R (R (R Z7547 u44 44) u82 82) u108 108),Z2112,Z2112⟩,Z3199⟩,⟨⟨Z642,(R (R Z4749 u8 8) u72 72),Z642,Z642⟩,⟨(R u91 Z1422 91),(R Z6797 u82 82),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2432,Z3357⟩,⟨⟨Z773,Z5220,Z773,Z773⟩,⟨Z1553,Z7059,Z1553,Z1553⟩,(R u101 Z2729 101),Z3603⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3891,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1106,(R (R Z6207 u44 44) u108 108),Z1106,Z1106⟩,⟨Z1848,(R Z7401 u82 82),Z1848,Z1848⟩,(R u121 Z2978 121)⟩,⟨⟨Z478,Z4524,Z478,Z478⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6642 u44 44) u108 108),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2194 u44 44),Z7694,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3264⟩,⟨⟨Z682,(R (R Z4805 u8 8) u72 72),Z682,Z682⟩,⟨(R u85 Z1482 85),Z6854,(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u121 Z2516 121),Z3415⟩,⟨⟨Z809,Z5651,Z809,Z809⟩,⟨(R u91 Z1592 91),(R Z7092 u82 82),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2778 u38 38),Z3652⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z4036 u8 8) u72 72) u120 120),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1131 85),Z6306,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1901 101),Z7452,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u27 Z522 27),Z4644,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1357 u82 82),Z6726,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u101 Z2316 101),(R (R Z7780 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3280⟩,⟨⟨Z709,(R (R (R Z4864 u8 8) u72 72) u120 120),Z709,Z709⟩,⟨Z1513,Z6922,Z1513,Z1513⟩,Z2584,Z3483⟩,⟨⟨Z884,Z5970,Z884,Z884⟩,⟨Z1640,Z7187,Z1640,Z1640⟩,Z2850,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z990,Z6020,Z990,Z990⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7275 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z272 u38 38),Z4312,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1187 85),Z6449,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),(R Z7512 u82 82),(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,Z3180⟩,⟨⟨Z605,(R (R Z4733 u8 8) u72 72),Z605,Z605⟩,⟨(R u91 Z1392 91),Z6770,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2392,Z3317⟩,⟨⟨Z744,Z5003,Z744,Z744⟩,⟨Z1540,Z7028,Z1540,Z1540⟩,(R u116 Z2693 116),Z3568⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1036 u82 82),(R (R Z6143 u44 44) u108 108),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1789,(R (R Z7355 u44 44) u108 108),Z1789,Z1789⟩,(R u57 Z2950 57)⟩,⟨⟨Z406,(R Z4456 u120 120),Z406,Z406⟩,⟨(R Z1227 u8 8),Z6558,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2140 u44 44) u46 46),(R Z7559 u82 82),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,(R u110 Z3203 110)⟩,⟨⟨(R Z665 u69 69),(R (R Z4757 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1426 91),(R (R Z6822 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u110 (R u104 Z2463 104) 110),Z3375⟩,⟨⟨Z777,Z5433,Z777,Z777⟩,⟨(R u27 Z1560 27),Z7070,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u101 Z2738 101),Z3616⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3988 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1110,Z6254,Z1110,Z1110⟩,⟨(R u116 (R u104 Z1856 104) 116),(R Z7408 u82 82),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,(R u121 Z2982 121)⟩,⟨⟨Z484,(R Z4540 u120 120),Z484,Z484⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6647 u44 44) u108 108),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2220 u108 108),(R (R Z7715 u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3268⟩,⟨⟨(R Z694 u46 46),(R (R Z4812 u8 8) u72 72),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1496,(R (R Z6867 u44 44) u108 108),Z1496,Z1496⟩,Z2558,Z3437⟩,⟨⟨Z819,(R Z5849 u120 120),Z819,Z819⟩,⟨Z1606,(R (R Z7121 u44 44) u108 108),Z1606,Z1606⟩,(R (R Z2800 u102 102) u120 120),Z3666⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4108 u120 120),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1141,(R (R Z6322 u44 44) u108 108),Z1141,Z1141⟩,⟨(R u37 Z1970 37),Z7459,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z548 91),Z4668,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1368 27),Z6736,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u110 Z2356 110),(R (R Z7824 u44 44) u108 108),(R u110 Z2356 110),(R u110 Z2356 110)⟩,Z3284⟩,⟨⟨(R u110 Z713 110),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1521,(R Z6948 u82 82),Z1521,Z1521⟩,(R Z2616 u52 52),Z3493⟩,⟨⟨Z896,Z5984,Z896,Z896⟩,⟨Z1647,Z7199,Z1647,Z1647⟩,(R Z2856 u120 120),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1001,Z6064,Z1001,Z1001⟩,⟨(R Z1735 u38 38),Z7304,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u121 Z2936 121)⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z4356 u120 120),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1201,(R (R Z6466 u44 44) u108 108),Z1201,Z1201⟩,⟨(R u57 Z2067 57),(R Z7519 u82 82),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3188⟩,⟨⟨(R Z615 u108 108),(R (R Z4738 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1397 27),Z6778,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2401,Z3327⟩,⟨⟨Z758,(R Z5069 u120 120),Z758,Z758⟩,⟨Z1545,(R Z7039 u82 82),Z1545,Z1545⟩,(R u116 Z2697 116),Z3575⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1077 85),(R Z6177 u82 82),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1814,(R (R Z7363 u44 44) u108 108),Z1814,Z1814⟩,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z443 65),Z4472,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1249 u120 120),(R (R Z6574 u44 44) u108 108),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u110 Z2160 110),Z7640,(R u110 Z2160 110),(R u110 Z2160 110)⟩,Z3219⟩,⟨⟨(R Z670 u69 69),(R (R Z4773 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1430 91),Z6829,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u110 (R u104 Z2475 104) 110),Z3382⟩,⟨⟨Z789,Z5457,Z789,Z789⟩,⟨(R u27 Z1570 27),(R (R Z7075 u44 44) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u101 (R u85 Z2746 85) 101),Z3633⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4004 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,Z6290,Z1114,Z1114⟩,⟨(R u37 Z1879 37),(R (R Z7427 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z506,(R Z4576 u120 120),Z506,Z506⟩,⟨Z1329,Z6684,Z1329,Z1329⟩,⟨(R u37 Z2287 37),(R (R Z7749 u44 44) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3272⟩,⟨⟨(R u110 Z701 110),(R (R Z4823 u8 8) u72 72),(R u110 Z701 110),(R u110 Z701 110)⟩,⟨Z1503,Z6877,Z1503,Z1503⟩,(R Z2563 u52 52),Z3445⟩,⟨⟨Z826,Z5954,Z826,Z826⟩,⟨Z1622,(R (R Z7138 u44 44) u108 108),Z1622,Z1622⟩,(R (R Z2805 u102 102) u120 120),Z3713⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4176 u120 120),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1156,(R Z6353 u82 82),Z1156,Z1156⟩,⟨(R u37 Z1974 37),(R (R Z7472 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z557 91),Z4688,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1379 91),Z6746,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 Z2367 110),(R (R Z7831 u44 44) u108 108),(R u110 Z2367 110),(R u110 Z2367 110)⟩,Z3293⟩,⟨⟨Z718,(R (R Z4903 u8 8) u72 72),Z718,Z718⟩,⟨Z1526,Z6972,Z1526,Z1526⟩,(R u116 Z2626 116),Z3509⟩,⟨⟨Z905,Z5990,Z905,Z905⟩,⟨Z1654,(R Z7206 u82 82),Z1654,Z1654⟩,Z2863,Z3783⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22672 ok22672)
