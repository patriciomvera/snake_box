import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s23753 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 116561319460904) (lf 1138823) (lf 1138823)) (node (lf 855780697969049742) (lf 81373255860236) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6376104027) (lf 127555160834096) (lf 6376104027) (lf 6376104027)) (lf 140754200363192)) (node (node (lf 14161240211) (lf 1144021520219095098) (lf 14161240211) (lf 14161240211)) (node (lf 4362543145) (lf 6936669404126758780942) (lf 4362543145) (lf 4362543145)) (lf 15369789603) (lf 70927023841393)) (node (node (lf 14832378005) (lf 1135043454868357240) (lf 14832378005) (lf 14832378005)) (node (lf 12953575599) (lf 129752305074196) (lf 12953575599) (lf 12953575599)) (lf 136905372803273) (lf 3408169)) (node (node (lf 55528894341157) (lf 7084387492795500675124) (lf 55528894341157) (lf 55528894341157)) (node (lf 876635) (lf 127554355527716) (lf 876635) (lf 876635)) (lf 70926084202545) (lf 3244397))) (node (node (node (lf 303109) (lf 954870334929666092) (lf 303109) (lf 303109)) (node (lf 4362477613) (lf 6493992581253686394892) (lf 4362477613) (lf 4362477613)) (node (lf 1567320846489067610) (lf 122059079008326) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 68727732019261)) (node (node (lf 1237015) (lf 954873085252239432) (lf 1237015) (lf 1237015)) (node (lf 138001528610971) (lf 96766553096206) (lf 138001528610971) (lf 138001528610971)) (lf 130307766132901) (lf 70926621089857)) (node (node (lf 52229017165839) (lf 1116998268757737512) (lf 52229017165839) (lf 52229017165839)) (node (lf 96718788228421268288241696) (lf 6936768489915630878746) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 68727060930605) (lf 3424567)) (node (node (lf 15503515811) (lf 9150666030031676768320) (lf 15503515811) (lf 15503515811)) (node (lf 8634058124478226382986) (lf 130852890460196) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 141303419347177) (lf 3539321))) (node (node (node (lf 1638552) (lf 1026927929101942830) (lf 1638552) (lf 1638552)) (node (lf 131954281685164) (lf 140746884644876) (lf 131954281685164) (lf 131954281685164)) (lf 140202833862815) (lf 141304224719069)) (node (node (lf 10330428900450345598996) (lf 1117009268907638868) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570810925) (lf 108861181181966) (lf 68723570810925) (lf 68723570810925)) (lf 131407143297191) (lf 141304224686273)) (node (node (lf 8191075032088930599054) (lf 7084333445201925619756) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 141300197695665) (lf 8707601881097975398432) (lf 141300197695665) (lf 141300197695665)) (lf 139104127590573) (lf 3227973)) (node (node (lf 59926672416805) (lf 8855446079352376918102) (lf 59926672416805) (lf 59926672416805)) (node (lf 1071978770998018190) (lf 120958896275516) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8389599349) (lf 878304192119652376))) (node (node (node (lf 7600842271574514024582) (lf 1080971125033140276) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 466967) (lf 127552744914956) (lf 466967) (lf 466967)) (lf 8657838173) (lf 14093889002893577404478)) (node (node (lf 12550660251) (lf 1135030264486920288) (lf 12550660251) (lf 12550660251)) (node (lf 12685058221) (lf 96766955749396) (lf 12685058221) (lf 12685058221)) (lf 66528037642341) (lf 3260685)) (node (node (lf 106113677910169) (lf 8855446056262632734764) (lf 106113677910169) (lf 106113677910169)) (node (lf 1630279) (lf 120957017227296) (lf 1630279) (lf 1630279)) (lf 132507192058031) (lf 3195229)) (node (node (lf 130303739076749) (lf 5682236762817187397644) (lf 130303739076749) (lf 130303739076749)) (node (lf 120960574963860) (lf 129757136912476) (lf 120960574963860) (lf 120960574963860)) (lf 16980549813) (lf 878307491057238046)))) (node (node (node (node (lf 1204363) (lf 125357412614184) (lf 1204363) (lf 1204363)) (node (lf 1071961176664227982) (lf 84671790792716) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832853203) (lf 8560280138883256778800) (lf 14832853203) (lf 14832853203)) (lf 8523833403)) (node (node (lf 10182836929063844724740) (lf 963877535526600768) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8120639529) (lf 87970459942926) (lf 8120639529) (lf 8120639529)) (lf 8634112179769926238370) (lf 70927023808609)) (node (node (lf 12684796045) (lf 8855446045267516456984) (lf 12684796045) (lf 12684796045)) (node (lf 12819325087) (lf 9445777882225291624468) (lf 12819325087) (lf 12819325087)) (lf 1117024664621449416) (lf 3522857)) (node (node (lf 125906229436579) (lf 8412616116499787612212) (lf 125906229436579) (lf 125906229436579)) (node (lf 1794253) (lf 6936768495413189017636) (lf 1794253) (lf 1794253)) (lf 8657969261) (lf 3482023))) (node (node (node (lf 1237127) (lf 1026927928967725100) (lf 1237127) (lf 1237127)) (node (lf 62126769446953) (lf 8117306059743079727116) (lf 62126769446953) (lf 62126769446953)) (node (lf 139103322218709) (lf 8560280150977884684358) (lf 139103322218709) (lf 139103322218709)) (lf 68726792364093)) (node (node (lf 10268893331) (lf 1035937878545055816) (lf 10268893331) (lf 10268893331)) (node (lf 137451571470490) (lf 120955809267726) (lf 137451571470490) (lf 137451571470490)) (lf 1062977070778040484) (lf 141304359002353)) (node (node (lf 122606352326811) (lf 1080987063388209192) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115691421873) (lf 8560081968405024210970) (lf 106115691421873) (lf 106115691421873)) (lf 13429788191944845590572) (lf 3391803)) (node (node (lf 1035923583015338118) (lf 9372062987713613070400) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 647239) (lf 8781650068370359042084) (lf 647239) (lf 647239)) (lf 1153054011731837160) (lf 3416479))) (node (node (node (lf 1171595) (lf 1135014320159031342) (lf 1171595) (lf 1171595)) (node (lf 11363716799950966136852) (lf 8117360102938608271372) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 9371954918371161194702) (lf 139104664527069)) (node (node (lf 88520954929301) (lf 1026938375871692886) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953559227) (lf 127552879132686) (lf 12953559227) (lf 12953559227)) (lf 1071984270166769830) (lf 141303956119745)) (node (node (lf 1318945) (lf 7084360466799689891884) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545776) (lf 103364830920736) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 9298240007368016167084) (lf 3162439)) (node (node (lf 33538124849165) (lf 9298276029010826690656) (lf 33538124849165) (lf 33538124849165)) (node (lf 1513271053890732104) (lf 140750105870396) (lf 1513271053890732104) (lf 1513271053890732104)) (lf 8389566565) (lf 963877532842246168))) (node (node (node (lf 401423) (lf 864793392365174842) (lf 401423) (lf 401423)) (node (lf 1564857) (lf 8781641047976964751372) (lf 1564857) (lf 1564857)) (lf 12987084341976450695200) (lf 141304358985967)) (node (node (lf 10805797013) (lf 1117018065000661092) (lf 10805797013) (lf 10805797013)) (node (lf 1564735) (lf 122055723565076) (lf 1564735) (lf 1564735)) (lf 57731139051561) (lf 3277077)) (node (node (lf 15100813465) (lf 9150666019036560490540) (lf 15100813465) (lf 15100813465)) (node (lf 127008023060679) (lf 8707854082677108604960) (lf 127008023060679) (lf 127008023060679)) (lf 9372026984762366017742) (lf 3342685)) (node (node (lf 1062946280693858444) (lf 6493893502061884063756) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 129757271130206) (lf 1761367) (lf 1761367)) (lf 9298276040562678857908) (lf 1026927928028200990)))) (node (node (node (node (lf 1597587) (lf 138551552344104) (lf 1597587) (lf 1597587)) (node (lf 3288719405) (lf 6493974566855176880140) (lf 3288719405) (lf 3288719405)) (node (lf 16846151899) (lf 8707908134668730171440) (lf 16846151899) (lf 16846151899)) (lf 16980598971)) (node (node (lf 10268876947) (lf 1035935129564659776) (lf 10268876947) (lf 10268876947)) (node (lf 16711622837) (lf 8707583856803861233678) (lf 16711622837) (lf 16711622837)) (lf 7047258149) (lf 70927023611969)) (node (node (lf 990879889287708812) (lf 8855446048566051340318) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 17114325151) (lf 90170288537626) (lf 17114325151) (lf 17114325151)) (lf 16040960235) (lf 3375413)) (node (node (lf 125356406513826) (lf 8265096210403906191418) (lf 125356406513826) (lf 125356406513826)) (node (lf 1794255) (lf 8781442902787499622436) (lf 1794255) (lf 1794255)) (lf 8657969201) (lf 3539315))) (node (node (node (lf 11208351879) (lf 1135014320024813612) (lf 11208351879) (lf 11208351879)) (node (lf 132503030849709) (lf 103363488743436) (lf 132503030849709) (lf 132503030849709)) (node (lf 9298167940976811344076) (lf 130856648556636) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 114852675792886373586534460)) (node (node (lf 10671546515) (lf 1117002671837872200) (lf 10671546515) (lf 10671546515)) (node (lf 35738222026797) (lf 7305703364793423233038) (lf 35738222026797) (lf 35738222026797)) (lf 1892455) (lf 141304358969537)) (node (node (lf 122606352326799) (lf 1080989262411497512) (lf 122606352326799) (lf 122606352326799)) (node (lf 141300197744801) (lf 127553684439066) (lf 141300197744801) (lf 141300197744801)) (lf 139104127639725) (lf 3375425)) (node (node (lf 89464347826477860678582308) (lf 8855464086054305038408) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7449731143) (lf 120958090969136) (lf 7449731143) (lf 7449731143)) (lf 2056437) (lf 3408255))) (node (node (node (lf 112161729912970) (lf 878307492533633076) (lf 112161729912970) (lf 112161729912970)) (node (lf 103915996881045) (lf 8781442889593360089100) (lf 103915996881045) (lf 103915996881045)) (lf 9371954918370892693662) (lf 9445872513900345131228)) (node (node (lf 101715631349909) (lf 1135024766928781398) (lf 101715631349909) (lf 101715631349909)) (node (lf 139100906021037) (lf 8707908115977032499214) (lf 139100906021037) (lf 139100906021037)) (lf 66527500755045) (lf 9482770506746634698944)) (node (node (lf 6509830175) (lf 8265006130714777223212) (lf 6509830175) (lf 6509830175)) (node (lf 9445602263833815416992) (lf 127554087092256) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 9298240007367613317292) (lf 3211601)) (node (node (lf 103915728511141) (lf 9150621013826612281444) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698602707) (lf 1802332) (lf 14698602707) (lf 14698602707)) (lf 7852564533) (lf 1080971123154092056))) (node (node (node (lf 401441) (lf 963877535123947578) (lf 401441) (lf 401441)) (node (lf 1564823) (lf 9445777877827245113356) (lf 1564823) (lf 1564823)) (lf 141302345474209) (lf 140203773386943)) (node (node (lf 10403094669) (lf 1117019164512288870) (lf 10403094669) (lf 10403094669)) (node (lf 8523358271) (lf 8117360107336654782484) (lf 8523358271) (lf 8523358271)) (lf 136904835916005) (lf 3490073)) (node (node (lf 11208532131) (lf 9372080991117006307372) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 9445732852826087604256) (lf 1646665) (lf 1646665)) (lf 9372026984762097385646) (lf 3375461)) (node (node (lf 91277957943850287122137102) (lf 8117206980551277395980) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609976631495) (lf 140753461313646) (lf 122609976631495) (lf 122609976631495)) (lf 1693423836756607032) (lf 1135014319085289502)))) (node (node (node (node (lf 2483134469) (lf 878304193461829676) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446959) (lf 8191075021639542636556) (lf 62126769446959) (lf 62126769446959)) (node (lf 9224371956933029675162) (lf 127555966140476) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16846119099)) (node (node (lf 14295441557) (lf 1116999922857476160) (lf 14295441557) (lf 14295441557)) (node (lf 1116998273120764056) (lf 90169483231246) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 130307766132963) (lf 70926889525345)) (node (node (lf 990895282853150860) (lf 1080959575597105192) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 70922862567457) (lf 1261594) (lf 70922862567457) (lf 70922862567457)) (lf 16846282987) (lf 3506485)) (node (node (lf 3154452519) (lf 8855446067257749012544) (lf 3154452519) (lf 3154452519)) (node (lf 1925315) (lf 8781541981979301953572) (lf 1925315) (lf 1925315)) (lf 132507192107185) (lf 3424633))) (node (node (node (lf 1245318) (lf 878307492130979886) (lf 1245318) (lf 1245318)) (node (lf 1080969475564880044) (lf 122055186694156) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 69825498701855) (lf 8781650099156684619868) (lf 69825498701855) (lf 69825498701855)) (lf 139105067180253)) (node (node (lf 7895918115861830975622) (lf 1008922877850550356) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860077) (lf 8560081961807954444302) (lf 68723570860077) (lf 68723570860077)) (lf 131407277777123) (lf 141304224751857)) (node (node (lf 122606218076303) (lf 1117024657037197352) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557105825) (lf 6493992592248802672672) (lf 106115557105825) (lf 106115557105825)) (lf 139104396091597) (lf 3522881)) (node (node (lf 10920940896786848227364) (lf 8486511196778003169364) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 13893165199) (lf 130853695766576) (lf 13893165199) (lf 13893165199)) (lf 2056403) (lf 107212584583192))) (node (node (node (lf 783713206178758790) (lf 1008913530995081268) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1098981675520925844) (lf 8781541968785162420236) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 70925010329693) (lf 9335178535360133824700)) (node (node (lf 1269787) (lf 1080987068958376032) (lf 1269787) (lf 1269787)) (node (lf 139101174472885) (lf 6493992585651732906004) (lf 139101174472885) (lf 139101174472885)) (lf 62129454243881) (lf 3547567)) (node (node (lf 6510092321) (lf 9371810775139363586092) (lf 6510092321) (lf 6510092321)) (node (lf 6778691657) (lf 96767761055776) (lf 6778691657) (lf 6778691657)) (lf 69826572574767) (lf 3359063)) (node (node (lf 130304812916909) (lf 9372063014101892137072) (lf 130304812916909) (lf 130304812916909)) (node (lf 1744981) (lf 1949806) (lf 1744981) (lf 1744981)) (lf 16712114389) (lf 107212987236382))) (node (node (node (lf 10134659219) (lf 1080971125435793466) (lf 10134659219) (lf 10134659219)) (node (lf 4362543157) (lf 8117234003248553295886) (lf 4362543157) (lf 4362543157)) (lf 140752589668512) (lf 1153061708313116862)) (node (node (lf 14832328845) (lf 1117024662070427760) (lf 14832328845) (lf 14832328845)) (node (lf 4228243487) (lf 108861583835156) (lf 4228243487) (lf 4228243487)) (lf 136904835915977) (lf 3326235)) (node (node (lf 1351717) (lf 8412616113201252728878) (lf 1351717) (lf 1351717)) (node (lf 860233) (lf 103365099356196) (lf 860233) (lf 860233)) (lf 70926084202605) (lf 3408231)) (node (node (lf 131404458762415) (lf 9445372553860781031436) (lf 131404458762415) (lf 131404458762415)) (node (lf 122060220809366) (lf 8191246178216592326704) (lf 122060220809366) (lf 122060220809366)) (lf 140754200461544) (lf 107214463729704))))) (node (node (node (node (node (lf 1204359) (lf 117660831105064) (lf 1204359) (lf 1204359)) (node (lf 1071961176731410598) (lf 8191020978444014092300) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6241869851) (lf 129754184122416) (lf 6241869851) (lf 6241869851)) (lf 2056315)) (node (node (lf 945840594210685075) (lf 900825487919087680) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 4362543129) (lf 7305604285601620901902) (lf 4362543129) (lf 4362543129)) (lf 15772475619) (lf 70927023841377)) (node (node (lf 12684894349) (lf 1135043458626453624) (lf 12684894349) (lf 12684894349)) (node (lf 12953575583) (lf 140747421515796) (lf 12953575583) (lf 12953575583)) (lf 1117024664621465828) (lf 3424553)) (node (node (lf 88255274414894044227608580) (lf 9297996781644673400884) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1486246157188972554) (lf 129753378816036) (lf 1486246157188972554) (lf 1486246157188972554)) (lf 7584210993) (lf 3309933))) (node (node (node (lf 1105927) (lf 963877534184423468) (lf 1105927) (lf 1105927)) (node (lf 62126769446957) (lf 6936714439023520940044) (lf 62126769446957) (lf 62126769446957)) (node (lf 1567320846287716436) (lf 127556637229126) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 70926889492573)) (node (node (lf 2080579607) (lf 963880284506996808) (lf 2080579607) (lf 2080579607)) (node (lf 104466222637210) (lf 103363622961166) (lf 104466222637210) (lf 104466222637210)) (lf 134705812644005) (lf 70926620958785)) (node (node (lf 52228882915343) (lf 1144019866924613672) (lf 52228882915343) (lf 52228882915343)) (node (lf 96718788228421268288176160) (lf 7305703371390492999706) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 68726792429613) (lf 3473719)) (node (node (lf 11745419399) (lf 9298239982621621616704) (lf 11745419399) (lf 11745419399)) (node (lf 15906611405) (lf 8707854084876131860516) (lf 15906611405) (lf 15906611405)) (lf 132507057856689) (lf 3187075))) (node (node (node (lf 106507) (lf 1035935128356700206) (lf 106507) (lf 106507)) (node (lf 1482805) (lf 6936768482219049484300) (lf 1482805) (lf 1482805)) (lf 140202699612375) (lf 141304224719037)) (node (node (lf 1261038683667218452) (lf 1135023667417153620) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 11658900736126696718380) (lf 9445624756539425865742) (lf 11658900736126696718380) (lf 11658900736126696718380)) (lf 1071984270166999238) (lf 141304224555201)) (node (node (lf 8191210140627843104918) (lf 8264925065921484406828) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197695649) (lf 8781388857392947822624) (lf 141300197695649) (lf 141300197695649)) (lf 130307497500845) (lf 3260741)) (node (node (lf 33538393350157) (lf 9150666047623862812768) (lf 33538393350157) (lf 33538393350157)) (node (lf 794697) (lf 122058407919676) (lf 794697) (lf 794697)) (lf 8121131109) (lf 878307490654584856))) (node (node (node (lf 2214715405) (lf 1116999922052169780) (lf 2214715405) (lf 2214715405)) (node (lf 516135) (lf 130851279847436) (lf 516135) (lf 516135)) (lf 6510321697) (lf 14093889002893577273406)) (node (node (lf 14698143899) (lf 1144037463741677664) (lf 14698143899) (lf 14698143899)) (node (lf 16980091061) (lf 103364025614356) (lf 16980091061) (lf 16980091061)) (lf 62129454227497) (lf 3326221)) (node (node (lf 123705863954585) (lf 9150593961442522431532) (lf 123705863954585) (lf 123705863954585)) (node (lf 56630687899719) (lf 122056528871456) (lf 56630687899719) (lf 56630687899719)) (lf 140203907735759) (lf 3244381)) (node (node (lf 130304812884109) (lf 5903597691702104670220) (lf 130304812884109) (lf 130304812884109)) (node (lf 134154714497172) (lf 130856648556636) (lf 134154714497172) (lf 134154714497172)) (lf 16443547861) (lf 900827138461597726)))) (node (node (node (node (lf 1335435) (lf 126456924258344) (lf 1335435) (lf 1335435)) (node (lf 1450033) (lf 84671790792716) (lf 1450033) (lf 1450033)) (node (lf 16846135515) (lf 8781641067768174051376) (lf 16846135515) (lf 16846135515)) (lf 17114833147)) (node (node (lf 10182981044251920580612) (lf 1008911878976176192) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8120639513) (lf 6493974567954688507918) (lf 8120639513) (lf 8120639513)) (lf 1876069) (lf 70927023808577)) (node (node (lf 14832279693) (lf 8264916051025648255006) (lf 14832279693) (lf 14832279693)) (node (lf 17114325179) (lf 87971265249306) (lf 17114325179) (lf 17114325179)) (lf 1925227) (lf 3359023)) (node (node (lf 125906229502117) (lf 8265096207105371308084) (lf 125906229502117) (lf 125906229502117)) (node (lf 1925325) (lf 96768029491236) (lf 1925325) (lf 1925325)) (lf 7584194609) (lf 3539313))) (node (node (node (lf 1368199) (lf 1035935128222482476) (lf 1368199) (lf 1368199)) (node (lf 7583703081) (lf 8707601870102859120652) (lf 7583703081) (lf 7583703081)) (node (lf 15101305045) (lf 8781650087062056714310) (lf 15101305045) (lf 15101305045)) (lf 114852675792889672658419772)) (node (node (lf 10671562903) (lf 1080973871060746312) (lf 10671562903) (lf 10671562903)) (node (lf 137451705688218) (lf 122055320911886) (lf 137451705688218) (lf 137451705688218)) (lf 1099005867797004452) (lf 141304359002337)) (node (node (lf 88521357582479) (lf 1117015860944044072) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115691421857) (lf 8707655920994969059354) (lf 106115691421857) (lf 106115691421857)) (lf 13429788193594314358828) (lf 3440955)) (node (node (lf 57727649128485) (lf 9372081002112122585152) (lf 57727649128485) (lf 57727649128485)) (node (lf 778319) (lf 103365904662576) (lf 778319) (lf 778319)) (lf 1153054011731837104) (lf 3539325))) (node (node (node (lf 1269899) (lf 1144021519413788718) (lf 1269899) (lf 1269899)) (node (lf 11363716797751741415444) (lf 8191147079233580695564) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 8265145767599913156766) (lf 139104664527037)) (node (node (lf 10268893333) (lf 1035945575126450262) (lf 10268893333) (lf 10268893333)) (node (lf 12685107381) (lf 129751902421006) (lf 12685107381) (lf 12685107381)) (lf 1071983720075411622) (lf 141303419248833)) (node (node (lf 35736342749209) (lf 9297969755648862617644) (lf 35736342749209) (lf 35736342749209)) (node (lf 9445602264933595545760) (lf 1310752) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 8855504637150434525356) (lf 3162443)) (node (node (lf 59927477723173) (lf 9372063005305799114848) (lf 59927477723173) (lf 59927477723173)) (node (lf 5839167571) (lf 1622086) (lf 5839167571) (lf 5839167571)) (lf 8389566549) (lf 1008913529116033048))) (node (node (node (lf 3288604685) (lf 878307492936286266) (lf 3288604685) (lf 3288604685)) (node (lf 1515687) (lf 8781650055176219508748) (lf 1515687) (lf 1515687)) (lf 141302345490653) (lf 141304358887647)) (node (node (lf 10805797005) (lf 1135032463510175844) (lf 10805797005) (lf 10805797005)) (node (lf 4362592315) (lf 127553281785876) (lf 4362592315) (lf 4362592315)) (lf 66528037642281) (lf 3375385)) (node (node (lf 15101075617) (lf 9372026947921477763116) (lf 15101075617) (lf 15101075617)) (node (lf 7896134315035445444742) (lf 9445723845626832846880) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 9372026984762366017710) (lf 3318163)) (node (node (lf 1062952877965025420) (lf 6936615359831718608908) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1540282755446358038) (lf 129757942218856) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 2039929) (lf 1035935127282958366)))) (node (node (node (node (lf 1597603) (lf 139651063988264) (lf 1597603) (lf 1597603)) (node (lf 35737416622121) (lf 6936696424625011425292) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967070875) (lf 8781695110963702595632) (lf 14967070875) (lf 14967070875)) (lf 17114816747)) (node (node (lf 99516071190675) (lf 1080969473014235200) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526425) (lf 90169483231246) (lf 12953526425) (lf 12953526425)) (lf 7852630117) (lf 70926889590897)) (node (node (lf 990895282853200020) (lf 1008900880973791272) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1581121) (lf 8707601877799440515098) (lf 1581121) (lf 1581121)) (lf 15906726115) (lf 3391797)) (node (node (lf 1026919682631049378) (lf 8412616123096857378880) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1925327) (lf 8707709969688055742500) (lf 1925327) (lf 1925327)) (lf 111225898279995991999184944) (lf 3252619))) (node (node (node (lf 13355835527) (lf 1144021519279570988) (lf 13355835527) (lf 13355835527)) (node (lf 132504104607919) (lf 108861046964236) (lf 132504104607919) (lf 132504104607919)) (node (lf 1826911) (lf 140752253354076) (lf 1826911) (lf 1826911)) (lf 141304224768237)) (node (node (lf 14429642899) (lf 1135017070347386952) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311931) (lf 96766553096206) (lf 68723839311931) (lf 68723839311931)) (lf 61029942616135) (lf 141304358904033)) (node (node (lf 122608365609119) (lf 1117018059967332392) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557171377) (lf 140747824168986) (lf 106115557171377) (lf 106115557171377)) (lf 139104396091621) (lf 3408193)) (node (node (lf 10920940892388331929636) (lf 9150666034429723279432) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5302181903) (lf 122057602613296) (lf 5302181903) (lf 5302181903)) (lf 2007267) (lf 3441023))) (node (node (node (lf 1171471) (lf 900827139937992756) (lf 1171471) (lf 1171471)) (node (lf 134702859460773) (lf 8117459182130410602508) (lf 134702859460773) (lf 134702859460773)) (lf 9371950412022486253726) (lf 9445872513900345131196)) (node (node (lf 12416393365) (lf 1026943873429831776) (lf 12416393365) (lf 12416393365)) (node (lf 16980091067) (lf 87970862596116) (lf 16980091067) (lf 16980091067)) (lf 57731273498697) (lf 9482770504547611443392)) (node (node (lf 53330676293663) (lf 8855301941074556616748) (lf 53330676293663) (lf 53330676293663)) (node (lf 1630403) (lf 129753110380576) (lf 1630403) (lf 1630403)) (lf 1957999) (lf 3244369)) (node (node (lf 97318390243469) (lf 9150666049822886068324) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 1818718) (lf 14430134419) (lf 14430134419)) (lf 7852433461) (lf 1116999920173121560))) (node (node (node (lf 1225005489071439884) (lf 1008913531397734458) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 1368215) (lf 81373390077966) (lf 1368215) (lf 1368215)) (lf 140752589668572) (lf 1153061709118554334)) (node (node (lf 12684845205) (lf 1135033563021803622) (lf 12684845205) (lf 12684845205)) (node (lf 4228341807) (lf 8191147083631627206676) (lf 4228341807) (lf 4228341807)) (lf 128108608659657) (lf 3522841)) (node (node (lf 15235063971) (lf 9150422825756193669166) (lf 15235063971) (lf 15235063971)) (node (lf 598087) (lf 8707908125872637149216) (lf 598087) (lf 598087)) (lf 9372022478413690945710) (lf 3391845)) (node (node (lf 97318524477583) (lf 8559928838321111941132) (lf 97318524477583) (lf 97318524477583)) (node (lf 118211661586583) (lf 8707709976285125509168) (lf 118211661586583) (lf 118211661586583)) (lf 1693419988130267192) (lf 1144021518340046878)))) (node (node (node (node (lf 106501) (lf 878307491996762156) (lf 106501) (lf 106501)) (node (lf 7583703087) (lf 8707583855704349605900) (lf 7583703087) (lf 7583703087)) (node (lf 1810525) (lf 130854501072956) (lf 1810525) (lf 1810525)) (lf 9372081034554964132026)) (node (node (lf 117110136316053) (lf 1135012668542779456) (lf 117110136316053) (lf 117110136316053)) (node (lf 1531963) (lf 8117306060842591354894) (lf 1531963) (lf 1531963)) (lf 128108474425509) (lf 70926889525313)) (node (node (lf 1302559) (lf 1008908577555300392) (lf 1302559) (lf 1302559)) (node (lf 70922862469153) (lf 120956614574106) (lf 70922862469153) (lf 70922862469153)) (lf 1941613) (lf 3522869)) (node (node (lf 6912548903) (lf 9150593972437638709312) (lf 6912548903) (lf 6912548903)) (node (lf 1925339) (lf 120957285662756) (lf 1925339) (lf 1925339)) (lf 141303419363561) (lf 3449251))) (node (node (node (lf 13423018118) (lf 954870335063883822) (lf 13423018118) (lf 13423018118)) (node (lf 131953275027628) (lf 127552744914956) (lf 131953275027628) (lf 131953275027628)) (node (lf 69825364418591) (lf 9445732885811436437596) (lf 69825364418591) (lf 69825364418591)) (lf 139105067180221)) (node (node (lf 1253401) (lf 1026937276360065108) (lf 1253401) (lf 1253401)) (node (lf 35738221977645) (lf 103363622961166) (lf 35738221977645) (lf 35738221977645)) (lf 131407277777095) (lf 141304224751841)) (node (node (lf 122606218043535) (lf 1135039055815114792) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197728433) (lf 6936714450018637217824) (lf 141300197728433) (lf 141300197728433)) (lf 139104396091565) (lf 3547567)) (node (node (lf 1417261) (lf 8855446078252865290324) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 140749300564016) (lf 16040845519) (lf 16040845519)) (lf 1859795) (lf 878296495538143256))) (node (node (node (lf 927828394254614662) (lf 1026927929504596020) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1098979476296204436) (lf 9445624755439914237964) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 53332690051105) (lf 9445872510601273245884)) (node (node (lf 10404368998033136959498) (lf 1117015862219309152) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953559213) (lf 90169885884436) (lf 12953559213) (lf 12953559213)) (lf 66527500755017) (lf 3383707)) (node (node (lf 10805829785) (lf 8412616112101741101100) (lf 10805829785) (lf 10805829785)) (node (lf 178126521434116) (lf 8707655924293503942688) (lf 178126521434116) (lf 178126521434116)) (lf 69826438291503) (lf 3490135)) (node (node (lf 130304007577741) (lf 9372081028500401651824) (lf 130304007577741) (lf 130304007577741)) (node (lf 6241820693) (lf 2097280) (lf 6241820693) (lf 6241820693)) (lf 16712114357) (lf 878296495940796446))) (node (node (node (lf 10403094675) (lf 1116999922454822970) (lf 10403094675) (lf 10403094675)) (node (lf 3825639465) (lf 8559955861018387841038) (lf 3825639465) (lf 3825639465)) (lf 140752589652128) (lf 1148555359906676926)) (node (node (lf 14832607387) (lf 1135039056821846128) (lf 14832607387) (lf 14832607387)) (node (lf 8523341871) (lf 8117459186528457113620) (lf 8523341871) (lf 8523341871)) (lf 136905372803301) (lf 3440927)) (node (node (lf 29140078370853) (lf 8855392014166615818286) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638012103) (lf 1343524) (lf 15638012103) (lf 15638012103)) (lf 7584211053) (lf 3457383)) (node (node (lf 131403519221903) (lf 6051198665889813790732) (lf 131403519221903) (lf 131403519221903)) (node (lf 118211594469526) (lf 8560181059691454447664) (lf 118211594469526) (lf 118211594469526)) (lf 1153058410180968632) (lf 107214866432040))))) (node (node (node (node (node (lf 1335431) (lf 123154631229480) (lf 1335431) (lf 1335431)) (node (lf 1071953480082833550) (lf 8781316788803793485836) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6376087579) (lf 130853695766576) (lf 6376087579) (lf 6376087579)) (lf 8523849851)) (node (node (lf 1220629) (lf 900827140743299136) (lf 1220629) (lf 1220629)) (node (lf 8120705081) (lf 84671925010446) (lf 8120705081) (lf 8120705081)) (lf 15504007331) (lf 70927023841345)) (node (node (lf 14832377997) (lf 1144050657881211000) (lf 14832377997) (lf 14832377997)) (node (lf 17114341567) (lf 8781641052375011262484) (lf 17114341567) (lf 17114341567)) (lf 1117020816129425608) (lf 3457321)) (node (node (lf 99517413499043) (lf 8265006135112823734324) (lf 99517413499043) (lf 99517413499043)) (node (lf 1695949) (lf 130852890460196) (lf 1695949) (lf 1695949)) (lf 70926084186217) (lf 3285391))) (node (node (node (lf 4764852231) (lf 1008900883859898412) (lf 4764852231) (lf 4764852231)) (node (lf 7583703085) (lf 7305649320498383061004) (lf 7583703085) (lf 7583703085)) (node (lf 1567320846489067604) (lf 130855172161606) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 70926889492541)) (node (node (lf 5838675991) (lf 1008916280780783688) (lf 5838675991) (lf 5838675991)) (node (lf 137451705696443) (lf 108861181181966) (lf 137451705696443) (lf 137451705696443)) (lf 134706081079461) (lf 70926084087873)) (node (node (lf 86441664369572614550765582) (lf 1026930672914726952) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 96718788228421268019740704) (lf 96767358402586) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 13429788193594314408036) (lf 3506487)) (node (node (lf 15503581351) (lf 9372026958916594040896) (lf 15503581351) (lf 15503581351)) (node (lf 14832738445) (lf 8781641061171104284708) (lf 14832738445) (lf 14832738445)) (lf 141303419347121) (lf 3219847))) (node (node (node (lf 221195) (lf 1080971124630487086) (lf 221195) (lf 221195)) (node (lf 33538661720085) (lf 7305703363693911605260) (lf 33538661720085) (lf 33538661720085)) (lf 122610245099679) (lf 141304224653533)) (node (node (lf 1261038684137005078) (lf 1144030866671910996) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 106115557187765) (lf 120955809267726) (lf 106115557187765) (lf 106115557187765)) (lf 1071984270166999206) (lf 141303956250849)) (node (node (lf 8191210140627843104910) (lf 8855220876281263800364) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 141300197630113) (lf 9445471644047699640352) (lf 141300197630113) (lf 141300197630113)) (lf 139104127393965) (lf 3293509)) (node (node (lf 59927477755949) (lf 9298240000213807661152) (lf 59927477755949) (lf 59927477755949)) (node (lf 925769) (lf 127555966140476) (lf 925769) (lf 925769)) (lf 8121131093) (lf 900827138058944536))) (node (node (node (lf 122893) (lf 1135014320561684532) (lf 122893) (lf 122893)) (node (lf 319511) (lf 140746884644876) (lf 319511) (lf 319511)) (lf 70925010313249) (lf 14093889002892771967038)) (node (node (lf 14698111123) (lf 1035953271707844708) (lf 14698111123) (lf 14698111123)) (node (lf 16980091053) (lf 1212436) (lf 16980091053) (lf 16980091053)) (lf 66527500738633) (lf 3490065)) (node (node (lf 123708011454623) (lf 9298167914032467279916) (lf 123708011454623) (lf 123708011454623)) (node (lf 12027664488512367419398) (lf 129753110380576) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 140203907735727) (lf 3277149)) (node (node (lf 846773498580074636) (lf 6051171644292049518604) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1098999269653364884) (lf 140752253354076) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16443547829) (lf 954870333990141982)))) (node (node (node (node (lf 1597579) (lf 131954482479144) (lf 1597579) (lf 1597579)) (node (lf 26941189365801) (lf 8191048000041778364428) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832853147) (lf 8560289146082511536176) (lf 14832853147) (lf 14832853147)) (lf 16980599019)) (node (node (lf 10182981059645083369476) (lf 1008913531800387648) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953526453) (lf 6936696425724523053070) (lf 12953526453) (lf 12953526453)) (lf 7315726437) (lf 70927023743073)) (node (node (lf 14832607373) (lf 8265006123018195828766) (lf 14832607373) (lf 14832607373)) (node (lf 12819226783) (lf 87971265249306) (lf 12819226783) (lf 12819226783)) (lf 7449976939) (lf 3440943)) (node (node (lf 98967590576290) (lf 8855446060660679245876) (lf 98967590576290) (lf 98967590576290)) (node (lf 1679499) (lf 8117360116132747804708) (lf 1679499) (lf 1679499)) (lf 8657969257) (lf 3359091))) (node (node (node (lf 1630343) (lf 1080971124496269356) (lf 1630343) (lf 1630343)) (node (lf 7583834161) (lf 8781388846397831544844) (lf 7583834161) (lf 7583834161)) (node (lf 16980386013) (lf 122060555403356) (lf 16980386013) (lf 16980386013)) (lf 114852675792889672658288700)) (node (node (lf 10268893319) (lf 1080973874818842696) (lf 10268893319) (lf 10268893319)) (node (lf 1548349) (lf 130851414065166) (lf 1548349) (lf 1548349)) (lf 1099008066820260004) (lf 141304359002305)) (node (node (lf 122606352326807) (lf 1135030259721961512) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115691323553) (lf 108861986488346) (lf 106115691323553) (lf 106115691323553)) (lf 132507057873125) (lf 3326269)) (node (node (lf 57728185999397) (lf 8412670170690432434248) (lf 57728185999397) (lf 57728185999397)) (node (lf 909391) (lf 108863462883376) (lf 909391) (lf 909391)) (lf 1007733) (lf 3359103))) (node (node (node (lf 1155085) (lf 837768496066019380) (lf 1155085) (lf 1155085)) (node (lf 103916265447589) (lf 8560081960708442816524) (lf 103916265447589) (lf 103916265447589)) (lf 9371954918371161194654) (lf 139104664395965)) (node (node (lf 10805780631) (lf 1080981571400237142) (lf 10805780631) (lf 10805780631)) (node (lf 139100906021045) (lf 8707854072781503954958) (lf 139100906021045) (lf 139100906021045)) (lf 1908841) (lf 9482770506747171700960)) (node (node (lf 53328528793625) (lf 7084387488397454164012) (lf 53328528793625) (lf 53328528793625)) (node (lf 9445602264933595480224) (lf 120957017227296) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 9298240007368015970476) (lf 3260747)) (node (node (lf 59926403915789) (lf 9372081019704308629600) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430150867) (lf 120959567364166) (lf 14430150867) (lf 14430150867)) (lf 8389566517) (lf 1026927927625547800))) (node (node (node (lf 270349) (lf 900827140340645946) (lf 270349) (lf 270349)) (node (lf 1515671) (lf 9445732841830971326476) (lf 1515671) (lf 1515671)) (lf 123710025212065) (lf 141304358887615)) (node (node (lf 12684894363) (lf 1144039662764933220) (lf 12684894363) (lf 12684894363)) (node (lf 4362592303) (lf 130851816718356) (lf 4362592303) (lf 4362592303)) (lf 66527500509225) (lf 3408153)) (node (node (lf 123708011454617) (lf 9298276000423524368428) (lf 123708011454617) (lf 123708011454617)) (node (lf 8486430125394151096454) (lf 8707863089876363362336) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8855513644349823500462) (lf 3490145)) (node (node (lf 1062952877763625100) (lf 7305550241306580729868) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1540278906820018198) (lf 140753058660456) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 1693423836756607080) (lf 1080971123556745246)))) (node (node (node (node (lf 873787397950750854) (lf 878297596391964716) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 3288719401) (lf 87970325725196) (lf 3288719401) (lf 3288719401)) (node (lf 14698569883) (lf 8781713125362212110384) (lf 14698569883) (lf 14698569883)) (lf 17114816731)) (node (node (lf 12147925139) (lf 1080971125838446656) (lf 12147925139) (lf 12147925139)) (node (lf 16711688377) (lf 6493992582353198022670) (lf 16711688377) (lf 16711688377)) (lf 7315693605) (lf 70926889590881)) (node (node (lf 990895282853200012) (lf 864786790262095912) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 35738221944865) (lf 96767358402586) (lf 35738221944865) (lf 35738221944865)) (lf 16846266603) (lf 3424565)) (node (node (lf 125356406571173) (lf 8265096213702441074752) (lf 125356406571173) (lf 125356406571173)) (node (lf 1695883) (lf 108862657576996) (lf 1695883) (lf 1695883)) (lf 132507192107241) (lf 3375481))) (node (node (node (lf 13355901063) (lf 878300895061114926) (lf 13355901063) (lf 13355901063)) (node (lf 132504104607917) (lf 1146892) (lf 132504104607917) (lf 132504104607917)) (node (lf 69825498701911) (lf 140752387571806) (lf 69825498701911) (lf 69825498701911)) (lf 141304224768221)) (node (node (lf 10671546503) (lf 1144024269602144328) (lf 10671546503) (lf 10671546503)) (node (lf 33539064504365) (lf 8117360104038119899150) (lf 33539064504365) (lf 33539064504365)) (lf 13208364209916567371814) (lf 141304358904001)) (node (node (lf 87421577519247) (lf 1080990361923141672) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557171361) (lf 8781650062872800903194) (lf 106115557171361) (lf 106115557171361)) (lf 132507057823949) (lf 3440961)) (node (node (lf 10920940896786378440740) (lf 9298239987019668127816) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7449862223) (lf 127555160834096) (lf 7449862223) (lf 7449862223)) (lf 2007251) (lf 3539327))) (node (node (node (lf 3154370575) (lf 954870335466537012) (lf 3154370575) (lf 3154370575)) (node (lf 846777897163456660) (lf 8191246158425383026700) (lf 846777897163456660) (lf 846777897163456660)) (lf 1843297) (lf 9445872513900345000124)) (node (node (lf 12416458905) (lf 1035951072684589152) (lf 12416458905) (lf 12416458905)) (node (lf 106115557138605) (lf 87970862596116) (lf 106115557138605) (lf 106115557138605)) (lf 57731273498665) (lf 9482761497348356702400)) (node (node (lf 4362346521) (lf 9150449846254446313516) (lf 4362346521) (lf 4362346521)) (node (lf 1728707) (lf 130852622024736) (lf 1728707) (lf 1728707)) (lf 69826572574823) (lf 3260753)) (node (node (lf 130304007577765) (lf 9150666050922397696102) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569875) (lf 1900648) (lf 14698569875) (lf 14698569875)) (lf 16980582645) (lf 1135014318682636312))) (node (node (node (lf 1204243) (lf 1026927929907249210) (lf 1204243) (lf 1204243)) (node (lf 104465954029718) (lf 6493920524759159963662) (lf 104465954029718) (lf 104465954029718)) (lf 123709958095008) (lf 1153061709118554302)) (node (node (lf 14832328853) (lf 1144040762276560998) (lf 14832328853) (lf 14832328853)) (node (lf 4228341791) (lf 8560081965106489327636) (lf 4228341791) (lf 4228341791)) (lf 136905372803303) (lf 3162395)) (node (node (lf 15235080355) (lf 8265006131814288850990) (lf 15235080355) (lf 15235080355)) (node (lf 7047028807) (lf 9445804910420125663264) (lf 7047028807) (lf 7047028807)) (lf 1974385) (lf 3457381)) (node (node (lf 131403519221927) (lf 8707502790911056789516) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609976533143) (lf 108863462883376) (lf 122609976533143) (lf 122609976533143)) (lf 141303956283625) (lf 107213926793256)))) (node (node (node (node (lf 2483200005) (lf 900814492802809900) (lf 2483200005) (lf 2483200005)) (node (lf 35737416605737) (lf 8781370831999322030092) (lf 35737416605737) (lf 35737416605737)) (node (lf 68725987057749) (lf 8560280145480326545468) (lf 68725987057749) (lf 68725987057749)) (lf 2072701)) (node (node (lf 14295670933) (lf 1135014321366990912) (lf 14295670933) (lf 14295670933)) (node (lf 11585104751533025091610) (lf 8560027918612425900046) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 130307497681061) (lf 70926889394241)) (node (node (lf 18144022454287) (lf 1008911876090232872) (lf 18144022454287) (lf 18144022454287)) (node (lf 96716463925156082222497824) (lf 122056126218266) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 68727060930661) (lf 3359031)) (node (node (lf 6912598055) (lf 9298167925027583557696) (lf 6912598055) (lf 6912598055)) (node (lf 1794187) (lf 122056797306916) (lf 1794187) (lf 1794187)) (lf 132507192074417) (lf 3473785))) (node (node (node (lf 1638534) (lf 963877534318641198) (lf 1638534) (lf 1638534)) (node (lf 1080969475564880044) (lf 129751768203276) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 140202833862871) (lf 9445777921807710224476) (lf 140202833862871) (lf 140202833862871)) (lf 139105067049149)) (node (node (lf 10330428900450345598996) (lf 1035944475614822484) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723839311925) (lf 8117414147233648443406) (lf 68723839311925) (lf 68723839311925)) (lf 131407277777063) (lf 141304224751809)) (node (node (lf 122608365592719) (lf 1135043453861691432) (lf 122608365592719) (lf 122608365592719)) (node (lf 141300197728417) (lf 90170691190816) (lf 141300197728417) (lf 141300197728417)) (lf 132507057627309) (lf 3178821)) (node (node (lf 33538393350181) (lf 9150593983432754987092) (lf 33538393350181) (lf 33538393350181)) (node (lf 14966972559) (lf 108864268189756) (lf 14966972559) (lf 14966972559)) (lf 137455329886418) (lf 878297595049787416))) (node (node (node (lf 927837190347636870) (lf 1035935128759353396) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 516153) (lf 120955675049996) (lf 516153) (lf 516153)) (lf 8657838175) (lf 2089087)) (node (node (lf 10404369013426299748362) (lf 1117015865977405536) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 139101174472877) (lf 8117306064141126238228) (lf 139101174472877) (lf 139101174472877)) (lf 66527500754985) (lf 3195149)) (node (node (lf 12953329823) (lf 8412724198492798189612) (lf 12953329823) (lf 12953329823)) (node (lf 178127595175940) (lf 103364830920736) (lf 178127595175940) (lf 178127595175940)) (lf 140203907735787) (lf 3539287)) (node (node (lf 103915460010125) (lf 9372081032898448162936) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544308438262509879316) (lf 122060555403356) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16980549861) (lf 878297595452440606))) (node (node (node (lf 14161191059) (lf 1135009370007896122) (lf 14161191059) (lf 14161191059)) (node (lf 3825639449) (lf 84671925010446) (lf 3825639449) (lf 3825639449)) (lf 6913040483) (lf 2105473)) (node (node (lf 10805747853) (lf 1135039060579942512) (lf 10805747853) (lf 10805747853)) (node (lf 8523341855) (lf 120956211920916) (lf 8523341855) (lf 8523341855)) (lf 132506789388489) (lf 3309861)) (node (node (lf 55528357437477) (lf 8855446057362144362542) (lf 55528357437477) (lf 55528357437477)) (node (lf 15570903238) (lf 120957285662756) (lf 15570903238) (lf 15570903238)) (lf 7584211049) (lf 3539303)) (node (node (lf 131403384938639) (lf 81373255860236) (lf 131403384938639) (lf 131403384938639)) (node (lf 122060220711062) (lf 120958090969136) (lf 122060220711062) (lf 122060220711062)) (lf 140754200461496) (lf 107215269134376))))) (node (node (node (node (node (lf 1597575) (lf 123158389325864) (lf 1597575) (lf 1597575)) (node (lf 1071961176731410574) (lf 9445399575458545303564) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14967087323) (lf 8191345257408394657840) (lf 14967087323) (lf 14967087323)) (lf 8389615675)) (node (node (lf 46732801155093) (lf 954870336271843392) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825541145) (lf 9445426598155821203470) (lf 3825541145) (lf 3825541145)) (lf 15772442787) (lf 70927023808625)) (node (node (lf 14832607393) (lf 1144052856904466556) (lf 14832607393) (lf 14832607393)) (node (lf 12819325103) (lf 8781650059574266019860) (lf 12819325103) (lf 12819325103)) (lf 1117024664621465800) (lf 3506473)) (node (node (lf 125905692565667) (lf 9298023803242437673012) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679555) (lf 140748495257636) (lf 1679555) (lf 1679555)) (lf 7584194665) (lf 3457393))) (node (node (node (lf 1171591) (lf 1008913530458210348) (lf 1171591) (lf 1171591)) (node (lf 4362477609) (lf 90169349013516) (lf 4362477609) (lf 4362477609)) (node (lf 14832853205) (lf 140750776959046) (lf 14832853205) (lf 14832853205)) (lf 70926889361469)) (node (node (lf 5838725143) (lf 1026930679290298440) (lf 5838725143) (lf 5838725143)) (node (lf 1126004373065261210) (lf 1163278) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1099008067021611234) (lf 141304359002361)) (node (node (lf 88521357615247) (lf 1008922871206674472) (lf 88521357615247) (lf 88521357615247)) (node (lf 96718788228420168508112928) (lf 8117360110635189665818) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 13429734148749317144620) (lf 3522871)) (node (node (lf 15503515783) (lf 9298276011418640646208) (lf 15503515783) (lf 15503515783)) (node (lf 15906480269) (lf 8707863092075386617892) (lf 15906480269) (lf 15906480269)) (lf 141303419314353) (lf 3391869))) (node (node (node (lf 1155211) (lf 1116999921649516590) (lf 1155211) (lf 1155211)) (node (lf 11363716799950966136868) (lf 96766418878476) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 140202699579551) (lf 141304224653501)) (node (node (lf 1261038684137005076) (lf 1008923977362178134) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 106115557187757) (lf 122055320911886) (lf 106115557187757) (lf 106115557187757)) (lf 1044962122311188646) (lf 141303956250817)) (node (node (lf 8191210140627843072142) (lf 6862999537914772619308) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7121298999747529801888) (lf 96767761055776) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 9298240007368016167116) (lf 3342661)) (node (node (lf 59926672416781) (lf 9372026976508780085344) (lf 59926672416781) (lf 59926672416781)) (node (lf 925793) (lf 129754989428796) (lf 925793) (lf 925793)) (lf 8121131061) (lf 954870333587488792))) (node (node (node (lf 270351) (lf 1144021519816441908) (lf 270351) (lf 270351)) (node (lf 1396149973103722518) (lf 8560280119092047478796) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 8657838113) (lf 14093884496544365527102)) (node (node (lf 8043618172539877081226) (lf 1080989267981631588) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9298023808194401697964) (lf 120956211920916) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 66527500738601) (lf 3227925)) (node (node (lf 12953329817) (lf 9371954890327439704108) (lf 12953329817) (lf 12953329817)) (node (lf 12027736546106405347334) (lf 8191345248612301635616) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 140203773452463) (lf 3293533)) (node (node (lf 1062952877965025444) (lf 78074720927756) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 134155184283796) (lf 127558247841886) (lf 134155184283796) (lf 134155184283796)) (lf 16443416757) (lf 1008913529518686238)))) (node (node (node (node (lf 1335443) (lf 136352529055784) (lf 1335443) (lf 1335443)) (node (lf 35737416622125) (lf 87970325725196) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967070931) (lf 8781650074967428808752) (lf 14967070931) (lf 14967070931)) (lf 16980599003)) (node (node (lf 10182981059645284720644) (lf 1026927930309902400) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12416622745) (lf 87970459942926) (lf 12416622745) (lf 12416622745)) (lf 59930430971941) (lf 70927023743041)) (node (node (lf 846764701211852940) (lf 8855392005370522796062) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 17114325167) (lf 6493992588950267789338) (lf 17114325167) (lf 17114325167)) (lf 8255283307) (lf 3522863)) (node (node (lf 125355869642914) (lf 9298023806540972556346) (lf 125355869642914) (lf 125355869642914)) (node (lf 1695939) (lf 8707655926492527198244) (lf 1695939) (lf 1695939)) (lf 7584161841) (lf 3391859))) (node (node (node (lf 10134610055) (lf 1116999921515298860) (lf 10134610055) (lf 10134610055)) (node (lf 106114751783085) (lf 96766418878476) (lf 106114751783085) (lf 106114751783085)) (node (lf 16980353237) (lf 129757136912476) (lf 16980353237) (lf 16980353237)) (lf 114852675792889672121417788)) (node (node (lf 14429659287) (lf 1117002668079775816) (lf 14429659287) (lf 14429659287)) (node (lf 35738222026805) (lf 140747018862606) (lf 35738222026805) (lf 35738222026805)) (lf 1099008067021611172) (lf 141304358969569)) (node (node (lf 105014166282383) (lf 1035953265466703912) (lf 105014166282383) (lf 105014166282383)) (node (lf 141300197744817) (lf 122056126218266) (lf 141300197744817) (lf 141300197744817)) (lf 139104396091627) (lf 3350935)) (node (node (lf 10920724719606218145828) (lf 8412724213885960978504) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 647183) (lf 1441840) (lf 647183) (lf 647183)) (lf 1666398940121808978) (lf 3383707))) (node (node (node (lf 1206988890263601156) (lf 878304193998700596) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 101716973625493) (lf 8707655913298387664908) (lf 101716973625493) (lf 101716973625493)) (lf 9371954918371161129118) (lf 139104127525053)) (node (node (lf 10805780629) (lf 1117010368419266646) (lf 10805780629) (lf 10805780629)) (node (lf 12685107373) (lf 9445723835731228196878) (lf 12685107373) (lf 12685107373)) (lf 62129454243941) (lf 9482770506747171700928)) (node (node (lf 4362346527) (lf 9297996777246626889772) (lf 4362346527) (lf 4362346527)) (node (lf 9445602264933327044768) (lf 122056528871456) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 9298226494919463764140) (lf 3178833)) (node (node (lf 59927477723149) (lf 8855473108646722584676) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698586323) (lf 122059079008326) (lf 14698586323) (lf 14698586323)) (lf 7852564565) (lf 1035935126880305176))) (node (node (node (lf 401421) (lf 954870335869190202) (lf 401421) (lf 401421)) (node (lf 1564839) (lf 8781695091172493295628) (lf 1564839) (lf 1564839)) (lf 141302345490593) (lf 140204578824415)) (node (node (lf 14832378011) (lf 1080990367493259366) (lf 14832378011) (lf 14832378011)) (node (lf 4362592287) (lf 96766955749396) (lf 4362592287) (lf 4362592287)) (lf 132506789404901) (lf 3424537)) (node (node (lf 1008911880453079192) (lf 9372062976718496792620) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8486466157489704943750) (lf 8781650066171335786528) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9372026984762365821102) (lf 3514795)) (node (node (lf 8707709976289488437388) (lf 78074720927756) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1540282755446259734) (lf 130857722298476) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 13872528070710125199416) (lf 1116999920575774750)))) (node (node (node (node (lf 1409392645) (lf 878300894926897196) (lf 1409392645) (lf 1409392645)) (node (lf 4362477615) (lf 8117288045344570212364) (lf 4362477615) (lf 4362477615)) (node (lf 16846119067) (lf 120958896275516) (lf 16846119067) (lf 16846119067)) (lf 17114816699)) (node (node (lf 12147957909) (lf 1116998270033264704) (lf 12147957909) (lf 12147957909)) (node (lf 16711622809) (lf 6936714440123032567822) (lf 16711622809) (lf 16711622809)) (lf 107598678076773038304280612) (lf 70926889590849)) (node (node (lf 990895282450497676) (lf 1008901980485435432) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 70922862567473) (lf 103364428267546) (lf 70922862567473) (lf 70922862567473)) (lf 16040943843) (lf 3473717)) (node (node (lf 1368103) (lf 8412724209487914467392) (lf 1368103) (lf 1368103)) (node (lf 1794243) (lf 8117459195324550135844) (lf 1794243) (lf 1794243)) (lf 141303419363565) (lf 3408249))) (node (node (node (lf 13356032135) (lf 878304193596047406) (lf 13356032135) (lf 13356032135)) (node (lf 105564995961004) (lf 120955675049996) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332690001951) (lf 130857722298476) (lf 53332690001951) (lf 53332690001951)) (lf 141304224768189)) (node (node (lf 14429708439) (lf 963886881576763476) (lf 14429708439) (lf 14429708439)) (node (lf 68723570860085) (lf 8191147080333092323342) (lf 68723570860085) (lf 68723570860085)) (lf 13208337187768711561254) (lf 141304358772929)) (node (node (lf 105014032031887) (lf 1117019159478976552) (lf 105014032031887) (lf 105014032031887)) (node (lf 141300197728441) (lf 90170691190816) (lf 141300197728441) (lf 141300197728441)) (lf 132507057823917) (lf 3506497)) (node (node (lf 10920940896786848227366) (lf 9372026963314640552008) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 16040714439) (lf 129754184122416) (lf 16040714439) (lf 16040714439)) (lf 2056419) (lf 878288798956634136))) (node (node (node (lf 113811198828687) (lf 963877534721294388) (lf 113811198828687) (lf 113811198828687)) (node (lf 1098981675520925860) (lf 8560181039900245147660) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 6510338141) (lf 9445872513899808129212)) (node (node (lf 828750302635278484) (lf 1080987065200279648) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953559221) (lf 90169885884436) (lf 12953559221) (lf 12953559221)) (lf 66528037642343) (lf 3514795)) (node (node (lf 6509830169) (lf 9298023798844391161900) (lf 6509830169) (lf 6509830169)) (node (lf 1859779) (lf 140748226822176) (lf 1859779) (lf 1859779)) (lf 62129856897071) (lf 3391829)) (node (node (lf 103915728511117) (lf 9298276037806919712880) (lf 103915728511117) (lf 103915728511117)) (node (lf 8043744303020015894674) (lf 1933420) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712114405) (lf 1144021517937393688))) (node (node (node (lf 1812111379) (lf 1035935129162006586) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 81373390077966) (lf 1515577) (lf 1515577)) (lf 1153045214564941984) (lf 1153061709118423230)) (node (node (lf 12684845197) (lf 1117024658312331376) (lf 12684845197) (lf 12684845197)) (node (lf 8523341883) (lf 8560136008302017871892) (lf 8523341883) (lf 8523341883)) (lf 132506789404873) (lf 3277083)) (node (node (lf 124255955353763) (lf 8855301942174068244526) (lf 124255955353763) (lf 124255955353763)) (node (lf 7047028807) (lf 96768029491236) (lf 7047028807) (lf 7047028807)) (lf 62129856946281) (lf 3359079)) (node (node (lf 105015240155279) (lf 8781289767206029213708) (lf 105015240155279) (lf 105015240155279)) (node (lf 122060220809414) (lf 8117459201921619902512) (lf 122060220809414) (lf 122060220809414)) (lf 141303956185273) (lf 107214061027368)))) (node (node (node (node (lf 172037) (lf 900827139401121836) (lf 172037) (lf 172037)) (node (lf 3288703017) (lf 90169349013516) (lf 3288703017) (lf 3288703017)) (node (lf 1567305453124927572) (lf 120959567364166) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 70926889607277)) (node (node (lf 954862087250813074) (lf 1144021520621748288) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 138001528627387) (lf 8707601871202370748430) (lf 138001528627387) (lf 138001528627387)) (lf 134706081112293) (lf 70926621089889)) (node (node (lf 52229017165851) (lf 1080969471201902632) (lf 52229017165851) (lf 52229017165851)) (node (lf 96718788228421268288241712) (lf 140747824168986) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 62129722662957) (lf 3408183)) (node (node (lf 11745419427) (lf 9371954901322555981888) (lf 11745419427) (lf 11745419427)) (node (lf 1925259) (lf 127554355527716) (lf 1925259) (lf 1925259)) (lf 141303419363505) (lf 3506553))) (node (node (node (lf 13423018118) (lf 1008913530592428078) (lf 13423018118) (lf 13423018118)) (node (lf 131954281685166) (lf 130851279847436) (lf 131954281685166) (lf 131954281685166)) (node (lf 123710025162911) (lf 8781713156148537688168) (lf 123710025162911) (lf 123710025162911)) (lf 141304224719085)) (node (node (lf 1261025489527685140) (lf 1080980471888609364) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 68723839311917) (lf 8560136005003482988558) (lf 68723839311917) (lf 68723839311917)) (lf 131407143526599) (lf 141304224686305)) (node (node (lf 7010483411371519295630) (lf 1144052852273938472) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115288670369) (lf 8560027928508030550048) (lf 106115288670369) (lf 106115288670369)) (lf 139104127590605) (lf 3195205)) (node (node (lf 26941055082509) (lf 9298167936022699835476) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714383) (lf 1540156) (lf 16040714383) (lf 16040714383)) (lf 2007157) (lf 878300893584719896))) (node (node (node (lf 927837191354310794) (lf 1080962875944468532) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 466983) (lf 122055186694156) (lf 466983) (lf 466983)) (lf 6510338081) (lf 70927023726687)) (node (node (lf 10671579283) (lf 1135030260728823904) (lf 10671579283) (lf 10671579283)) (node (lf 16980123837) (lf 8707601874500905631764) (lf 16980123837) (lf 16980123837)) (lf 57731273269289) (lf 3244301)) (node (node (lf 15100813471) (lf 8486511174787770613804) (lf 15100813471) (lf 15100813471)) (node (lf 178127595274244) (lf 8781541979780278698016) (lf 178127595274244) (lf 178127595274244)) (lf 140203907735783) (lf 3178845)) (node (node (lf 130304812884133) (lf 5460875833932270125068) (lf 130304812884133) (lf 130304812884133)) (node (lf 134155184283858) (lf 127558113624156) (lf 134155184283858) (lf 134155184283858)) (lf 16980549845) (lf 878300893987373086))) (node (node (node (lf 14161207443) (lf 1135014320964337722) (lf 14161207443) (lf 14161207443)) (node (lf 8120639541) (lf 6493947546356924235790) (lf 8120639541) (lf 8120639541)) (lf 15504023779) (lf 70927023841401)) (node (node (lf 12684894357) (lf 1144046259834699888) (lf 12684894357) (lf 12684894357)) (node (lf 12953575611) (lf 127553281785876) (lf 12953575611) (lf 12953575611)) (lf 136904835899593) (lf 3375401)) (node (node (lf 55528894308389) (lf 9298239972726016966702) (lf 55528894308389) (lf 55528894308389)) (node (lf 745551) (lf 122056797306916) (lf 745551) (lf 745551)) (lf 8657969263) (lf 3178861)) (node (node (lf 131404458745999) (lf 6493920523659648335884) (lf 131404458745999) (lf 131404458745999)) (node (lf 999917328870719638) (lf 122057602613296) (lf 999917328870719638) (lf 999917328870719638)) (lf 136905574121656) (lf 109964249595944))))))
set_option maxRecDepth 524288 in
private def p23753 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12e424447a9877e017a3d3c3b9006601823d1c4bd035112ee25d836c8ac70ee4019805a87cf158c1f3479b8b8e32ba3c8c3bf1a491e3e1dd8d148f1b0114671409b8bce026a3c4c04718f5037602280dc81b7011406d476f85d6310a027c043009d1cee1d4878c8e5f0eec681470f8e761c3a384c73b0e111bce39d86f28e431e6c390472d8e5e1cb237cc72f0df11d6e3b7875a8dcb1dbc37247758f121dd23b9c7a90f1d1d363d487a68e971ea43b947298f521ca2385c7af0e151c963d187248b5f1e442d743838e9a0e0a392c74b0705099e39282668e471c8c13347218e42099a653c6c719ed23de17d88f699170f4c64544f189e2329a073c04b01cd0dbe1a9836e80b3012402c4c4d80923132030c04900c10f5e1aa83d6988f1744623436b86a60daa244c3570911016e024805a80a3011c028405d877e01726a3c4c1035135161db83a09a63102c6984d4381aa00e26a0c1f3190d34fe0f982749a7b0cfc69cc0291a7134ee19681f9047d34e601582748a4f0d743c0852698bf18a4210471f84ce16bc62f871e80bb012401881fd00b934de27985689a6b177432c4d33826a09d2698c4090b7934be149828d013d34b6122808c8e4f099c39d87269a231b4468886d28f4b003c04f45078a12141c23f84ca8dbb1e9436e4d2b86aa0e823c2c88d113e1a2444c47658eca1e143a1493f8c2a19da49ec93d125a1a2449f4d29813e045a693c0270071349633681ff0add348e18482a69a43034c01c478f8f1e16ba68fc005031d3476002818c9a371d843a847938da21b3414a83468dcf1e4c37346f58dea1e8c39e4d19804e31d268bc0270079017e024805e9857064412782748f1b0eb41d58c2a8eaf1e343ab4d158ce2113a689c66b0add34462ea86589a1f18441524d0d86ae16f2685c293068d116622c84209a13034c13a4d07819e00ea3b0c7a50ec1341663684209a07101c335846b089d33fe0238cfe9a03012467fc02700b533f62ce856c8def1e1437b46378c6e190c2de476788a21d9a198c331068609d2672cc2d08c62d8a3c1c12b025e09d23b5c19b188111463b58782889b11441c8844c99372b1c0328a5e991702cc1fc49018616326a47bc6050d02156433048db812e226e1478258912f226c44b89010d3623da0a2cce5028a322c46d4cfb8e7e1d4267cc309054533de280855c99eb08040d2856891f70a4c01c47ad91f61eb2679c29718c533c60bd8b7699df0c1435a834e99db151c0f44ceb8f5e1eb2674c06d13d1339e280803c99cb051444b4ce3880a048c06d47ab84e20d3a3a3c16b06991cfe3d2873e8dc71b8c39787468e731ce439d87aa8e2b1e6c38a4ce1810e092266fc30d0401337653a806513fd336e1b98bfa99b31ccc18e4cd7893216f266ac8df049119462ee85330ca132be13f8cae99a716e432a48d7861e15b2378c6f111ae23dc35188928de31bc4669869f1115334e35086a311ad32ce2ee8cb298b317141f585f30eb323ec3ac471b84ce316437f46d98db21c6a668c60b0ce5333e16c828d199b178412c48fb8f5e1e5244dc89b0d2e1a4c449489b91f61a8444d4cbd851232f2665ccb9036d1c163c48704999308041358348998f14ec32b4cc58e6a1e663cd879899870aec658479f8dae1e7a660c565040932fe3058652997b06dc65dc5f319731c143c4879c996f0a3412c4cb58a7607aa659c5330ca532c614485c702f632be2f9824711bf1c4c3cb4145828a237c34b888a828b1a54351889a828305041388144995b178432a4cab8bc2182c32a4ca98db21ce2377c79b0ddd1dee3c4877a994f175c64f826b0bf532962ed82910bf51e363d486ec8db71b6c3c685ae994732243754ca18e261bb264fc47f098d327639987138f521c4a64dc6170ced1c7636d871d04cd326639a87038f361c0a3bbc7af0eed325e377879b0e6932562ea85fa8f0f1e243c34c938c1616f2648c73106391bc644b86a511b51b5e36b86f0991f185c2de4c8d96ee2edc0e68a2e99171a744804c898f5e1d62103c60b0ce90816102826f040d1ba6374808a990f05c40d446e98e86196e3c286e88caf196c2d886569247184415444af8bbe1962254c1a1090a13121a8c4a90b6612ba1a6c35104d20d32490c923123a1a244904c85933e271c35089ca93af26844eb868513b1320e35b83050ced32061a0832f04e931fe02381e1074e01423c0c7810e831e4c3a0470d84de0d222aec2950c01110e0f882670e1a1e6c390436d86a60db21f3c55d07420f44221861507f209c433b43e187c216d41f34c7d8b6216e41ef4c7b83a6014204dc09b07c531e614b860098ef0a5c2ff4c7580920172639c1a508fe1312638c5d70bf131be146834a8dc31b84636c7850ec931ae24a802106b931a628883a08dfb1d143b586fc98cf103c2de4c6588260e82631c5d50bf93186149834e98bf1ea43c747498f461d2262ec0050079316e133871118b31ebc38e4c538622182c6294c57819a09d262ac7a30de91db63b7876c87d70f2c1f54c5388821aac33b409181220052628c3bb0ae1313e1858617054d31361df806098970a4c0b380d682a70bbc0a9832493ab159c49cc1a5099524de49c89d509c624da49cc4cf09aa24e2624c4cf08fa125a623c27903020aec1234c45815e0fe24b9c2eb05da25ca621c279055e0c7a620c47d0969) (q (ReplayFast.packedGroup 6 0x37fa14ec60705393a0e18786789d0318143314c9d863a32741234e7f860e15ba73ec00b1cf7362c0c84e79998a38d243ec73110d333ac330484d90d2213415e887c9cef169c1204c97992e02fa597c6090cc504860908b2e929716644a54e75975e070c5df4e738c1210e43314e6d8bb639b271ec7211c7939c6181834a8c1f0a0430781b09cdf0a4412c4e6d852217fa6f5c2910bb6095a563c04b008e37aa08fce6d151e047c5634e6d824604745b14deb821e05a46f581169cd711845324e698c9e1532733c169086137ae04b839d071a0a3c08382591bd6179c2184e6586a60d545684e63870a016a730cc790071397e16d834c9cbb0df401d464d8c9a16f272dc24d031907760ee80509cb30e642b94e57851e095272ac02d0079394e013815b00b139462ed88da9c9f00b41b6447f88fe130a726c0bb08aa05ba725c251031939260b8818c9c8f01e4065809e9c8b129424e85bc9c87057c2b14ddb8712376a720c27f0495377e1d68d7319f6377a71fc2f50e4d12de23e84b699fb0efc0fd8cfc9c7b1ecc3314d6389420e9c0f08d629a93006c1ad450f88fa12342878d49188138ee250838a9c73104c1f8808107ad38de323838a9bd30ccc120426184fa37a2063c0a707d502fe0638261017d38d613f85f09b3f00d46cf4e338156112a718c7a10be538be65d81b087bb0f2c1ee4e2d860a389a715cddd049538a62738cbc9a8b0d4c6a2471f88fa1c7a713c29306952b4605783fa953f237c1254a9d801e0642527cda900710d961d98364929f11041888678929b253454e848d153d2536248849515a1252e0ea8de692932e4c5274947928e255c4a582af129d251e4a3894d056e25224a3c2b3057a251a712c0a718b1110e0ce84429c4702b405480149c4312341bc835c97e7165c6f346fd8dc6013a06dc6f501b5060e37e81829713126469841cd839e07345c44b9397262fcc0e48b8e9727070c0df8b929c3f06f45154e1d80de2ae270dcac900d2300270cc1c7038207145114e1787360e242cb85469b8f171c6e34d2d80ee34b270ac4f3193d384e28683ad0e4938463a8873f1ae5383e01283669c1b31b42124365804a0d9206ec4130252112a046c0dd011a0adc2114e0b8c52108a6a9c4031aa538261df8d008ed31d94211472d8e5a1da237cc6f90ed1381e1ad8765083d38161be804099330a0464c4dc1874e370268cc3bf1a31380e0138c429c03066c26a81b48aa306340c784fb1949152633c867304d216c42fe438b8a920e2c2a84c838c1610f4641419f802a067c13a4c99836e183e64c83248c1b183430783a09bff0bec3304dfd89a2310202fc1ff025e017a25dc37b005a12ea6fdc5c70be537e6304829c9bef05ac16b834a9af700cc6bd4df58c0a19826f9c6a9061e1594103479f8b8a03043cf85f09be30bc41904def8abe19e26f6c2e311b537ae2f088da9bd3021c0604d2381c2348a6f3c5110a993796305867688b3100422c4de3880e0eec1d04de188ae0f22628c66b18a1377e230857f0791377638287169bb306c46ec84969bb70e6c2a54dd98e961c026ebc46b016b0eec05a4d958aa2152c3068d949bab07345e34dd383aa09026afc345048104c60988d5e9ba314442b74dcb8bca372a153c611054d373e6ae8dcd8276016a1afc021092a0d7a6e5c18b04ad372667f830d1a31116e1ed8d730eca116a6e3c27f0bdd36b603b8dac9b8b185c18586749ae7007c6b94dc38e9a18aa6e0c1db00a104de09a81371b7f09d40698d269b7b02dc1fe4dbb8b4a15321dac405076a1c926d9c0271b66349a6aec05b1aba31d26dcc37d1a2d36de6cb804e9b6b04ec09e82749b67016c63a80d3019635761868d3e88b7116c6ae4db187e20f5a6d7c189002936b608f840501b5340e1df805a87630ec46814d33826e34ca6d5c30b0c2e0a926d4c0050321369e38e8da58dfe06da6d1c3f307ad36761a98d9c9b43032c13a4d9f806e09d2632c04b18c912ee1db84ba9b3b14446a24d8b8bb6362a6cdc131077a3402621c3bf1885366629985410481365e371835c9b2b144c2de4d93831a063c25282589b23169432a4d8f9a6216f428a83a09b0f01241df85950a2212846c34d8d89160d721bac3b106e9362e14885fc9b13003c0c74d87893636026c2c4150b79360e3bc874b092d36061d185471a57192431c8d311a5616f26bfc3071a1d359e28881d51acd35f61df8cfe9af70ee463a4d79874635de32285469aeb12441ae4d7387b60d6a068c1d501a135c618586170cf5335e24f8cd69adf1a9c32a4d6d870a0e4c2a54d6b80b600bc13a4d698a22359e2cc854a8def168c25543838dee0e0a6b2c48b0a95358e28885950a9535862d1837c9abf0ef422740d18b3208ec69d824103ea315c0684d5d8802107a62bc0d518ad35661fa80b886eb12441ba8d589ab71d2439e4d5986ba12cc39e874906cd355e2d184a10a9535562ef86549a9f353c6a940b58cd61122058c0b1016a00526a9c07701b535462f184ac9a9f1bd46924c65877631926a6cd390071352e1cd8568893705cc24d4d498ee61de269ec1710029005e00b804e9a4b0f6c1af4d158cd61b4206ec40300ee0372681c4b306cd33de016803899c70cb469e4caf89fa090263dc0cf0071310e0fd8c7481a334f401c40c98192034413a47af84ea07d411f449b8936) (ReplayFast.packedGroup 6 0x3d462b1812b025d0ce619c87838f063cea717c2891c5d14a624a852886730ce479fc3711a2e3cea788c373184930861b98c2086730ce479d80271a2e349c77e8eb709ee35043c04eb7804e3bf462b81f30dbb08fc0b0805886733cec70183391e76006c75b86dd1e7e2e8236ecf3b1b361cec00d8f110af212545ce86e300361d4436e804e86733cec0dd81cf004e3bf45df83390f0207cc11b46e388ba0f2200bc0170dc6349266cc71319b1023e3a1865b011d3d3e2f2889a9e9b11845fb4f4b84a2033c68e80388a5718942954f49892a12345c04f25892a3c946354ce399c609027a3c58907913c462bc8f109e8b356c1d94f4383a23afa611c37318453d0601c8041005a0df279fc6fd18d53cf620b80e695830dcc5604d0f9a1e36ac3684f3b80ca2a9a79cc37b1ca93cde62b8d4c9dff006c21883d91dfd162e2c58bae9b2f013c2458d96825f009c6a18d9b025d382e1ed84011c153cd61ab817300291d5e20680e687bb177425640c181821d5c1ee4eb5851a09d22c5c06f0b15353e0df8b8286db100c6a7403380660ee41b68d7b034a3ad26a9c46d080e1e3a2b3c5650ace140a2c5cf050b151be65f486f91aa51d9e3b3852a9e3b15ec78e4f0f98fa0aaa5ffc45717ef35cc3b28be897df046c2b14be988062f861ed841e8b173c3c51a805f17c2366c08280eb0b162ff45ff8be90af62ee25f4cde10e9e2c947098c048b172fa42c58d9b1e6a2f4a5f4c10517a12f8602f8bb7020a366c5f08be917de160c5fb8de09e6b37843a8873f1ae63bdc5724ce5804e1e025fbc7510e7e339477b8b0080bf009c02f44b398122fdc2598c0a9bc30eac6f04c8b8d5a081a3c1cd27019a009c6a18d9b1de204be0248353077235ec2b1812f0f06067c0d28c8b06dd017e02f805d0f03315c01c452986ba1e042944f338d960d32798c3050cf138366b983db1c1a1d0a797c4c106dd2d861ed8b609c2701147094d838cde186a25ac47d1b0612d2796c77b0f391de63b987790ed53cae1a9837c9e5305c40c84f2785c20642709c4031c253c963a284510a552cfe24a848d167d3c8e335846b0da53c863a8873f18d62e2a78fc071175d3c7624a8f109e3732e42f74f19804212540e085269e2f35cc5cd4ce59ae630ba09dc0211ae904de09d813719c9083e10e820f122d3c5605582749e27032c03c80b89e2314342934f0f9a422eba672cec90285117e22f8ce49a4301c45a5413b804e04ec6904f0d801e0632690cd2104e91e9e0ff87a69e170d64211413d83fe04f46264d85877a009c6c24f09897a321a783c24f031936b622885288707011420283831b593bbe0228eee9d6b158c75a8d7a9e0b0dc468b4f03832a333c1204b55849e0652222c04906a600cc2b18d7b074231cc222836e876b2d3c5aa83b516153b8608c8ee102291b86370804e9b9b00bc6e64f0187120e6c2a643cd879a0f7a77fc04f0dc60d6a77ec1f7025e016277dcd730dea354a75bcd7b03ee07cc1bd8eb698530de41b98c289df30ce41a28bc89def033c6934b4583b2193c1c54b43968615fc5a24ef59ae61b8c00b4b5f875a0ea45af4b6f96ea11745b74b7188ae11845b84ef3877236ca778c37d007939a60ec8e689b1f0e8c6c74ec3870a3b0a777c4050e493bb62d18e3a9b9f0ef40138dce9877117c2338c3a826b016c09a8d5c8e171bfc38581f09dd70ef46c2c13900b5105e20b8d849a0f009c6834ee987123b9e1cd854e9dcb004c0c64ee3849a0652770c07b01cd3b7e1c283930a9d3b762d885b709553b6e01985631db33b4c1b74d6b8f0635aa76bc1fb04753b5628984c49da702dc13a4ed181c20b9a767c6471bc93b361468e709b4336846a64ecb8bba12aa764c0cb1a4d3b1e0558d5c9d8b02ac06b4ebf84a206526a7c01f1a9d3a862e48ea09d271a5c749479f85161e7a1bac02106e93a8e0ea8ebe91bf09fc46f4e9b8b923a6a73ecc711cf93a663498e98839b071c0e64e918b46374a6fbc28d1bed35662e285f0806b00d46ac4d5783aa355a692c01f1a49078e1d381e29aff0c0c6bf4e41899e3a8a707c27f1d210ece1d98e0e965f0bdc5974dfb8b8e39026fcc27f1bf537b617b8df880bf0efc02f476b89aa1daa12bc2d904ad145e2f08dec8937145c24d4ec387261532734c3a31cd13b0619c82409d7f0e8c2d184a1032a359c0c7817102e60e2c3228ec1000a3afa760c37b0996362c2814ebf807e33cc2844ebd8b6a17f275dc41507f13ae62f284a691af235c2b44cfb99f60f22015c03d00563ade62b804083c7078c0284eb5861a080a759c2970bf93ac61b98c6a9d5f024c00a4d0d86aa3432756c1e10a9d3aae2ec85f89d5315b42b583110a323a9e22086769d4b0ddc1d84d7f82c2389a2b8c2d11afd15ae2b883930ad5237e74888df1b8d34f61a980371a7918ae2e486070a3a18aa563c097158d3a8e0ce855718813a8615f85230c553a7e2e184e71d3b0a242f74e9b858206041234e738aa6198267ac2f71ce50e7e1cf8395009233d41024e798b8e39e274cc5c109d617ba74bc19903613a562e682489d270a142e082b30c0e0c8439c862a9d23171c1234257851a178412b4e8f8d7a0a546314e8d885a11ea745c055151137564fa806714352de65bc8dd51461018e0318a929c6b171c71a4e8982ce00e2743c16900713a162ac868f0c12))) (q (ReplayFast.packedGroup 6 0x1441d286df08c62f4236fcb49169a03dc7098b0a8dbb0ef46e6464d96da2da422b83db0802381a2bec3b917ad14be0108f1c8a5b0dcc1bc8a568a2b0dcc519448381ae00e2222c043144d0ff60218a3487c70eb41d58a6a8773010c1dacdc11469060e72b8040827704ec248818286ff3b4408841f796223bec5cd417583e61e02021c0431f0503ee2c686e280eb16d466940438086345c03a837d004e3bf46bd81f319c901d62d180431d6e349a02bc0270db9010e02186fc809f3b246df404380da05d40f98d17009e06ec02180751e06015c0fb83bd1b9a3c0c6938e0306fa035c77180fb1bd107de1de8dcd0376349c7018c811b9e0df4147819501f714b429a844480af010c02781bb02ea01d47818d2703ee07cc68b805706fa158c05581430dbe09d202bc1bb00ea3c0c69381f703e6009c701804906fa0d4c1dc8563015632040a18275051e0654639852d0a6a0dbc75d83a08087013c7b981bb02ea07dc0f98d171e0a01340138e0300ae010c77980fb077a016c09c8111004e0ef402d81391de6380c024864f080e0e8c1be83530742144c28a84c505560dbc21f83f108620f8c2f38ed306660b9a07dcb51076a3dcc0dd801b07fa03ec5a68f5f0a620d6c3a1874118da1d4c20f837f1f0903ee2b183b901f6050c1368edb18e613142418f5c87fb2d441da8b5f07f90ed62be858d16e9010e0278f730376168c1208333008610cc7844043809e3dcc0dd85a304820ccc701805702ea07dc0f98f0508f2010c7af83b51d9209d21dac3e10a6226ec4938b4302f60b5c4c540439ee6006c0218e69168a03ec285848b06ba0ed439e404f82ea345c013804f1a4e075429780751e06193456a837d0772158c09a86df9dc609346f482930a663b42326c04d023114be02781d51a4e05d40fb81f31a2e3c14701804907463a8c779852f00ae0df432683b90ac637342038db50dce37a2326c37d08f21b7a297c04f1d463bcc1d181d51a4e05d40fb8d171e0a012429783bd1b9a101c3268e2704821b9e1be80d706a60a3c1d0852d032914be0278ea31a4e05d40fb81f31a2e3c140ea804906fa0d4c1dc8563015632040a185a5081a11e4297404f9e0a013c3738ad316a63bcc5f84b5383b23c1400d85a31ed92b56026811095a7009c1de805b02ea07cc68b8f051c0601241d184070c9e3bfc21f8ad306fa0d4c1b78ed507412b4e1d181d91e0a006c1bd8d971ad11b9e02783bd004e016c09c8db30dcd193620383a308d61932373c04d021d1b7e2b183b90746193c07d8eff02860e6c1368f5d18e63b6a02bc1d91efd013e02b804e8a5f0e8c1d0852f1dfd013e5a88f050036013c36f874102762cf202bc17500ae01d67648d2701a607dc69f40578b463c1402b81d904820cec23c807517e114c65b08ad480eb0e8c3278f011dfd015e2d1802700ae016c03a82411eee00e203ac02700ae016c7018f0502ea2fc41d185a303ee01241178d270156050c06b840d052e14c423c80751dfe0d5c1cc85411b0114c600d86450d9e19ec2db85151b2e360203ac3a3074214c477f40579e0a05d45f885a303ee009c02b807504823b0c32280899c4e00e203acbf100362d4c03a80390176013c36f86e715a6022459e824516b92fc600d804f0dbe1d045a68d7315a52d4e1c883850b4601345f884791dfe15c4073810e82eb05d437ecec700da2d4a0bac175037635ec68b8d6104750ff65a88f53166d05d60368ec716a63de469380d3004e31d41de8d7b1de63b241fe8049071e0e4c1c8838500b23c1400d85a3047608fc0ec83030696050c03d80150dfa0d741ad848b07b2151c1eb863f0c6634cc0ba85bc9ef335ec68b8f7906f93e1e0bf84e70f353e161e48b7116ce1b8c5b54f79804e3e0c2d18f7900712fc61c983850036013408c804f0c8a1b7c5f885469f073b1c5eb4f8181ce03b41524f7f8b4a3be27a9c13b0e822d5c7a98b4e8c9b191477f463d8c7a19327bec0e705920b3c1204c3b88c630ea7bdc1ed046d3de60138059047e3dde055829301ad3dd6073811698470de46114e4d87b630ba1bac02506e9022e6b9874318da196c1ed8efb00ee2fa408d8e4d01153dce5a481c9166d3dc60ea8f02833f067c0d182749e07168c2508f031dd935a62d1838b0a9635a4120823b0a263a3c49c85029edf182c2ea86549edb09046cb82df07153dae0ec8ec08dc3006c370862708b13d9e0328f669ed30bfc11f4f679d8e2b2a212c62708493d9620784529ec70dec1b54f41819e3d027b0c0cb1a993d7e5a6846116ad3d0e2508f4299c7338c01c4f5d8c9e0e8c2a74f5b8b4635b27acc29701ad320611d8241060232047134a8d80da2a327abcd8b0bfa175c0c84f3f860a15ba784cdcf169d2a360328a8c9b1b07d46c64ef986760902240c37d1a4e158c6bd80ab03ee035c72d824d06663b8c24084a70b62177476882ab05cd3bce7798db89d8f0ce40368b4a9cef0cec73b4c8780da321a6c6c1f904e9321e0328a8898573b1c02d402f800a00bc6154bf18e8236325c3cceb0cc51e0e0188f0886733cfc3c18f3b004e3bf45c380590aee0ce468b803902c208fc27b8c8718ad15de1a285a7047d0ce619c8f3b1c062e1c2bb81bb039e3be411b4b879e7607cc0138efd0f0115de00d8b871e3a2fc2293c50d091a15dc2934f5588320e827a9c7530dc5) (q (ReplayFast.packedGroup 6 0x248449e86850d2e1a744e54eb783362c4a751c7090f423a7274cc17903cd3a4e0ad80388cef111c18880b70cee16e41ff4e7785f2028c38e4e6380de29724f4c06713d101660218059069d396630d8d0c8def1bdc2564e53870e15342564e4d860208cc1a744ed851213b42f94e19833606da646c3050d620d3a047c01f1a4a0f6c04741c1991a070450f405986060c0402c4e038f2e17ca6ffc17d170137a67a48b8e838f071c6464ce59a6233926f1c1230df1373e50b806713e1373656a806f1401370e1c383990a9d36fe036806f00ca2a2a6decedf18e63b9c2274db782da1b2c1a74db388720bf47404d97871e396202cc02700b135a62ac8dfe9ac308346994d53851235626a7c4eb1d39352e5478d4980e22aca6a0c097022534fe0b68f329a070e9c2a34c73870a0e242274a1d8402340c10141a38602068c75a4093851e024c63949b995ae26e201bc037076e3cba4f9c043169227ca4fbc9f700ce2872699c1991c5d2c360cc812f0512171465d4a8d951a2c32063c43b018d349e21c8b4e9a2b12842844cb9997204ba262cd3d098934160d3802d098d33961eb861b0b7905860b08ec4926f179446d4931891624dc4984cd580ce27d2669c09718951d5e08c8757021d321e6438a0f941e019c4f34caf9a3e00f2640c171031d31ce12c85b501052de604b8e5693a7118460b49d189ce258a15cc2b916f124de27384e1101924c640788f909c623a2497c92f126e274c49889d098d3072c3148486989b0bfc1524c35949201a44f844c183521e8c2608ef0985b0da41fd4b738a320e825a0c8d71bc92cfe7638a30961b284c03389ea939f170c27085ee8c27184c3394935803636da090c049077e31a208fc11f161a04845424933885a0b7c32b45bb8b8e371c6e18796887f10fc6de45298b7616dc20c448d967e12345b9448798d6121c3a183811a09121e010852882ef004c0bb85bb0b6e121c7aa493189b224ca497c92f139e24c42688934939f139c26e89ce925f13ac26b84e1125d1236246849116812ffe2a9893897e70a8c1838f6897e305fc5c0473980ee007c3748d488c6307fc626462b8d360acc18f87390c5518be0cc8215036d0c9e31785ad0c610c8e1818165028d0976193825d0645260616082b913012da62e38cd51b8d276e18f8cc51b8d260e15882bf0576260a4ebcb5f13ae276c4d24a43978e38640e68a4296bf19745b44b118d162d7a0dfc1bf16212dc62318b7097d707446f44ba785d63a4a244c49d09112c062e98b00964304cc6a94a8180523c4a287c1d51dd912fe1448e988927124c28743e98cd215a205ac4b107d219ac05a83bb1a951266590804315010ee624c83b8891305cc25f8488974707842a54b9f86362f221c9c3930a8d2e7600f808a838f071c6a74b939e4e063a5c4c565061e19d25c1c27b162507360e68b9296ff249c1014b7586020c340b74b6d93b6275c4eec9db13b92da65b689d713b62da25b6c6870d1e1a044d349dd8d3627724edc6a10d16276a5b4c6870cfe268a4edc69713b52d86341899a96bf19fc344899c96bb30cc1ed8b0296a72ff41ed8aee96a311bc68a4b4d8c8e2fca242c1a1090a131a5a4c0431e752d162758dc696870a542eb86c90bf92c4e1238ddd03692c0613e808704951de623e877895bf2b7c580899b0d1e272a588c1c917552c0634686a513512b7e350869f0d0e267a056c0ab015a016a56bc45d08ae30ca56aca4715a70194559491795a6244c108891695a7085410f8942937330d42308c2c8913144c244498b8d4e15a2493cc75061a016a48fcda9007d24661d1864517e502ce1e980b3010524562ec85fc8dfb1bf4116821b12291bf648c8217123d1b9e18282ff0c351b8e1dd8d1289030754240464d8a220e8c6f1457d8086162a293c1df090312840ca445f8a8212b2222c3a31b390ff60fd83bf0a2216642b643b9893e363a1c1cddd048d07de24f8b8883e7333c11c417583a239da097c2890361037e266837c80af205c0bf88288087010c3718d2701a6032c01383fd0f120e146ae4043825e349c0218789070a037c0ad8cfe8087380c78280570086298a097ce0302ea3c145c28057804e07dc02b812f0f12349c0ad8e62825f05d456b83b902ea07dc6cd8057020a03ac09783ad16fe143478b873d1dde2c42097cadf174e2c4c5ff8ba280af07dc1c18d27019a04bc0138efd1de21e046938d17004e35040f984f700ad0e0e0ba844481bf15f406f41f787fa05d4373845f01be07dc56b40df8772009c3c48d1703a60e942408789070a349c67f80ab1b92009c1c381d31c0601240a180df002a3cd42548d271a2e0ee4013837d1d8a0dbc1478c45032a16d425341f7804e0e0c1de8eeb19fe046c00f8b9f0a4e06ec02883a503ed0e0e28683ad0705117e1dc8b0107fa1b9c0ba83b9004e380c02486fd0f12345c69381d3070a0e1c1d28cff1b92117c240ceeb0902044a22fc0ab003e19340a180df002a12a41f08e4d1d8a11d422f8297137226f449384dd17d51bf61dc8b828dcf15f4371c17516f50e0e5ce8b3d08b60e0c5cd80f9162115f668b802700721e241c28cff01563b14625828f03a632bc0ca41758afa009c77e803902ea394a2bec57d1c062f622bec0270afa1b7e1b8803c8afb0ff42be8c6b0e821d4c39e83ad0af614bc1e481bb0396) (ReplayFast.packedGroup 6 0x13fc4564fdf89fa13ec7d44fdd9fba241c34888e09fbb1a7434288e29f9f3f3c48186a311c13f6e40386a50d2220346f98812824b10a445f405380a60492214c5df08513f6648286851205081e18882069faf09547e786970d0a253c4824fd584aa227444c867f0d2a227c4a7888c9fa720e411688449fa33a3c4074fcb901a3f2c4084fcf8d2e1a7446e4fcd8fa61a5c3e14fcb8d26203a7e4c55f09851c36135870c9f8f10f41fb4fb391e213844724f8f9f1e3eca7dec4cf1f793f163058d0c9db709e476d4fc39142134c45d4fc1916222cc33f88b49e373c6c41c4fad9f5a20427dfc357002615442eb84aa9f7b13544064fbb802632940c64fb991e21a1c47a4fb191f23ec44774fb7908a211c34988489f6b0e641c3854d045e3e626cac38706ae0d5477284ab1b293ece47c8fb189ba20327d7c37d11593eae7d588f29f5b1ff434b880e9f5723c434b88909f532214458869711653e9e27f803c9f4b13cc01e46e787320e5c14a86e706953e667cc88fd11f21a5c44a4fa3800e0e3c1178c749f433e8446e88e10d2623627bac3970022056c7ba4fa19f4223f434f89029f431a6434a88f89f3f216434888669f3b20cc4168687105d212e343884a9f373e6c347869b120d3e6e47f868511f93e667cc889d0d2622627ccc6a10d36240a7cbc6a111b93e564a7805a9f273e4c349869b02d622627c9c90302d61a8444e4f91872e0e3c732845299db0b941cc8387002613cc5c98cec9f1f135c26c880e9f1b17840c84caf800e0e3c6574f63870e01446e08e5e98ab079c0284b57885602641f04a0791ce202427588e884ab281c5dd825516ae019c0218aae96bb2c7c40d82b510a12c7e15882af102d2b3e1c382db00a129960348a88940f09540388b5683b30e641c381d918a909565678a0717763cec12a8dc114c9095658f810501fa2d7458f8105140e2eec0818bc90cae0e1c3c4810301fa04140038d4307c2095401c88c310aa059c15e8886984f0a2438c4b1f959e281c7b18bba959f281c0218bba940f2b3c50380fd1605281e567806f000e31ec5034acf80de2994003838f020a2c7c0348acf1d26016a58fc0eb184e040c5e4808d163d3e2e21983fe984f0d4c1b98c269f130d4c0038ef09cc3362c04f45ed8b8a17b2046c01f01192dce0038e60877b0ef4024841116e53d8e7b38a64830b061400a47ab84da1eaa6e7c02d1ec5285e50b8dcf00e2010c5244f859332085c4be4f8380961034222442588c210921d5c4a1147503ee1d580fa9eff16345dd4f799396327c2b4496b8d7a3b9a4b4c4111c89259e4b4896b12ce1a1c4b1496f9792070c5dd496b8d1a1a7c4b7496992d225ac3448960992f0a0c64b8324985b12ac0ea84a6815f02bc6164f778a761ae432b46538c16175435386529ee70c0c0ae83469edb09fc4e74e77810e39da7b4c6110cb13c6e4248697108d38ae0208c5d051e063238ccf1b037113a6279847e84970a4c1808edf04ea02bc22940bd84fa17440bf84e9049638ac38c82650dae02f27afc0a305de1c727aac2870b86139c2f94ddd850e06d46ee8b009ea7170434a85f09d2f17340bd82471bba3a5a799c51f178d328e1238ca318913cbe17f8f149a6b1a6c114831e84c3029413043098a8234d2153c42f095d03860708309054d3c9e2e882469e3b170c2f74cf9859e33e278bc21705da0c9278ac1671a153c4e176831e9e130a3416a834685bb0c0416e822f068d3c1612f8263064a331474f4f03850a0c9466289ce9e03332c25f4e97841a3a5a77fc19b09be06d275bc5d91dcd0fbe133875b07dd3a360bf8eb69cef09f474a4b2d86e62cb25a8c5d102fe2c4a51ec19d1ced273627e837c939715a40d2856e938b121426383570029253617681990502369a0e3c5110b2a15a20e0c1c1038e28f21dcc055129907060e381c0873b0ee41ce47678806072c3b38420933f0e4409049719386271434b899892db0cf45a849599396273434b899e92af05a4746495584d209b40af80e102850ee61dc89570cfe25521dcc68b0d0a25b21cec97112b21a5c4b7439188120e741c883b898ab31542a64efd800e00f25b4c27f16d10fa61cc835706aa0e3c25184f307d216f2714c5df07bd3596319863f1a19315631d864b1a19108e3a18c6d0e8a1144314842307021492046c07708060f6c6b9873d0e86315432d8c6d01191d8e0ce855b18811c962e18e288a170c0c0a3441f87b6107c3af87630e4a1d042858d651a4932be1188c74926f32bc62e8041126e0632015c59d1a7600aa674c6b10ce92a2e6748a8a9de70b6c1a54a91841601a42c58a909ddf249c0a14eed8c523c92711ce2301ad350668f81951a8200e2734c5110b3239a2689c51108ea11ec1dd85971a253bae1778c5b1db50306052847908e6052420d80c08eb30c24055844102c635c402e8146818f171406387590be13b9e14a85fa8ee717141e587729dbf0c3478a4edb8b9a0af41234ed58bb23aca650cb0119420982768c2e319593b3605280c49caf0b5c76640c999a60b541398e570192342a737c5db1cdd33e60708cf89d93170c2f94ca38eea1c5a061c0a50796021c1f68ca3018538ae2e8817f1c5606d2153c2d3054d3aee3098cd10a993a961a28b50885310a41ef4b6d96be2db44d54bf182ca016a49ec4d517e100960128ea49243)))) (q (q (ReplayFast.packedGroup 6 0x3e642a985650abe3c6c7d5819d188113962728ec885db0bb477e44d989de3f2225bcf99033606647d5825f1e350bb6114825506263e641a989cc8453014c483825506ae0d541a982ed0bae13c46488811191e23cc81388fd050208a40cd887f09b23f1c75982eb11a21f540528da685db014c12a88eb05da409c47e872b1186173c1ac88b316e6133427c88111b1623cc14082290336219423e817f0362376480686fe85db014c48383ef11e623ac1ab8355096e140440888b306b2230c2ec8c8f05da21fa25bc053120e0fbc4798ca510ca23ac0098811032224f21f7c4f51f910fb62808eaa85db3b543ea828305da362c43242ed89aa066c1578b50842717641f68ca480a709541ab83530d3a014c10982ed1fba409c4ea8b89192223542d8861711a621cc4038def05660a040cd84d50a02229481a8b5110b20fb6148809d04b2406412d42ed8426014c39582ed07da406c12f84fb1f8e0c3c2b28b89129e19e42d886030c2e10cc75984b70e420bbc30f8801117a1f1c1f788b68c3f0d6440488e50f9a23241f7c281033602941b183ee896f1ffc45088a70f8a228c43688a90502066c2e580a507960bac38f43ed85da095434d835706a63e6c45f88e71f8e27542e588cd11de0f2c7de847d101a362c430817f1db61c4438b86db0eea187c24b42ed84aa1a6c189835706aa0d4c2eb84f11d6632447cd88bf101a1f444778fc7191e172c140819b119a21e41e580a505d60acc38e82670e221d6c67083ed10c20d8c7f08ca48427014c12a82ed096e1cac1098f9b2036324427d421384aa1a6c1cc838f06a63f1c4a78ea70b62180c7598779042613c4648856c8ef30e3c5b9901b09f23aa2109c553042622b43ff88a1114e228c2af85cb07961de44544213a066157c77583591082202447287cd1192084c26f894c9dd720ec40088bd0f8e3f0c45b8213129b02944a644fb916a23b41ac88c4896f095434e83531fba20fc33b88c704aa409c7ee88071bde0a040cc8213099a13d427d850111aa234c4528363096e1df438481b685db014c12a869d05da3f74813883f0fce201c7af8def9dd6234c648cdef19213d7e1098255204e133428088a5206a3b543e580a312993bae2458807002632947e4819110b224f446a42ed9f9a0bb2648c4fb1f7d0bb602982550d360d5c1aa8f9b108a1fb47e382ed119a029c77588e70bae20347598c8f0502066410987d110f2052c1598f5f19213bae12a869b101a362c140819910c205fc7754fcd9fea014a6f7c53720551cae1aa842b20151c863f483590fc90a761678daa80a7095434b8313000e0e3c7cc8fd9053a1fbc029887b0c2e2e2403083131e363f6418586171b560aac0768e8a80a70a7412a83130d2e0acc0298fcd0e420a047d6472184aa37bc18987ef1f321cac390882f0462001c1c7805b04091c8612a8fd91f9e3a0c21e88cf014e0c4c1a9835713aa3eac1778fad033608743908735029e0c72395cfcf02d21fbc1898007071e1caa6f7cfcf02d21fbc7ec83131f32001c1c785650e573c6c0308e8a80a70c4c12a86971fb20a743f782ef1f320a0c05180530e421bec2af85651f56067478d46fb832e09541ab835309963eac0cd8fac80a7095434b829d0fde028c0a5828305660bbc7ec83131f321bec39a831d04161cac2b28e83040a10cc029472b8626085c78d429d84aa3f647e783131f321a5c1a9831102be3f5c7f784410cee37bc2b2887b119e3eac78d89730566067481b87d305060294390872b053a03648098140a06f09541898f991f9e3f6422083110156404c0a34ea786223a9a81ac255204e22e427d835911a540ce4738359117d179e2f383e4a0633f7444f889d0d062232817d021113e1a3444a5027a04e23f435288e0a04f1a6c34e88d88f0b409c3c24fd99fb21a5c3458906a05b177c1aa83de9d730d5c75c4e7b9cf640ae1ab85d709f6129a810d0210d4a1a3c4714cbf84aa10b417185e1197e409a7cbd0291f2e2362814c6a50d4623e2813d02711c61a2c46e50278d461a444825025900e1a8c4075023900e1a44409502191fe1a4446c501f8d22220280ed01b00790f761ab842d200a0f74804c8d30d4623a2802c35706aa40244698691200a23b280dc3530a020df236fc0070dbd406600984fb17253f1e1aa83531f8d405e1ab817b02fa219447590158bca12b2809c007071e016c63a8565129d404605d9000a01f0b846f5500d8eee15e43b5500b8bb20f7a804c3570bae12b2803c3571dca12b2745c14f1d15401631e8652a00705b4800c00700713ffe47c88ff0cfe23f27fec013052a3d5a7c6c0130bba3e32637c2d918dd3fee1cc838f1e7f0c0479f4e718a3a20a207ac0f101e603d41a58e7105fe3b827fcc8311fef20bc349882c9feb3e240038ce69fe70e1c56780511fe308d41a64fef888224027e4c35706a63f22503c8e70a4623f2498c931140d3fb61ab801306a2129c129818c9f630d5c1a9826b098e3ec27f5cfeb1fda238c33f88e09fdb1a2434a89069fd7240c482868311b92fc6003838f17e13fa63a38fa09fcf1a1c4744fe590c2218c343886684bf0d5c1a98561127106e60bf8834836706e412f81b280af015c0bd817d10b53f8e44e825506aa0d4c7cc889509e21a643408891111a227c1b18fc711113f7e4428fdf09fe3e627f0cfdf1f32) (q (ReplayFast.packedGroup 6 0x19ca062c8991f523f1c4448f991a1a180c79584cd1fbe13dc4478fad1f5611f414487731c0503061aa809d0856179a031c0530146018c12a80c1111a1a6444a8c91111e031465282130a0208a444340c580a6018c05182550182223434c889502ba052442880c501790576648888f052e3b544438359110a140430040bd90a2095434c889500221f0c05e8887013e10740438afc817b324444783550bb20fb41f28885010a02f43fe40c580a6028c03182550182223434c88951922223c2e48061113e0fbc4488397070e10c408380ef1daa0fb462787c3110a21ac13e87fd09be0adc74640c180c2014c051889f00c61cac7e388871112172c0b487c3018a11b46c5885104fa021c06040c582d21cac0088e610e56221c0b487c30b96052412a8d8b10a209f413080870dda2bf4389862719c1028e0038e8880c709540318695014640440b581670f95028e12a80630d2a014c446815f00a6018c12a8695111a080c3e182b910d60a2c030889f02ba082c0a487e101460bd416286fb05ea028c06242c59f32154c2b2855f1e363eac02a844285730184029889f04aa3e640a486171b8a3fbc5c4855f0fc23c6c7d580a305f20674062420384aa018c34a805302d222320aec25500c61a540a4806100a605747cc889f111a080c30b89011b8a3fbc5c4843d0abe1f8478d88891f560be4053819d018a05a43e140c585160312101c25500c61a54029815d111a018444f8f9902920d4c43582031faa19dc0b185650abe22243e18f1b1f56029414582f3033a031613386d70189080e029815d10d609540318695111a05243f081690f86028c14582030dd60312101c0a305ea0184029889f04aa3e6438e86fb0aca157c78d8a3d1f55057612a80630d2a001c1c790031fd63e840ae87e700b6330441f80551542085440341af88360f92031c0070072014c0b3889880c3014c12a865d06c63fac21f8fff00c219fc44c82b902d6095433f8863035e080c03141af8b9a082c11a8233105e211c40782c1033209ec0bd82470e2e1c140d7420385920d32031c2550cfe018c1a682db04aa19fc43d80630f56218c15b82f70b9a18141aa8353105e125c423830104be3934478826b04ee0a4c1628203101e1f4c3888553033633ac333871d086602941ff88ce892f095433f8063105e218c009880f031a083467842c584ee091c0bd880e80c7218c0098007071e08d4119882f031a31d47f9880f02f62cdc0318a1e85730d8c029825500c219fc44c865d087e3ffc7f5801302d60b1443d82d71bee1d1c27a82350bca20bc7f98dc3031e0ae2162c28d05fe0b141a5406184aa0d8c32e8feb00a622740b5825506c6197421f8fff1fd6014c44e8497051a0e1c003838f1c9a0b5c72b874700c208d40288c8689eb0e641cb82ff1cb113b680084e586aa026a24bcf8910220d8c48188650b8e09fc029889d04aa197421f8fff099a13b4475817f09ca13dc479847d1c021bfc38087770e961d8c3b584971092154c28d82330b55139640888eb099a240c13f8fc10a0a139412f879d109213c6382862e89db13b4461836304aa19747f583550bc610ac1ef44ed86c6240c12a865d087e3ffc003835309da13c44e6803c89e32044432801311d606441ac84e702fe22cc27b8b8089db23cc432825506c6197421f8fff06a6204427889cd1f820d8c48185c709da1e5c389879d0e0a066c26e827f00a6227412a865d1fd63bfc65e817b041620c427a8249055a1d1a27ac053113a021c3ea81691cbd13c647988111206137443285c704fe23ac0bf8cbb1c0110fe343868112050d8e12a801309e20d8c21f872b09f6362c2b988650ba615745a184cd11d60d6427a88b28ae709541b1843f0e5613ec2e5868109e2004c2ae8b43099a40cc45684f589f2064427a44fb91861a0445f44f58cba0e3c1cc856904aa13d447588fd10ca2044479817f0aaa2e8227ac6810c0a2184473880d11de09ec0bf847d033613d473288cd07961b6c3888771048e189424b44f590c237743e8443f887e1a0434188d8887f23f434688e086c713c46538c9106c623ac278829511660d6448a88c286c7324427882950cba09541cc838f06a61a0c21f88d32036229c27d816d18f2393473284f5108215cc46488e50ab60d8c61244fba03616ba21fc4f1194e095434184f1052a10fc27d85cf122a22e22e7c4f1052a197400983530e56362c42a85af02da31e47268e651eae13d46cb883b100222dc45e855b02fe0d8c5cc45af800e00fa27dc8a50e56228221fc2550d0613c41aa835306b222942ae84cd09ea22a43ff819b1b16214c13d817f09f6228c1fd8e65087e02843e287e316020bf462d44fb82fe09ec0cd82550d060d6445285c90c0a0f2c2d786d90e1213ec12381b10f8a0ab41058d3e8b5f11f42d744fb84fa0d6436c86f31d3639dc130881f055a05247f844f18cba014c12a889d20621a04395889505db221c648901b111e08a61ac888480a7095418980530cba1a148188fd91f36406c3958c911166230c1ac88ea80a70c4c12a8053120e08a47cc890305da23ac27884cd09a23f247d544f180a6241c12a82290626240c14282ed11d6170c27884ef0eee1e542f944f180a6241c12a82291f9e0c4c481828505da23ac7e388d10b86253c3f882ef014e12dc3938e30896f095425b8fac89df) (ReplayFast.packedGroup 6 0x13ac19d83411b9621946658b4485db19f4105835706a6167c2d285a708fe129c1a888f30b7e05e426e8cb91d390afe119828b00260afc2d282310b4e3ae40c68350857f08cc40882890bd6082c1ab835311fa13ac176822f0d9e2754479819b1996204447e84eb0cfa0a2400385ef1b8e171443282bf11850bb640888fd09d608cc33e828b0512082c1cc838706ae20c42a682ed05e6394c2df871885e708cc40883870732153441882ed11fa13ac33e828904163b9427688c30b8a1c6215fc4e5007108ce1458811051217ac105835706a609540298061113a241c18282bf046608bc4ea8fa111fa3ed441888f309d6066c176812f0e121e841798df71dc90bce1cc83571ca616fc2f942ed82f2405a15fc053113a0184483830505162044144820b06ae004c003884900c606646e2867510fe16c417982bf0dee08d426c81791dca06a44798eb509ba028438d812e857f2124030890700c6371443f82f300a6227418286791022066412a82890bd63e8447e894f087a13ac3f888d1014e13c4391428b9022082c475828b10920664392428b902223ac27385eb04160d5c1a9828b0cfa3a7c3ce8787057e065c0cd88f30996097c4ea855311fa1b3c2c9822f0a3e20c215fc8eb102217ac273828b0cfa3a7c3ce87050512082c0db428b91d620441ab801306a6014c030889d120e08cc11789d50a0620c40c78dfe84fb0c1427a427788aa40ba133c5d7200d096e2cf8ea484530e9c7564213857e2602044c68f0111006e00d835c82c31a0c6d940a985260582049c0a9012505963618932827707f43c141378baa25aa08ec3051915016630e8058818b3bdc09b40bd8a1a124a018c021027500be018802e811315d44ee406380b2001c029889d00c623f41cc838700260e3c1a980890a9a151c117856d078a22cc2608e14811301640628849000e310c05e8053113a0184483806311fa0c1412a85891ece0474567816b011104764fa8cd500aa286c0b287f0818b001c6218059017a014c44e806311fa09541c3822f00a216247b38cd5143605b467140bd80c6016447083c711f9018e2ce8f8880b302f412a821300b23fac0318fa120020a4c67782c51fe6321a02cc0bd00c60474800829308f2016411a8cef1b6e0c0c7c84059823a02f403190010526393477e8353000e004c1be84f703523fcc266805908f227341aa8ad100c2063c6e18229060a33bc2208e2704ea167479d82ad150219d42d8825b018a289c24a82b8845323b44198523057107660bf88ec823b084c05e806104aa08a418282770d2604746fb8860823b095413b869300c2084c11490110fa2018c05e826704fa0c141a581d9051609fc1568397071e00446fc87970e263a5404280d71d8a02b43f68b49159e3df44f78a15023a282a145c4cd12623fb40e8835084fb09dc12a8061042608a43498267017a0a341998861177e0adc6d5887884cf095434980bd00c2084c114830500c60d341a782ad051a2034430827d1962099a13ec4cd1f6109de05e825500c2084c114830500c60a2c7db8277069e09ac13e835706a613347c784c711e109de12a8213017a0184114830500c6001c13b81d9011109de105825504260a2c7db806104523f1c46788f9017a0c14031838705da2b3c0288ef31bee389c13b8fcb10c61f4c14e8199014a21ec15b82f3178e1c742c28da485db001c145838f18ea084c47c825500c6162415c428b842623e412a8061045202f40318387000e0e3c145822f1f6a3fdc02885210572310c7ca42c5800e0e3c1498c2a85733cec6ea428b842602f412a806104520c14031834f051a218c2e6835306ae27544788fcb03363e3c13b834d055a2c4c0bd826684fb084c05e825500c208a41828063069e0a344318fcb04ee0d341568e9704cf397c7fc426193aa23ba114c9050d2623fa109c007203a02f414a806300c20d5c1a982130dce0d2c137830505fe3fec6868d8b10ce220426585bf0bae0adc1014213817a0a54031806107320e1c1c782ad1dfa2dcc27c84ff1b1617f47fe85470b7e16c41018305191a33a42b68cfd045e3d9c5678a2700af015c40487f903021fd2101c8ff102623d447688670a3a09ec0bf8ca2818b2104404882910b609ec74b40c38332066c42140bd80c2014c12a835706aa227c06288510406030c4468699112a32441f7815d111e22443e1827d017a0d6426988870bb2323c43587fd056e066c5a840bd80a6080c12a80c3111a1a6444a815d0f8603141cb8387110a0fb421881570179030e1018053018a21442e6825504262254061888516e613fc26684f90ffa223c448827b02fe066c28e847d1bb2160425a40c380a6084c030889f1f8e2224395888706b2223c2eb8fe30ffa3acc13d80c30f85084e39582ec84070954029806311321a54446847900a6095444c8695111a0314428827f00c2227c0318433087a110444487e1014e080c435821307d6221c215847a8427014c44c827f0eba12dc71f4203814e014c44c82551f32018444f835706aa185c6478dc51712154c2af8f1b1f560be40ce872304ce1dec3ad8dfd07d6223c2f18886818b014c12a8d8b1132170434a888d00a60954030889f06a6030444386df1f523f1c44480c50b621794753888f0fc2029c1be805311320954030889f099a3eb414485f318b21e54219877709de))) (q (ReplayFast.packedGroup 6 0x1c1c782ec85e70c04179441b86ae40521ffcbc7039a387c4a443fb87f623e41fd88ef09a2239a1fdcfb3099e135c47443f787ee23641e188ac87ef0f141e388a487df3f4c10b821b112906a60d488ee87db223441f8e8b0fcd02de1cb8355071e0d4c1fb83fb016e113a1b1c27f153e38d2199c35506a602dc1ff4323872e0e3c094844e85fb241421a88dc85f317342e0886285e72b3c78a415785e605540ab888c85e71f0c0ac87ca85db2dfc10242c592063c74475428b850a0c9439a87990bde17042e188ea84133314192405380a6016444e406180b2018448341a9878e235209fc13f106239c4416413f940e148428f88ea8217154c6fa4063a002018c02c8209068a0cec1458f890b4e133433e8397071e399408586c90d62112416282b9027e238c46387e705fa10ec7408bc30f661c0c02c86c90676082c0d981791bd6216413d82c1036e209c0cc822f107d04fe09f81a8857302ac28541a9878e1fb209fc1511512015479d83c7070e23344228437045e014450c410b80c601647c485a702161b34105828b099a04fc0d48261878e23720d4c20b00c63e2426680590b4e0a2c08586cd027e082416283330332066c0d483c7107d06a6031805904120d147c485a707320e1c1ab8353045e2754028854d1056148415c413f86ae0d4c47c85c1197a06640cd82611089042e73282090516018c02c8f890b4e133433e820b0d6e010c08588f911fe0bcc14485c11d3a181405587950f3a0c8c6758705086606dc13186628217018c7c4828b0412010c02c8345099a001c01e8f3b0d6e0cbc1a0833b0b4e082c1cc83870026042c76280ab027e0c8c078846b151a285c31482b90a8e1534279822f03520be2085c0631f120a2c10480590d6e3994266867d0416042c139819719a60ccc46789050fde218c30280a705fa10ec13d8e3c8217018c7c4828b0412010c02c8345099a001c01e8f3b0d6e169c1058399070e0e3c08582f9045e153415c85210a3a15ec176882885f30e641ab838f06a615bc26580c3066627dc423855711e1042e7c480630516082402c83451cca0e5c1c786b708a611d4105833b0b4e13341cc838706ae00441a9878900a2042c07c8b7916ae08bc6258bf30ade02842658ce5018616fc17c8333108e1fbc431887b11ee09ec71f87b486670a2478042f9997a241217ac55711e90bce02c867d119a23e447f87ed0b823a7430282fd08762e1c3ca429d82f2146c256420980c601647c485a7047e0a2c266867d04160d5c1a982090d9e275414e889511f223bc14085c105f23a7214ec2091f12018c02c85a706a60d5c11f86cf13aa090414584cd04160ccc14e82b385020bd439a82f305663c0443d42f385020bca159c28104c6066c69a82b310ed0cce44c8891051212fc17cc19b19950bd63cc8703097e06dc0cd88f085e70bac1598d348413001c01e820b00c6016433e8f890b4e0a2c120823f05e61abc1ab83550bea16f41cc83970c360bd418384cd070e001c1c784ff09f2010c01c85470ad20824139819705f2224444f888f0aaa147461b42f98482016435782f905e20bbc67c87f285f3082c14081b70e061cd402c867d0026326469a8149055a3d645f980f103da236c0c842f5899a225447f82f11dfa13e4477819b1932053c67c87ec85e7018c02c8f890bea169c11f828b099a19f4105835706aa0d4c36889d5191e0bcc477889511b221e40cd815905d63262179c35700c601647c485f506aa169c3688c8f0516082c1e283c7114a223443984ff05020bac31588d285230bac159831e85170a443fe806300b23e242d382410516001c01c82f3000e00e40218169190d0bce1c3878903ae2de43fc82bd177d0a4614580071f1200e403180590b4e203426683450d921adc407881305220bcc02c833b0cfa0e1c3c4805116f208bc3fc87f71b8e1eb447b42f38086001c01e8f3b00b2169c4068399071e0ae428e857b10120bb669b89f68523018c14580590d6e204c0218f89000e00f41a28f3b0b4e20341cc8387071e37042a384f3101615a42aa89f685173e2403180590b4e08ce406817d878e201a0a3c7f9057a1ff209ace47028d018e1ab835310220a2c475813502fa08cc5c084d509c623cc47e84c30b3e018a119c17d051623ac1198903102205fc736886482fb04d414588eb0466240c4088399070e0a4441880510a9e05f477e850111fa147c5a48a2a852304d414588eb0466240c408829102fe0bb2148c135051623ac119890310223bf414882eda01e2192148c20b03a21bfc38087030eee1d2c39a85d104160d5c1aa850109f223f44798e4118921dac42485790aaa08bc12a8907113a17d4647876f10fd074626681b2826b0a2c11989030026064414885db05da17f42d382331206004c14581910bb60a444088179031e074412c82ed0bfa13341ab83550b7a0e1c3c4820b07320e5c003838f11fa0bcc44e823f05ea241c30d8bf3078a04d445984f911e615a42aa800718f63cec4fb42f58cfa0d5c1a989d51b561abc479887f11c2066c17581590c1d0bce36483c711c10bb6119890300260a2c7368190851708cc4818399070e0d5c2eb828b05da30b42538dbb1f750bb61198903057f001c7d3428b8466240c2eb8357000e3e9c25542339022082c144828b046619f415f884903320bb447e823f0476) (q (ReplayFast.packedGroup 6 0x4fe16a81e6825f124424a8c1082170a347b940178216018c0978c03000e00e400b828f07320e1c2a682e1027d04be28d80630b1604bc031810b002e0e1c0038ad500a20b847288038825f018c0858ab3025e014c00386d500ce3a1c5ac41a98316106a0bec7c702aa221a097c01705ae005c0978017051a018c1a3827119a640020a3c8dd1a6620fa09fc399070e151c6e5854c825f001c01c80cd19a5042e00b8063000e0744085880d044a11fc3fa830105aa110a085c1d1043e08ac10a882d108a0c040e88063002e016616a80070885005e0318399000e0e3c00b81d10926051c02c82ad056e04bc1158215086e21e40858844825f005c249814700b20adc16082ad03a2018c1cc8007071e20343fa87fb08fe042e17f810a80b3005c0a3849300b219f47c484cd02fa04bc6e387970e9a1c4c0e8806306ae2da446f808502f204fc56781a9045611fc17987b91cee20040d78bc70706354440441af80b219f41cc838706aa146c2a3849f035e0c9a0d4c01703a2018c7c484cd092605f4097813f000e203410a884505e600e209fc0590cfa051c46f8179027e06a4406821f03ca20b20d4c0590cfa237c0bc8225045607943fa41478ff208ac430413f80b219f446f817907320e1c16d854d03821fd4115882c825f203c11588f8821736ac67c805b143a272c1024017827e3e240be8063000e042c40887f9101e0be40978017055a0adc1f4401790220164406848b00c613341aa8bab159e0cf40a38a11002e180c3038cd70ff62d6c16385210fe9005e3498b6904fe17bc3cb874d0c5a16ec2908016828f20344088693099a2da4042805900c62eac0a386b7102618142dd852105b61fd20a3c007100e054401c80a90fb104be7c484cd02fa042c407880d10221a4c3fc827f05f217bc3d08ca900b21b3c36a81470ffa276c12e8f130ede0bbc0aa87f70ff61f643dc87590882255476f410b825e04fc7c484cd02fa018c36f810b11f2240c43188b102f613cc41781a911320af45d582cf056506a60be810b1f1204fc36f88b109e623c447c806307320e3c0d489050ad2155460241a982fa042c481805911f21adc130410b9f1213340be813f0dbe10fc25b82f91d3a1e84654879d0e0a0a2400381b704c6066c085803d09e6224442e88ef057a34d2085cf89099a0a24031817d027e1b7c21f84b705f23a743ce8705036e065c0d4879519d609541cc838f0d6e042c279856901870bb4061410b84c6065c1a988b50216141a0d4cf8902fa04fc36f843f096e0be42668e9d0f3a1c141448007036e3e940cd81a8896f3e2409f86df087e0a2426688fd10ca22cc5a284f3096b1e7447987051c3110fe266867d00b2219445985c709e623cc0cd8cbc84fb05b4630412f827e3e24266817d00c609f440888fd10ca240c36f88b309e623cc0cd812f0e021c2438987a11c1e371c156867d1f323e847c9834c84fb3e24266817d00b20be433e843f00b219f47c484cd02fa018c003827d101e237c15682b7028e0fa63fd82ff088509f602c867d02fa0be413e813f1f12133436f8c2704f6016433e84cd11f222c427988f1033606c438087090e261e2c1238593055a0adc2aa887b1b56241213ec6df00c609f45d5851b02fa162c1f48a9500ca2884567810d021203dc02986d508aa125a1f4c007027e122c36f806304fa2eac01e8f8902fa0e1c009818d03ba06ec49a83e905b63e621f4c4cd04aa12dc1f4857b14a110fe3fc8c2710c509f6156817d00c610fc28d813f00c63e24266817d000e19f425a84a3007209f40d987090f4212fc4328dc7120512fe15682f9184e218c15b82bd10f63cbc44c427d855a051c13e8f14896f203447e886111f20be413d8718896b0ab403183870b162a540328c55144104fe0318399070e004c2a38191027e079c031813f02fa3e2428184b10a120dc4009819107320e1c2a38357000e0e3c1a982db00a61b3c36a89d508aa31d4676810d021203dc24b84b516462cac53f8f4518d512d65d88bf715c1125e5878b8d17ee2b6209fc01303220e641c38547027d124e408822b11f911fe115821b0fed051e0a3881088f3211c44c8e8b0fdd11ae7c7880b11de13ac47844439e2a00e221fc2551fd2014a0bec17d057f175c003803d007213fc63b417d82fa0ab40318399070e004c2a38191057e10fc0f7813f827e015c5c7443f80c6004c0c88399070e151c0be82ad18a90e0e1c1817f10c2147443243839022147440642bf802606441cc83870a8e05f4156806303ce004c0c88399070e151c028813f00ae01bc515417d857e05f2101c399001a001c1c7801106a6272c4e2856883a30744406822711290746115822d0ff905f60038353007a0df426684ff03a213e41c1820300b208ac11687fd0d9205f2101c007007a0d4c1be84cd09fe074427c820307072034473886111de05fc2e4819b1705080e003803d06a60df427f81d100c60e641c385470406202428e8c028407001c01e835306fa13fc0e8805900c60e641c3854709f213341c783c70706217442d88590b92147435782030ad2155460a43838706173413d805911ca234c0cd86af0d9206dc101888f0e060bc439a8d34870705fc28e8b8e83a3204447e886511d608ac13d85d102fe0e0c0e842bf9f12004c15f8190886f20b416088608857133426d8fae85db) (ReplayFast.packedGroup 6 0x1c4c180822f160209f43eb41dd9f8a1a1c1ab83550f360ad444081b98c2216f20dbc6c304aa15d41ab817904ae066c0dc85dd095a3f142a08fe502f63e720cdc17906ae218c0bf817b11d220bc0cbc5dd08bd04de05e801702161b0c12a8575026e06dc0cb817904ae066c2ee81b910c605fc47441b982f2095c36182550aea0a2434381b9060a37946298c83086607640bf87e91c4a23220ecc7df1c4a215a0dcc1d91fc9066e0bc857506ae3f142558fe502fe3f9c4764197802e02f42ba822b02161b0c09b81b704aa065c0cd41b786ae0d542358931036a1774649419b8aea005c361813704aa0e1c5c08f8d1f8a241410181b51f721554609878914de005c7e282030d86001c1c78ec71e7630fc4938bf11f4631bc6ca4197845615d427585c517023e347e281b51f72066c717410b817a08ac00b810b036e13ac14485c50372077438c8575002e02f4115810b036e06e40f481b503ba17141ab817904ae3b2c115819711ca05fc42e41e9878e02f40db85c5002e08ac08581b903ba353c3ce87870e0a1e54675828909d60d5c47181e90466097412f88d5033615540d8829d0b25097e2ba835309d20fda12ec57507320e3c2b484f307ed08ce2ba835706aa0d4c28185bd0c0618446b48873107e0bdc739893883d302f40db85c5002e08ac08581b903ba0a2427585dd0bc2234c42c81e782fe1c620eec6870d3e238a0dcc5c509d61ab408e8fc504aa17742f08f8d0d3e234c42c817f1702159c0a341b7821609820dac35706a6080c26141af9096211209fc12f05ea23fa097c5590ab623ba085ce8f002d030e41f8211104d02f605e801706ae0d5406188130c160474085813f0abe04bc2de880b0eee17742ea85e10f2a202440787f909a237e209fc807002e203434f8fd0825f154c305835706aa37cc2af85bd0fee202c2ee85d5033a20246fe880e8217005c0618813060a02f433e835706aa001c01c816d1c4e18f423d40c3817a19f400b80c3100e032600b800712ae00e2061c67d0d121a34407880d192204dc404850106b21ffa05ec01704aa1b04361823280c7098c21c87d880b335940f3405391a6237442c85c306c5005e05e8017000e00f402980c900c63e2428084fd11d20164030813f0215026e0348a9880c3300c24a8b8a80b3030c003803d002e3e2428080bd09fa23a423e80610b9200e473288cf101e014c26680c900c60e1c009835502f2064404d80591182300c0d983cb0afa1bfc36d8ad50c4207745d5405980c6087c10a8227105e211c44c830100b1030e05e8017000e00f402981af0192018c009880b11e21b1c15f8501112223947368227025e06446f440bd802e001c01e8053035e0324030867d00c6170405e80c30512065c6018f2b099a13f438c849511c906be1a984f706f9065e144819b09ba3a8c0db40c3817a001c01e8f2b00c6005c003803d00a603246018061002613f42be880915aa2acc24a806717162e4c5ac8bab020a18a45fe40bd8186018400b8007007a014c0648039072e0e1c0098355017a201c79584fd101215f409f810b0322026c4008431083a05860348ac4827f15f424a80691595042e034857d153103261a985a106f902f61138289018601842e080530cfa001c01c803d002e018c05e8f89099a13dc27e8e9d0f3a1c1410f82150216209c46a88d304ba38040bf830102f2032442c410b80a619f403085c11f12133474e879d0e0a001c01e801709fa13dc2d080c3007202f41448063042a05840cd81b502f204fc179810b03d220a2085c17900a6005c35a85eb00c219f4031817f0216205c16d81ea827f05e440a8841027e06e20b0c06100a6058442140bd8512030c003803900c2014c01e801706a6223410a88391ea6097c3ce88910e0a066c26e81b506fa066c7328889111a0dc42ba8397070e0d542d084fd111e05fc428809b0862221c20e83cb185e02f478c40c380c2170400380391cca014c33e803d002e0d4c36586b3139a0df426685a10b3613dc061819705123a743ce87970e0a089c44f8889111e2244302847d1c0205fc42884e50ee6221a0cbc0630ffa085c3fb857d0409030e03085c100a619f406187fd10262024142860505e217bc14587970f42053c3a68ca90fb23a8414887f519f21fea061c0610b82014c33e806305123a743ce8705036e065c061406180a619f4003803d002e0d4c40880610d8a1b2c481889d06fa27341448227099a13dc25a82c480c3001c01c81af019e2044030889d044e02ec01e837100c60e5c1c38aef051e10c408280ef07b2291c39c8b24851f0f845a988c2835f2384030889d02b22044113806316b10186470881100a619f40038039002e018c35a86c70526241c48181af014601841a382ad051e02ac66988651c6a1e543cb8ceb0e262cbc707887f02f60b1c418428f8146014c00b86b511c2241c0d78397071e113c3f8815116c501864708053002e1ad448381af1022018c1cb8007071e0c0449383031092113c3f8821500aa2ada029c0070072005c031805300c20a4c0b38cee84c710cc21a83331005097641f86cb1071058633e801704be224441586b50d8e23d447885c11d3a1e5467581610fd609745978cf910ed097621984350666232a0d7c433087210d43f8833311a1042e09f8827105e20cc74f879519d605843ed82d70215))))) (q (q (q (ReplayFast.packedGroup 6 0x214441c818104222dda061c017010e1e1409f8df31f8a030c3518863105e08840ae40c3802e209c061885902bb070415d864b175504fe7cb888d11321a7c44a40a585ca331a030c0170baa19f4003813f0071014e043801700a6018433e8fc50f0a02946798156814b005c33e80a5010e3f143c2815d16b206be10b82271fb61fda0aec087000e057401c40a5810e005c7e2806b84ee40844464061802e0d5c1aa82550c6e09540308017014a1ae403581af196a20ba0bdc333119d0296029806104aa02940bd81b70361073e110822d105906de00b8159035e0f1c41641b1810e06661e3889482f7095400b8d6503d503662a9855512722242052c087002e0d5c1aa8007111a237435c88d9045a2eac2de861110e60abc054885880c3014c04380170bd605ec12a80611f8a1b4c0cb81af014a32d441340a580a605ec12a8061010e17ac00b8fc50da606641ab8355035e06dc05281b91031029641982f10232021408a80d9050a005c1cb829b0c123b840d887291bda2c7c28b809d0f7620843cf8d59014a1e544118ceb066610cc33141b780a605ec12a80870bd6005c7e28cb50da506c614287b10f2e35640d8888105e2198c2198435066621c20d8c7330f620bac1908325055e06c40318b2e8363219c04e88c48333005c12a8087033206bc65a881a826f10cc1998136835f06bc5088bab1aca073c5ad41af80de284c6b281c51521066600b819786ae0d5431b417b8bd60592030c017010e055c09785170cfa01840ac888710a205442e2827f1c6a1f843cb80e10e2621ac0bd8119010a0d8c124817903ca2d720bdc087002e0ab417286471c1e206c0bc81c080c3005c04381570a2e223442c814f1c6a1f9c3cb87a101c21c4c65488730ede0abc110822d1c1e209c46c817905ca14ec0f74053810e005c2df85dd0baa17840bd806b00c219f4321863f023202140cb815911a621640298179030207bc4134197911e21441b18179030207bc40d406b810e22640ac88dc80c309540bd806108ca2ff40358a5c80c3005c2f085dd010e004c44688d306320c6c5d582e50c96064c030417b802e17540bd8199010e09543c281af111a1a8446c8df3032e20fa0d7c255002e17842ee8087000e0e3c34f86a3112a223c4288df318ea20e454480550fc2081c2a9855f112213440ce8df91e5a37f20ccc08704aa1e1400b889911ba40a46f98847032f085c5ac417b82f6005c31f86430bc21774043801310a206640c9881704420734508417b802e190c08c863f0bc217542ee80870026065c44c88e902f606640c9882f04422ce20ccc6430c7e07aa0cbc085002e18fc321867d0bba16fc0438e3506c609fc3cb81790e2607bc124817b10520aec447417b892a2d920b2c08702ca005a0b6c5c309a217ba09fc087002e095409f81659f8a1e1209fccf3002d04de4448435113d018e1138063102504966858038823b17547e2410b86aa10a205ed02d002d028e1aa8124810f005c1aa801105be028c0858087085a059408e8f63026e37dc7138e29013d021e05e8017010e001c45c812f0071042e05e8017010e0d54361810b117104de16f8399072e0e1c1ab800d071e0bfc1818d2b1dc102f680080a3002e0b7c043812f026e02f436083c7117d02f64628455072e0e3c6bf844f017a1f9209bc6ad1c5904be04c85df01e9042e2ef842f07bd03d61aa842f07c902f60a88d26810f001c04380170153145c01c40a18196334a043c10b017a005c1c380f5025e19f436086ad0d7a04dc43088ff11f209ec0438d530fa21e8414981670152014416e884503320bec39380a101ad02a600b86c10216021c3e8816705be046431a80a90216021c3e88167002e0b7c0088c4d0ead04be07a801705be004409790010526059c6bf834b1fe60bfc3ab412f800e00e400b82df0526059c6bf834b060a04ba07ac01705be042c05e83d90022021404f829302ce04dc6bf834b01ea0c147f9812f9f2204ba09bc3570cfa1b0435e886111f2174c1b18179026e05fc0cb88e681eb00441ec809f02ce0a4c00b82df021602f41cc8397070e0d5c0068007071e35fc1a580f5069a016c18281151a563e440978235026e05b2097c305060209bc09f810b06ae0d4c42287ed1ff623fc46c8151099604bc5b7416d802606347b38a26827f0f6400b839700221b0c16f816b085a059408e8f63022a34bc07a4137802606341ab80570bba12b4299886102f620b2085c0171d1e042a08ec0170d860b7c0b5842d02ca3d8c08c410b826e133405e822b002e042c0db811d035e218c0b6813f0fa505b60d88b00827f02f400b810b0d8604dc266822b036e04740d788630aea09ec09f816d05be389a0d8c7170e0a06ca09fc35706a609bc17483011ff60c0c182884709961fbc0cc813f00aa1c2c0d841af802e042c00381af04e2334c01c41af8d8637da08ec017017a042c11586c3026e13340db82550aea0a24343811d03b217847e28b0d035e0c046fb41d98d86219c1828de518a6320c21981d8823b005c08586c304aa1a1c05e822b026e13340db857507320e1c0ee85dd023a06ec2a58164823b133436181e9060a04746f28c830ace10cc2e28df9161a38bc3ca883d04ca32241f541e984aa20cc6fc8b0d0f2e07a40d741dd8d86095434381b70aea3f146fc8b0d03ba1e5c0d7883303d3) (q (ReplayFast.packedGroup 6 0x14e30181348023014c00b80ab0022048c0a385bf0bba17542f08165025e09520b2c20b010e005c33e87851be608dc66382ad05a205940ac82810d4625cc431819b1939059644c888f1f0e21420a3c0ab00a6021c00b80071f8a04bc12a878519ce021c12a85f90f0904be2d38f88824702ac0298087002e001c1a981231f8a1ff481182550b4e3bc2091c0870ffa005c2f087f904f2004400b85d500a6082c09180e1101e40943ec8e35198a054a091c7fb04f200440ac80170baa177c029820b05d60abc18e87350f32203c40090251ab100460558053010e005c008812302ae038428b812f10e62164094c807010e223410580170252051c35c8cf2828f021c44688dd02ca39e43b741299172174c2ee85d50252234a091c087111a02ac02980170246216407a85bf0bba17544698807025305fc46e820b09ce330c0a38231104d03d6043888d04f2082c00b835706aa3f1447182f10b7a184443982af063a1cd438a812901ea09543c28c91100e234c0bf8f26825314ec2998827188e234a091c0ab00a6021c00b85e11f8a048c2d285a304aa32943c241238156005c2f08087111a014c07a82e30cad03d67e288e305e2082c1ab83530cfa167c2d386b9094e130c46e88d301ea2352008c087111a02ac0298017000e0e3c02d87e7029e0bbc008861102520fb42b881230bc20b346c88f688247209c1ab835510b2048c2df85bc8253005c3088087111a1f9c177814f071e001c02d801302de0b4c0978517117221642e98123104e08c4663853b0612064441f85a70772234a091c27904160d5c15d81228023021c44687e705de053c05580530416005c1ab8129055a00440b782e505c604bc4138859117209e42e98123863a1cd438a8c47048e234c0bc85dd0ded0046008839701ce021c44687e7029e0e3c003805b0156005c54483ed161637cc091844f169d04a61cb8ee110e6021c44687e705de014c105801702de3dd40978517010a22e442c85d304f20abc66c82488157014c1058087002e0e5c1ab8355023a095405e86370252344430186110156073c44688d911c621cc0638135038221620e7c397002e047412a8087017a0d541ab86370252344430880ab071e113c1e3889510f21fb447f843917860abc43081c19dc2145c0b740ab802e014c08e8255010e02f41aa83570c6e04a468886110c0602ac0cc80530252047412a8087017a0d5400b83570c6e34443018611015606dc08e825506aa005c1ab8637177e014c094820b023a095404380bd06aa005c1ab86371a22180c30880ab02b2031c36982af0382014c094811d04aa021c05e8355002e0d5c31b8d110c0618441e380aa827f219c09cc35706a635a433088350aa6155449c885c8157005c105811d04aa021c369835506ae18dc05e888d11b2238c43980c7015604d442c8e6f010a145c64b87ca826b0abc3b78bc70e6215ec43440ab810e223400b8007071e05240ab82970156357428b8a8d055e2162094c0530416047412a8087002e1a9c7e285dd0bc204fc09488dd11b221644698f6d0f2e1e843898ca9188e1dbc41388730ae208fa094c129002e3f142f08355023a09541ab8637017a182c2578397071e004409a844b02720464732809e82730e5c1c7844b010e39940b7413586aa014c08e8255002e0d5c0438637017a182c257813502de033c6d58f74826b005c7e285e1010e0e5c00881191dc2027c72380d306161ebc6b84129827e056400b80531f8a17841aa811d04aa0d5c31b80bd0c1612bc0038311025219ec62180071d2604d408c4129802e014c7e285e106aa047412a83570c6e02f430584af0252045409c8f67142904a6008815b025234a209fc08703990476043801700d6047409f40bd9aca005a029c087017a014c0e6c19911190576043801707de08b42b8887880a7057412a80171aca014a0e2c0170bba17542f0885b10c621841168f028383218428b8e6f0fa2021464b4053802e014c17281ea80a7057412a80bd002e0d5c1aa81cf0c6e359402985e11ed2070441683c7104d07065d582b110e606de1e3887880a702f40e7835502ba095400b83570c6e2eac6b280530292004c58f81b70baa099c7b48193038220620dbc1cf06aa021c12a801706ae18dc5d58b1f1aca004c3698fc50bba064c0d881c1105a20a40db82ef1e05070615d83ff10c2147c42d41b7903203843ed41b190c60aec4174197825e060671a85f102db171442a40f5850a08240b640c785e20bac44040bd802e001c05480f5002e0d5c009818d017a015c2ee81b6817b014c0ae818101ea02f40e28013031a095400b86a90d72021c1aa8197022e070419185b10c7e0764691816f188a031c0e683ff0362290a063c82f106620843ed8823050a031a0cbc19704a907060ae80bd038a095400b800706a607640e08f6883b3014c0038f75007107160298011019e027a0dbc533095903d60db8016813b027407a406385e21e543d08ceb1952198c03183248303005c0c081b785ca32d20c0c15d04aa005c1ab8007030206dc29984a709fa00f20dbc15d04aa001c1a981b70383168477841b7810e206c009818f03810606043881b002e004c2ee85e10c8618fc447885103260ffc52181cd030206c60e28a2082bb021c00b80130cfa01843c2860b1da204fc0528df30ca2064c061888f1036) (ReplayFast.packedGroup 6 0x14c0088285001a005c35586bf0cfa06d447a822d05e2018442e85e100c61e846548325013b055428b87ce80c719f41ab89cf0bde23942e284a7117a19148164061850a371c4ed87a1055e32a443b832501c2053c3f54053801a005c35586bf099a13ac0da880a8023003400b86bb0d7e021c44a8899002213ac3fe4011810e19f400b800d0d7e2254355889f0d7622641ab835500c216f4308886b00a61ecc3cc86350bda0042030c67d010e003400b86bb11321afc44a85e110a21774447827f09c216fc0e881e70ff9014e30482f706ae0d4c6b4866101b220e2008d02d110d00360298087001a004400b835706aa19f408e863d00c21e1444c860b1f8a37cc65985df0bc220e4447888710a2018c3fe84e702fe2c32031c2150ff900360068357073200440438053071e0e1c00b8063063234ac08e82ad0cfa0274028810501521e241188caf07ba029424680ab0b3a1e1410380be81530c6418b8b46813b00341ab83990022021c029838f070e005c0318d2b023a0ab433e8013013a02f40548cbf0f0a182c65981eb032502fe23c86a307d902a600b8013000e40ac0548190817b02740068357073200440438053071e0e1c00b80631a560ab433e835503de02940618b5d0baa194c2de8f9f0c220aec40c409d801a0d5c1cc8011010e014c1c78387002e018c695811d055a19f404e80a501561e1400b8df3010e3dea055c00d06ae0e640088053071e0e1c00b8063063234ac08e82ad06aa175432985bd1f3e1844157901f01e902966f58cbe813b00341ab83990022021c029838f070e005c695811d0cfa004c7c68fc51cf61e12031c053010e004400b835706aa10bc0318157063605640a7851710b21f9c31e811d01c22eac094887280c7014c008801707320e1c1ab8355001a0e3c31e811d1a562f1c0318bab013a3b1c5098789167612541ee409d978e004400b8013020a040419c809d1cde40ac329902303223e7c802817f144502765e3867d0672004400b8105010e004c65f87850c1632cc80484950322288a031c053035e005a029c011002e0d5c1aa82550c8218d42de4011810e005c1c3801100a20b9402985e10a2e02747e28157014a095405580bd1ed2031c03187d7118a204c1418227064a325c39a80850f3239bc6ac890480c702ac02980170bc23f141c3801100a20b940528255017a3da406381a90a2e021c0ab80630f96201c43988d3044e02fc782872480c7005c1c3801100a20b9402985e1014a095405580bd0cb2180c7e28f69018e06a428b808702ae027409b8283025e018c43788bb10023d5405f41378f821ee41138281064a1cc46758cf5165e1edc219843506661f22097c017070e004402882e500a617840528255015602f432c86031f8a3da40638517010e055c14180631ab204bc11380bf192e04dc43d412f802e0e1c008805105ca203c7bb83c7101902fe141835506a6089c1928c970e6a1cc404286ef19d633347378ecd165e09b47c588ce8157029400b80530bc23f141c380110a2e021c0ab8051013a0b9444680ab0f86221c3fe889f10d60a1c09787b30f321bbc6ac80bf113204de0428e6e80d7021c0e84053810e014c1c3801100a2005c172806b113e04dc32b86a9039904de0438053002e0e1c0088051111a14ec0cc41358c1617546b7406b810e014c1c3801100a2005c32e81350a7601ac12a81370da504d60438053015621ac428888d002e0e1c008805105ca195c33e812f0f661e6409a8137810e223400b8387002201441728f77033104d671a8898825f182417b865d19ea198c09b87e08157021c4468017070e004402882e5000e0e3c30880e10ae2016c3f0883902a2015454480eb0551014e00b83870022014417280ab10b209e40528255017a014c7bb88dd0b8e17c43cb87a10e2632a4091887301c215c43f3883f029e3c5a091c279055e1dbc123820b1d31014e0528255017a09e400b83870022014417288d9045a048c43982eb055e2f1c2c389db11ba1754353865900a6238a091c0a504aa02f400b83870022014417280870c2204bc68840a5802e0e1c00880510cfa029408e40ab802e0e1c008805105ca02ac33e86910d461a9405288ff1ede23e2055c159002e0e1c008805105ca095405e80ab0c161a9c35482a70cb2048c13c812f026a0bac15783210e6a0f1c3cc818111f104d600b82550d5206da097c0170d520e1c008805105ca021c1858d0e8247005c0e282ef05d61f7c070884e816f04fc43040aba002095405e80ab002e0e1c008815900a20d5c1a986030c22031c091812f04f202dc0ae887911020c943988ceb1ad2198441b85530aaa24e443b412f878e218205bc15904f20abc1908731078e33ac47f8b2f016e10d4466412382b2005c1c3801100a20b947bb8135024604bc43141238c22031c0ac8285032e1e8465483250642089c0914135802e0e1c008805105ca3ddc30880c70c060d5443d884f110238d43ca8ceb0cc610cc21a8c4510e102ae0ac8017070e004402882e5010e001c1c786590baa02ac431812f10f603842b8805b08f203ac491412f84f224141578df10e6233ac5978cf508660bf40bd87ee815716fc0ac82850be21e8465480ab018e0c9419082270ff6048e15787f881570a140ac8017070e00442f887a119523c5c02880e10ae21f740a982270fed))) (q (ReplayFast.packedGroup 6 0x5f45dd8319175505fe0ab803882fb0c545cf417b8776319c09c416d837a091431382c282cb0de46ba415d8c9e151a003c0070309056600383bc8163001c0584157800e388a0aac0071d5d0486003812082a7001c3264151800e36ba0a7c0071b1d051e003860c8287001c632413f800e0f9a09cc007074102460038090802b001c00a41378cd611d2097cd390f4504a65b88b6a8247077c71d411d804e149c01c804f049a3b12050c1d5094212045aa80a11a99042e0038595074604841c881e51bb503d66df8a1100d2278a070c6290396121c1e38f2481b301a45a340c986e62fda063c00701f20efc6e480271afa011c3268143018702b401c40c1800e35f41d380e3024102fe30c82a8817b100422b8420816f0f5472240a5800e14441d381210b2a0efc023864d014a0e4425c8d031af22d040e340ab8b460ff425c80a481470754240850f0b46028c0fd81f28153101c6eb40a5800e14441df80490746267c6c040a3877e1654288848103f607542b782390c163d0c3568cac813b0f441e98d9d0989021e314876680d701a44f7406380862a4a030c0070342069c00a4059800e0c3c0cf405780ca2ac2029c0651571005e4af895d09aa244a009c1cb0a5d004655f810914f500362e28d60800f00340648017001a1afc35d800700ae17847c780610022014c142867d06ae0d5402c82f100c60c9406080a50b8a17bc3ca8ceb0026155433086030b79018e3988ceb0e6a1e6400882f100a60a140038017001a1afc33e85ef0b5a171433085550145018600b800d0d7e01aa02cc0570022014c142800d002e1aac35f867d11fe08b402c80610f4232a419281550a2e1f5a030c053000e003400b86ab0d7e23fc26b8011050a19f42f785c50216231202cc0170022003435582ef00b2031a02bc053000e004400680170d561afc33e805711fe219c26b822d1b8e1e84654876f11020184177805880c3371c3d08ca90ede22041428325029e016607087f280af005c00686bf00d600441788053050a001c00b800d0d7e19f402b805900c21ecc3da87991952371c19284d700c621e2030c01105e2014c1428007001a005c35f867d06a6018443c8063064a1cd43cc842b1b8d018e0a780e10fd90186029801105e20a14003867d0aaa135c3328dc708661e8465483250292003400b842d08e901660088053050a001c00680170d561afc33e8861109e135c02c80b70b5a17bc3d08ca9064a053c07087de80b30a143d987b50f3232a42f783250b8a055442a8b570f7d015e00882f100a6001c258800d002e1aec35f867d0c1201644308057027101661428357055e1dbc4ed8735099a0fec38a85dd095605e47074057850a1ecc3da879919521dbc192886102aa135c3df85ef16ae05b2029c0070022003400b86ab0d761afc33e88f9120a08b42aa82f100a6218c02b887b0c1221f43b740578022003400b86bb00a6218c13c86ab120a0bc400386bf11f21554116867d06ae0d5430880570ae2211c0ce85bd0bba23a4720877d19521c3c192806703e1015e308886304f20bc433e835706aa06c4417831f0e6a1c5462388e90bba16f2029c00d002e1aac35d8905000e1afc47c8555002208b433e835706aa178402981b910f5014e17886090cc21ed465480610502203a003c011001a005c35586bb0d7e19f41ab8353000e23e448288f1045a0bc402c86030c2221ec02b8863101e0a040298061864a055428b87d280b3003400b86bb000e0d5c1aa805910c617842de4059801a005c35d800711e2004435f88f9045a1aac482867d06ae0d54121805710f618dc6b285bd0bba23a402c857103623ccc4174059800e003400b86bb0bba23a400886bf11f208b43558905010e0e641c7856f108e15647c6823f101e05fc5c8405785e20d5c1a9876f0c12014e3988ceb1d0a19845ff8846800f003400b86ab0d7e19f400388ef036a133402988610b8e371c3cb87a10e2632a402b8017001a1afc43080110cfa0d5c1aa86371aca16f42ee88e7188e20b409188790ae2016202bc011001a005c35f867d010e184443c81d10edd014e00b800d0d7e1aac0da84cd002223fc17882850cfa021c1ab835506a617842de86030c6a014c3ca87a119d632a433080130aa624e41f740538bde171463e88be80270c940aa85170fa1001e008800d002e1aac35f867d00a6018c030809d0152004c43387f905e2001c42d8e9f1e061e540a78ceb0fbe02dc0708609109d001e0038fa4802702a40088285002e19f41ab83550b8e371c3d08ca90ede004c2ee8d650b7a12b430881790e321fea009c67d1b8e1e5c389809d0152004400680170d761afc043838700260644284837101560144120805711be37ec51082bb1dea10b45c640ab8152004433e8dc70f4232a43b785c7050a005c02c85710ff6079c43a40598026064400680170d7e021c1ab8355047e18dc02c40a9845a004204ec017001a1afc04381d1001a005c35580110bc20d5c1aa85bd0c22031c142867d013a1e543d08ceb19520c942f0835706aa16f430880c70c060d4c0aa85170fae35a43308bff0f79029604380170a2e05f204ec0170bc20d5c1aa85bd0c6a0044142867d000e273c2f785c518fa3e9445d406180a60044142800d002e1aac33e88f5045a0bc4030885d013a0c9439a87990bde171408588bc80c7) (q (ReplayFast.packedGroup 6 0x82656f8c8513861a2c4cc41f98b3207e46e8866d1955081e103811480f30edc2b4836908a5000e001800f00f2063412782751b1a351a0fec1fd03ed07460e889470426261c15a898e840f026c068820681132d7c5b689d701121a4c4d442078232012c1db809b03aa01ec69e81cf040e093c6d04207876e026c0ea81cf005a07a4025807b1a7a07dc01681fd813200e20fbc7a51c8e34220e8c3131306251a0e7c59903f23744182823c825330ec09441c997763d3459441c59b5639fc15241bf8a22165c3c88792837b2eec2308bfc8357105c6ce41a780de2fea063c44706dd026e04d80c7146a01bc0d341a99dde016a0d3c09b00862eba06cc3711a0d023e122808e8137026c0d380d9151237046a440d980ce026c0d38dc101b1069e04d8c8682c324444858223121903ee00c804e815f019c5a5409b81f60e9c08180fd020a03ac6e08047034e12ec057816101362e2a0b0c1a902c201a455d8a8515920de412a41a980422eac5a98bbb02ee0d6c3a1865b18da10945938d2d15e105de1bc8c00815f14446a284bb076e00b40bb840f08de19ac018803d0372056c057844c82ef165c2888d45076e07dc2a3863302ee10641e88036834f03ec6e08019175a01a455241a59a4a1d945f04165805a31ea07dca3501f6082411f85991ed5047601b827481f728d407d80651692059425d8e1d06f2047454c4165837e2a5c0e18a9482373cec51a410b8b1e3dfa07dc019146600640328aa480af327c2b5404f809e27b40348a44809f01bc02b401986c200640278db88187009c06140e380523bc200cc019169601c40338aa100322d2c0368dc1141d022e200801c806311bc045401980be00c400c80d10215036e63f8ad48063006463f8031003231fc0688a2e81170eec28885970dc619ac0dc81a516ea0802018c06903a100761ed801f1c0d00661b0804f011606a401881ab038a040c1b98019003a01bc513401d95b22c3c0fe8107171900661b0804f011606a401881ab077e340408d8d9b038a040c00c806f13fa007406d81650e82282451c87531df603ec51b81a71481036e0818a6080330d84027808b035200c40d583bf1a02046c6cd81c5020628bc5708bb5162a2ecc00c816500ee101406d4031811600c408280fd01c500c60d4808b009e0d8401881ab86fa341a018c1c900de27f450f806f146201bc0e781bd048a28ec0d5803083932eac5178b7703922ed41b9811c8353010c04540b1816209d2045c08b0b323dac103804f011637044f989e715260ddc0d4811c840f08bc045411d892224d2045c04f023a03ac08180fd020a095c1b080691756022c1bb820d15c1022e57a8cdb01162ca2101c33d08e506c62cb864712d9050e230858d07910476085820313cd042e032823e81f3077c77140c58a8a03060a38cac811702345d8404f8b2a013c04581d51ee23a4411d81f90141022e0278c7f040e022c0d883bf00ba361c013805b124e031408e81188117013c103805f18fe08fc0e8404f809e081c0218dc11e76279a027c2070a22022c02783a7018203ac07c80f102862d2c0388373156a2adc22d8a74809f022c08583bf038a361402e8027124e091c0278b4b00e201b452489ff14960dcc22d424787461034090410b840e2a84103806f13cd022e12381e30116081c08581b102220efc013892700ba013a123c24704ba031e1df80c701c601746e4804e84bb022c1038d4a848f022c08a810b8116042c10381b19a422a2a045c05f040e091c081810701fe022c0378a7f156a07f466e408b86e630d44ef89e1003e022c064833d0361077603781dc848f081c12380fd020a038c08280fd04af0dcc5548abb14fa09560468a76849329fc55a824914e9091e10382471dee27bc77b806f15a9091e1238116849302345d54247840e042c121c9ef047f01bc559423384562d4a103c207045f3704104c0651469081e0338b4b040e03ac03480671696040c5d5837300ce2d2c07e8069020a0824106cbb1011a2c52104c06915dd081e032820380d228ba0fec373173a032419e8461177504be62e80411a76033406a8c571b1a04ba0b6c3170c4e1164055c72d02d9028e05580a2818f0414063419f9b0e042a0bdc1330f1d05760ae817a81c703040cf8103074e038c09041f79dba07da0fdc39d043a269c5b089a882ef10640bb83d5002907de29484190b6a12aa0f9cb4d1b2507c608a81e9809601ec00a417383d224fa017c173009200bc79a8095032107be3c883bf009200bc0f78095000d07be0c8812b090a262a095c191090a24ba071c3bf0092009c68c8cff03fa038c0898d9b025605dc00a81eb87aa020a0f4c26f193e235a0f3ccb7048107960678e0483bb16444fc41d983be3d720dcc5110b2e15a20cbc1df037102a6590834501521cbc791812d0bee363476984bd032d06061d185970301074602f89e6839f0d8429641cd8806317a030c061138907160938e088383010c56241b98b2e38da0dbc3110c6106d67358a5c836311844fc41af80862a6a0d4c1c91545069e48c810703c9020604080e6834719c42b741a188c62d2a0cfc1e3022506762d38d5e8337347c778415d877605720ccc20d12e9065e2cf8c50830b077c75f4029800a00a40d1818c82bb104428c813882170e8c28885950156048408581f702b906062888d7682fb) (ReplayFast.packedGroup 6 0xde63880b08007026c25283b7009614441c485350a7e000c03d80371a2611ec33589cb007a17fc06e833b0496027c03c8db519bd00f6001807b0136012c1c485350a7e00dc23d84a5066e039c06e40378a2200b401e803904aa058c62b8079087a00da058c24d066a035414c407b8a2214d40258003013601ec058838903be0edc016803d0072095408b80d704ea05c4725411787ea38ca058c09b0096000c03d802d0a7e0e9c25281df091209ac1348e5b049a23ec05840f38b22163460040b185ce02c40fb80f31e1d02c617383e106fe04446398e39191d01ee1c4838d076e06c4068817b026231c43378e4507e200dc2258c57016204b413a83350531000e02581c50006080c23a4003813612940e885ff0a220edc29a81c51e7e14fc1c4838d043a000c1a786cd022e19a400781711c8a09d41f983d71ec20f82001c21d03a214441db8535038a3cfc04d802d094a012c0ef804300f609440018e4b1c9209d40fb80cb044603cc0a0407b8136012c0e881c50086087425283a7071a122467b82b902ae003c03d421d8136012c28883b70a6a071479f8207805a077c0fec03903f703346698e4918ad074611e81c5813614fc29a8389071a129402581d10bfe071423984750d9e03fc08b86690cda0f8400781711c8a368c13a41c583f6026c25281d1009617fc29a853f0daa26e4140838d076e077c156851103fa2eec0f48cf7038a09440658e4905ce09d44808e7e838b2eec0bc8157031208b40e241fd8136012c29a81df048107ee04d84a503a2012c2ff85350a7e1b544dc828101a207c65dd81df03d20894116895083a300b40e88d4308e9074604d853f0a6a12940e881eb81ce1b520f4c99912c2087449441d18136074402581df0a7e093417382690a6a0e9c1db8511120231c412b829900be034c1bf856283a3012c04d853517d507164cd8985123a266427588de83570b2c11040c7843a2eea000c3b707e2103c2258d45089200040634165881e25a2058c24d031202c2098c53507120edc28889cb18e615bc0988cde82ab002c2a881448297119c5b8845d16cd029e4e08999137626344888909014e052c650411d873a0984490811d03f60874588869513550476230845d180d045e334866d1c8a367c00a807f07a6047203dc11105923cf2025c09b18fe012a02ecb1d17ba0234574404b8136122402e84a500f6012c29a8097022d04de0b38cf681cb07146e6404b80ba01ec103804b01c9039e63b8cf6809700b404d84a50912144402f8d4304b233dc08b815b012e0e242a1804a81cb01ec08c40b7805a005405b8d9c817f05440f58d9c8097012c7868286813f00b401f407b80f600b4103809f0b2e31ec1a6409f876e00b42888f3f02ca049203dc02d01360174103807b031200e463d8155009203d203dc02d0136017425282070912039403d85350a66025c08a80cf017e002404f8c7d0552039a05fcd9d017e039a03dc09b005a1444244805d094a0394724807b18f60452073c1d104ed01ee1db802d03d201ec12f81fc81cb061c63d81f081bb1b5409b86ce81730fcc05c4095812a3c3204bc04b0355020673a8a3480bb025c01681191a86017466680810c02039c06e405d8136025c08b80e50329016e1db805b124e0172072c0dd0a76026c040809700960394016803907c231e414540dd810200b404b81191a8618041db805f022e081c1198ccd007200f40b3816904ce0a044dc80dd06d224bc70d4233813604641f08117009600b402f82770a2200e454e816702b605a414384131372099c13e891d132a08cc4cc427d87c20c5c5a989bb0d4226f213bcbab04c601bc038805f1425039e01c803d02ce056c0b4837101cd039604d802d000e00e40728092827f00b41db855f027e0dba060c53b0a7203040ca4081813633dc04b8119019a02041988cd31e51020604b859719ee026c08c811702d2056c13b863f0c66020213bc5971c2e1b543688e6f0cda19a454e8f80838b326c56a808b1cc5020624483b70a22105c2de81c50101039e04b83e1022e165c103809b051603947748d8901ce36ac6de89b904c209dc13e827e81cb012c288853d000e03946a2428b8096122428881950bd214f420b8d4485132ccc581808d18650a1e1db8d3d01ce36ac0e2856f05420802142c3b7047e1e9a141cdab1cfe0a8a140c97105022724350899c85031a6c34c8693133509fe5848a711dea30f213ec91313a2257213dc96512c61a5c4a84279923624744958ba7125909de4b78a4084cf2eec034806f13f1025e0b2809684cb2f244e98260844310446c140c7876e157c06340978442025a130c95916222724342899a812f025c130820704ca158c07a42658136093c016805d01e909861308221840e00b41db892701e901761db8d7b00ba158476c4097805a31ec04b421b91260abc42f4097876e144404b802d047e18c410380f4812f00b410d80970071086e0b28260842f085c1128221042225da10bc21b128a085c4a9421b845a086c4a04263975601a403789ea84c30454025809b00f634f401681fd03d103d607a8dbf00e227a212fc23f1e7a0a840e2425d80ba35aa12bc9cb040215ba12ac3b7047e19c403c423f86220c342b7423d805a23ea117c09b03aa16641204207813603441034223879a02e2109c00b03190836335846f0da5)))) (q (q (ReplayFast.packedGroup 6 0x1240068e7d06fa308c40e8883115e14ec35088aa800701e402d80190002002404d8003018e012405f807b0776032c29d80c105c60652065c92f025612140c781df0189031e00c80010006013a05fcca5192a175407c81950caa15140ac400380b60064000809b0b320754021818f032a1214652892f000502de1078199123901e604d805b0002002403c80ad8a76066a03cc05b0002002404d8511013e01e405683bf016e02e44e58dd10ad2131c0ff85b30b6e00bc32a8247021d02e66f28311061e1ea205bc1df03b218ec7688194815b144404d805b0062027e1d38ba280f3017c018c22f0061016e28880190002002429f809b093a129402d815d009201e404f804e80b7026c0008019001214cc04f853f00b6029e28883bf024205cc7bc409f9b32002204ecda91a85024e0138d9b027a01fe1a680f9069d01ee0d38a5680f3144402383a702b9016e63f804e80af09bc182830100ad012e69c8ef0807b3cfc1a1825c806b32941be8c79123d002604d8c7f000236e4004400f801e2ef2004c0090063000407d400f975a070c519400d94b60194561400b94b601bc5dd40098002026c288859903aa3b0c1c5849d0482001c2b68485098e34140c6827306fa334c01d40078136075400080e280073cec52b40018976000400181530136001c31c86490012101c24485bd085e36c2003c0010006054c02483a30136252c02380f500020e8c04d894b0006054c024802d1a86001c018815b0e5d001e590846d020e0e8c04d894b02a6011c0248e7d069205141334003800e000c0168001076e026c288800b001a165c48c8f3f03be0492006c09b00020e8c2448511069a076408684a51a62048407a400b826e001e006809b000e002c00785330a76063a007c001001a026c0038645000639f4216804700921bc4133400d800e011c024800301ea0004006859701360604252847103d5003604d800d000e01240238035001e002c0168191158e00e201ac00301e9003e04d84a5000e003400180011f060edc28885f9001e062c29b8283112e2eec5e4884d17da163c10d400f8136002c0168d4318f6364a003c003076e00b404d80011f060e8c24485111a56351420584091c8a151c003800f035209b402d400f88161024722822901e9001e00083a30a220edc016809b091234ac6a2840b081239142a781811a6200347c18d430c02003c00380930071003e00084270bd10036001809b00020e8c244851103b204342528d310242041c07a4003876e00b404d80011f060e8c24485110b3207546e08e69008603446b3894b000608e40a084a50c7234ac2de8009001600346c68d93019602e2006c00b1e0e043a001c3a3076e14442cc81d51cd2359c79f8919094a0d2c244828d1a62084c2224001801a09a41388003000200b404d804b030a120a006c09b0096000400181df19020edc01680f9032a09d40f18039015a0b8c1c5859901e9000e04d804b03be00040cb848901fe000c1f080370162003400783b70ce204cc01a85bd07e23d9201ac5110c760a7c110400f83be3204244851118ae09d40968035001e01fc0c9803d0b7900de6528194802f08445a9400d84a6192c2f44003813600b402581df00023204001832b0f01000e04d80010096077c0ca82e30006026c000804b030a065c4dc847303be065465283b701a2040c0a481790a360e2c01b89010abe0c3c7278371001a005a01bc9b908e632940a4811d17760b2c13c821f044e2542001c09b0096077c0008002802f09ec00b827e801b09e41f0800d041e2d4c4df89bd174e2642006c997133626544ba84e70019000e016809b19021e02000c09b0096077c0018b4d006e01e423d800080f3012c01b807900f609c4134832906061e9c063802d0905025e0a5812880f7026c02581df00062d3403c8037005a01ec47d834e80f7026c025800300f20b7c4a540798136012c0ef8003169a00dc23b8489094a025c1db81790a2231c44dc809f00f209c40e7807b0c7614cc722823f050a235c05f86f11b3a02dc04e83cf0312029c06b80c7821203d2053c0f3014d02fe24484a5012e2eec08f816080f70edc04d804b03be000c01b8b4d0912129404b8c7100f2073c13889b908ee00b46f3807b027e047406380bf05cd031e1db809b0096077c0e78003169a2eec4dc803708ee031a03cc09b0912129404b809f03be0edc016851100f218ec2998ecf1c8a272c2b7827500fe01441208257073e04840a883cf1c8e044203cc09b0912129404b809f03be2d344dc8477005a252c6f3807900f609440c4817e813f093414c80d318fe044201bc003009600dc04d81df0a2205946a280090016063472583e11b62391401ec63b035500060ef851102ca3514005818d007a14cc00081ab1c8900f6171854c806f012c01b832b040e026a01bc09b0096077c0018b4d08e600f4299809b0096077c0018b4d1372129401b85fb01a2122404b802d00f604fc1308bbb013e09c407280bf84a202fa072c9b905ce031e1838916813f03440ef8b4d177600b402f8489094a025c03c8251017e09cc100891680f72094445880502aa031a03cc1df031a0b9c00582ab0c32367201ec09b0096077c00185110a9a18ec722804b0006026c0ef8b4d137212941db80370bf600b402f80d1020607c43788d9d07a203fc1b5837101c9) (q (ReplayFast.packedGroup 6 0x3e23980030016001c2a08009002a33444b380ff0101002600b80070032001c0048015000633440074017800e002400a800319a215040078ccf031a0014744400f885a003a004c007002e00540018cd1001200666678da91d11005e00380150016000c1028cd10942150401189b908e60f844be8967002e26ea006c007001a005600a8c631b16027200ac4a10a8232546528036801f2b7c104800f0d461a444ec400f84122b7c4d28689134100360018cd10011002e0ea800d1ba500264dc84730411001e00180070942002c1d185470c26144c1cd8e3b03c2003c091850f04ce002400a850301121c3426540159b1636a46a18039122a399a005c0071c76000c287820503c226e42398ad5005e25f410a892880130dec0168dcf007e345406a8ebd1889001e0048105001600241d180070036005475b8003003200c200dc3a30736102c2048e450a8d006609b800a802b05ac21840078016001c19f801506fa075462e81e51b2500560ea800b065a00b40fe400b9ba6099c00483a30006002c04488970cf2184c3398ebb04e2151c07785b90b6216dc0c3814f078200b400a8c7b0105002e01380030031002663f8003001200d4005801b0063099c0278f3106e6008c1be8030806f34746a1401b994a3b9c252801a806b00240ea800c806326cc4db867f13690036196833f0019002663f800b000e002401381d5000608140dd83c104c6099c04488970cf2184c339826f0c2a132409c8543125e00c418b86fd005e08544bb4031981a30243708a4c804f31c401a40238b22042c2bf8c12803736a477840098016001c001838b0482002433c83111d0609a410b8bbb00061cec77880050046364c067804102de0dc422a804f0916006c02983aa803716341e487510e9e1cfc3a4801b07622942004c241001202245dd8003040a085a005c02d1d12000c005801903aa08144dc847305022eec7c2822b0df90066638800f194a00b40c884a90bf218041b785b504da0fe2007c3850725002e001838b094a09042fc89b908e60a045dd81e9040a02dc4a882191285001e08380070656077c00583351a7207ec72e400783be040c005800700061cec1c584a5091600641388269040a17ec7a5800f0112225c6b8867305ce16e4076818901060054011804f042e3374611801f06ba1cf43a087490ea60d9c25981430391006600580190162012a00cc1df071612942fd8e5b000a3bc2005c1070015003e10b8bba801b07ec6a6400b83be002c19a832b1b3e07f2005c00703be0e2c25285f9137211cc14081f0800f077c76040038016000c04d8007001e00040068d631b0a0452007c0071b360002005c511000616540038001001e026c09d86dd0015003e1df81ff0345002e25080f904e9000600180070b2a14441df800d0136028c24d8d630942000479f800b032e006431f86330b7a003c1a3828d032a1514090841502290066001809b000e028c250800b032e165428883bf00023cfc0068e3b001e0d1c78482951b5211d400c81be801f144400185950016001c1df803d0001002e0018595000e000404d80a3094201fa000c003000e0efc006809b0942002c0008197004e003c09a80198ace31d2007c003000e16541df800d0002017c23a81b900621b4a000c00b0006001c00080190b2a0efc006809b014604ec0248d630942017c04b8b4b08ee02e46e881ff006e003c0be89510a8a03140a381911aaa07dc08c40378c763b44293400b8136000c00383bf0a221654006813b00161e4402f80dd0bee030c13a400b8136000c00383bf0276128400580270072030c0db8c7504ea0a5c2b3400b8136000c2ca8007000200640518d63006e02240054037800e000c1df81c7006313e468b40078002006400385110006026c1d18d571ac6013a003c0030136358c00c8001000e013a017c06903b90036052819e801331c401b4007800e026c00184a103aa143c2408f5b05b207e4001809b0902143c0508cce800f000c04d8d630061000e02b802f001a026c00185970a22006400080090c8e027c003863f00f6009c497812b090a063c0f7889b007100be02b80010012000c323859701361444353800d077e1e444e58569090a131c0c8802f1cdd003600c80010a22026c001859700ae027c0064057813631fc00180090a7e026c24e863f0c8e191402b812100be105c08a405780020064006c04f000f026c0ea80010012000c2cb8511001a1ab40038d6d0ad212140c74007801a000c00080090d5a14442cb8f79072a14fc04d8341065e07543198e45000e34e42b58061090a01f40f9400d8136075400185970481000e04d8c7f0002002404d8057001a01240a98079015a0004004800d00ae01240a980790136000c02d807e80af000c004809b001a012402d80a700ae024a053c09b00020024001800d00b60efc0248079014e01fe1df85111e7e017c03f40a78a76065416c80c080f314cc29f80a680b716640ea8ed6801b0064000800d009d015e288849d094a14fc0ae400d801a0eec00180010012026c288859903aa3cfc068800718de15b4242818c801b0064000804f0006002404d85110b320754068800d1ada065479f8c6e801b026c0ea85990006000400480571bca31bc0c68485000e15aa001c09b18fe01e402d80190002002404d80030746193c0a98d67001e) (ReplayFast.packedGroup 6 0x6e012801b004a00ce5a58067003f010c553400f82e2063c7a78e4880072d2c00080030aea15ec2c38589001e007c5ef8be5004334ec1a28577041a07d42fb8f36803f16242ba8001020a007c0548a40803f04140008033020e00da007cbe3020a28fa001cb4b0002007c0128b7d00420114081803f0b3a04bc00783711e4a31ac30e874504b61144001403f8002040c01f8c1d18523c94312861d04b630f2022cd9b0002299c4f88a530b3a0dcc0278eb1036a1154024873c804300940008a37020600841bc8e210e8a114401f8f250c3a096c001cbbf00062f9201fc103001d007e5a5801f004a00fc0818b9b001e01142978be2808b0dcc60f403f800229a45338a531452013c1b9852f036a06ec0ce4025820a28d200fcb4b099a079426683511696366c0008025003e123c01f8103008a037c0c183791312091460b4045960a29e41ba8afa807f29a44f8837514a5007e5d281af172e007c56e4025899a0d445a58d9b000210cc082846d004a125401f80df06f226c44ad89af0b5208d4118867d124a264c4bc81ad1e2e1cdc3b68468807f041400081cb020e2cfa012ca2d13ca28944fd801f803e38846ad8024806f07b401b403d9696019c55440378b3e357a019c5870b1229c2011c071006500762338f46803314342bd84031c261dfc3af8f0b0a4900560e58f24801f072c5e0400d80ee007c20181a51a4a0db40a686e8800f18a424a835f000e1d141c08dac800f1da41af4001975e00540004003892a14aa000c0010032162c00181e301fa001c5e880eb1b360072000ce63001e3d440078d9b0b16000c03783e3000215d40068ef70b42008c01f8a6d1406013452a402394b229ac50283731c223782006c00f1b36162c001806f07c614b41be8d07007a297a003c04b1af5000601b80230002001c6cd8053001a008c00080071b3600dc01680030cfa011407581e301fa08145a983e1037a01542bf8bb880ab25ec4dd816902be00ec487837100aa092201bc0010046001c6cd8018801b00dc0118001000e366c06d80230002001c6cd8037001a014e0828ad4801b008c00080071b3600dc001867d037a003456a80eb03c603f45d5824916a6125c1d7802106b61d0c3a08c6d0ea610941e4857f181500de0118001000e366c01b8105001d00de03480230002001c6cd8003006e03f45568aa9154a29cc026c3731bbd008e0298bb70002014c01181050cfa15f402b81030cae013479c817717fa2acc2c4867d020a06f41d783c90ea21d8439f805a809b0414000867d0b12040c5d58625037a05e40268149001a26d41be84cd127606cc38386e500e60ebc1e487510ec21cfc5fe805b82062eac0e68d73162a03a457040578afa014c55983af00a6000433e8023020a06f42c4805706e2395400640579e420f22029c0530002164401181050cfa15f40818bc70cae01a4566862700ad014e0118105000219f408186570b2215f4034805300af24ec10a822712fe268c1808cc880a7188c3128abc809f0ea41b98cfb1d610006000804f00ae366c557404f808a04140008d9b01d603f402b80531caa0dc4027405380a6015e0348bae80a700046cd8ac1008a03ac07e8105009f2aa45428a77011a2e7419e8aba80931d241d980b506c9011601b8a2f0002366c56980378002366c00740018062000401b80eb01fa04140228bd107c201245d7404b805a0814749856280932b945ec858317a62c641ed84571bc626ec7218aa6808b00dc081810501fa03ac5e8801d803a2f0c22b8bbd162e0324571401d95ca2f2c1b9805d08ae10041b9801c807f145401eca5d14c6280422b8d730b0633ea01bca3500de2eba01ac4570115006e00d858b16b200ce0338ab28063006c5d7402f8b162aca013c01f00ee388437a878c8047006c2c58ad4801718a4005401b8b1600660348aa6802f382c3b28d728017378468d80bc80130f6c2118d72800f005c0058009000e03ac51c4007800e0024005801b0086006200dc06f024e006c2b1804317f20dcc6ef80e915e500660378c06801700240038003001600645ee8bc3004600bc1058461004e03f4574805d163a03241b88033179d009e5e1862708c20eb42c88a0d0806108463680270eaa280c06c83c8805f0c5c5358c39166a03f463f84610c4e100c5838ba90156108200cc00917ba000c0038009004600641d68461163a01142018a39074e03f45748bb303b6107a011c06f0045002e0048103001628e2013c0c90df22fbc52a400b80de002a011c0431765006e00180198086303a004c009002f002c00ac10500de28d2006c37317e9002e0058bae801300242bf845d0cbe19f40018473001a271c1898cd10a920a02004c0090006005c00c801b020a005200dc003002a03f460d8aed02da30c200cc06f170a31fc53140178012000c081801580de298a004c009000d002e02180068013000c0218bb8800f001c555806900122ecc003c00b020a002c33e8007002a01a408180fd15462a4c554816d14e500560048aa108ba002c00480fd176200546f18ae0802b03ac58a400f80de01aa006c9c71e622662005c009048601a40048065148d00266e0811a800f31fc00582670012040400480070016000c668800d001e03fc03a8015049e11cc1a4830304e226e41fc8ad5193600bc4e389110876270200ac0cf149d))) (q (ReplayFast.packedGroup 5 0x1b400180070afa0014547400786720002002c065000700440028003005d0016033800d0007007c0578013146a001c3c483a503a6002c001810301d603f40ce800f000a2b5c32b847306e200e40b38241046e16742808e8304c20a241324013815e000c0058a35000e1e241d28f39020603ac07e8bc318420172003ca35001602bc79c81050206004c5ca8015177e3ce400380fd15f1005679c8bcc8027040c082837316f62efc0708bd08017000c2be8a350016008c0018a35001615f4004400b8066041408180130016005407e800f06e2005c60e803515ed005e575801717bd00560818bc51e822e0400a800715fd00560828bde800f072c1ed80068017004c08181050afa03ac07e8bbf06f2161c0058ae71552009c58d401397ce040c08280eb01fa0de402e8bc28023082c0008d20801f074c49b400d80022d2a001c00300610026004800114c900260008b588007006c51a800303a6011c006800f0022004c004837103422d2c0218015177e03dc0ba806714e638345fb8623150d0056004837103422d2c02186291c1a00f2007c00f006500360068011006d004e08480f1004900463c4838503a6011c08180eb01fa24dc0148005800a347c0c684a309fa079a006c00f006d00260e980471c5624dc0208c5d0212055a001ca3500123ce4021801b00062d2c01d81a1007e00340338ac0801b010c0338c69001a0424551400d98d231ac033874318da010c008800d01ee2efa008cbe914ed003663587410ea63ce4021820b09322a0c0eb83a9009e00742ba8ef9150d000e51a80090206000c5df8b7b1e7203ac314800d002600542ba858917b200845ed400d8c520dc4596802b00323c42001c14900123ce400140099e9228d4021801b005a00dc0048b4b008a003404280670021003660c8aff01ee0f6c0068b30808b118c021837900ce2efc07b8109150a2fdc53b40099e920024078804501c20f141e18379010e2cc2022cb3d007f019c0314009808600240e580070a620f6c01ec06714ed00267a48b810b0e0de4004403b80ce070201bc043007900b651a801b020600dc5df8f4107c20d44023803b00a203ac1c2803f005a00a201fcf4918460df44d680e107b62b6a01dcf4103760d447a483e1007e00b4022837106f200ec57f8b810176023a022cf49008a161c5ea40459dda00260048ada807f3d24611837d135a0f6c572403780362f42014c3891a8600e4066816902ce056c11b8c73089602cc02c4025926e044c6a0809509fa090411d8301005200e40488151013205c40fb400f8f12074c08180fd126e0df401680391a8605a40b3815b001e3cdc11b830f18e5) (q (ReplayFast.packedGroup 1 0x600180431e3e0002001c0050006008a002c0090007000c0028dc113cd002e021800c800f2a9c002c06700ca00065a58003076a0002001cbd70006) (ReplayFast.packedGroup 0 0x4036800b000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23753 : (runProg 6 (evenMask 217) (s23753,get4 s23753 0) p23753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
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
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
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
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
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
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h44 h66 h68 h78 h84 h85 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u34 := (R (R (R (R (R Z7590 u21 21) u44 44) u85 85) u98 98) u108 108)
  have u40 := (R (R (R (R (R Z7605 u21 21) u44 44) u85 85) u104 104) u108 108)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u38 := (R u40 (R u37 (R u34 Z1906 34) 37) 40)
  have good : Claims4 f s23753 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4280 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1195 u85 85),(R (R Z6910 u44 44) u108 108),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z2278 37),(R (R Z7669 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u65 Z450 65),Z4512,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1399 27),Z7057,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u121 Z2523 121),Z3266⟩,⟨⟨(R u78 Z710 78),Z4722,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u91 Z1584 91),(R (R Z7275 u44 44) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2690,Z3509⟩,⟨⟨Z901,Z5587,Z901,Z901⟩,⟨(R u37 Z1885 37),(R (R Z7497 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2868,Z3813⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4336,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u8 Z1215 8),Z6947,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R (R Z2353 u14 14) u38 38),(R (R Z7777 u44 44) u108 108),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,Z3167⟩,⟨⟨Z512,Z4556,Z512,Z512⟩,⟨Z1489,(R (R Z7095 u21 21) u85 85),Z1489,Z1489⟩,Z2580,Z3282⟩,⟨⟨Z733,(R Z5370 u84 84),Z733,Z733⟩,⟨Z1629,Z7332,Z1629,Z1629⟩,Z2768,Z3575⟩,⟨⟨(R u91 Z977 91),Z5747,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1904 101),(R (R Z7550 u44 44) u108 108),(R u101 Z1904 101),(R u101 Z1904 101)⟩,Z2896,Z3864⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u72 72) u84 84),Z4400,(R (R (R u68 (R Z193 u66 66) 68) u72 72) u84 84),(R (R (R u68 (R Z193 u66 66) 68) u72 72) u84 84)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z6970 u21 21) u85 85),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,Z2418,Z3196⟩,⟨⟨(R Z588 u44 44),Z4612,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1518,(R (R Z7138 u44 44) u108 108),Z1518,Z1518⟩,Z2639,Z3305⟩,⟨⟨Z772,Z5420,Z772,Z772⟩,⟨Z1650,Z7408,Z1650,Z1650⟩,Z2797,Z3635⟩,⟨⟨Z1108,Z5819,Z1108,Z1108⟩,⟨(R Z2009 u104 104),(R (R Z7582 u21 21) u85 85),(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R u57 Z2947 57),Z4076⟩⟩,⟨⟨⟨Z352,Z4456,Z352,Z352⟩,⟨(R u27 Z1365 27),(R (R Z7018 u44 44) u108 108),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u40 Z2449 40),(R Z3233 u59 59)⟩,⟨⟨(R u78 Z647 78),Z4668,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨(R u78 Z1543 78),(R (R Z7215 u21 21) u85 85),(R u78 Z1543 78),(R u78 Z1543 78)⟩,Z2658,Z3376⟩,⟨⟨Z809,Z5490,Z809,Z809⟩,⟨Z1765,(R (R Z7468 u44 44) u108 108),Z1765,Z1765⟩,Z2839,Z3743⟩,⟨⟨Z1140,Z6885,Z1140,Z1140⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z7620 u21 21) u85 85),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R u121 Z2979 121),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4292 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1200 u85 85),(R (R Z6919 u21 21) u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2307 101),Z7674,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z480 u14 14),Z4524,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u27 Z1403 27),(R (R Z7069 u21 21) u85 85),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2537,Z3270⟩,⟨⟨(R u78 Z714 78),Z5038,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u91 Z1591 91),Z7289,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2699 u84 84),Z3515⟩,⟨⟨Z918,Z5611,Z918,Z918⟩,⟨(R u101 Z1891 101),Z7501,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u40 Z2873 40),Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4348,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1219,Z6953,Z1219,Z1219⟩,⟨Z2367,Z7783,Z2367,Z2367⟩,Z3178⟩,⟨⟨(R u91 Z541 91),Z4572,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7101 u21 21) u85 85),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R Z2590 u98 98),Z3292⟩,⟨⟨Z754,(R Z5399 u84 84),Z754,Z754⟩,⟨Z1634,Z7339,Z1634,Z1634⟩,(R Z2778 u38 38),Z3591⟩,⟨⟨(R Z985 u84 84),Z5751,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u40 (R u37 Z1959 37) 40),Z7559,(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,(R Z2906 u104 104),Z3875⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4416,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1330 u25 25),Z6976,(R Z1330 u25 25),(R Z1330 u25 25)⟩,Z2429,Z3201⟩,⟨⟨Z592,Z4628,Z592,Z592⟩,⟨(R u78 Z1529 78),(R (R Z7154 u44 44) u108 108),(R u78 Z1529 78),(R u78 Z1529 78)⟩,(R Z2645 u123 123),Z3309⟩,⟨⟨Z777,Z5432,Z777,Z777⟩,⟨Z1654,(R (R Z7412 u21 21) u85 85),Z1654,Z1654⟩,Z2801,Z3642⟩,⟨⟨Z1112,Z5850,Z1112,Z1112⟩,⟨(R u40 (R Z2032 u38 38) 40),(R (R Z7587 u21 21) u85 85),(R u40 (R Z2032 u38 38) 40),(R u40 (R Z2032 u38 38) 40)⟩,(R u57 Z2951 57),Z4092⟩⟩,⟨⟨⟨(R u40 (R u8 Z363 8) 40),Z4470,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R u91 Z1379 91),Z7025,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2458 u44 44),Z3239⟩,⟨⟨(R u78 Z698 78),Z4684,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1553,(R (R Z7222 u21 21) u85 85),Z1553,Z1553⟩,Z2663,Z3417⟩,⟨⟨(R u78 Z816 78),Z5503,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1799,Z7476,Z1799,Z1799⟩,Z2853,Z3749⟩,⟨⟨(R Z1144 u85 85),Z6889,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2170,(R (R Z7624 u21 21) u85 85),Z2170,Z2170⟩,Z2998,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4308 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u8 Z1204 8),Z6934,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u101 Z2316 101),Z7682,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u78 Z486 78),Z4536,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u91 Z1424 91),Z7079,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u34 Z2557 34),Z3274⟩,⟨⟨(R u78 Z719 78),Z5294,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u91 Z1598 91),(R (R Z7313 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 Z2729 101),Z3563⟩,⟨⟨(R (R Z933 u66 66) u84 84),Z5673,(R (R Z933 u66 66) u84 84),(R (R Z933 u66 66) u84 84)⟩,⟨(R u101 Z1895 101),Z7510,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u40 Z2879 40),Z3841⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4364,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1231,(R (R Z6960 u21 21) u85 85),Z1231,Z1231⟩,⟨Z2376,(R (R Z7821 u44 44) u108 108),Z2376,Z2376⟩,Z3184⟩,⟨⟨(R u91 Z550 91),Z4580,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1502,Z7109,Z1502,Z1502⟩,Z2594,Z3297⟩,⟨⟨Z759,(R Z5404 u84 84),Z759,Z759⟩,⟨Z1642,(R (R Z7379 u44 44) u108 108),Z1642,Z1642⟩,Z2788,Z3614⟩,⟨⟨Z1011,Z5775,Z1011,Z1011⟩,⟨(R u37 Z1970 37),(R (R Z7572 u21 21) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2931 121),Z3882⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4428,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨Z1350,Z6980,Z1350,Z1350⟩,Z2433,Z3205⟩,⟨⟨Z603,Z4644,Z603,Z603⟩,⟨Z1535,Z7167,Z1535,Z1535⟩,Z2649,Z3314⟩,⟨⟨(R u8 Z786 8),Z5457,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1658,(R (R Z7419 u21 21) u85 85),Z1658,Z1658⟩,Z2805,Z3690⟩,⟨⟨Z1132,Z5854,Z1132,Z1132⟩,⟨(R u121 Z2102 121),(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2955 57),Z4108⟩⟩,⟨⟨⟨(R u40 (R u8 Z373 8) 40),Z4484,(R u40 (R u8 Z373 8) 40),(R u40 (R u8 Z373 8) 40)⟩,⟨(R u91 Z1388 91),Z7033,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2477,Z3257⟩,⟨⟨(R u78 Z702 78),Z4700,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u27 Z1560 27),Z7232,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2675,Z3437⟩,⟨⟨(R u65 Z859 65),Z5508,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1818,Z7482,Z1818,Z1818⟩,Z2857,Z3775⟩,⟨⟨Z1173,Z6895,Z1173,Z1173⟩,⟨Z2207,(R (R Z7632 u21 21) u85 85),Z2207,Z2207⟩,(R (R Z3075 u44 44) u59 59),Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4324,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1210,Z6941,Z1210,Z1210⟩,⟨Z2325,(R (R Z7714 u44 44) u108 108),Z2325,Z2325⟩,(R u121 Z3150 121)⟩,⟨⟨(R u78 Z498 78),Z4544,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1446 u84 84),(R (R Z7088 u44 44) u108 108),(R Z1446 u84 84),(R Z1446 u84 84)⟩,Z2568,Z3278⟩,⟨⟨(R u78 Z723 78),(R Z5336 u84 84),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1622,(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),Z1622,Z1622⟩,(R u101 Z2740 101),Z3569⟩,⟨⟨(R u27 Z941 27),Z5734,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1899 101),Z7537,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2889,Z3860⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u66 66) 68) u72 72) u84 84),Z4380,(R (R (R u68 (R Z188 u66 66) 68) u72 72) u84 84),(R (R (R u68 (R Z188 u66 66) 68) u72 72) u84 84)⟩,⟨(R Z1249 u84 84),(R (R Z6966 u21 21) u85 85),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2392,Z7835,Z2392,Z2392⟩,Z3192⟩,⟨⟨Z560,Z4596,Z560,Z560⟩,⟨Z1509,Z7114,Z1509,Z1509⟩,Z2621,Z3301⟩,⟨⟨Z765,(R Z5412 u84 84),Z765,Z765⟩,⟨Z1646,Z7399,Z1646,Z1646⟩,Z2793,Z3619⟩,⟨⟨(R Z1015 u4 4),Z5797,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 Z1997 101),(R (R Z7576 u21 21) u85 85),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2940 121),(R Z4060 u84 84)⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4444,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1356 u89 89),Z7007,(R Z1356 u89 89),(R Z1356 u89 89)⟩,Z2438,Z3209⟩,⟨⟨Z618,Z4660,Z618,Z618⟩,⟨Z1539,Z7203,Z1539,Z1539⟩,Z2654,Z3339⟩,⟨⟨(R u8 Z797 8),Z5463,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u34 Z1726 34),(R (R Z7427 u44 44) u108 108),(R u34 Z1726 34),(R u34 Z1726 34)⟩,Z2815,Z3716⟩,⟨⟨Z1136,Z5870,Z1136,Z1136⟩,⟨Z2117,(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),Z2117,Z2117⟩,(R u121 Z2975 121),(R Z4192 u84 84)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4500,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1395 27),Z7047,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R (R Z2486 u104 104) u108 108),(R Z3262 u123 123)⟩,⟨⟨(R u78 Z706 78),Z4712,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u27 Z1570 27),(R (R Z7258 u44 44) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2681,Z3449⟩,⟨⟨Z883,Z5545,Z883,Z883⟩,⟨(R u40 (R u34 Z1830 34) 40),(R (R Z7490 u21 21) u85 85),(R u40 (R u34 Z1830 34) 40),(R u40 (R u34 Z1830 34) 40)⟩,Z2861,Z3786⟩,⟨⟨Z1183,Z6900,Z1183,Z1183⟩,⟨(R (R Z2219 u108 108) u123 123),Z7655,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R (R Z3099 u108 108) u123 123),(R Z4264 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4284 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1196 u85 85),Z6912,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z2285 37),(R (R Z7670 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3105⟩,⟨⟨(R Z455 u89 89),Z4514,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u27 Z1400 27),Z7059,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u121 Z2525 121),Z3267⟩,⟨⟨(R u78 Z711 78),Z4724,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u91 Z1585 91),(R (R Z7277 u44 44) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2695 u84 84),Z3510⟩,⟨⟨Z909,Z5596,Z909,Z909⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R Z7498 u21 21) u85 85),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,(R u40 Z2869 40),Z3816⟩⟩,⟨⟨⟨Z88,Z4340,Z88,Z88⟩,⟨Z1216,Z6948,Z1216,Z1216⟩,⟨(R (R Z2354 u14 14) u38 38),(R (R Z7778 u44 44) u108 108),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,Z3172⟩,⟨⟨(R u27 Z518 27),Z4560,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z7096 u21 21) u85 85),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2582,Z3283⟩,⟨⟨Z739,(R Z5372 u84 84),Z739,Z739⟩,⟨Z1630,Z7334,Z1630,Z1630⟩,Z2771,Z3577⟩,⟨⟨(R u91 Z979 91),Z5748,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1939 101),Z7554,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2898,Z3866⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4404,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1307,Z6971,Z1307,Z1307⟩,Z2420,Z3197⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4616,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R Z1526 u14 14),Z7144,(R Z1526 u14 14),(R Z1526 u14 14)⟩,(R Z2641 u123 123),Z3306⟩,⟨⟨Z773,Z5424,Z773,Z773⟩,⟨Z1651,Z7409,Z1651,Z1651⟩,Z2798,Z3637⟩,⟨⟨Z1109,Z5847,Z1109,Z1109⟩,⟨(R u40 (R u8 Z2029 8) 40),(R (R Z7583 u21 21) u85 85),(R u40 (R u8 Z2029 8) 40),(R u40 (R u8 Z2029 8) 40)⟩,(R u57 Z2948 57),Z4080⟩⟩,⟨⟨⟨(R u8 Z355 8),Z4460,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u27 Z1371 27),(R (R Z7020 u44 44) u108 108),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u40 Z2450 40),(R Z3234 u59 59)⟩,⟨⟨(R u78 Z648 78),Z4672,(R u78 Z648 78),(R u78 Z648 78)⟩,⟨(R u78 Z1545 78),(R (R Z7216 u21 21) u85 85),(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2660,Z3380⟩,⟨⟨Z810,Z5491,Z810,Z810⟩,⟨Z1773,(R (R Z7469 u44 44) u108 108),Z1773,Z1773⟩,Z2840,Z3745⟩,⟨⟨Z1141,Z6886,Z1141,Z1141⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z7621 u21 21) u85 85),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R u121 Z2980 121),Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4296 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1201,(R (R Z6925 u44 44) u108 108),Z1201,Z1201⟩,⟨(R u101 Z2310 101),Z7676,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z481 u14 14),Z4526,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u27 Z1404 27),Z7070,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2541,Z3271⟩,⟨⟨(R u78 Z715 78),Z5215,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u91 Z1592 91),(R (R Z7294 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2700,Z3536⟩,⟨⟨Z927,Z5618,Z927,Z927⟩,⟨(R u101 Z1892 101),(R (R Z7505 u44 44) u108 108),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u40 Z2875 40),Z3832⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4352,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u8 Z1220 8),Z6956,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u78 Z2368 78),Z7789,(R u78 Z2368 78),(R u78 Z2368 78)⟩,Z3180⟩,⟨⟨(R u91 Z544 91),Z4574,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7102 u21 21) u85 85),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R Z2591 u98 98),Z3293⟩,⟨⟨Z755,(R Z5400 u84 84),Z755,Z755⟩,⟨Z1635,Z7340,Z1635,Z1635⟩,(R Z2779 u38 38),Z3593⟩,⟨⟨Z1002,Z5752,Z1002,Z1002⟩,⟨(R u40 (R u37 Z1960 37) 40),(R (R Z7567 u21 21) u85 85),(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,(R Z2909 u104 104),Z3879⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4420,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1331 u25 25),Z6977,(R Z1331 u25 25),(R Z1331 u25 25)⟩,Z2430,Z3202⟩,⟨⟨(R u68 Z593 68),Z4632,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u78 Z1532 78),(R (R Z7155 u44 44) u108 108),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R Z2646 u123 123),Z3310⟩,⟨⟨Z783,Z5441,Z783,Z783⟩,⟨Z1655,(R (R (R (R Z7416 u21 21) u44 44) u85 85) u108 108),Z1655,Z1655⟩,Z2802,Z3661⟩,⟨⟨Z1113,Z5851,Z1113,Z1113⟩,⟨(R u57 Z2067 57),(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2952 57),Z4096⟩⟩,⟨⟨⟨(R u8 Z367 8),Z4472,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u91 Z1380 91),Z7029,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2464,Z3245⟩,⟨⟨(R u78 Z699 78),Z4688,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u27 Z1554 27),(R (R Z7223 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2665,Z3432⟩,⟨⟨(R u78 Z819 78),Z5505,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1813,Z7478,Z1813,Z1813⟩,Z2854,Z3756⟩,⟨⟨(R Z1145 u85 85),Z6890,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7627 u21 21) u85 85),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,Z3052,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4312 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1206,Z6935,Z1206,Z1206⟩,⟨(R u101 Z2317 101),Z7683,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z488,Z4538,Z488,Z488⟩,⟨(R u91 Z1426 91),(R (R Z7082 u21 21) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u34 Z2558 34),Z3275⟩,⟨⟨(R u78 Z720 78),(R Z5320 u84 84),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1606,Z7317,Z1606,Z1606⟩,(R u101 Z2732 101),Z3564⟩,⟨⟨(R Z934 u66 66),Z5711,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u101 Z1896 101),Z7519,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2881,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4368,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1236,(R (R Z6962 u21 21) u85 85),Z1236,Z1236⟩,⟨Z2382,(R (R Z7822 u44 44) u108 108),Z2382,Z2382⟩,Z3186⟩,⟨⟨(R u91 Z554 91),Z4584,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1504,(R (R Z7111 u44 44) u108 108),Z1504,Z1504⟩,Z2600,Z3298⟩,⟨⟨Z760,(R Z5405 u84 84),Z760,Z760⟩,⟨Z1643,(R (R Z7382 u44 44) u108 108),Z1643,Z1643⟩,Z2790,Z3615⟩,⟨⟨(R Z1012 u4 4),Z5783,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u37 Z1971 37),(R (R Z7573 u21 21) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2932 121),Z3883⟩⟩,⟨⟨⟨Z300,Z4432,Z300,Z300⟩,⟨Z1351,Z7003,Z1351,Z1351⟩,Z2434,Z3206⟩,⟨⟨(R u68 Z605 68),Z4652,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u78 Z1536 78),(R (R Z7189 u21 21) u85 85),(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2650,Z3315⟩,⟨⟨Z787,Z5460,Z787,Z787⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7420 u21 21) u85 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2806,Z3691⟩,⟨⟨Z1133,Z5857,Z1133,Z1133⟩,⟨(R u121 Z2106 121),(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2956 57),Z4112⟩⟩,⟨⟨⟨(R u8 (R Z374 u4 4) 8),Z4488,(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨(R u91 Z1390 91),(R (R Z7040 u21 21) u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R Z2482 u104 104) u108 108),(R Z3258 u123 123)⟩,⟨⟨(R u78 Z703 78),Z4704,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u27 Z1564 27),Z7233,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2676,Z3439⟩,⟨⟨(R u65 Z866 65),Z5529,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u40 (R u34 Z1819 34) 40),Z7483,(R u40 (R u34 Z1819 34) 40),(R u40 (R u34 Z1819 34) 40)⟩,Z2858,Z3776⟩,⟨⟨Z1180,Z6897,Z1180,Z1180⟩,⟨Z2211,Z7640,Z2211,Z2211⟩,(R (R Z3076 u44 44) u59 59),Z4252⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4328,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u8 Z1211 8),Z6943,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2329,(R (R Z7716 u44 44) u108 108),Z2329,Z2329⟩,Z3155⟩,⟨⟨Z501,Z4546,Z501,Z501⟩,⟨Z1447,Z7089,Z1447,Z1447⟩,Z2571,Z3279⟩,⟨⟨Z724,(R Z5356 u84 84),Z724,Z724⟩,⟨Z1626,(R (R Z7326 u21 21) u85 85),Z1626,Z1626⟩,Z2753,Z3570⟩,⟨⟨(R u27 Z945 27),Z5735,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1901 101),(R (R Z7546 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2890,Z3861⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z4388,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z6967 u21 21) u85 85),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2401,Z7836,Z2401,Z2401⟩,Z3193⟩,⟨⟨Z565,Z4600,Z565,Z565⟩,⟨Z1511,(R (R Z7121 u44 44) u108 108),Z1511,Z1511⟩,Z2626,Z3302⟩,⟨⟨Z768,(R Z5413 u84 84),Z768,Z768⟩,⟨Z1647,Z7400,Z1647,Z1647⟩,Z2794,Z3620⟩,⟨⟨Z1095,Z5798,Z1095,Z1095⟩,⟨(R u101 Z1998 101),(R (R Z7577 u21 21) u85 85),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2942 121),Z4064⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4448,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1357 u89 89),Z7008,(R Z1357 u89 89),(R Z1357 u89 89)⟩,Z2439,Z3210⟩,⟨⟨(R Z640 u14 14),Z4662,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u78 Z1540 78),(R (R Z7208 u44 44) u108 108),(R u78 Z1540 78),(R u78 Z1540 78)⟩,Z2655,Z3341⟩,⟨⟨(R u78 Z804 78),Z5467,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),Z7431,(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩,Z2824,Z3722⟩,⟨⟨Z1137,Z5871,Z1137,Z1137⟩,⟨(R u34 Z2135 34),(R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108),(R u34 Z2135 34),(R u34 Z2135 34)⟩,(R u121 Z2976 121),Z4196⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4504,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1396 27),Z7049,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R (R Z2487 u104 104) u108 108),(R Z3263 u123 123)⟩,⟨⟨(R u78 Z707 78),Z4714,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u27 Z1571 27),Z7259,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2684,Z3463⟩,⟨⟨Z894,Z5555,Z894,Z894⟩,⟨(R u68 Z1854 68),(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u40 Z2862 40),Z3789⟩,⟨⟨Z1184,Z6903,Z1184,Z1184⟩,⟨(R (R Z2220 u108 108) u123 123),Z7656,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R Z3100 u123 123),(R Z4268 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4286 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1197 u85 85),Z6915,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z2291 37),(R (R Z7671 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z3106 57)⟩,⟨⟨Z459,Z4516,Z459,Z459⟩,⟨(R u27 Z1401 27),(R (R Z7061 u44 44) u108 108),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u121 Z2529 121),Z3268⟩,⟨⟨(R u78 Z712 78),Z4728,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u91 Z1586 91),Z7281,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2697 u84 84),Z3512⟩,⟨⟨Z914,Z5601,Z914,Z914⟩,⟨(R u101 Z1889 101),(R (R Z7499 u21 21) u85 85),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2870,Z3823⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4342,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u8 Z1217 8),Z6950,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R (R Z2355 u14 14) u38 38),(R (R Z7780 u44 44) u108 108),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,Z3173⟩,⟨⟨(R u27 Z522 27),Z4564,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7098 u21 21) u85 85),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2585,Z3284⟩,⟨⟨Z749,(R Z5376 u84 84),Z749,Z749⟩,⟨Z1631,(R (R Z7336 u44 44) u108 108),Z1631,Z1631⟩,(R Z2774 u38 38),Z3578⟩,⟨⟨(R u91 Z980 91),Z5749,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1940 101),Z7555,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2900,Z3868⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4408,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1324,Z6973,Z1324,Z1324⟩,Z2421,Z3198⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4620,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1527,(R (R Z7152 u44 44) u108 108),Z1527,Z1527⟩,(R Z2642 u123 123),Z3307⟩,⟨⟨Z774,Z5427,Z774,Z774⟩,⟨Z1652,Z7410,Z1652,Z1652⟩,Z2799,Z3639⟩,⟨⟨Z1110,Z5848,Z1110,Z1110⟩,⟨(R u40 (R u8 Z2030 8) 40),(R (R Z7584 u21 21) u85 85),(R u40 (R u8 Z2030 8) 40),(R u40 (R u8 Z2030 8) 40)⟩,(R u57 Z2949 57),Z4084⟩⟩,⟨⟨⟨(R u40 (R u8 Z357 8) 40),Z4464,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨(R u27 Z1374 27),(R (R Z7021 u44 44) u108 108),(R u27 Z1374 27),(R u27 Z1374 27)⟩,Z2451,(R Z3236 u59 59)⟩,⟨⟨(R u78 Z651 78),Z4676,(R u78 Z651 78),(R u78 Z651 78)⟩,⟨(R u78 Z1546 78),(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),(R u78 Z1546 78),(R u78 Z1546 78)⟩,Z2661,Z3397⟩,⟨⟨Z813,Z5492,Z813,Z813⟩,⟨(R Z1787 u33 33),(R (R Z7471 u44 44) u108 108),(R Z1787 u33 33),(R Z1787 u33 33)⟩,Z2841,Z3746⟩,⟨⟨(R Z1142 u85 85),Z6887,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2168 u98 98),(R (R Z7622 u21 21) u85 85),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u121 Z2981 121),Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4300 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1202,Z6927,Z1202,Z1202⟩,⟨(R u101 Z2311 101),Z7678,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z484 u14 14),Z4528,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u91 Z1421 91),Z7071,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u34 Z2553 34),Z3272⟩,⟨⟨(R u78 Z717 78),Z5261,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u91 Z1596 91),(R (R Z7300 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u37 Z2703 37),Z3539⟩,⟨⟨(R (R Z930 u66 66) u84 84),Z5634,(R (R Z930 u66 66) u84 84),(R (R Z930 u66 66) u84 84)⟩,⟨(R u101 Z1893 101),Z7506,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u40 Z2876 40),Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4356,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u8 Z1221 8),Z6957,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u78 Z2371 78),(R (R Z7818 u44 44) u108 108),(R u78 Z2371 78),(R u78 Z2371 78)⟩,Z3181⟩,⟨⟨(R u91 Z546 91),Z4576,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1500,(R (R Z7105 u21 21) u85 85),Z1500,Z1500⟩,(R Z2592 u98 98),Z3294⟩,⟨⟨Z757,(R Z5401 u84 84),Z757,Z757⟩,⟨Z1640,(R (R Z7363 u44 44) u108 108),Z1640,Z1640⟩,Z2780,Z3604⟩,⟨⟨Z1004,Z5755,Z1004,Z1004⟩,⟨(R u40 (R u37 Z1961 37) 40),(R (R Z7569 u21 21) u85 85),(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,(R u57 Z2915 57),Z3880⟩⟩,⟨⟨⟨Z247,Z4422,Z247,Z247⟩,⟨Z1344,Z6978,Z1344,Z1344⟩,Z2431,Z3203⟩,⟨⟨(R u68 Z596 68),Z4636,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1533,Z7160,Z1533,Z1533⟩,Z2647,Z3311⟩,⟨⟨Z784,Z5443,Z784,Z784⟩,⟨Z1656,(R (R Z7417 u21 21) u85 85),Z1656,Z1656⟩,Z2803,Z3666⟩,⟨⟨Z1114,Z5852,Z1114,Z1114⟩,⟨(R u121 Z2093 121),(R (R Z7599 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2953 57),Z4100⟩⟩,⟨⟨⟨(R u40 (R u8 Z368 8) 40),Z4476,(R u40 (R u8 Z368 8) 40),(R u40 (R u8 Z368 8) 40)⟩,⟨(R u91 Z1381 91),Z7030,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2465,Z3246⟩,⟨⟨(R u78 Z700 78),Z4692,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u27 Z1558 27),(R (R Z7225 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2667,Z3433⟩,⟨⟨Z822,Z5506,Z822,Z822⟩,⟨Z1814,Z7480,Z1814,Z1814⟩,Z2855,Z3762⟩,⟨⟨(R Z1146 u85 85),Z6892,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z7629 u21 21) u85 85),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R (R Z3073 u44 44) u59 59),Z4240⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4316,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u8 Z1207 8),(R (R Z6939 u44 44) u108 108),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z2320 101),Z7685,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u78 Z491 78),Z4540,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u91 Z1427 91),Z7083,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u34 Z2560 34),Z3276⟩,⟨⟨(R u78 Z721 78),(R Z5329 u84 84),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1620,(R (R Z7320 u21 21) u85 85),Z1620,Z1620⟩,(R u101 Z2734 101),Z3566⟩,⟨⟨(R (R Z935 u66 66) u84 84),Z5718,(R (R Z935 u66 66) u84 84),(R (R Z935 u66 66) u84 84)⟩,⟨(R u101 Z1897 101),(R (R Z7532 u44 44) u108 108),(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2886,Z3858⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4372,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1242,(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),Z1242,Z1242⟩,⟨Z2388,(R (R Z7826 u44 44) u108 108),Z2388,Z2388⟩,Z3187⟩,⟨⟨(R u91 Z555 91),Z4588,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1505,Z7112,Z1505,Z1505⟩,(R Z2616 u59 59),Z3299⟩,⟨⟨Z761,(R Z5408 u84 84),Z761,Z761⟩,⟨Z1644,Z7390,Z1644,Z1644⟩,Z2791,Z3616⟩,⟨⟨(R Z1013 u4 4),Z5784,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u37 Z1972 37),(R (R Z7574 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2933 121),Z3886⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4436,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1354 u89 89),Z7004,(R Z1354 u89 89),(R Z1354 u89 89)⟩,Z2435,Z3207⟩,⟨⟨(R u68 Z608 68),Z4656,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1537,(R (R Z7195 u44 44) u108 108),Z1537,Z1537⟩,Z2651,Z3316⟩,⟨⟨(R u8 Z794 8),Z5461,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7421 u21 21) u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2811,Z3692⟩,⟨⟨Z1134,Z5863,Z1134,Z1134⟩,⟨(R u121 Z2109 121),(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2973 121),Z4116⟩⟩,⟨⟨⟨Z406,Z4492,Z406,Z406⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z7041,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R (R Z2483 u104 104) u108 108),(R Z3259 u123 123)⟩,⟨⟨(R u78 Z704 78),Z4708,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u27 Z1565 27),Z7234,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2678,Z3441⟩,⟨⟨(R u65 Z872 65),Z5535,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u34 Z1821 34),Z7488,(R u34 Z1821 34),(R u34 Z1821 34)⟩,Z2859,Z3780⟩,⟨⟨Z1181,Z6898,Z1181,Z1181⟩,⟨Z2214,(R (R Z7653 u44 44) u108 108),Z2214,Z2214⟩,Z3089,(R Z4256 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4330,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1212,Z6944,Z1212,Z1212⟩,⟨Z2341,Z7719,Z2341,Z2341⟩,Z3158⟩,⟨⟨(R u78 Z504 78),Z4548,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R Z1470 u25 25),Z7091,(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2574,Z3280⟩,⟨⟨Z726,(R Z5366 u84 84),Z726,Z726⟩,⟨Z1627,(R (R Z7327 u21 21) u85 85),Z1627,Z1627⟩,Z2764,Z3572⟩,⟨⟨(R u27 Z954 27),Z5736,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1902 101),(R (R Z7547 u44 44) u108 108),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2892,Z3862⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u66 66) 68) u72 72) u84 84),Z4392,(R (R (R u68 (R Z190 u66 66) 68) u72 72) u84 84),(R (R (R u68 (R Z190 u66 66) 68) u72 72) u84 84)⟩,⟨(R Z1251 u72 72),(R (R Z6968 u21 21) u85 85),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2414,Z7839,Z2414,Z2414⟩,Z3194⟩,⟨⟨(R Z586 u4 4),Z4604,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1513,Z7122,Z1513,Z1513⟩,Z2627,Z3303⟩,⟨⟨Z770,(R Z5415 u84 84),Z770,Z770⟩,⟨Z1648,(R (R Z7404 u44 44) u108 108),Z1648,Z1648⟩,Z2795,Z3632⟩,⟨⟨Z1106,Z5799,Z1106,Z1106⟩,⟨(R u101 Z1999 101),(R (R Z7579 u21 21) u85 85),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4068⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4452,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u27 Z1363 27),(R (R Z7016 u44 44) u108 108),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u40 Z2443 40),Z3211⟩,⟨⟨(R Z643 u14 14),Z4664,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z1541,Z7209,Z1541,Z1541⟩,Z2656,Z3373⟩,⟨⟨(R u78 Z806 78),Z5488,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R Z7437 u44 44) u108 108),(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,Z2834,Z3724⟩,⟨⟨Z1138,Z5872,Z1138,Z1138⟩,⟨(R Z2140 u44 44),(R (R Z7618 u21 21) u85 85),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2977 121),Z4200⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4506,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1397 27),(R (R Z7055 u21 21) u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u57 Z2490 57),Z3264⟩,⟨⟨(R u78 Z708 78),Z4716,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u27 Z1572 27),(R (R Z7272 u44 44) u108 108),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2685,Z3495⟩,⟨⟨Z896,Z5568,Z896,Z896⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z7495 u21 21) u85 85),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,(R u40 Z2865 40),Z3792⟩,⟨⟨Z1193,(R (R Z6904 u21 21) u85 85),Z1193,Z1193⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7667 u44 44) u108 108),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R (R Z3101 u108 108) u123 123),(R Z4272 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z4288 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1198 u85 85),Z6916,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2304 101),Z7673,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z475,Z4520,Z475,Z475⟩,⟨(R u27 Z1402 27),Z7067,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u121 Z2532 121),Z3269⟩,⟨⟨(R u78 Z713 78),Z4732,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u91 Z1590 91),Z7285,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2698 u84 84),Z3514⟩,⟨⟨Z916,Z5606,Z916,Z916⟩,⟨(R u101 Z1890 101),(R (R Z7500 u21 21) u85 85),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u40 Z2871 40),Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4344,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u8 Z1218 8),(R (R Z6952 u44 44) u108 108),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u78 Z2362 78),(R (R Z7781 u44 44) u108 108),(R u78 Z2362 78),(R u78 Z2362 78)⟩,Z3174⟩,⟨⟨(R u27 Z531 27),Z4568,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1496 u89 89),(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R Z2588 u98 98),Z3291⟩,⟨⟨Z752,(R Z5383 u84 84),Z752,Z752⟩,⟨Z1632,Z7337,Z1632,Z1632⟩,(R Z2776 u38 38),Z3579⟩,⟨⟨(R u91 Z982 91),Z5750,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1941 101),Z7558,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2903,Z3874⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4412,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1329 u25 25),(R (R Z6975 u44 44) u108 108),(R Z1329 u25 25),(R Z1329 u25 25)⟩,Z2427,Z3199⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4624,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1528,(R (R Z7153 u44 44) u108 108),Z1528,Z1528⟩,(R Z2644 u123 123),Z3308⟩,⟨⟨Z775,Z5431,Z775,Z775⟩,⟨Z1653,(R (R Z7411 u21 21) u85 85),Z1653,Z1653⟩,Z2800,Z3641⟩,⟨⟨Z1111,Z5849,Z1111,Z1111⟩,⟨(R u40 (R u8 Z2031 8) 40),(R (R Z7585 u21 21) u85 85),(R u40 (R u8 Z2031 8) 40),(R u40 (R u8 Z2031 8) 40)⟩,(R u57 Z2950 57),Z4088⟩⟩,⟨⟨⟨(R u40 (R u8 Z362 8) 40),Z4468,(R u40 (R u8 Z362 8) 40),(R u40 (R u8 Z362 8) 40)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7023,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R u40 Z2455 40),(R Z3237 u59 59)⟩,⟨⟨Z670,Z4680,Z670,Z670⟩,⟨Z1548,(R (R Z7221 u21 21) u85 85),Z1548,Z1548⟩,Z2662,Z3415⟩,⟨⟨(R u78 Z815 78),Z5493,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R Z1788 u33 33),Z7474,(R Z1788 u33 33),(R Z1788 u33 33)⟩,Z2850,Z3747⟩,⟨⟨(R Z1143 u85 85),(R (R Z6888 u21 21) u85 85),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z7623 u21 21) u85 85),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,(R u121 Z2982 121),Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4304 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1203,(R (R Z6933 u21 21) u85 85),Z1203,Z1203⟩,⟨(R u101 Z2313 101),Z7680,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z485 u14 14),Z4532,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u91 Z1423 91),(R (R Z7075 u44 44) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2554,Z3273⟩,⟨⟨(R u78 Z718 78),Z5281,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R u91 Z1597 91),Z7308,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u37 Z2708 37),Z3543⟩,⟨⟨(R (R Z932 u66 66) u84 84),Z5661,(R (R Z932 u66 66) u84 84),(R (R Z932 u66 66) u84 84)⟩,⟨(R u101 Z1894 101),Z7509,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u40 Z2878 40),Z3835⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4360,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1229,(R (R Z6959 u21 21) u85 85),Z1229,Z1229⟩,⟨(R u78 Z2374 78),(R (R Z7820 u44 44) u108 108),(R u78 Z2374 78),(R u78 Z2374 78)⟩,Z3182⟩,⟨⟨(R u91 Z548 91),Z4578,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1501,(R (R Z7106 u21 21) u85 85),Z1501,Z1501⟩,(R Z2593 u98 98),Z3296⟩,⟨⟨Z758,(R Z5403 u84 84),Z758,Z758⟩,⟨Z1641,(R (R Z7378 u44 44) u108 108),Z1641,Z1641⟩,Z2781,Z3613⟩,⟨⟨(R Z1010 u4 4),Z5768,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u40 (R u37 Z1962 37) 40),(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z3881⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u38 38),Z4424,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1347,Z6979,Z1347,Z1347⟩,Z2432,Z3204⟩,⟨⟨(R u68 Z602 68),Z4640,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u78 Z1534 78),Z7162,(R u78 Z1534 78),(R u78 Z1534 78)⟩,Z2648,Z3312⟩,⟨⟨(R u8 Z785 8),Z5452,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1657,(R (R Z7418 u21 21) u85 85),Z1657,Z1657⟩,Z2804,Z3689⟩,⟨⟨Z1115,Z5853,Z1115,Z1115⟩,⟨(R u121 Z2096 121),(R (R Z7600 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2954 57),Z4104⟩⟩,⟨⟨⟨(R u40 (R u8 Z369 8) 40),Z4480,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R u91 Z1387 91),Z7032,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2471,Z3251⟩,⟨⟨(R u78 Z701 78),Z4696,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u27 Z1559 27),(R (R Z7231 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2674,Z3434⟩,⟨⟨(R Z828 u72 72),Z5507,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1817,Z7481,Z1817,Z1817⟩,Z2856,Z3763⟩,⟨⟨Z1147,(R (R Z6894 u44 44) u108 108),Z1147,Z1147⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z7630 u21 21) u85 85),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,(R Z3074 u59 59),Z4244⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4320,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u8 Z1209 8),Z6940,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z2322 101),(R (R Z7712 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u78 Z497 78),Z4542,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u91 Z1430 91),Z7084,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2563,Z3277⟩,⟨⟨(R u78 Z722 78),(R Z5333 u84 84),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1621,(R (R Z7321 u21 21) u85 85),Z1621,Z1621⟩,(R u101 Z2738 101),Z3568⟩,⟨⟨Z936,Z5732,Z936,Z936⟩,⟨(R u101 Z1898 101),Z7533,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2887,Z3859⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4376,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z6965 u21 21) u85 85),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2389,(R (R Z7830 u44 44) u108 108),Z2389,Z2389⟩,Z3188⟩,⟨⟨(R u91 Z557 91),Z4592,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1507,Z7113,Z1507,Z1507⟩,(R Z2618 u59 59),Z3300⟩,⟨⟨Z764,(R Z5409 u84 84),Z764,Z764⟩,⟨Z1645,(R (R Z7398 u21 21) u85 85),Z1645,Z1645⟩,Z2792,Z3618⟩,⟨⟨(R Z1014 u4 4),Z5785,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1996 101),(R (R Z7575 u21 21) u85 85),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2939 121),Z4056⟩⟩,⟨⟨⟨Z346,Z4440,Z346,Z346⟩,⟨(R Z1355 u89 89),Z7005,(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u40 Z2437 40),Z3208⟩,⟨⟨(R Z614 u108 108),Z4658,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u78 Z1538 78),(R (R Z7202 u21 21) u85 85),(R u78 Z1538 78),(R u78 Z1538 78)⟩,Z2652,Z3337⟩,⟨⟨(R u8 Z795 8),Z5462,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7422 u21 21) u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2813,Z3708⟩,⟨⟨Z1135,Z5869,Z1135,Z1135⟩,⟨Z2112,(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),Z2112,Z2112⟩,(R u121 Z2974 121),Z4120⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4496,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1394,(R (R Z7046 u44 44) u108 108),Z1394,Z1394⟩,(R Z2485 u104 104),(R Z3260 u123 123)⟩,⟨⟨(R u78 Z705 78),Z4710,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u27 Z1566 27),Z7244,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2679,Z3446⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z5538,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u40 Z1824 40),(R (R Z7489 u21 21) u85 85),(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2860,Z3784⟩,⟨⟨Z1182,Z6899,Z1182,Z1182⟩,⟨(R (R Z2217 u108 108) u123 123),Z7654,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,Z3096,(R Z4260 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4332,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u8 Z1213 8),(R (R Z6946 u21 21) u85 85),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R (R Z2351 u14 14) u38 38),(R (R Z7776 u44 44) u108 108),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,Z3160⟩,⟨⟨(R Z509 u66 66),Z4552,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1477,Z7092,Z1477,Z1477⟩,Z2578,Z3281⟩,⟨⟨Z728,(R Z5369 u84 84),Z728,Z728⟩,⟨Z1628,(R (R Z7331 u21 21) u85 85),Z1628,Z1628⟩,Z2766,Z3574⟩,⟨⟨(R u91 Z973 91),Z5737,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1903 101),(R (R Z7548 u44 44) u108 108),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2894,Z3863⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u84 84),Z4396,(R (R u68 (R Z191 u66 66) 68) u84 84),(R (R u68 (R Z191 u66 66) 68) u84 84)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z6969 u21 21) u85 85),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2415,Z7849,Z2415,Z2415⟩,Z3195⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4608,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1515,Z7124,Z1515,Z1515⟩,Z2632,Z3304⟩,⟨⟨Z771,(R Z5417 u84 84),Z771,Z771⟩,⟨Z1649,Z7407,Z1649,Z1649⟩,Z2796,Z3633⟩,⟨⟨Z1107,Z5800,Z1107,Z1107⟩,⟨(R u101 Z2000 101),(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2946,Z4072⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4454,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u27 Z1364 27),(R (R Z7017 u44 44) u108 108),(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u40 Z2444 40),Z3219⟩,⟨⟨(R u78 Z645 78),Z4666,(R u78 Z645 78),(R u78 Z645 78)⟩,⟨(R u78 Z1542 78),Z7212,(R u78 Z1542 78),(R u78 Z1542 78)⟩,Z2657,Z3375⟩,⟨⟨(R u78 Z807 78),Z5489,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z7459,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,Z2837,Z3742⟩,⟨⟨Z1139,Z6884,Z1139,Z1139⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z7619 u21 21) u85 85),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u121 Z2978 121),Z4204⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4508,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1398 27),Z7056,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u121 Z2516 121),Z3265⟩,⟨⟨(R u78 Z709 78),Z4720,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u91 Z1580 91),(R (R Z7274 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2687,Z3508⟩,⟨⟨Z898,Z5582,Z898,Z898⟩,⟨(R u37 Z1879 37),(R (R Z7496 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u40 Z2867 40),Z3810⟩,⟨⟨Z1194,Z6905,Z1194,Z1194⟩,⟨(R Z2222 u123 123),(R (R Z7668 u44 44) u108 108),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R (R Z3102 u108 108) u123 123),(R Z4276 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23753 ok23753)
