import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s33040 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277117) (lf 57349) (lf 57349)) (node (lf 1044936279962468516) (lf 8265105225299742343240) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1925325) (lf 8191020978444014092300) (lf 1925325) (lf 1925325)) (lf 57731273498665)) (node (node (lf 95668115988614) (lf 3260783) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702859460773) (lf 14899142750) (lf 134702859460773) (lf 134702859460773)) (node (lf 121510330785989) (lf 8707655914397899292686) (lf 121510330785989) (lf 121510330785989)) (lf 140203773452463)) (node (node (lf 101715631349909) (lf 756691601501437980) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738221912093) (lf 107762072190996) (lf 35738221912093) (lf 35738221912093)) (node (lf 9224371956933029675162) (lf 990879885126402080) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980599003)) (node (node (lf 8191210140077751713934) (lf 900818886352863276) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 581699) (lf 120958896275516) (lf 581699) (lf 581699)) (node (lf 141302345490593) (lf 8707863110767084290118) (lf 141302345490593) (lf 141302345490593)) (lf 141304359002305))) (node (node (node (lf 1335429) (lf 3293511) (lf 1335429) (lf 1335429)) (node (lf 59927477723173) (lf 9372062992111659581512) (lf 59927477723173) (lf 59927477723173)) (node (lf 6241755149) (lf 792710505600253964) (lf 6241755149) (lf 6241755149)) (lf 128108474212521)) (node (node (lf 1204243) (lf 3375485) (lf 1204243) (lf 1204243)) (node (lf 1466519) (lf 135800424103968) (lf 1466519) (lf 1466519)) (node (lf 103367511432038939215151126) (lf 990869989521817614) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2023635)) (node (node (lf 119859250970779) (lf 954858784151683100) (lf 119859250970779) (lf 119859250970779)) (node (lf 1135012671898730676) (lf 10335420442) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 139103322218709) (lf 8707709969688055742500) (lf 139103322218709) (lf 139103322218709)) (lf 114852675792889672658288700)) (node (node (lf 1351843) (lf 13422362668) (lf 1351843) (lf 1351843)) (node (lf 125908377182341) (lf 13288276038) (lf 125908377182341) (lf 125908377182341)) (node (lf 59930162520101) (lf 1071984262045827152) (lf 59930162520101) (lf 59930162520101)) (lf 3383707))) (node (node (node (lf 10000375941) (lf 3490135) (lf 10000375941) (lf 10000375941)) (node (lf 11745419407) (lf 138555109113976) (lf 11745419407) (lf 11745419407)) (node (lf 7449862223) (lf 8781541968785162420236) (lf 7449862223) (lf 7449862223)) (lf 16846266603)) (node (node (lf 83417800140907063963435012) (lf 963880284506996808) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953526441) (lf 103363488743436) (lf 12953526441) (lf 12953526441)) (node (lf 66526426882073) (lf 882786896731209748) (lf 66526426882073) (lf 66526426882073)) (lf 16980549813)) (node (node (lf 33537319477261) (lf 1035937872303685660) (lf 33537319477261) (lf 33537319477261)) (node (lf 17114325179) (lf 122056528871456) (lf 17114325179) (lf 17114325179)) (node (lf 123710025097375) (lf 8560181059691454447664) (lf 123710025097375) (lf 123710025097375)) (lf 9445872513899808129212)) (node (node (lf 125906229436579) (lf 9297996781644673400884) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466154191170060422) (lf 15838576728) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 130307766132933) (lf 3277077))) (node (node (node (lf 891803995751956615) (lf 3318163) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 434227) (lf 16577200160) (lf 434227) (lf 434227)) (node (lf 14295916691) (lf 666610815545278478) (lf 14295916691) (lf 14295916691)) (lf 139104127590605)) (node (node (lf 10268893331) (lf 7084360455804573614104) (lf 10268893331) (lf 10268893331)) (node (lf 16845856923) (lf 103363622961166) (lf 16845856923) (lf 16845856923)) (node (lf 6241869907) (lf 999883785980477466) (lf 6241869907) (lf 6241869907)) (lf 66527500640313)) (node (node (lf 88521357615255) (lf 1144050653250650140) (lf 88521357615255) (lf 88521357615255)) (node (lf 141300197744801) (lf 140748495257636) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332690018337) (lf 107758045757508) (lf 53332690018337) (lf 53332690018337)) (lf 9445881518900173848766)) (node (node (lf 15503515811) (lf 123157785346106) (lf 15503515811) (lf 15503515811)) (node (lf 127556839325892) (lf 140753327095916) (lf 127556839325892) (lf 127556839325892)) (lf 61029942616135) (lf 3227941)))) (node (node (node (node (lf 548869) (lf 3440961) (lf 548869) (lf 548869)) (node (lf 12483674274) (lf 123158724870216) (lf 12483674274) (lf 12483674274)) (node (lf 1794243) (lf 6493974566855176880140) (lf 1794243) (lf 1794243)) (lf 66527500738633)) (node (node (lf 927837191354310790) (lf 3482023) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 9002857885867424759956) (lf 16577822828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 8781496933888400261134) (lf 121510330671253) (lf 121510330671253)) (lf 1076488969238724782)) (node (node (lf 101165808427156) (lf 98959536521244) (lf 101165808427156) (lf 101165808427156)) (node (lf 68723570810909) (lf 120956211920916) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718605853) (lf 1153009474127659040) (lf 68725718605853) (lf 68725718605853)) (lf 17114816699)) (node (node (lf 123705863954585) (lf 12080021548) (lf 123705863954585) (lf 123705863954585)) (node (lf 1630403) (lf 130854501072956) (lf 1630403) (lf 1630403)) (node (lf 1153045214564941984) (lf 120952453791824) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304224555201))) (node (node (node (lf 1597575) (lf 3244363) (lf 1597575) (lf 1597575)) (node (lf 61026049777679) (lf 139652339056726) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758931085) (lf 8781442889593360089100) (lf 13758931085) (lf 13758931085)) (lf 1049465172316979368)) (node (node (lf 10134659219) (lf 3211649) (lf 10134659219) (lf 10134659219)) (node (lf 1368215) (lf 990900781685899334) (lf 1368215) (lf 1368215)) (node (lf 1108007568553951430) (lf 8781695092272004923406) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1859795)) (node (node (lf 18143888236557) (lf 1135006070465789980) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 127553684439066) (lf 1564735) (lf 1564735)) (node (lf 1135030266232520916) (lf 90165859713060) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 139105067049149)) (node (node (lf 1351717) (lf 1117015860944044076) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 129755660517446) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 64328477483045) (lf 999920069864292440) (lf 64328477483045) (lf 64328477483045)) (lf 3260685))) (node (node (node (lf 13221666949) (lf 3490139) (lf 13221666949) (lf 13221666949)) (node (lf 16040452239) (lf 12013633548) (lf 16040452239) (lf 16040452239)) (node (lf 16040714439) (lf 999876089399083020) (lf 16040714439) (lf 16040714439)) (lf 1958123)) (node (node (lf 117108257235091) (lf 963886874261880899) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711622825) (lf 9395961868) (lf 16711622825) (lf 16711622825)) (node (lf 48933972287513) (lf 990873288056635412) (lf 48933972287513) (lf 48933972287513)) (lf 991351)) (node (node (lf 51129237020685) (lf 1026937269984591900) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581121) (lf 140748226822176) (lf 1581121) (lf 1581121)) (node (lf 8265145767599913156766) (lf 1062946276331094064) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70927023825007)) (node (node (lf 125906229436549) (lf 8265042163909842763828) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964805) (lf 127558113624156) (lf 48933166964805) (lf 48933166964805)) (lf 128108474179749) (lf 3162395))) (node (node (node (lf 1155085) (lf 3178857) (lf 1155085) (lf 1155085)) (node (lf 1466531) (lf 16577331248) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 8559982882616152113166) (lf 1744981) (lf 1744981)) (lf 138554371817676)) (node (node (lf 10671546515) (lf 7896107267041817853976) (lf 10671546515) (lf 10671546515)) (node (lf 35738222026797) (lf 9530179598) (lf 35738222026797) (lf 35738222026797)) (node (lf 6376087579) (lf 792721501253402656) (lf 6376087579) (lf 6376087579)) (lf 141303956185273)) (node (node (lf 88521357582479) (lf 900812289283031080) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197728433) (lf 11811815472) (lf 141300197728433) (lf 141300197728433)) (node (lf 53332555800657) (lf 1071964470836330564) (lf 53332555800657) (lf 53332555800657)) (lf 70927023841377)) (node (node (lf 1384489) (lf 8265042170506912530496) (lf 1384489) (lf 1384489)) (node (lf 630851) (lf 6493893502061884063756) (lf 630851) (lf 630851)) (lf 131407277777095) (lf 3457321)))) (node (node (node (node (lf 548871) (lf 3227973) (lf 548871) (lf 548871)) (node (lf 128655344124066) (lf 8486529204579442917448) (lf 128655344124066) (lf 128655344124066)) (node (lf 5436448837) (lf 720652912099065868) (lf 5436448837) (lf 5436448837)) (lf 13282196222757368004680)) (node (node (lf 3288604687) (lf 3506547) (lf 3288604687) (lf 3288604687)) (node (lf 93696104730989123072213014) (lf 1153057303689166860) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 990909030104334484) (lf 8191246159524894654478) (lf 990909030104334484) (lf 990909030104334484)) (lf 958547)) (node (node (lf 85232590831888008332066826) (lf 116553870049308) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 95509714816837451367415836) (lf 130851816718356) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 105181121531399715726983196) (lf 9445723845626832846880) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 68727731888189)) (node (node (lf 123156108132504) (lf 1135009369000722476) (lf 123156108132504) (lf 123156108132504)) (node (lf 55531042054213) (lf 13154058308) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 140746079010896) (lf 15504023779) (lf 15504023779)) (lf 1157564759124213952))) (node (node (node (lf 873787397950718084) (lf 3178833) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12819243183) (lf 139653010145376) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 882782498147827724) (lf 1695823) (lf 1695823)) (lf 1925227)) (node (node (lf 14161207443) (lf 86865915133980) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 129754385449040) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 6936696429023057936404) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389566549)) (node (node (lf 33537051025429) (lf 954868679756480540) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341871) (lf 90170691190816) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 1062939679261327396) (lf 1826911) (lf 1826911)) (lf 141304224653501)) (node (node (lf 55528894308389) (lf 17046683692) (lf 55528894308389) (lf 55528894308389)) (node (lf 98530627489893313900199942) (lf 14898937936) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 59930162274341) (lf 3211535))) (node (node (node (lf 4764852231) (lf 3277149) (lf 4764852231) (lf 4764852231)) (node (lf 35737416622121) (lf 12013649934) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040714383) (lf 1152998479011381260) (lf 16040714383) (lf 16040714383)) (lf 68726792478821)) (node (node (lf 810731505810817156) (lf 810731499300290584) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104751533025091634) (lf 129751768203276) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 66526963769369) (lf 1071938082557263892) (lf 66526963769369) (lf 66526963769369)) (lf 2040055)) (node (node (lf 85837127663781805736230924) (lf 15033171996) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 70922862567457) (lf 108862657576996) (lf 70922862567457) (lf 70922862567457)) (node (lf 9371950412022486253726) (lf 891816085681651772) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304358985951)) (node (node (lf 8412526037914533249156) (lf 125356405981236) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57730333745223) (lf 127558247841886) (lf 57730333745223) (lf 57730333745223)) (lf 134705543946405) (lf 3293467))) (node (node (node (lf 13691363460) (lf 3195245) (lf 13691363460) (lf 13691363460)) (node (lf 33538661720085) (lf 13289021510) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133264076869) (lf 6936714440123032567822) (lf 51133264076869) (lf 51133264076869)) (lf 69826438324327)) (node (node (lf 14429642887) (lf 9150485864056349065240) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504349) (lf 129751902421006) (lf 33539064504349) (lf 33539064504349)) (node (lf 14832853203) (lf 8707745996286051516448) (lf 14832853203) (lf 14832853203)) (lf 1121531563521933496)) (node (node (lf 122608365609119) (lf 8486403086197690269736) (lf 122608365609119) (lf 122608365609119)) (node (lf 141300197695649) (lf 127555160834096) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332555735073) (lf 990900775847329862) (lf 53332555735073) (lf 53332555735073)) (lf 70927023611969)) (node (node (lf 128104447402149) (lf 9150593972437638709312) (lf 128104447402149) (lf 128104447402149)) (node (lf 876623) (lf 8117206980551277395980) (lf 876623) (lf 876623)) (lf 131407143297191) (lf 3391797)))) (node (node (node (node (lf 548899) (lf 3162439) (lf 548899) (lf 548899)) (node (lf 33538393350157) (lf 9150620998433449492552) (lf 33538393350157) (lf 33538393350157)) (node (lf 6241755205) (lf 6936714439023520940044) (lf 6241755205) (lf 6241755205)) (lf 136904835916005)) (node (node (lf 5436088333) (lf 3449251) (lf 5436088333) (lf 5436088333)) (node (lf 1515671) (lf 1112516660839645198) (lf 1515671) (lf 1515671)) (node (lf 1761367) (lf 999877188910710798) (lf 1761367) (lf 1761367)) (lf 2007267)) (node (node (lf 102815008776339) (lf 360476) (lf 102815008776339) (lf 102815008776339)) (node (lf 139100906021045) (lf 96767358402586) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709890978005) (lf 792723700276658212) (lf 123709890978005) (lf 123709890978005)) (lf 70926889361469)) (node (node (lf 123158188531864) (lf 954873077803057196) (lf 123158188531864) (lf 123158188531864)) (node (lf 97926681115943859833552900) (lf 129755526299716) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8634112179769926238370) (lf 1153042459476590672) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195139))) (node (node (node (lf 4630618117) (lf 3293521) (lf 4630618117) (lf 4630618117)) (node (lf 131403519221927) (lf 136354743648356) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465167) (lf 891789697402585100) (lf 5436465167) (lf 5436465167)) (lf 7449960547)) (node (node (lf 29139004497941) (lf 11274838056) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526453) (lf 84671790792716) (lf 12953526453) (lf 12953526453)) (node (lf 66526963769431) (lf 792714903646765076) (lf 66526963769431) (lf 66526963769431)) (lf 16712114389)) (node (node (lf 51131384569883) (lf 1135012667535654940) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953575583) (lf 108862389141536) (lf 12953575583) (lf 12953575583)) (node (lf 105785658228184424664121374) (lf 8117450194722365145136) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 139104664395965)) (node (node (lf 88255274378863047984037892) (lf 123156980039726) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023044231) (lf 17180917840) (lf 127008023044231) (lf 127008023044231)) (lf 130307497681093) (lf 3408145))) (node (node (node (lf 11208351879) (lf 3211615) (lf 11208351879) (lf 11208351879)) (node (lf 11879694504) (lf 16577151002) (lf 11879694504) (lf 11879694504)) (node (lf 12396644407632502292552) (lf 8781650055176219508748) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 13429788191944845393964)) (node (node (lf 954862087049461892) (lf 963853888912588824) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685107355) (lf 84671925010446) (lf 12685107355) (lf 12685107355)) (node (lf 103972048137830297584074776) (lf 792718202718519322) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2039929)) (node (node (lf 52229017165851) (lf 16643981340) (lf 52229017165851) (lf 52229017165851)) (node (lf 96718788228420168508112928) (lf 122056797306916) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 70925010329693) (lf 8781541995173441486908) (lf 70925010329693) (lf 70925010329693)) (lf 140204578824415)) (node (node (lf 6912598055) (lf 9372080995515052818484) (lf 6912598055) (lf 6912598055)) (node (lf 57730333810761) (lf 129757942218856) (lf 57730333810761) (lf 57730333810761)) (lf 9003056068993060733092) (lf 3211553))) (node (node (node (lf 1171471) (lf 3342701) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 974928) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327672045637) (lf 8117306060842591354894) (lf 64327672045637) (lf 64327672045637)) (lf 13503584176538449985582)) (node (node (lf 48930482233365) (lf 123155503644696) (lf 48930482233365) (lf 48930482233365)) (node (lf 68723570860061) (lf 87970862596116) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846151899) (lf 8117459193125526880288) (lf 16846151899) (lf 16846151899)) (lf 8389615675)) (node (node (lf 122606218043535) (lf 126455112319016) (lf 122606218043535) (lf 122606218043535)) (node (lf 9445602264933595545760) (lf 107764756545596) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 70925010280481) (lf 8191345269503022563398) (lf 70925010280481) (lf 70925010280481)) (lf 14167680482238421270592)) (node (node (lf 128105521160357) (lf 138551351017536) (lf 128105521160357) (lf 128105521160357)) (node (lf 876635) (lf 6493920523659648335884) (lf 876635) (lf 876635)) (lf 9076870068535266164902) (lf 3522871))))) (node (node (node (node (node (lf 90117) (lf 3309885) (lf 90117) (lf 90117)) (node (lf 1044936280432255142) (lf 117661166649416) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1695939) (lf 8559955859918876213260) (lf 1695939) (lf 1695939)) (lf 66527500755017)) (node (node (lf 113260302033030) (lf 3285391) (lf 113260302033030) (lf 113260302033030)) (node (lf 134702322458773) (lf 16577708126) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330785941) (lf 7305757407988951777294) (lf 121510330785941) (lf 121510330785941)) (lf 140203773255855)) (node (node (lf 87971199107220) (lf 92361929850908) (lf 87971199107220) (lf 87971199107220)) (node (lf 68723839311917) (lf 108861583835156) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810525) (lf 999887084515360800) (lf 1810525) (lf 1810525)) (lf 16980598971)) (node (node (lf 1318945) (lf 954862082686615596) (lf 1318945) (lf 1318945)) (node (lf 680003) (lf 122058407919676) (lf 680003) (lf 680003)) (node (lf 141302345474209) (lf 8781650087062056714310) (lf 141302345474209) (lf 141302345474209)) (lf 141304358969537))) (node (node (node (lf 1597573) (lf 3342663) (lf 1597573) (lf 1597573)) (node (lf 59926403915789) (lf 139652204838996) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315496973) (lf 792710506137124876) (lf 7315496973) (lf 7315496973)) (lf 136904835670185)) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (node (lf 1564839) (lf 1112497972228702268) (lf 1564839) (lf 1564839)) (node (lf 103367511405016791359471638) (lf 8560280120191559106574) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2056419)) (node (node (lf 119859250946194) (lf 837768490630152220) (lf 119859250946194) (lf 119859250946194)) (node (lf 138551351550138) (lf 10335485978) (lf 138551351550138) (lf 138551351550138)) (node (lf 139103322218701) (lf 882795692287361060) (lf 139103322218701) (lf 139103322218701)) (lf 141304224768221)) (node (node (lf 15235063971) (lf 1117002666804314156) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167502018) (lf 120959567364166) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 64328745951333) (lf 1153049056546455632) (lf 64328745951333) (lf 64328745951333)) (lf 3178765))) (node (node (node (lf 11074117765) (lf 3211609) (lf 11074117765) (lf 11074117765)) (node (lf 16040452263) (lf 139654620758136) (lf 16040452263) (lf 16040452263)) (node (lf 6375989263) (lf 9445624755439914237964) (lf 6375989263) (lf 6375989263)) (lf 1941739)) (node (node (lf 83418980732527781374738436) (lf 1008916274136809539) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953526425) (lf 107761535320076) (lf 12953526425) (lf 12953526425)) (node (lf 53332287332425) (lf 8117450179329202356244) (lf 53332287332425) (lf 53332287332425)) (lf 16443547861)) (node (node (lf 51129505521677) (lf 13422362652) (lf 51129505521677) (lf 51129505521677)) (node (lf 12819226783) (lf 127554087092256) (lf 12819226783) (lf 12819226783)) (node (lf 122610245099679) (lf 990888681219424304) (lf 122610245099679) (lf 122610245099679)) (lf 9335178535360133824700)) (node (node (lf 99517145063557) (lf 7822284277342989189172) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486466157489704943750) (lf 15972810840) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 130307766132901) (lf 3326229))) (node (node (node (lf 106507) (lf 3342687) (lf 106507) (lf 106507)) (node (lf 483379) (lf 12013830180) (lf 483379) (lf 483379)) (node (lf 14698602707) (lf 8191020979543525720078) (lf 14698602707) (lf 14698602707)) (lf 1135037413930598604)) (node (node (lf 10671562903) (lf 7379508360984463310872) (lf 10671562903) (lf 10671562903)) (node (lf 9224227824150620029082) (lf 107761669537806) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241869851) (lf 1071941381092147226) (lf 6241869851) (lf 6241869851)) (lf 113643749955258445950943288)) (node (node (lf 88521357615247) (lf 123155906297886) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557171377) (lf 103365904662576) (lf 106115557171377) (lf 106115557171377)) (node (lf 70925010329681) (lf 990899676335702084) (lf 70925010329681) (lf 70925010329681)) (lf 9408965512754617893054)) (node (node (lf 11745419399) (lf 9298167921729048674362) (lf 11745419399) (lf 11745419399)) (node (lf 15570903238) (lf 140753461313646) (lf 15570903238) (lf 15570903238)) (lf 61029808365639) (lf 3309861)))) (node (node (node (node (lf 90119) (lf 3547567) (lf 90119) (lf 90119)) (node (lf 15704899746) (lf 9150593976835685220424) (lf 15704899746) (lf 15704899746)) (node (lf 1925315) (lf 6936696424625011425292) (lf 1925315) (lf 1925315)) (lf 66527500738601)) (node (node (lf 2214715405) (lf 3359091) (lf 2214715405) (lf 2214715405)) (node (lf 9002839869819446395028) (lf 16577839214) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206549) (lf 8560172033800502018062) (lf 134705007206549) (lf 134705007206549)) (lf 1144045712696787118)) (node (node (lf 1269787) (lf 102258474057756) (lf 1269787) (lf 1269787)) (node (lf 68723570745373) (lf 122055723565076) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725987057749) (lf 990879885126467616) (lf 68725987057749) (lf 68725987057749)) (lf 16846119099)) (node (node (lf 123708011454623) (lf 1135006070465789996) (lf 123708011454623) (lf 123708011454623)) (node (lf 1728707) (lf 140750105870396) (lf 1728707) (lf 1728707)) (node (lf 140752589668512) (lf 122052099637328) (lf 140752589668512) (lf 140752589668512)) (lf 1157564759124410592))) (node (node (node (lf 1335443) (lf 3260747) (lf 1335443) (lf 1335443)) (node (lf 61027123585039) (lf 126458870415456) (lf 61027123585039) (lf 61027123585039)) (node (lf 15906611405) (lf 7305757406889440149516) (lf 15906611405) (lf 15906611405)) (lf 9150634525732254580904)) (node (node (lf 10403094675) (lf 3277185) (lf 10403094675) (lf 10403094675)) (node (lf 2023591) (lf 1112510067527876678) (lf 2023591) (lf 2023591)) (node (lf 1108007568553951382) (lf 9445777878926756741134) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1859763)) (node (node (lf 33537319477275) (lf 1144013269854748700) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362592303) (lf 129752707727386) (lf 4362592303) (lf 4362592303)) (node (lf 1135030266232520908) (lf 990882084149657636) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 141304224719069)) (node (node (lf 29140078338083) (lf 1135030259721961516) (lf 29140078338083) (lf 29140078338083)) (node (lf 8412670172895966150788) (lf 130855172161606) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139018789) (lf 1153042459476590680) (lf 57731139018789) (lf 57731139018789)) (lf 3293453))) (node (node (node (lf 13221798021) (lf 3178845) (lf 13221798021) (lf 13221798021)) (node (lf 131403384938639) (lf 9396215820) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893165199) (lf 1044912086343876620) (lf 13893165199) (lf 13893165199)) (lf 1925347)) (node (node (lf 117108257235077) (lf 1144037459110920259) (lf 117108257235077) (lf 117108257235077)) (node (lf 16711622809) (lf 120955675049996) (lf 16711622809) (lf 16711622809)) (node (lf 66526426865689) (lf 999880487445594132) (lf 66526426865689) (lf 66526426865689)) (lf 1040503)) (node (node (lf 51131384569877) (lf 1135023662652096540) (lf 51131384569877) (lf 51131384569877)) (node (lf 70922862583841) (lf 96768029491236) (lf 70922862583841) (lf 70922862583841)) (node (lf 9371954918371161194654) (lf 1071953475720052784) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70927023726687)) (node (node (lf 810740302977712260) (lf 109963242962996) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 57729259987013) (lf 129757136912476) (lf 57729259987013) (lf 57729259987013)) (lf 134706081079493) (lf 3195163))) (node (node (node (lf 3020136461) (lf 3228009) (lf 3020136461) (lf 3020136461)) (node (lf 1466515) (lf 12617932860) (lf 1466515) (lf 1466515)) (node (lf 51133264076883) (lf 6493974567954688507918) (lf 51133264076883) (lf 51133264076883)) (lf 1135037413930598604)) (node (node (lf 14429642899) (lf 8265042148516679974936) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026781) (lf 120955809267726) (lf 35738222026781) (lf 35738222026781)) (node (lf 6107586587) (lf 8781442900588476366880) (lf 6107586587) (lf 6107586587)) (lf 1153058410315284712)) (node (node (lf 122606352326807) (lf 11274649640) (lf 122606352326807) (lf 122606352326807)) (node (lf 141300197728417) (lf 11811881008) (lf 141300197728417) (lf 141300197728417)) (node (lf 70925010313305) (lf 1153029265336959044) (lf 70925010313305) (lf 70925010313305)) (lf 70927023841345)) (node (node (lf 57727649128485) (lf 109964048269376) (lf 57727649128485) (lf 57727649128485)) (node (lf 745549) (lf 7305550241306580729868) (lf 745549) (lf 745549)) (lf 131407277777063) (lf 3522857)))) (node (node (node (node (lf 155659) (lf 3260741) (lf 155659) (lf 155659)) (node (lf 33538393350181) (lf 125357748158536) (lf 33538393350181) (lf 33538393350181)) (node (lf 6241787981) (lf 8117288045344570212364) (lf 6241787981) (lf 6241787981)) (lf 13282128667113555558440)) (node (node (lf 5436088335) (lf 3539315) (lf 5436088335) (lf 5436088335)) (node (lf 1515699) (lf 98415820800014) (lf 1515699) (lf 1515699)) (node (lf 1098999269653364884) (lf 8707754993589701623822) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 111830139851395718072385586)) (node (node (lf 85232590957989897477251082) (lf 117653515894812) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 95509714830349899516968988) (lf 140747421515796) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 105181121531399715726917660) (lf 9445732852826087604256) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 70926889558125)) (node (node (lf 1008911880453079192) (lf 1116998268757737516) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 97926681115943860034904130) (lf 120959433146436) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15369789603) (lf 999920069864292432) (lf 15369789603) (lf 15369789603)) (lf 1157564758855778496))) (node (node (node (lf 1089541) (lf 3211601) (lf 1089541) (lf 1089541)) (node (lf 11879702671) (lf 9298276029010826690656) (lf 11879702671) (lf 11879702671)) (node (lf 5436465223) (lf 8117450174931155845132) (lf 5436465223) (lf 5436465223)) (lf 7449976939)) (node (node (lf 14161240211) (lf 4496654364) (lf 14161240211) (lf 14161240211)) (node (lf 3825639449) (lf 140754065293392) (lf 3825639449) (lf 3825639449)) (node (lf 53332287348821) (lf 720657309608706068) (lf 53332287348821) (lf 53332287348821)) (lf 8389566517)) (node (node (lf 51129237069845) (lf 963875879145439260) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341855) (lf 96767761055776) (lf 8523341855) (lf 8523341855)) (node (lf 69825498701911) (lf 1071946878650286116) (lf 69825498701911) (lf 69825498701911)) (lf 141304224522429)) (node (node (lf 55528894341157) (lf 1135043453861691436) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 15570108496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 130307766132963) (lf 3244303))) (node (node (node (lf 4764917767) (lf 3293533) (lf 4764917767) (lf 4764917767)) (node (lf 106114751783081) (lf 9530433550) (lf 106114751783081) (lf 106114751783081)) (node (lf 1071978770998018190) (lf 999876089399148556) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 13429788191944845590604)) (node (node (lf 954846693886673028) (lf 864774695634042904) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94905178124558541550665754) (lf 130851279847436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426767385) (lf 1153002877057892372) (lf 66526426767385) (lf 66526426767385)) (lf 2089207)) (node (node (lf 1302559) (lf 1117015860944044060) (lf 1302559) (lf 1302559)) (node (lf 70922862534689) (lf 11006509092) (lf 70922862534689) (lf 70922862534689)) (node (lf 1843297) (lf 8117459208518689669180) (lf 1843297) (lf 1843297)) (lf 141304358887647)) (node (node (lf 1026919682161262724) (lf 9150611980239078457396) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933703852101) (lf 129757271130206) (lf 48933703852101) (lf 48933703852101)) (lf 9003074085041039229124) (lf 3326235))) (node (node (node (lf 13691363460) (lf 3244397) (lf 13691363460) (lf 13691363460)) (node (lf 64324987297813) (lf 16577511494) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327672078421) (lf 7231862345302922264590) (lf 64327672078421) (lf 64327672078421)) (lf 69826438291503)) (node (node (lf 7895918115861830975622) (lf 8265096191712208519192) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860085) (lf 130851414065166) (lf 68723570860085) (lf 68723570860085)) (node (lf 16846135515) (lf 8781532972581023940640) (lf 16846135515) (lf 16846135515)) (lf 1153058410315186360)) (node (node (lf 87421577519247) (lf 109962437656616) (lf 87421577519247) (lf 87421577519247)) (node (lf 141300197630113) (lf 129754184122416) (lf 141300197630113) (lf 141300197630113)) (node (lf 70925010313249) (lf 999907975236288582) (lf 70925010313249) (lf 70925010313249)) (lf 70926889590849)) (node (node (lf 128104984289447) (lf 9298167925027583557696) (lf 128104984289447) (lf 128104984289447)) (node (lf 647179) (lf 8707502790911056789516) (lf 647179) (lf 647179)) (lf 9076870068535266394310) (lf 3359031)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477755949) (lf 136352864600136) (lf 59927477755949) (lf 59927477755949)) (node (lf 7315497029) (lf 738667310071709708) (lf 7315497029) (lf 7315497029)) (lf 128108608659657)) (node (node (lf 5436219405) (lf 3473785) (lf 5436219405) (lf 5436219405)) (node (lf 2023609) (lf 1112519959374577678) (lf 2023609) (lf 2023609)) (node (lf 52232775721043) (lf 1062927584633421838) (lf 52232775721043) (lf 52232775721043)) (lf 2007251)) (node (node (lf 120409073901723) (lf 136347495268380) (lf 120409073901723) (lf 120409073901723)) (node (lf 139101174472885) (lf 103364428267546) (lf 139101174472885) (lf 139101174472885)) (node (lf 139103322218715) (lf 8117360116132747804708) (lf 139103322218715) (lf 139103322218715)) (lf 68727329366109)) (node (node (lf 1335331) (lf 963880277192015916) (lf 1335331) (lf 1335331)) (node (lf 112713432342661) (lf 130855037943876) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 1062971565098647632) (lf 1876069) (lf 1876069)) (lf 3227907))) (node (node (node (lf 2483200005) (lf 3342673) (lf 2483200005) (lf 2483200005)) (node (lf 105015240155279) (lf 138553766936676) (lf 105015240155279) (lf 105015240155279)) (node (lf 6375989319) (lf 8117459182130410602508) (lf 6375989319) (lf 6375989319)) (lf 8255299691)) (node (node (lf 46731190542357) (lf 109955995164716) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622761) (lf 87970325725196) (lf 12416622761) (lf 12416622761)) (node (lf 53332287348761) (lf 8117414150532183326740) (lf 53332287348761) (lf 53332287348761)) (lf 16712114357)) (node (node (lf 18143888187405) (lf 954873077803057180) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114341567) (lf 10738073632) (lf 17114341567) (lf 17114341567)) (node (lf 105785658228184424395685918) (lf 8191237171017337569328) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 139104127525053)) (node (node (lf 88255274414894044026257412) (lf 138550143057966) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486466157489772093634) (lf 14764703832) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 130307497681061) (lf 3178773))) (node (node (node (lf 13355835527) (lf 3244383) (lf 13355835527) (lf 13355835527)) (node (lf 12886352046) (lf 10737836064) (lf 12886352046) (lf 12886352046)) (node (lf 5839167571) (lf 5682263785514463297550) (lf 5839167571) (lf 5839167571)) (lf 110016824868412175078228012)) (node (node (lf 954862087250813060) (lf 1008889885857382424) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16845873339) (lf 87970459942926) (lf 16845873339) (lf 16845873339)) (node (lf 103972048137830297449857048) (lf 882790194729222170) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 70926621122649)) (node (node (lf 52229017165847) (lf 16912449564) (lf 52229017165847) (lf 52229017165847)) (node (lf 106115691421857) (lf 127554355527716) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332690051105) (lf 9445624781828193304636) (lf 53332690051105) (lf 53332690051105)) (lf 9445881521099734106334)) (node (node (lf 11745435815) (lf 8265006138411358617658) (lf 11745435815) (lf 11745435815)) (node (lf 128106595147973) (lf 130857453863016) (lf 128106595147973) (lf 128106595147973)) (lf 9003074083391570215076) (lf 3277089))) (node (node (node (lf 2080497671) (lf 3162479) (lf 2080497671) (lf 2080497671)) (node (lf 103916265447573) (lf 2023504) (lf 103916265447573) (lf 103916265447573)) (node (lf 51132995510293) (lf 8560027918612425900046) (lf 51132995510293) (lf 51132995510293)) (lf 13503584176538181550126)) (node (node (lf 48932092846101) (lf 9150593950447406153752) (lf 48932092846101) (lf 48932092846101)) (node (lf 35738221977645) (lf 90169885884436) (lf 35738221977645) (lf 35738221977645)) (node (lf 14967070875) (lf 8560181050895361425440) (lf 14967070875) (lf 14967070875)) (lf 8523833403)) (node (node (lf 122608365592719) (lf 136350717116456) (lf 122608365592719) (lf 122608365592719)) (node (lf 9445602264933595480224) (lf 108864268189756) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 70925010214945) (lf 8707854103567829532742) (lf 70925010214945) (lf 70925010214945)) (lf 14167680482238152835136)) (node (node (lf 128105521225897) (lf 139650862661696) (lf 128105521225897) (lf 128105521225897)) (node (lf 99740291233317385855844362) (lf 6936642381429482881036) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (lf 9076870067985174806694) (lf 3391803))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 1044936280432255140) (lf 9150548940839411433544) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1794255) (lf 6493947545257412608012) (lf 1794255) (lf 1794255)) (lf 66527500754985)) (node (node (lf 113261375774854) (lf 3309935) (lf 113261375774854) (lf 113261375774854)) (node (lf 6936804533563976614036) (lf 16577790056) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 846754801177296910) (lf 117112149942421) (lf 117112149942421)) (lf 1144045712696983758)) (node (node (lf 101165338640532) (lf 900812289282998300) (lf 101165338640532) (lf 101165338640532)) (node (lf 33538661785629) (lf 9932767252) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725987057755) (lf 1062937480238071840) (lf 68725987057755) (lf 68725987057755)) (lf 17114816747)) (node (node (lf 4362346527) (lf 963869282075574316) (lf 4362346527) (lf 4362346527)) (node (lf 811075) (lf 127555966140476) (lf 811075) (lf 811075)) (node (lf 140752589668572) (lf 8781713137456840015942) (lf 140752589668572) (lf 140752589668572)) (lf 141304224751841))) (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (node (lf 59927477723149) (lf 123159664394326) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832738501) (lf 8117360102938608271372) (lf 14832738501) (lf 14832738501)) (lf 1117020816129425608)) (node (node (lf 5570207763) (lf 3383707) (lf 5570207763) (lf 5570207763)) (node (lf 1564823) (lf 107764152664132) (lf 1564823) (lf 1564823)) (node (lf 122609976631495) (lf 8781650056275731136526) (lf 122609976631495) (lf 122609976631495)) (lf 2056403)) (node (node (lf 981886983952621714) (lf 864790088797028380) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 138551150198964) (lf 120956614574106) (lf 138551150198964) (lf 138551150198964)) (node (lf 9298167940976811344076) (lf 891802891542118436) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 139105067180253)) (node (node (lf 1368227) (lf 1026937269984591916) (lf 1368227) (lf 1368227)) (node (lf 7822338331541218279556) (lf 122059079008326) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59930430971973) (lf 1071986461069115472) (lf 59930430971973) (lf 59930430971973)) (lf 3195149))) (node (node (node (lf 13221601413) (lf 3227993) (lf 13221601413) (lf 13221601413)) (node (lf 12819226767) (lf 139654889193596) (lf 12819226767) (lf 12819226767)) (node (lf 7449731087) (lf 76971720179724) (lf 7449731087) (lf 7449731087)) (lf 16040943843)) (node (node (lf 83418980840616371454885892) (lf 13422362691) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16711688377) (lf 108861046964236) (lf 16711688377) (lf 16711688377)) (node (lf 53332287332377) (lf 8191246162823429537812) (lf 53332287332377) (lf 53332287332377)) (lf 16443547829)) (node (node (lf 51131384602653) (lf 1117002666804314140) (lf 51131384602653) (lf 51131384602653)) (node (lf 17114325167) (lf 129753110380576) (lf 17114325167) (lf 17114325167)) (node (lf 140202699579551) (lf 999895880608383024) (lf 140202699579551) (lf 140202699579551)) (lf 9445872510601273245884)) (node (node (lf 125906229469349) (lf 8265006135112823734324) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 17180917848) (lf 1646665) (lf 1646665)) (lf 134705812644037) (lf 3293463))) (node (node (node (lf 122891) (lf 3514795) (lf 122891) (lf 122891)) (node (lf 1482931) (lf 16577232932) (lf 1482931) (lf 1482931)) (node (lf 14430134419) (lf 8559955861018387841038) (lf 14430134419) (lf 14430134419)) (lf 138554371817700)) (node (node (lf 10268893319) (lf 7822284261949826400280) (lf 10268893319) (lf 10268893319)) (node (lf 1548349) (lf 108861181181966) (lf 1548349) (lf 1548349)) (node (lf 6376087635) (lf 1153006175592775706) (lf 6376087635) (lf 6376087635)) (lf 113643491687329514818043960)) (node (node (lf 105014166282395) (lf 138549069316126) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557171361) (lf 107763951239216) (lf 106115557171361) (lf 106115557171361)) (node (lf 53332689952801) (lf 999906875724660804) (lf 53332689952801) (lf 53332689952801)) (lf 2105473)) (node (node (lf 15503581351) (lf 125356808634426) (lf 15503581351) (lf 15503581351)) (node (lf 15570903236) (lf 5460875833932270125068) (lf 15570903236) (lf 15570903236)) (lf 131407277777123) (lf 3326245)))) (node (node (node (node (lf 155655) (lf 3178821) (lf 155655) (lf 155655)) (node (lf 15704998062) (lf 9298167929425630068808) (lf 15704998062) (lf 15704998062)) (node (lf 1925339) (lf 7231844329804901122060) (lf 1925339) (lf 1925339)) (lf 57731139051561)) (node (node (lf 3288457229) (lf 3391859) (lf 3288457229) (lf 3288457229)) (node (lf 9002857884217955877012) (lf 98415686582284) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 8707745986390446866446) (lf 134704470204565) (lf 134704470204565)) (lf 1144045712428351662)) (node (node (lf 32437673631771) (lf 105557411594268) (lf 32437673631771) (lf 32437673631771)) (node (lf 95507501207548606221221916) (lf 127553281785876) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 105181121531399715726983244) (lf 999887084515426336) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 2072701)) (node (node (lf 123708011454617) (lf 1144013269854748716) (lf 123708011454617) (lf 123708011454617)) (node (lf 1859779) (lf 108864805060676) (lf 1859779) (lf 1859779)) (node (lf 140752589652128) (lf 129749620555856) (lf 140752589652128) (lf 140752589652128)) (lf 1157564759124410560))) (node (node (node (lf 1597587) (lf 3293515) (lf 1597587) (lf 1597587)) (node (lf 11142112670088899641358) (lf 136354475212896) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14832738445) (lf 8117414146134136815628) (lf 14832738445) (lf 14832738445)) (lf 1117020816129196200)) (node (node (lf 14161191059) (lf 3309953) (lf 14161191059) (lf 14161191059)) (node (lf 2023575) (lf 1062958375723958342) (lf 2023575) (lf 2023575)) (node (lf 1108003719927611542) (lf 9445804900524521013262) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1728691)) (node (node (lf 51129505521691) (lf 864793387331960860) (lf 51129505521691) (lf 51129505521691)) (node (lf 4228341791) (lf 130852219371546) (lf 4228341791) (lf 4228341791)) (node (lf 1135028616763703500) (lf 999889283538616356) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 141304224719037)) (node (node (lf 55528894275619) (lf 1144037459110920236) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 720976) (lf 1630279) (lf 1630279)) (node (lf 64328745918533) (lf 1153043558988234840) (lf 64328745918533) (lf 64328745918533)) (lf 3326221))) (node (node (node (lf 882795696851353733) (lf 3195229) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 131404458745999) (lf 16577036300) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040845519) (lf 1062926485121794060) (lf 16040845519) (lf 16040845519)) (lf 2056427)) (node (node (lf 117110136316053) (lf 16643981379) (lf 117110136316053) (lf 117110136316053)) (node (lf 9150449853405299277976) (lf 122055186694156) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 66526963769417) (lf 1044916484390387732) (lf 66526963769417) (lf 66526963769417)) (lf 974951)) (node (node (lf 51131384569869) (lf 14362001436) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221944865) (lf 103365099356196) (lf 35738221944865) (lf 35738221944865)) (node (lf 9371954918371161129118) (lf 999895880608448560) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 69827243663455)) (node (node (lf 1026919682362613922) (lf 123157382692916) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 48933703852103) (lf 130856648556636) (lf 48933703852103) (lf 48933703852103)) (lf 134706081079461) (lf 3244315))) (node (node (node (lf 81000834017453136196747268) (lf 3309929) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1482805) (lf 13154803780) (lf 1482805) (lf 1482805)) (node (lf 48933972369429) (lf 720654011073822734) (lf 48933972369429) (lf 48933972369429)) (lf 138554371768524)) (node (node (lf 10671546503) (lf 8486403077401597247512) (lf 10671546503) (lf 10671546503)) (node (lf 68723839311931) (lf 122055320911886) (lf 68723839311931) (lf 68723839311931)) (node (lf 104576584825608357357961242) (lf 7305757417884556427296) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9445854497302812360888)) (node (node (lf 105014166282383) (lf 98967321215016) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115288670369) (lf 120958090969136) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332555800609) (lf 1062957271447437380) (lf 53332555800609) (lf 53332555800609)) (lf 70927023808609)) (node (node (lf 10920940896786848227366) (lf 9150485886046581620800) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 876621) (lf 639588118269378572) (lf 876621) (lf 876621)) (lf 128108608413863) (lf 3440943)))) (node (node (node (node (lf 286739) (lf 3293509) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 9150611991234194735176) (lf 26941055082509) (lf 26941055082509)) (node (lf 7315529805) (lf 8781370831999322030092) (lf 7315529805) (lf 7315529805)) (lf 13282196222757367775272)) (node (node (lf 5436219407) (lf 3252619) (lf 5436219407) (lf 5436219407)) (node (lf 1564857) (lf 135799216144398) (lf 1564857) (lf 1564857)) (node (lf 1098995421161226388) (lf 78071231807502) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2023669)) (node (node (lf 85232590957988797898440714) (lf 123151745122332) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106115557187765) (lf 87971265249306) (lf 106115557187765) (lf 106115557187765)) (node (lf 105181121517887267174711324) (lf 6936768495413189017636) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 70926889492573)) (node (node (lf 123158188531870) (lf 1135012667535654956) (lf 123158188531870) (lf 123158188531870)) (node (lf 97926090784102505085681668) (lf 122058944790596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772475619) (lf 1044956066809086032) (lf 15772475619) (lf 15772475619)) (lf 1157563659344150720))) (node (node (node (lf 1409392645) (lf 3244369) (lf 1409392645) (lf 1409392645)) (node (lf 16040468655) (lf 9372063005305799114848) (lf 16040468655) (lf 16040468655)) (node (lf 6376005711) (lf 8191237151226128269324) (lf 6376005711) (lf 6376005711)) (lf 7315742819)) (node (node (lf 7748434236364146507923) (lf 107215269134364) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543145) (lf 78074720927756) (lf 4362543145) (lf 4362543145)) (node (lf 48934106603593) (lf 8117288049742616723476) (lf 48934106603593) (lf 48934106603593)) (lf 16980582645)) (node (node (lf 33537051025421) (lf 12885426204) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953575611) (lf 103364830920736) (lf 12953575611) (lf 12953575611)) (node (lf 105785658228184424664186958) (lf 8707709976285125509168) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 139104664527069)) (node (node (lf 88253503491431971867082756) (lf 1144050653250650156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821735768159698950) (lf 15838576720) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 128108474425541) (lf 3260687))) (node (node (node (lf 4765048839) (lf 3342685) (lf 4765048839) (lf 4765048839)) (node (lf 105564995961000) (lf 16577052686) (lf 105564995961000) (lf 105564995961000)) (node (lf 6510223439) (lf 8560280119092047478796) (lf 6510223439) (lf 6510223439)) (lf 13429788191944845590572)) (node (node (lf 954862087250813074) (lf 900803493189877784) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819341499) (lf 140746884644876) (lf 12819341499) (lf 12819341499)) (node (lf 103972048137830297584173128) (lf 720660608143589402) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 2023655)) (node (node (lf 18144022454287) (lf 1117018059967332380) (lf 18144022454287) (lf 18144022454287)) (node (lf 70922862469153) (lf 11006574628) (lf 70922862469153) (lf 70922862469153)) (node (lf 53332690051161) (lf 8191246184813662093372) (lf 53332690051161) (lf 53332690051161)) (lf 141304358887615)) (node (node (lf 1026919682362613892) (lf 139650057355316) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 57729796874309) (lf 130856782774366) (lf 57729796874309) (lf 57729796874309)) (lf 9003074085041039229092) (lf 3391773))) (node (node (node (lf 1671309) (lf 3260781) (lf 1671309) (lf 1671309)) (node (lf 93091568025198314593337380) (lf 655411) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51133264076821) (lf 738668409583337486) (lf 51133264076821) (lf 51133264076821)) (lf 13503584176538450182222)) (node (node (lf 1253401) (lf 8265105198911463276568) (lf 1253401) (lf 1253401)) (node (lf 33539064438813) (lf 140747018862606) (lf 33539064438813) (lf 33539064438813)) (node (lf 14832853147) (lf 891800692518862880) (lf 14832853147) (lf 14832853147)) (lf 8523849851)) (node (node (lf 105014032031887) (lf 9150485872852442087464) (lf 105014032031887) (lf 105014032031887)) (node (lf 7121298999747529801888) (lf 130853695766576) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 70925010280529) (lf 1062958370958999622) (lf 70925010280529) (lf 70925010280529)) (lf 70926620958785)) (node (node (lf 101716705222821) (lf 126456722931776) (lf 101716705222821) (lf 101716705222821)) (node (lf 745539) (lf 8781289767206029213708) (lf 745539) (lf 745539)) (lf 9076870068535266394278) (lf 3408183)))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 1106053) (lf 1106053)) (node (lf 59926672416781) (lf 138551887888456) (lf 59926672416781) (lf 59926672416781)) (node (lf 5167947789) (lf 6936768482219049484300) (lf 5167947789) (lf 5167947789)) (lf 128108608659625)) (node (node (lf 5436219425) (lf 3187075) (lf 5436219425) (lf 5436219425)) (node (lf 1564851) (lf 1153057303823384590) (lf 1564851) (lf 1564851)) (node (lf 52232775721031) (lf 1071934784022380558) (lf 52232775721031) (lf 52232775721031)) (lf 2007219)) (node (node (lf 102265185853586) (lf 138546786959388) (lf 102265185853586) (lf 102265185853586)) (node (lf 105565801365684) (lf 107762474844186) (lf 105565801365684) (lf 105565801365684)) (node (lf 139103053766869) (lf 8707655926492527198244) (lf 139103053766869) (lf 139103053766869)) (lf 68727329366077)) (node (node (lf 2617548835) (lf 1008916274136809516) (lf 2617548835) (lf 2617548835)) (node (lf 125908377215173) (lf 140750642741316) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731139264549) (lf 1071978764487606352) (lf 57731139264549) (lf 57731139264549)) (lf 3260675))) (node (node (node (lf 4630683653) (lf 3391829) (lf 4630683653) (lf 4630683653)) (node (lf 131404458762415) (lf 136354877866086) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449731143) (lf 8191246158425383026700) (lf 7449731143) (lf 7449731143)) (lf 16040960235)) (node (node (lf 46732801155093) (lf 1008911876090257472) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 90169349013516) (lf 12416622745) (lf 12416622745)) (node (lf 66526426882121) (lf 8560136008302017871892) (lf 66526426882121) (lf 66526426882121)) (lf 16980549861)) (node (node (lf 33537319477269) (lf 963880277192015900) (lf 33537319477269) (lf 33537319477269)) (node (lf 12819325103) (lf 10738139168) (lf 12819325103) (lf 12819325103)) (node (lf 123710025195735) (lf 8560172052492199690288) (lf 123710025195735) (lf 123710025195735)) (lf 9445872513900345131196)) (node (node (lf 88255274414894044227608580) (lf 7084387492795500675124) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7896134315035445444742) (lf 14898937944) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 125909316706469) (lf 3195157))) (node (node (node (lf 13355901063) (lf 3277151) (lf 13355901063) (lf 13355901063)) (node (lf 105564995961000) (lf 12013797408) (lf 105564995961000) (lf 105564995961000)) (node (lf 6107603027) (lf 6493920524759159963662) (lf 6107603027) (lf 6107603027)) (lf 13429788191944442740780)) (node (node (lf 2080579607) (lf 1026904284635299864) (lf 2080579607) (lf 2080579607)) (node (lf 138001394393243) (lf 90169483231246) (lf 138001394393243) (lf 138001394393243)) (node (lf 1794139) (lf 8191246166121964421146) (lf 1794139) (lf 1794139)) (lf 66528306077785)) (node (node (lf 52229017165839) (lf 17046683676) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115691323553) (lf 129753378816036) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690018385) (lf 891820483728162884) (lf 53332690018385) (lf 53332690018385)) (lf 9445881521099734106302)) (node (node (lf 15503532199) (lf 9298023806540972556346) (lf 15503532199) (lf 15503532199)) (node (lf 127556839325892) (lf 140753058660456) (lf 127556839325892) (lf 127556839325892)) (lf 9003074085041038983332) (lf 3326241))) (node (node (node (lf 3154370575) (lf 3211631) (lf 3154370575) (lf 3154370575)) (node (lf 101716973625493) (lf 2023512) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762089264516544363790356) (lf 8707601871202370748430) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 131407411994799)) (node (node (lf 84628054252200188107210772) (lf 9150611964845915668504) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35738221977629) (lf 96766955749396) (lf 35738221977629) (lf 35738221977629)) (node (lf 14698569883) (lf 8707755003485306273824) (lf 14698569883) (lf 14698569883)) (lf 17114833147)) (node (node (lf 8191210140627843104918) (lf 837768490630152236) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9445602263833815416992) (lf 12617121852) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141302345490653) (lf 8781641079862801956934) (lf 141302345490653) (lf 141302345490653)) (lf 14167680481138641207360)) (node (node (lf 8560118009301034123428) (lf 8265096218100487585864) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1695949) (lf 666609716033650700) (lf 1695949) (lf 1695949)) (lf 1908841) (lf 3440955))))) (node (node (node (node (node (lf 286725) (lf 3375425) (lf 286725) (lf 286725)) (node (lf 12550791331) (lf 8412724213885960978504) (lf 12550791331) (lf 12550791331)) (node (lf 1925327) (lf 693631313797922828) (lf 1925327) (lf 1925327)) (lf 57731273269289)) (node (node (lf 113261375897743) (lf 3342703) (lf 113261375897743) (lf 113261375897743)) (node (lf 9002857885867424759972) (lf 15839158380) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 8560136005003482988558) (lf 134705007206597) (lf 134705007206597)) (lf 1144045712696983726)) (node (node (lf 101165808427158) (lf 11274616860) (lf 101165808427158) (lf 101165808427158)) (node (lf 68723570810925) (lf 9932832788) (lf 68723570810925) (lf 68723570810925)) (node (lf 51133398294557) (lf 1071944679627030560) (lf 51133398294557) (lf 51133398294557)) (lf 17114816731)) (node (node (lf 87046201075363972919820312) (lf 1008905279020367916) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1614019) (lf 129754989428796) (lf 1614019) (lf 1614019)) (node (lf 123709958095008) (lf 9445795924111591833670) (lf 123709958095008) (lf 123709958095008)) (lf 141304224751809))) (node (node (node (lf 1335431) (lf 3195211) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 9150593984532266614870) (lf 1433647) (lf 1433647)) (node (lf 15906480325) (lf 8707655913298387664908) (lf 15906480325) (lf 15906480325)) (lf 1117020816129425576)) (node (node (lf 1812127763) (lf 3441023) (lf 1812127763) (lf 1812127763)) (node (lf 2023615) (lf 135802840023108) (lf 2023615) (lf 2023615)) (node (lf 122609976533143) (lf 8707908115977032499214) (lf 122609976533143) (lf 122609976533143)) (lf 2056371)) (node (node (lf 18143888236565) (lf 963869282075574300) (lf 18143888236565) (lf 18143888236565)) (node (lf 138551351550132) (lf 122056126218266) (lf 138551351550132) (lf 138551351550132)) (node (lf 1008927827197329612) (lf 8707755005684329529380) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 139105067180221)) (node (node (lf 1859747) (lf 15033172012) (lf 1859747) (lf 1859747)) (node (lf 8412634141899923931268) (lf 127556637229126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 59930430971941) (lf 1153052355081388112) (lf 59930430971941) (lf 59930430971941)) (lf 3244301))) (node (node (node (lf 11074183301) (lf 3277145) (lf 11074183301) (lf 11074183301)) (node (lf 16040583343) (lf 9395658764) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 990868890010124300) (lf 14966972615) (lf 14966972615)) (lf 16846282987)) (node (node (lf 83418980840616371656237060) (lf 13423370312) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12416524441) (lf 9395896332) (lf 12416524441) (lf 12416524441)) (node (lf 66526426865737) (lf 81369766690836) (lf 66526426865737) (lf 66526426865737)) (lf 16443416757)) (node (node (lf 33537050976269) (lf 1144024264971190300) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114325151) (lf 130852622024736) (lf 17114325151) (lf 17114325151)) (node (lf 9371954918371161194702) (lf 1044931877553176624) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 2089087)) (node (node (lf 125905424130181) (lf 9298023803242437673012) (lf 125905424130181) (lf 125905424130181)) (node (lf 44535120453701) (lf 122060555403356) (lf 44535120453701) (lf 44535120453701)) (lf 134705812644005) (lf 3408153))) (node (node (node (lf 221195) (lf 3195235) (lf 221195) (lf 221195)) (node (lf 1532083) (lf 12013928496) (lf 1532083) (lf 1532083)) (node (lf 8043744303020015894674) (lf 693632413309550606) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 130307833233612)) (node (node (lf 14429659287) (lf 7822320290746845429784) (lf 14429659287) (lf 14429659287)) (node (lf 35738222026805) (lf 9530114062) (lf 35738222026805) (lf 35738222026805)) (node (lf 8255168603) (lf 792721500716531744) (lf 8255168603) (lf 8255168603)) (lf 141303956283625)) (node (node (lf 122606352326811) (lf 139648580960286) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557105825) (lf 108863462883376) (lf 106115557105825) (lf 106115557105825)) (node (lf 70925010329633) (lf 1044942872669454404) (lf 70925010329633) (lf 70925010329633)) (lf 70927023841401)) (node (node (lf 8486285992611741450374) (lf 139650460008506) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 647245) (lf 5903597691702104670220) (lf 647245) (lf 647245)) (lf 128108608643271) (lf 3375401)))) (node (node (node (node (lf 286727) (lf 3195205) (lf 286727) (lf 286727)) (node (lf 15704998050) (lf 9371954905720602493000) (lf 15704998050) (lf 15704998050)) (node (lf 1053962173398220994) (lf 720652911562194956) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 66527500509225)) (node (node (lf 5435940877) (lf 3424627) (lf 5435940877) (lf 5435940877)) (node (lf 516153) (lf 135799081926668) (lf 516153) (lf 516153)) (node (lf 1098999269653364932) (lf 8117459183229922230286) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9372022478413690945710)) (node (node (lf 85231410240267290920763402) (lf 109955994976284) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 95509714830349899919622172) (lf 129752305074196) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 105180088500219139439820828) (lf 8191345248612301635616) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 68727732019293)) (node (node (lf 105563922088088) (lf 864793387331960876) (lf 105563922088088) (lf 105563922088088)) (node (lf 1613893) (lf 13153992772) (lf 1613893) (lf 1613893)) (node (lf 106993846205060452603936802) (lf 130849266401360) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 9482770506747171569856))) (node (node (node (lf 1597603) (lf 3342667) (lf 1597603) (lf 1597603)) (node (lf 11879702695) (lf 138553498501216) (lf 11879702695) (lf 11879702695)) (node (lf 15906480269) (lf 8560136003903971360780) (lf 15906480269) (lf 15906480269)) (lf 1117020815994978472)) (node (node (lf 10403111059) (lf 10201096216) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361316282518) (lf 1112518863621029958) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1108007568553853078) (lf 693635711844433940) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 9224480056518695862450)) (node (node (lf 15944730714125) (lf 1135009369000722460) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341883) (lf 140747824168986) (lf 8523341883) (lf 8523341883)) (node (lf 1135030266232471756) (lf 1044925280483409956) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 141304224653533)) (node (node (lf 55528357437477) (lf 15301640236) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768226848834) (lf 14764703824) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 64328745918501) (lf 9445732885811436437596) (lf 64328745918501) (lf 64328745918501)) (lf 3162383))) (node (node (node (lf 1105927) (lf 3244381) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 9529876494) (lf 1450033) (lf 1450033)) (node (lf 14966972559) (lf 1071933684510752780) (lf 14966972559) (lf 14966972559)) (lf 1941613)) (node (node (lf 117110136283269) (lf 17046683715) (lf 117110136283269) (lf 117110136283269)) (node (lf 1531963) (lf 127552744914956) (lf 1531963) (lf 1531963)) (node (lf 53332287234073) (lf 1062930883168305172) (lf 53332287234073) (lf 53332287234073)) (lf 974935)) (node (node (lf 85837127663781805736280076) (lf 1026943867054456860) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 70922862567473) (lf 107763145932836) (lf 70922862567473) (lf 70922862567473)) (node (lf 9371954918370892693662) (lf 8191345257408394657840) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 115457138711704186634747966)) (node (node (lf 1026913085091496068) (lf 9298167918430513791028) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729796874311) (lf 140752253354076) (lf 57729796874311) (lf 57729796874311)) (lf 130307497435301) (lf 3277083))) (node (node (node (lf 1155204) (lf 3178861) (lf 1155204) (lf 1155204)) (node (lf 31339638464533) (lf 16577495108) (lf 31339638464533) (lf 31339638464533)) (node (lf 51132995625029) (lf 8781370833098833657870) (lf 51132995625029) (lf 51132995625029)) (lf 1957999)) (node (node (lf 14429708439) (lf 109961363914776) (lf 14429708439) (lf 14429708439)) (node (lf 33539064504365) (lf 127552879132686) (lf 33539064504365) (lf 33539064504365)) (node (lf 14967087323) (lf 8117414157129253093408) (lf 14967087323) (lf 14967087323)) (lf 1153058410315284664)) (node (node (lf 122606352326799) (lf 8412616109902717845544) (lf 122606352326799) (lf 122606352326799)) (node (lf 141300197695665) (lf 122057602613296) (lf 141300197695665) (lf 141300197695665)) (node (lf 70925010313297) (lf 8707854102468317904964) (lf 70925010313297) (lf 70925010313297)) (lf 70927023808577)) (node (node (lf 97318121824421) (lf 123158187999296) (lf 97318121824421) (lf 97318121824421)) (node (lf 745551) (lf 639588118806249484) (lf 745551) (lf 745551)) (lf 131407143526599) (lf 3375413)))) (node (node (node (node (lf 548883) (lf 3342661) (lf 548883) (lf 548883)) (node (lf 59926672416805) (lf 126457259802696) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436448781) (lf 6493992581253686394892) (lf 5436448781) (lf 5436448781)) (lf 13282196222757233557544)) (node (node (lf 3288604685) (lf 3375481) (lf 3288604685) (lf 3288604685)) (node (lf 1515687) (lf 1044933529370951694) (lf 1515687) (lf 1515687)) (node (lf 1098999269653250196) (lf 990869989521752078) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2056437)) (node (node (lf 85232590957989897410068490) (lf 126450682658844) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 139101174472891) (lf 90170288537626) (lf 139101174472891) (lf 139101174472891)) (node (lf 105181121531399715324264476) (lf 792723699739787300) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 70926889492541)) (node (node (lf 1008911880453079192) (lf 1144019866924613676) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 97926681079912863791333380) (lf 127556503011396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007331) (lf 1071977664975962192) (lf 15504007331) (lf 15504007331)) (lf 3162371))) (node (node (node (lf 2483134469) (lf 3260753) (lf 2483134469) (lf 2483134469)) (node (lf 97318524477583) (lf 9372081019704308629600) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449747535) (lf 8560172032700990390284) (lf 7449747535) (lf 7449747535)) (lf 8255283307)) (node (node (lf 1220629) (lf 548892) (lf 1220629) (lf 1220629)) (node (lf 8120639529) (lf 81373255860236) (lf 8120639529) (lf 8120639529)) (node (lf 53332287348809) (lf 738671708118220820) (lf 53332287348809) (lf 53332287348809)) (lf 16712114405)) (node (node (lf 51129237069837) (lf 1116998268757737500) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953575599) (lf 107762877497376) (lf 12953575599) (lf 12953575599)) (node (lf 105784551419033653416149022) (lf 882802289357127728) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 139104664527037)) (node (node (lf 88255274414894044227608610) (lf 1144052852273938476) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 127008023109831) (lf 15972810832) (lf 127008023109831) (lf 127008023109831)) (lf 128108474425509) (lf 3326223))) (node (node (node (lf 10134610055) (lf 3162463) (lf 10134610055) (lf 10134610055)) (node (lf 105564995961000) (lf 12013748250) (lf 105564995961000) (lf 105564995961000)) (node (lf 6510223433) (lf 8560289126291302236172) (lf 6510223433) (lf 6510223433)) (lf 13429720636300764741676)) (node (node (lf 7822230218758660702340) (lf 954846689523630104) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105016045559963) (lf 81373390077966) (lf 105016045559963) (lf 105016045559963)) (node (lf 103971162662587912732344344) (lf 738675006653104154) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 2023639)) (node (node (lf 34636831121435) (lf 15435874332) (lf 34636831121435) (lf 34636831121435)) (node (lf 96718788228421268288176160) (lf 120957285662756) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 53332690051153) (lf 8707755018878469062716) (lf 53332690051153) (lf 53332690051153)) (lf 141304358756543)) (node (node (lf 3154452519) (lf 9372062981116543303732) (lf 3154452519) (lf 3154452519)) (node (lf 57730333745221) (lf 140752387571806) (lf 57730333745221) (lf 57730333745221)) (lf 8707908163813707907236) (lf 3490077))) (node (node (node (lf 13691363460) (lf 3309933) (lf 13691363460) (lf 13691363460)) (node (lf 93091568025198314593337364) (lf 1466448) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 738668410120208398) (lf 48933972254741) (lf 48933972254741)) (lf 13503516619794991923246)) (node (node (lf 48929945346069) (lf 9150548914451132366872) (lf 48929945346069) (lf 48929945346069)) (node (lf 68723570860077) (lf 84672327663636) (lf 68723570860077) (lf 68723570860077)) (node (lf 14967070931) (lf 891800693055733792) (lf 14967070931) (lf 14967070931)) (lf 8389615707)) (node (node (lf 122606218076303) (lf 125355600674856) (lf 122606218076303) (lf 122606218076303)) (node (lf 9445602264933595545776) (lf 140749300564016) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 53332287299617) (lf 1071965570347958342) (lf 53332287299617) (lf 53332287299617)) (lf 14167680482238421467232)) (node (node (lf 128104984289445) (lf 136352327729216) (lf 128104984289445) (lf 128104984289445)) (node (lf 876611) (lf 5903624713299868942348) (lf 876611) (lf 876611)) (lf 9076843046387410583718) (lf 3424567)))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1204357) (lf 1204357)) (node (lf 33538124849165) (lf 139651399532616) (lf 33538124849165) (lf 33538124849165)) (node (lf 7315628109) (lf 7231916387398939181068) (lf 7315628109) (lf 7315628109)) (lf 136904835899561)) (node (node (lf 1225005489071439884) (lf 3219847) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 1466535) (lf 135800021450778) (lf 1466535) (lf 1466535)) (node (lf 52232775720983) (lf 1152999578523009038) (lf 52232775720983) (lf 52232775720983)) (lf 2023651)) (node (node (lf 119857371898002) (lf 139646432804892) (lf 119857371898002) (lf 119857371898002)) (node (lf 1135012671898730676) (lf 108861986488346) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 123709890928845) (lf 7305757420083579682852) (lf 123709890928845) (lf 123709890928845)) (lf 68726792364093)) (node (node (lf 11208532131) (lf 1035937872303685676) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853765) (lf 13288210502) (lf 117111478853765) (lf 117111478853765)) (node (lf 59930162520133) (lf 1153043558988234832) (lf 59930162520133) (lf 59930162520133)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 3408215) (lf 4630814725) (lf 4630814725)) (node (lf 131403519221903) (lf 138553901154406) (lf 131403519221903) (lf 131403519221903)) (node (lf 5302181903) (lf 8707754992490189996044) (lf 5302181903) (lf 5302181903)) (lf 15906726115)) (node (node (lf 46732801187861) (lf 12885450816) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622837) (lf 96766418878476) (lf 16711622837) (lf 16711622837)) (node (lf 48934106505241) (lf 882786896194338836) (lf 48934106505241) (lf 48934106505241)) (lf 16980549845)) (node (node (lf 51129505521685) (lf 1026930672914726940) (lf 51129505521685) (lf 51129505521685)) (node (lf 12819325087) (lf 120957017227296) (lf 12819325087) (lf 12819325087)) (node (lf 123710025162911) (lf 891809489148756016) (lf 123710025162911) (lf 123710025162911)) (lf 9445872513900345000124)) (node (node (lf 125905424130211) (lf 8264979113515059462196) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486430125394151096454) (lf 15570108504) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 134706081112293) (lf 3227925))) (node (node (node (lf 13356032135) (lf 3293535) (lf 13356032135) (lf 13356032135)) (node (lf 12886352040) (lf 10738393120) (lf 12886352040) (lf 12886352040)) (node (lf 14430150867) (lf 6936642382528994508814) (lf 14430150867) (lf 14430150867)) (lf 139104127639781)) (node (node (lf 84023517438318590189256710) (lf 10200907800) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819325083) (lf 96766553096206) (lf 12819325083) (lf 12819325083)) (node (lf 6376104027) (lf 990876586591518746) (lf 6376104027) (lf 6376104027)) (lf 70926621024345)) (node (node (lf 52228882915343) (lf 1135043453861691420) (lf 52228882915343) (lf 52228882915343)) (node (lf 141300197744817) (lf 130852890460196) (lf 141300197744817) (lf 141300197744817)) (node (lf 70925010329689) (lf 891820484265033796) (lf 70925010329689) (lf 70925010329689)) (lf 9445881521099733975230)) (node (node (lf 11745419427) (lf 109963645616186) (lf 11745419427) (lf 11745419427)) (node (lf 13490503876) (lf 130857722298476) (lf 13490503876) (lf 13490503876)) (lf 1892455) (lf 3195173))) (node (node (node (lf 81605370723245044522893318) (lf 3244399) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 103915996881045) (lf 14898937907) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400518164) (lf 792711605111881742) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 140203773485231)) (node (node (lf 88520954929301) (lf 139648178307096) (lf 88520954929301) (lf 88520954929301)) (node (lf 68723839311925) (lf 103364025614356) (lf 68723839311925) (lf 68723839311925)) (node (lf 16846119067) (lf 87966836457504) (lf 16846119067) (lf 16846119067)) (lf 16980599019)) (node (node (lf 8191210140627843072142) (lf 864790088797028396) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 565315) (lf 12617187388) (lf 565315) (lf 565315)) (node (lf 123710025212065) (lf 9445723866517553774662) (lf 123710025212065) (lf 123710025212065)) (lf 141304359002361)) (node (node (lf 1044931881915957412) (lf 116561655005256) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1794253) (lf 8117234002149041668108) (lf 1794253) (lf 1794253)) (lf 66527500755045) (lf 3506491))))))
set_option maxRecDepth 524288 in
private def p33040 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fac538870d086210b47568c431ae63244724ce8f1d211f7640287dc9af7349c3a985251c96151a6bacc3b081d35c6277857d0ea614942a38c3f8dae392261dc6470c8a1aba5f5ca7117d630ec04d8c3e992705bc7434c8f8e2e1c646bd4c3f9aea1c7c6b84c3d99261c7c6474c3b987e1c7c61d4beb94e23ad45f58e6518793b061088027011139963868c4389de39925f5cbeb187b30f45cf4c419cfe0abc3748794987b10d461e4beb9d6a2e7c5f5809b187d2fae21c8c4101362faa620ca710e2e10dc1ff843102de026c6218e87188135de0e8827d055d35ce6c18d77088235ca6c1c437086a360a75fc56b0a193af627d81209d77069c1084e878b023a1a704c4251c113ae6324840e9d673acc0384eb78ab2144a43bc3f307de0f9c4378877113a21843e487ab022200140364a7194e22e7a75acb39012e2b12759c3ff023d394e1f983ef1ca53ac675881129d1f00747554cdd8342072a662c88310011eb640287ac94e310e45728a7102a610d421b8ead02de058c6c18d551d1e3374437889d0f92331461ec09b1879331621883f307de3ac40898139026235e46fb8cc49d630b3c124864904223abe01380849d5b027459c4eab8492021268fc75309de10b42be85271a3e151a3edc8830fb5213644f884c9a3f120c256402f8c920844017840e94e310e421b8d1f14e13aa602b84ac9d4f21d46f085129d4b13bc2a64d2789de1d4c6934ea389de349e2be854c9a3f347c649821b1905347e6938d571ab2085c7508d1e9a4f084c10d8d271b0a3a861248e9f8c92384a538c43708720fc41f38ba90cb221d4441885108aa026c04e8b3915ca10c41f783e70106021c012801d00b2015c5628bab14e22dec5398e91049a2e8c157850d0a26052c2348b030202034a74ec6bf0e793a6e05587449d3319241084e9781563a5627d811e9d27356c3a98d589d1f0fc41f38d811d1e3552748c42d00e13a3e10d86589d1b1b5c36985509d171b5c36985469d1308fc04247cf91061f3a743c7530a993a160d081ce9d071964740ce6b10a539fe1b08371055d39f613582690061371e6e386589a1b34342b485771a1d34366d485711a1939ee2b48bbc9cf317a41ed83be9cef05bc2a44e759cea39dc2ae85691b5d39de73a8d990aaa367a73ac55f0aea15ac6c94e73885e01da738c049084a12241d24ddd88563772737c16902da0aba736c423006a01b46e386569cd7218443b454f80960ea22a5c54f080a152a734c0eb095538d636983411c691d7e369875e9ccf0a6414a81809ccb15fc295482f905e0fea731c80f106539863d6880510751bbe36886ee8de71b443794e5f88d2149272ec89f10e137363688dcc9cb70b2c6e642d384c604341694e5984c60b4a72bc6d105921bb272ac4e902be0442729c0a30221203e44f880e9ca31fbc4374e4f822239366e487a29c9703bc724c45f0959391e3d68805102d391642b889d1061390e5618d47811e2b8a6a0c137162934f66a38d41078e34f2720c2bb040538ce2d986ae8fe31b441648e3284c31fc41304e3f8da2187c376489b8da238ca444c3450d1109de360828a84c3098413b483d8da61bf43ad47e9914620f2372c26506360ae43608288856f0adc36486e4851b099414646e583da1b943f48889113538f613282b9051138be04c8e2e9c771b0439f4e39811e2c12445c6d10d760afc37647f18fe203f23d0c7a111161a4a3f8c7f10f8d38de2c885f68fe3228c3f84e358e121d7a3f9c7a10fe60a42719c6b50dd938c6362828a9c5f023c56d4e2d8da60d143af87610d4e38ae11c82ae9c53099c36987090d5d0a1e1328286851709941454e278df20b4613182d09c4b023c55f4e23959a38860478aec9c3f2b1c0468b689c3b1bf43ae4e1b973e38660478ae49c2f2b1c56183c7158938563218e138342082a708c0e10209079e0cf81e69c1f204c3e0c8830f81383622f84948e8b13d408f428584ca0a123a0c7450d2e1d02705c6d701ce117c2554df18da21adc6f84ded8da2382a2eec6d11bd9175e36a81e10b2e17d21bec6970d4a124a084c5d70d321772081c1090532040a1bdc37d052a0dea705c2c90d721bc2520c9f714821dac5214e098912149a703c0ab023d381602280709c071b0c2e94e01858e080a436c10702e20aba1afc36f06be0aba3cfc79f10d937fe2178dfd808601ca6fdc873102322544084df98582080c15183769bef10b46fac04100e1210e16286f28fef203c44f88428fdb0a443f688990fed0efe1c483be892f1b4424b4df3808a10a4039449785921bca248c4910d36125a102c1dd0bf107fe0ff8297040937c616486f09bdf0b2c3794ded85961bc26f5c1e50b2217d26f4c6b70dd5379e11a86889bcb106c2d286569bc71ea46f0c88310a1377e1bf841b0b6200fc1cb4ddd8c86103a6edc63d081d376601f837f072e06ec6ebc8150fc721843f14dd589ee1aba6e9c2d702ca04726e8c7350d5d373e27d840e9b9b1ad437748a58466021240cc8a311191fbe44e881884eb09d414887ef114a1fca6e5c02f004e17a41df47af913a1eba6e4c89d0f91371e43b88610f5537160dc8dc38f4e1f8644a87e09b83169c32b44a188b612826dfc44d0d1936f61a0870905c536ee22880889b7306fc0e380309b6f07942fd4db583ba17d26d9c1fb03e60aba6d8c05d0785) (ReplayFast.packedGroup 6 0x1fd20eac1f9055d07360ea80210399092e02c824b0109354e0b982ae9aa313c43574d1f9ae610ec21e8d9c8ff30a4440587f88f97227c3e54d058c963aea672c62f0c5a16442fd4ce38dce1e5266ac3df0c51334e0b1802c992b13ec0bb8c948f4b227c3d24cb38716103a64ec38700960e9a64cc2671b7921464288883102532563be811e98db058c74d4c2b8e0e1d7a5f6c71f0cb12ac612282ae8f931d54126868a85c7099c19f82e287df09246dd43e787e20fbc1f3871f0f912aa63688dee94e315cc289488d84ce0b8a43bc2490c92082a014ca71087e10cc0148ae6895b0684107402f8dae12b2014c02914e210ec219802f02de2ec2400c57f032900be538802f087a10cc5db47d988be1aba014ca71086600a45be47c99d4e19621bac88d0d2500a6538843b08660fc41f783e700520dd46c98d9b1a061c7c0a2821b0cb221d444188510a2615b46c5437594e210cc5da802914e210fc21983f107de0f9c10d83750f92325c38f814510ed1f263ec843302ee1f24095814519bd1f2610d843308620fc41f783e710021f2432c8875110621445d785130ae62ee43a98aa1849222d6324868a9003086c21e843307e20fbc1f38d970e3e196443a888310a2144c2b68d8e8fb3086c21f843307e20fbc1f388010fb2325c38f88778cb221d444188510a2615b464a4801825604f40a28cdf1d2e33223ecc431069a086c21e843307e20f9c5db88770cb221d444188010fb121de21987c98e3e2eba1f9c027039d0dd610d802914e210f421f843308620fcc1f883ef07ce34046368d070e3e1964437889d0f920dd40a9817719aa04e4758487184da03623ecc30f059e0dea3bec02501050dee12486491d810dd65388433086210fc636843d005a341a017c431005b09240434029805200b42c58a71005e29c40148375005a093c1bd88b5069a13bc2a9843d087e10cc21883f107ce086c5508c9d193e325438b865910e2227c3ec88a90efa21dc29f8aa9027a37dc6304aa990ee054c2a9818712671304499487790ee04ac09e8c671d36318243bc42d10ed2a86538802906ea00b445a855308662a84558817715512ac609e812b04360d342778a71086610c41f883e71d1a2ac438b865910e2227c45487790e8e15446fb8bed0e8a02cc05784ac9563334c74d8ce4954329c4016824f06f622d41a68934916b10cc59d402d94e200a42be8c2a805329c421f843b0866093c016837b06ea10b40148c9918da13bc1a688b5025604f4295852718ce318435f80ab0e7a1c0c09148b5887610cc21f8c9909de10f464e842d086221de32488b5081d00a621d8433176200a4017c433176900a62778375085a10f4219843107e20f9c10d8877154219644378875113a220c3e488010052054c0bb802f155337dc5f6402f869a10b4218830f059e37dc017843d0866338c7298cd080531534043808300522eda550c4330e2e2ee243bc21b06ea10f4219843107e20f9c6848d070e2e1964437889d0f9221dc0a9817719aa37dc554487789de10b42a68087010600a633f802886eb10cc59d84331aa100b6538843d087e10ec2198431005a2ac46cd8c9b1b4a34142778d2702f605dc04b8c4d085a35c439182e3005d00b6538843d087e10ec219843107e20f9c10d83750cb221bc43a889d11061f244008877085a2a8454a8a931932327463684ef0ea6349c1a6854702a603bc68f8c61027a394c1878c67059e048c295802d01661cac6ba4aa1954230aa5f5cbeb0d5d30ae219843b17612a8621683e707e2086c32c887511062004437889d0f9210f4219843109de2a841a68bb70ea6349c2a3817702f21b5c68f8bed061e0b3c017c249005d2fb6095813d195d2a8621e843308622a846838d2702a605dc0bc8cd51a3e2aa665981311ca521de538843f08662aa443b8bec955310ec2198c2a90ef29c410d83e707e20dd432c8aa9086610c4693815302ee21dc6a8c097158d21de6078cd5026a21da554c43d08662aa2676c097189d0dd6538843d087e10ec21984310e1a0dd42168ced06ea1c34538843b08662ec4216843d086610c46b88bb699db2a5464c8c9d09de35ea1bac37514e12aa65548c4e86eb10fc219837517db2fb404b8c6c86eb1c3421d843306ea30ae62480971a050dd621e8433049e10c46158375189d30ae21e8433049e10c41ba8aa9812e341a1bac75306e92a8e2b6850e805300a42074a719552355c5388d51086a35546158d530e2a356c551858119d9324e2878c83909a20ca551caa91aa210dc21a8d551aae29c46158d530e2a3a4c6ad843919063564551843119da05bc64980830a9613dc7544d7f82ee3a5a6bec871113e20ca1bac7910f160b141ba817b049a1534206868a98572aa46a88439190610dc6ac84311c9230aa676c09d19d935c669381791ae130ae5548d51013630aa3dec89f0f7935e607a819699fb121c2408c3a99f31b5c72547bf912a1efa648c7c9113a2032647ce8d0a92020c22f8ea8987b06840e84beb871a192c2074aaf8c9a2ab632586ae9557069c0184aa9973e29c42188439086e10d45f58c3d19f22aa404e8c909553323c386816f010e020c02c805715521c7c5578aad1b0a33f46c34aa982de2aa45558d7d1afe33f673f824d0b021d4c3c7819705960aba67ccd790e3e3602648ccfd0e3e33e25f5c4350872)) (q (ReplayFast.packedGroup 6 0x3e2e21e85e1075d3e2672383969f0f19047c2c63f0d5d3e0e21586669f03034406986c7050d3dfe362828c9efb028c09786e29ef7069c2ec4f798e5e19a27bbc49d07613dd61c38f591d693746215840f0a5619046e84f739aa21abc320840e9ee309241084f6f8b360e5a7b6c7f510b13dae1c38427081d3da62fa86a909553d9e02e8ea89ecb13fc170812281b7109c06d4e6d8c7a11247364f638346179c2cc4f61857e1bba7afc0ad08cd3d7601581ce81b7173c64e40d581b6007c06a4f5b8c86082a7acc4270b72172c1ce8d510a5a197c2074f5789fa1aba7aacd27047e092c0b681691cde36cc7a9c36d04b93d461248e14996710ac33187350e4a354465986ae9e9f058c7034ee582c63b947034eff825e3bfa784c6431e113cfe20c8f3e9e9b112c0424f4b88ee0e527a4c3cb1e813d1e2288eaa9e8b10ac7a1c72f0cc53d062d583969e7f11ec1ca4f3d85761b1c1444f3b8096173c1d54f398f2a1e4c37e87629e6f0d0438487629c6716fc7194f358b2217d2799c3fd080e199a4cfc5e107c6267a798c08300ae0aba797c70d0a293cb622f84aa9e571f3c1fd4f298b36199a793c63d0ccd3c9605081149e4708cc70a4f2189d220bc3e981109e3f138c08a4f1d89be143a079c4a701e53bd626f8ef49e373c641ca4f179e2e0e5a78cc7ef10193c5e40687ef07653c562e186669e270cf44464f118a6e217440f4f0f834e1aba0d7c615035e1842786c4ef088e3772785c46901853c2621385c10ccd3bae01e8eea8a8f1d4c2a34f07814604cc0884f058e160b8a781c2af1e0303a407680309dff028c0884efd808201ba77dcd57004201ba77cc5e907753bde40684e30f393bd62aa850e9b9f11346e74ef3816a00c2778c20b041a066c167879b0f9a0452777c04300dd3bb6425850e9dd7195c6fd8ed29dd308d412e4d838346360a773c6a5005d3b962028233010d3b8e23883949dc3067c0184edf89c6044a76ec4850d5d3b6e0a4803500d93b6602483aa9daf00841054ed58b7a1744357487b89f621ea769c47b07313b463a987909d53011c7544ecf910a19da765cdc909c63b2c0884ecd9b92138c08a8ecb802e1e72764c4e31d8f028c08a4ec58bc20eca761c3b30cee3b0644288209d7706240694eb5884a012424483aa9d0f393c0cc4e7987b639c2736c5e90d1139a627488829cab08bc1574e4f81fe04041574d838b6e17942cc4d27847e11440434d1f880e082a64ac44b00b60222647c02704212a8605580d2915b13c427985bd0d5d22ae324820c914717a41df489f80b6209a44ec44b00b6020a44cc1f704bd2256167889388a20dea448c44f191d21b6071886c911f018c7364883806a393a3e4c4510f9121ee2268e868dc7019c72a439586fe0e521ccc37f07310e4e1bf8392872f0dfc1cb44a18d9e1282364c6c90dc5128e36784a28e9f1b2c3a743b587020ed208bc067022d043e033810e822b019c08a411380ce044a1d7c381075d0ece1c083b28223019c088407f80ca01fa1d8c381076101b6031806c90cb219468f486b88a22a82433c44f192921962198d82904f112473c480b889a349a3f5c80b0fd5201644c88268fcb20143f247d3900a1f4a3e1c8050f851ede40287b68b1f227c2c747f5913e1fd23ccc89f0f311f7e44f87de89db2194276484190ca21023ebc8650fad0dd645183748ff7228c3fd47d591461f52430c8611159200e430880290af220c45548479106211a3cdc8950f35212644a886a908b2254422481d912a20723cec89d0f391e5e44e8796905b227443d482b913a215a349c8930d2520a64488692904f223c349458f90ce163a276c84909d90fee41583fa904b20a41fd47f5904e0fea3e2c82d07f51e7641283fa85231fd414840df8f8a037a00dc79d00351e663cc801a8f371e6c00d47978f2e006a6b9c41b1ae5396e3688e5a9c7f11947344e1d8da63872164c2c91c7d153e1c3854e9c6f1b5471b4de98da237a2421c6d1108537ae36a8dea840b1b5410243c387120f0a1ddc389077536c61c48db08eb71b4c3ad47638da61d8a3aec6d30eb9119e1c584668de31b4437846ed8da21bb2375c6d10dd50e961c383a48ec31b4c3b040b584d602d2144c265051117de36a85f69b6f1b546db45fb8daa17ea2f9c6d50be536d636a8db48beb1b542fa45f98daa17e21e0c38907810ef61c483bc8b330e342cc43a3870e0e8a1d5c38707550ea61c383a8874f0e1c1d34dcb8892372a254c6d7095112c636b84b089571b5c25544af8dae12ba74bc3871d2d092e228824a9ce30e1c7384df18c3e37c2758c23302c6021c2038e129d5b016c22588a48cf319e429c888110bb220c42e4e4f80c604bc0518e4f00d93aa6157810104fa0342753c1f7039d3a5e0258425090e17441d54e938892103a6a8c4f31aa13a3e0d080309d130b8435745938b2600c273bc49d07f60ec4413889f103539960b18745032a0094057835d06da0204729c237055d221643088849c9716d42e286ae9c931094702c38707c60e9a6f7c2330342082470984070c9a36f617180869b771d2c33c4da5889e13bc2bf8e769b3b11447444d9b86ba08f412e4d878c6619e26c2c027041136062f086109af710b403a4d73872e35c66fd86569ab710947024d59811e2df26abc649046a082a6aac71f0a25206614886931032) (ReplayFast.packedGroup 6 0x83c1068269034e091c0c082ad01de354439584bf0a52121c35c86811b620f7c25b862b177d03b627a84ef08120dac3998327064614a413286c7067e060415680ed01d22aac6a848e989ea06442068021041e41dc78244d195c602545b244cd899a312c2088c36899b107420b8d66897f1cac3618528896f12dc25f84cd11d612e447844cd898212ec50544bf896e280447484d1140912de25b84bf11ea133447b44bf89a6133c51344b7896e12f425f88fa8bff13bc27a8191081a17fc29487330e563c1471282a7068634122ffc5ff033142be21188828bff17fc0c884f309ea13bc206836b06c225d4712c18105420ab46a881a7041d274e028843f00fd255604a8e24929f04d458c45ff8a3a064427a84ef080a121c36186b920ee3c143ca837106c20dcc0c088ab0d0203bc15485fd1b620f7410185fe8c1b0f6430648dd886a157422c460b8c16253c26888dc91fb00f4835460b92aa23f405c89d28c13182430549199232306610e82170436306246fc8df01722622856c40d080a42ae36a86d30d0917fe4f285fea15310341ff80770042083a853c221182d429602e83bea147011c0684d5f8152034251dc3cd177d27964f28a3b07a22eb251dcb9f13cb0f3c1ec8ba08f07103420287830d09274651d89e505e62742682ce991a0a09a46a846818d021e2a51cc04701aa034c1328ffe8c1b0f541e78d5e8c1318244bd860d14711826307860912ed182e4b98a130c16286a1bdc4f309ea1014124837b1e0a22aa1bdc19312ea0dea850c633086e1e7284fc7530d1542760a984990a75426e10e8658a13304dc2718110a12f137c21a87f48a5f01441d945298a520ffc29750959bc2145a849c74b0a714246415880c910f1eb4443508f858e08026e3c4231b8e01b2846c23321170d9c12d5089893a421e02883b0a10b13ec0b38548a107175c10550819d9203141798514a0ff1c7c28a4f0789c63c1a83ec643041d41ee23a8ef4a0f3214428a507786d6066283ac7d310a941ce3d1806ca0e304041b68198a0df0e54428850ea0db0a5c082506b88220e52834c27b01a1419e20083ff20cb0b6409190638056083a830c0ab20bf0b64091466d8ec21d6c14a86970ddd199633284010cd941761e38baca0b707942fa5059855217da15bc60f09a60ada0efc0311cfa077c15746ff8dfe1c042074f4d956a2b7c04d8ae69433007401381d2849b09340b68086942b0e1c212840e942310b42934975866a22323a7c05b1e991bd637a874e92e31b04381888d052a0cf470a828692df1a54350849481fb037426580bd01f917fe508897512e217fc4b74a11942a182c3028a10942b28643008a14a0af18f433446fd8dfa1d7a75bc4df1d6d4156277844d081d3a9e02581a10b923a9a724c04b1c913f9e1c08fe6a0a7155c22c4dbf8ea636fa758c20b080a3aba6f7ceb11bdd4146381820ea09f068420684f509e6384c10782311119413659a809315c1412e1a38762a09315bc22c50478e1a1492822c5050ca5410e293852f09ba1c34820c79d10de19627edcfdb1c0d402e277900aa07f1034333503d89ea149a81dc40d0a4d0d7e02b835ea07315f42a34edd891a3b722a3c44d0a8d40de1fd90359bc21432819c1671c0d40c636886269f0b19b433386ff1f0940be2e08eb4a05b1704793502b876212cc25d80c2a053113c0b78082a04f05bc0ca50258e5e160c2959023881a198a810c04b0b920eaa80fc227010d4076292901b8c8218fc24384810d5d40661b9825ea02f1edc41d50158f3a20c23f2c7e510f13f9e6a986331fcd404e39785249c93173c724501189fa119a807c459201b207441a500b889e1522804c4e30fe93c860518f20a00f05bc6935005906a1162801c08f158140062be852a9ee319247b84fff81520aba767cecf0f893ff6386866a9ff7085c3198fed1fa5375e6eb81b89ff301047394ff790a20e520bcc17901053fd61198073010a10047f9c02704153fc627c864d081d3fbe27c84f71fad3fb673587c49fd7113c0414fe9807e16c41cc4fe7903a209278ec4191e3a0e527f2c41908f63cfc78ec8511e3935ce2d28d729fc717d41e14fe188360e527efc52b0a4e1afc37f86ae9f6b028c7da43418e120d043ae4fdd869209727edc33f02453cfe01e8f3e9fb313fc27e8fd78b72172c35744b3898612cc1d84fd5893a280a551c47115453f4e2d88fca9fa317946594fcf8f5a01b27e6c0ef095d3f2e31986568fef0e543fb84d69f93138c7da855b1ddb37247764fc788821e72729c0831ca602127d2c2bd0511383e23b8fa51c1e0e527c4cf8900d93f163e188549f87120c7c34ab184822ac27e0c17902f60aba729c3431ca53efe232802e9e3b156c78e4fbd8156048a083c0d902e6041a7ddc0ad1f7312942334fb78dfe1cf20e0c1c100613ed60ac8fb389d204427d8c5d707853ebe02b8fad80b20aba7d5c04b07fe13fc27e8ed50755354e21e8ec482eb05d46a947f39f0e103a3f3c7f30fce07b27cbc3891f2d3e9623b8fa49f53017c1574fa78146030a7d2c0f901853e8e2158735091614b27d0c63d1b9d3e7e0d385989f3b3d7c3574f9b8b9e3ad2083c2bd020d228e22488a29f33082c01080769f2f18f47494f95885e01d27b0c6bb1ec13e4e0af88829f2312747c54f8f81a21b1c06942e38e060b8a7c6c5830a55))) (q (q (ReplayFast.packedGroup 6 0xb146e650c78d6a1baa72cc6f91cb143161a28760a187005408a50c19b8606ea85fc57f032542f6399852aa1770aec36281c5051542de35d90b6a1730afc14450b7857e1bc285ac2bf0d760a1a859ccc50f5142c63988668a15f1a943ae50a98e7619a2853c42300d9209640888249d67023c574407182c63acc038802507fa020a2eec6b90bb91d5e3ab81710a99425e1a787190ef1417e27a905ea10f1ce43574ff589ea3fd283bc2af15620b54104503f80b600c280ac5dd0331404e13c81f903953fd616c81209f53419c03a4f25859e3c927c7c153010d3d36225805b113a0ef40a984990a6d035e22f80d68cf7016c41c867b110a0fe433a4ef985be082276bc413212d3ac60288d529d27320c2894e4d847e1d3a720c21f00d9389680a84589c3f02ac70384fd0e8a3e3c24780d293db1dc44f643f3803a0fca705c0270bae0efa700c74b146936c62c885f29b1b1d2c36f8a209adb082401581229a9303d42a981969a6b138c0aa81129a43049401582089a3f0d9c0cc4d1d801a044268ac0af02c2047a682c27f0395338e02d88a299b3190c6024ca78b9a16ec3574679810602140a982270cf119ee22588391062221441585390a6a054c24c80890786089c2ef867a993b0ffc81f4c8d8e3e18cc6e34c8b886e104479f8e63209132060498af098fb0af4066810498f7067c7544c7385b20832631c63d08564154615840e98bb08cc62e8073003a008468f808498bb08cc1fe84011dae3fd2613c4e3025a0442611c1450ab6307e26f841f1aa9307620e8039072930160d082d9041d2f963868652944f16e42e58d510a492816428850c9387020c0cb805700b239fa4c8c8151cd6194a4c7c0ef0955262e2e1866492ff058c44e497d8166119a498c6bf092524360b7889c9217073c0e981dd1c812396398866491c30d8c0fa825e8f9313bc2be90128f070f6c64e469189de377223fc42d1bf911f623f869108f91dfe02e8fa88cbb06840e940bd817a197405d877e8c3318645da83d3173118666c686191ad91dfe05c89c28cbb1974469472b87123a4a340c27111a1197647080bf11c9195602d844b077918962248ef88c330f4c5e04609884a0eaa2f7c04701ae00ac0e845eb887e421a05ec8d3124a02f449844bf884a0e8a1d0c3a118e631ec2d28c7c87430e842d585b1194d0e8664685a719150d8676a830580960eaa17ac301060a0bd44de424384860bc448482e712190bc612182eb05e225fa190c0a3006a0454726806c854f12ac1e14243921625f417e898e81db099c132832081cb1cac67140cb819626544c582e71321032e065898f05e625fa065c2ed05fe25f2030c0610e661cac27984f509de103407680cb0c160ab4153818100c20654395873309e613d42068975215a182c10740e186d60c9a064c0cd097d018603080c9019f0dac3ca40c9819e018450284f509e6289c3ca840506c213bc2948e0b01c2032427888ab04861a048568e7f1c9e36c424a83df0d86189470086090bdd038603080cf01ca147407082c30f29038607280e10742018428e8489090e032406784f309ea103408282ad01c635447cf86811a0a289c1b5819481c3039424484870a3a0184067879506e20414156860b01c1070e5828bb5215e2c82072c1c30a51038620480e501c200c2123c65507da19720e1c0c90e5617ac3978c1709e213cc27a840d07fe101412383ab038642b476a45eb881a2fcc8568d50848f13cc27a840d0042032e065820a838717540d385911809032e10782471119032634e82670386092411a8a5114ee02545334061819e13d4277840d0812101436882cb17ca182c30c80ff0de21dfc29480cb019200c42f587c900c217a4344878318391f2620682490f92341413382ae8bd7103420285eb04861a223bfc40d080a1e1c3bf886b0d1630761238181032918363068b8e9833090c12382ae982f1ccc294432186d61ccc1904bf983d625da30ccbe5019e0b2c36884f1081a1bc430c836b0e661e44294849517e63544714826506412fce2da8bf28c332f9406782cb0de21b4430584f5081a10145fc8619180b1a1464c820e97f310345f98d51054204125f9c5e51f3d2f9639586b90a512aae3e78836944f32644ba878e940b0dcc3ca49199232093c56380951e99246e20d85a507aa0e5a48cc24f011a3d32489ce4700d923ee2d98d5091ef03ac01848f59e9a237e4aa8e1e8c1709a40d38d508bff318c0478cca8387070c682437b9fe60212067c0cf20ee0dea2f7c3e317662f445d38bbf0aba28ec24e8a0083fb17bc1e141c3881a101436a86d30d1d03b6124840d1d61033e27a84ef0322399c2ff81fd1e0a0dac399832701da14a40e180cf097f1b1c14541fd8bfe13bc27a81911cce054c26e840d07fe083c10690a90056008413481a1034a069c11a824701da07f40c08f81055a03bc1428d510e5612fc373852920ae121c47a860b183223c48538c1c8c17182c47b809b011a246446f8c6091ef23dc65c808f18b923de21188df11062454489891b09723362305c8f7180a307460b8c1f18462fe409885b10c1523de48c88df17ca02545fe48f591ea309c5f98095189923d647a8d49011e320247ac09b011a326a478c22504463452474c8e91a6a087c68e48e98432085469045ff91d217fc0c884f509de103420280ed1e0a) (ReplayFast.packedGroup 6 0x82205ec90b23762b1c02d80bd078a0e3c30c844b077a129425390b303f22eb47798b53175e46de2388fe883f3016c1c48043034246dc0188ab1016a07e413e81ca9de71294253805b07123bcc5a98fe91bee469a779c043034237dc77940bd976a02f45b451b19cd6196a05ecbb108960f1402d83bf0bbe0ef424c8ce3176e18cc59d80bd2386089c64a80ef236246fa8e1c4410cee220442e8bad164215843c4c15909d214da05ecb3b0c66106c7d48b7d04360d34741808301de12ac34d846308be3ea45d7842d0a4e37dc2968dfd0b16040c1468b050f1202f28e0c06709d23cac7da51bf888218cc20d837f16a62c847e9916310dd3a0e611871f1d051fee3fd8290a37b13d4090516380ce458a8ddc3d316d60f4c8da51b985b20c8a8dbce13080237f28dac09d167946c602d8389008606848d88030a35316c410b86569a7b3f7c2074cfb8cee089c3a7490b9216112c8d7838f07aa33ec04e8d3c92170f141c791ad00b60efc8d58ac70b2204240ff8bb323522da45a985a517f1164602181a11d42242c2c891070ba61b140e551b384921d3a8d5c3d5235546c664a820902330cfc08c817ca35b46b48d7cbb307962e7a8d6c3d5078e2e9a8d5d1ab013a2dc2892c42d224946ae59d83d5168546a65da83d517b1469e582847717593ef627a8fbc839308ec043833904b507060e481c0a34b0734372825e9ebb007c7ae51a383ea09f40e651a19bc601b20bcc05702f1467e27181370a25467636986d702de15428cdc27f23330d9c193519787fe1034334519580b622740b48e5299df1b5436b805b078532d60b18120996332d40a68149196132d667781471969464e09a814715ed464621b918f8aea11628c6c14708ee391e0368e470729462e11d816d0101462627184df164d461e79f8c911e0d461621b84331755460e2ab856f17ad46061b38373171545fe1b681fb04bd45f60b68db2a2f710cc21a8ba4a2f31cec332517795f22cfc8bacf3f1c8e3b6a8b9cb490ade2cfa8b8c6430ccd45be1e38b389a27155c2b78d12a2db1b541e14cfb87aa0f1c67d4f7388563dca8b5c42b0cc61034292512787fa449a8b4c43708b1459e5828b211f6a2ec28b2c43522c713a43ce5161975a0f5c5d9514183ea4502670c4e309be33828afc4e902b2044a8aec643046608328adc643046631ca192c26504ce0c928acc26b04ce048a6d7c5650af636ba8abc44f216705dc041430d80da42cc186477d82c61df43a251558156011c13f80d89eaf13fc7ab4f13841e3c4c105515383a625c433551158c8644528a8c02b0239453e023827f0cb9408e1ff9022a29b05947708ea8a2971b7c26d51499f8614b28a3c44f02de021a8a2c5850329450e2278088a28309e40e6513f87fa101c335513d8d8a0a1a89dc6970d461762798ce6f1e6144e636b80ef055d40c636a9030a26f393c0c7513582e636ca100c25904b60b041004f7b8c86083c8948f7aa26720e422c513188561cec621512f825e043a6ddc4411b7544b623b88fca13709fc0e64dd7807e375a646c2251919383e01e8e0e9dd7107c7754ecd80ce3b32765c0671d95224644e88908d0720f434142f58846426a178c2f505e13e4e2748f92864304bc19050a1882a4282812c42b204903f615980fca25710dc8244fc9825a3f22874c41921d134d60968d348eaf16043ab5089887e422251dc3cf147541761e4905c91e3087447840618b0601827a4c03f1e9103ce02e80f29fa7106c7e9458f870a163a769c03d1da514be21f852e83fb11240fe4bf38c962fca60bc583182d3fa620d8fe892e30c644b8424d88a2093276dc4211db521ee0b3887a9d9304cc7644d71883635c41cb50cb8636432a894c64309593e7e3258f9e81930af40644e3f81ce30fa6c1c6451b051ade36b8e3e85931adc1645127880e19a2140c6af0502074a854c42b2151449627a872aa2470f2c6a951219cc60e5a786c3891e19447e27a852aa23b1cec87e511b8c8619a288cc161031d445e26f8536a22b0b64831811ca22702ac6e9836720c20b6420690d1041e0c741068161004e008413d81dea207011c881511185b24342887c47107923072886c23504b5442e11a8c7291132224342510982ca0d740ca51078b2218746da50699c9e41a2882c4ef0afe149a682c0471a09440e13f8ee11c9e428a2a7c5c90a9d44063e1883aa1ff13cc7eb4fd3842e3f4a87ec4f50a5943ee20884371e923f967318458956704fc7f24a9d82ce3a52548cab31522023c54e50f985aa08c410450f78c860b5410650f5806e088c0364aa388322a8a879c4750a1d43c6223840ea1df0f1c6ef50ed823e101404150eb88823b3a874c4711de9439e0278f76a1cb10ac29350e38a36103a870cdb304bd437e3218f8291433d8431747218f4222843904fb5824e3ed286ec6b90dd535d61c384810a3235d26f3c6491bcd436e1c084df08761e7286cc0491c0940ce27d9032a1af17041d34f3b89be1452782c4271e75046e08d8f049baf375c1cb50d588be12a27e3c4df1f8d35ce1bf8d72a1a70f3c6a9468d888e11342f946878d1a101c3434c1f8aae42844258c1ea1a302ac08e4ee18712017c7704f7788763dda867c149028e2e02341c7611c6a0cec191467f8cfe1a0c20750cd846a3a7a066c6c7019a3e92865c2b921931b0414347878f0e)) (q (ReplayFast.packedGroup 6 0x41d478352498c6619da923c3c707aa0f4c1e28bbf19c62e82922c90d1741490e7408246a453019c2748633245148ee79f885123e948ce0a9889ca1db007400f816321d947de041802501a20ae40c751f589c611ec099850e9d230014328841106fe48fc921923523ea2dd45b58e91003a010c8148b4b24762dba748c0711d222c648fb8b6ca3eb48fc921841100de00740218041205248cc8fa88dd1066203c6ef912d15f547d65e191f516a9490e91f8411246a2f04921801d008240a458791d717a5490e2088e91179615a423884591066203c835803f1dde2d72920ce6320d548fe037923d803a3d1a91dd1db11b948e66be8458a46f09248a35235886e10d48c2890d17a948ce5ac91f517a948c636b86d30a951946328922f87a62b223fac4e90fea21f2328c651157d48b62f08612a457058c7fa5229904a377a913c245048200c405482af03aa09f461e52238e3e04e42894651882200145688ac90ca22b2c9118abd1bbe47b44088633106a2b4c46e8249228e2b32328c41106fe15a42389225159a40a402d8ac5086611644198831101e1944896906b156e000c819879d09c62ae2912c4710ad210441bf88dd1066203c328906b00063b5a911cac9149229342089223004a013c02b805900b62b142199225103620744078835225a237422c8ab7159a15d422784ef15aa1d5c75452259eee0ec456684991b49488e564841106fe488c55b8c6d1572019c8148acd11ba13a441890a11e8e2b4a911c411225a204441a88dd20522b32829c43520a548160b18744a3a320d446e40cd819a0a24360852883bf0e24225874f113a05b473781df03ca1adc1e140bd866e0dda002c0bd23a2001490251ff88360e5c8eacdfb0cb5459e2348fe0a24b18cc7e34fc9869e34227ccc70d0a513c7630d83c2984f154c2a44c238c6610f43ce438b8c6610f43fa400586fe2ed459d8b6908362eb41c58bb70c66308c5d884410ac2309c5d784df08e23c740018005206e3f2438f8f989e3b3c7409681451f3347fc5904c2796d20e2c7cc8bb698470e2c5db8633175a106c59d837f1846000c002803d160a35fc5908df7175e04b42718aa3109637243ce8c27087a054c44e8b9e98470e2c5db8bad16760e3c7cc8baf08e23f844098de11846138c5908d7f160a040c24880f9216704fc46b4f998c6647b423f8b5298472a8c09f812d160a23066bf8b20871711445d68b3b071e3e645d88ea116a6377c40688131b9237841c58baf09be308c5518b7d025a3ea4590438b8c922eb45d8842d216613d48928eb9173e0f7c1c5849d09522302859cdf722cd3e665d68ea116a6377c4098de1049242cc5908f9923aa2eba7ccc6491f3147165d88b21238a459a909c21b0e3e4102902d1d1158d0cee19d87609d5711440278eaaa3a302f490292132446489c8e844ed89da20a28e8c41106fe2ccc5ba8633244a2dbc8e888331062203c5b5922916da3f1c23880031fc148a66ef847f1695489621b841124522db49158833244948ae4078b6b225a37dc57e5229886e10441bf857108b220cc418880f23f23cfc58c8d7f15f9489e8d992131666488c5b384331d42489c5a551e9893a47a2913cddf102220d4208922596d615dc22c5095a12a204a911d21316e548861de83c30bd20f9290fc3e5077d4876055817ca437054c29c52198802082a90bc59b1ae117be23485eea42b1d9c4fd5213813a2d147778b3123da18c43198b4706f70924228837aa3f3019c8fc52118aae2d02800c4ef2001483e3198658a41b010c742465187f2203c42683930ca21432905c02b01b104560968114a413013c0425205a40a2afa903c407010945960339164a40b027455d52038aa6116244bc7a1112d480622886d30daa0924324868ea3ff3ea45be51fd82ee22728f4c0f923d1383e05181271c1d47ee0028dc9184d47e627190a0a3ef019c2b484e303e307c422c51f58c6647b28f9c8151cd6091a790c0671e41375e2d88dd6a3e316c48ec51ef89c6428443751ed807e16c410b8d70a3d7099413481d0a3d300f423b87f6a3cf00fc7a051e5893200041d851e38152428a8f0c63322c5477e07182aea3bb06846824403806202a45584119810a100c203844f0062084404080e981d204620bac1751d35476e7318ddea3b318cc6b851d791ba398c89651d589c604b455145658aca34328e9c4690725474621a856508b1473e1678116a38f00ac0e54cfb82ee3fd205ec0bd19de29ec1e38a7299df112c67740bd99f629dc67d80bd239942ce12484511de705dc043459184362fb20fcc3910a2902f67798cfb017a2054735859103f22ed45b483c519c63f4a0fcc043078a112c02d83bd0712068401880eb0d6e119485981f8a36b1adc018459199f602f440a8e6b16d22ed42c891b31fa72d4c7e98bb68b23112c1e2805b077e0e3c2c88ef3958e33ee1e38cfb1de546ae27191c699f70f4c05e8815110a0f1402d844b077e177c8d58ce319f62d1404e8b7299f746d45ba84370c6633ea05ec0bd14ee299c67bc09d14b902f605e8cf7239b41745cf50418c6641028e5c74710d53e662168f98a393005406251c7825a143a8e2c06709d23caa8e1c06709d23fee1bf8ffaa37709b4063490b8342242a0f8d0a1106107560f881d49de745bc04e8b6699ef0f1c1e980bd1a7e027467b490b85b2) (q (ReplayFast.packedGroup 6 0x8bc74351258b6200e420e837f224a3f4c7f4512580c6205440688171cd61e743d6865b0a1201b2665c70d199535162c08583176e2ec48928bae8eab11242f48d45214a1d546d9522786e64432910c2671d313ba65738dd7811e459c0478ee903d2253c01c841d15ba16c41118dd723b2066c6ab8af29dd3253c1b9808f00722b742d8822323b23ba4579516787a62ba2887c1671d2143ae3ab84a7055d15261fe8548a1cf2df48ee8b049fa711c45d6491380721074887814d122532360a68c8c9d57412c0c94e8f9022459a6bcc5c70d8207326a2c4490bd2228c31690a500be1ba41578755847a1d543434ccb8f2206540cc834701c631046d98a71845e09724a7c37311311fde22485e91bcd1b362ef8de68d97016c1de435b97760f245d141df8e2a29c20e1c6cb0d9a19d2016ce6322d100160168b73005a2dac01680050386077c1ad894f07a6107401c923d15fa2d2c89691750b62205c5b691d90f5a2dd4036845124890d6e0ef81c3005a00141ad8ccb1d421fdc40988110f8220d457e8d45086e2dd26a2c477044a0f4c20e803900d62d8c5ba91bf23222c6446e845916ee028c5b7855306d6030c0b78d789997070c002802d03be0f4c20e803915fa44b440b88110f5a20d403688dd025e2dbc4338b188fef0f4c8968afc83bf00b400281df0fee253e1118b4a8fef001401681c303be48f41e98039169616c46ef91d9101a2dd43f791b314d2299c126824b1c9e11447988b671e8e007402791f71eee1fda0efc1c307a600b4002838f03be08940358b6323ba453c06b89428fef05bc5b745ef883a00e41cb8c1d0b3617ba0efc02d14ce29a40e183d3000a00e47508b750fee18cc02d8d711ae6166c0ef8b708fef070c016835b16ce10cc1e98005083a00e4031837f16ea18cc6b8859b229e2d8c3fb880d102e1e743d684dd00da3d3c4a747f7805a070c1c783df16ce0f4c002910f16da31b458c813512850d6e0e18005005a48f20efc38906b61d3a0e1cb69005b332c0168bb481af18841f2402da4d2332c002802d175a035c10e91a716a63fa440a8e6b1fa6092422881c281af035c02d8f4716a616c420e80391fa621cc408839908e22ebc4868c6d1a89035e8e68b9f16a616c46ef87f7101a1fbc1248f47228e013c7bb8bb0805b332c5d68ccb03be001410e9269005a035c747805b08a24962747d0eb08a210745d88b05173e3d2c40687ef21ce496206bc047005a077c228926919960e3c53b8a7b049609347988e4f053209f4747805b24421adc06b84aa9d1f077c0028ccb24d200b41258a7714f611441268f3105322ec4875821d071e0f7c5cf84af093a266a70fc7ef1d563dda016c1df08a249a40b7802c83bf332c5d68005043a49a4665841d00720dfc0ef87f7239a2edc22586331f9621bc4398811073211c45d7890d0efa2ec461e8b208fef087420e8039072e20549148bb683bf001410e92691996077c3fb91cd00b6112c92c47f7843a107401c8b051e96205c3d6926100d9077e665804703be0f148e6838900b6112c1de87f70d6e3a3a3fbcccb239a243493441df9996077c5db435b808e068491341df8b3600149348ccb03be0d6c44e8047083a00e41c7837f17622e7c24e926d164231b470f8baf01ea11c42aa87f6a4db18cc10e8c3d0f4601b409a8801a29e2df21adc00524d2332c4869033089e087420e8039205205e453b8a7b16422e7c012805924da01b409a81371d522df45d7835b100149b68198b210c661074031837f0f561e8c3d38e6b1846204417a84e3183a1c345d784691cfb15fc29441df8b4a166c6658bb324d205a40b7816d008e49b41c4805b19de39f40ea81dea4db49a40b4816f19960e3c1ef84af1762280c24e8b9ea4d704bc61e9072a4d3332c04b8004a1d70f14875526785b23ef2932c7330b15498e3198de4a0ff11ec26f907ea43b02a490e5261828e04bc5be91bf1641497e0d0820b080214aa92ec4f51969496e0a487151b8d070e8a381c3010d4966814808303872ec40a98163038613a4590525789d20c8292ac43b22c5025e04b8b3aa4a70e340d180309a5f16c42d28d2e89cf18ec273879ca4a307942fc524f801a0eca924c437249149362758720814b029405184eca48b1df40978b18a47b026459952358c9a082a8dfc1631d2143b615c82ae9997026c002465182a6220a002c38f06fe00143288ccb078a491403892350c3247345db841b00b6112c48683bf0e9e18cc2ef82271762363c59050eba39a016c45191609b1f019c27490ea9a8b2edc8df8bb09997332c3288005248a2c84038d0ed00e1332e328800500ce4914927801d00860104814924d083648d46a28d8f247a332c7a588151cd63f4a91ec3f909d247b46964d8f80ce363c2748d8aa46b48f49274d8f883634a46c592351b1d493e0379244a49b19445da4c3d8882458a0efcc3d04fa077a7a5c03d1e95491e056848ea48b194456352299cd63f2a6a2c41b06fe351468b8d4b088248a2665c41b199632dc668923588823fea8e1c44f02de0222748cc0505b210340904651800a194474883d316d60f1c1e98411071e491c922924d008643b430c8b23246a2f0c5de91c316a949361e983c7248a491c1e28411071e0dfc038861917422c8c91a8bc3177a016c225874f077e019c2748633044e177c767524ba3ea) (ReplayFast.packedGroup 6 0x79c9308c6698d33bdc79f4c67844a2b84436c50510da2bd249ac70d06ce4664191888b05b2319c49a877312b121b67748039083a16941cb88151cd60e840f3850506ce068486690f910da2a66386832323320b6c445875d14821dcc90a4a7183de29c254bc1a121f22a6454b8149025e328c634890b09ea345472a4a9b8742079c2828039083a321454d92610b4a0e5c0478c89219a482a644c039083a49842d28397102a39ac123870d0e2e466c6ac4a9b990a0e842828039083a2a6c77485a5072e20547359263219a1bbe64486ef19593ba60f38aee953732141d081e700720b941b3827f23320c74386926d0b4a47fc3198a9a990b32148a683a10a0a3ba4866841d0b4a09fc8cc870d00720e5c40a8e6b1bae1e7c5f1870d1bae47740f486170dbe2f0a774c3a1219a00e420e81e7074232147748397102a39ac13f91990e1a023c6eb8da0990b08941d081e70a0a00e420e926d0b4a0e5c408883523c62e2c8668c89190a46445be51e3807210740f383a1044a49b42d28397102a39ac1b3827f23320c743868dd71537433454d4dd78c66194a54dc26704fe375c54d81f503de0b548f1486d90da194a936ca971532321c0d091dd04fe43e40fa81ef23c7393c8f182aea4d32df40a38cd0935f1b4c34343a183ce26bc1d05261811e2eca905c8151cd649824d7d20b222626ba930cda324c6369a4d7c64f071e04244d7525f89be1432889c5b10b4a2d6a7ccd0610812444a633cc67025e3182638c223044a31c21d0c1e70c9e0e3c1d081091f3226ba92cc65707e21162922c02b00420362914c1a11c26082420083190a59482e11185eea31b0994133831ca29b08946ac50a396aa11c45ab500589be2e0a747c0ab1d5139865829175175d38ae01c841d231934be8dd88a1160928e631988a094271fbc25949a78b6247cc6ef48a18e2e051c6e3486d8c662bca3a4c5b10ddf1c5c123459f9cc21162297c59b1d09079e0f382230a5e167c2f7c08f16a5167e2978f9903cd14be0f3822503ee14bc0478e8716f914be0f38ae70a0a10742978af515d22b5c89690cd1a5d14be0fb822523ba2b8222ec0471d09079e0f3845d011e00e45d68b530b62377c8ec880d176e1fbc3fb8e1b211214bc5d885df089a379a22ec1e70a0a2b9c01c841d15ea2b7457485b11bbe15d46b8881107e240120f3c50503ce1174047859e88bb079c0fb845c8b5b051c036445d8a0a3a1c573841d15d228e443641e783ce141422e85ef23762ee4080804703ee00e47438b7d0e2e47fc2cd85ad0c5d17be22e804703ee141401c841d177246ec6b8859b21362df48db8717164219645508e8f10e516b67b086ef03a21ae4905445d811e079c4d381f70a0a00e420e8e8715d228e41cb85ef0b3622820f3c50500720e3c1ef8a13229a167c22e8bb914f646ec53b80ff03ee3a1c5be81e7176e32348db8baf1c562c822cfc039083a2ee48dd91a7160a3f8440a88171cd61eb432c806d0e1a1c5c0978d5916420d9c8dc44ed89ea3454715445d871e0f7c0fb8039083a018c1bf8e8716fa2ee438b90a30bbe17a45db8633088a323432c8d71236e21bc43985ad0b3e20b43ce8811038619d47f087490e96117453a84eca147011c0fb80392376428a8a6ca1315cd38ae02384f51c0e02ac8a641e781fe04040fb8d9b0bd238ac727877f03cd46de38b81351b8d428e8ff859b0c4e3d840e8802b2145284e1c783df1426023c4d350319066397490749a783ee2ba44d3818d04bd3a1e1b3825e934f14144d38af49427023c5094d2f95e6204441a9190942707dc2828039083a22641b3835d06da2ba451c83971e96166c5098ad6934f15d44d34a39902a2044735883515ea2b842ba871708b20fc432c4a13a06200e47f085ef08d23d8451c85ed0c4d21b620e8f4b15ad1e4e36886d30f2514164368e870a0a4584697864f071e04241f28a12a24b059c16c8ebc8a0b3a1c4368bb30a0a35161eb8bac8a1344940cc450590da3a1c8db8bb30b4a00e420e8397101a018c1bf92290a0a43346a245058b4a00e420e8397102a39ac406806306fe43345db8633088a1e7432985050a122542914cbb3245208945be92450b062eba922c5a5007210741cb8815110a0dcc5d78733219a1e441918bb70e8e3cdc2228d8709de089c92f52299766169401c8373175e160c0cc90450e1a47fc8ddc633219a2eda822d0450a5138ae6cd8e2aa36f3a1c573512581c60652884c529033241162ee87949d0f023c4368e87244e332c7ccc22315b93a1e743858310da3e6401c90cd1996089482288130f822b8460b87331a3e01ac234919b233203d48dd8ad6a08b246c7f08c8708d2305a743c86d1d0e3e661ea8aee9d0f21b48668f9915d62bcc4088835102a39ac406841d00c60dfc57785a51d0d3e6601c891b15dd3ba62cd914e9d0f18cc8b490452141375e8ee8c88999700e457785a507aa4764579494f893a445a436c94f1bae3ba4436822316a521b6913841d00c60dfc5a9886d0b0635145d68baf101a46da436d227176e2d4c2d8841d199621b47f44ccb8c6629dc53d8373102a39ac665865a90db2d4c9138bb70c6611148928baf0b621074234886d10de3e6432d486d86e6111420e8e8703e607ec53b8a7b06fe469c0cc81951c9e21b48848bb122c62c82743ca7714f60dcc12e91a70462))))) (q (q (q (ReplayFast.packedGroup 6 0x504094814302762df45908baf24ce2c12857cb61089e440c04391030d9a2d840178b3b1f1e42bc5a981f7007210740bd8177164204a403687a710220e5c7f0859b08d2384c0d082091d0a0734206864d111a011c9148e60a20708cc5b050af807210746ef88170f5a01b4094886716413e3e366802f16762d84111822516a607dc87382330342082409d82cf03ee439c1198b7d12162c840518e13080e3e3c01c841d021e1f3440883970b3642ba7ffc57d20153e96830840d18e51b3604c8b611f4a00bc59c8fff08664334228802f1662377c4068d9d0fde013c36683b29fff00bc5a38b6100723ffc8ec859b0b622cc40fb90af8466384c1f992069fff02641128223005e2cc459a81f70466384c0d084070412021412a801d062a072a7d2cead16c13dbe1b482569def203c7b74d4586d2096a5b0cd4516c13ba604c8b489cab023c57a4d45805e38ba5b0c02f152f2b9c1c8c08b1675079e0478adc805f079c1c8874f1e56079c6568391005e2a5c72a8be2952f2d841c88a97005e39546a24b6183ce0e445b081f71ded2d861c88a9716c239561b9825a9b1f053409a8cde96c300bc01c91f116c135ce3198d729a8b18cc01c8d710b4a2f7254bc391005e08948c0825a872308cc0f3402f87222a5c017916099af08cc12d4a97805e0e441ea8a96872300bc1c7839107ca2682377c717241d0e46017838f07ca01ac4a1402f8dde00bc0f38cd707223cac1e28ce31f3d335e795890d06b51bbe6a286ee9103166c1cb8dfb1bad1bbe01787150eca079c01c86ef1102335c2288ee91caa18c42d891fe99af1c544d38b5e91031c5401c841d00c60dfc31991d9241e16c46e3886f1cd604dc7e3883916b244ac4338cd68ddf00bc1118b550e2a00e420e856b08e23f840359094805f1bbc1e281e7005e338c795402f8dde0f143b281e7083a0dfc017835b1e563e7c3a5844b113a1d3c02d86cb077e18cc220815302c6089c24c85df1b76363c4408b2110ba158c29d4f9f976e0f4c5e14f2ba0ba47341e98ba086b72ec41e98bbc805f2434017835a8ddf1bbc6a2c1f71a893bde6f78eeb86ce0952774c23f228e09348558ee90d151bbe0f386ef1b3a009c11f920124423d52774cf550d4e1d7a72aca6514c63d526f2d1911cc63d2a377c6ef03ce1074774876503ce00e431991d90b6239546f2886516b22d4c20e837f0ac611645aa8b57106620c44078c3d1e962c5c6368afa9dd32d7c2d88ddf102a204473588351cfa2f545db856324b139f611991469cab3ab40f34de5805e2d5a377c1e70dde07dc6974da18ac611626a2c1e71a5f2a646f7402f8afe00ba377c1e70dde32b66ce8c77804e355a54cc367128f08cc12a46ef84462d7c5ab838f03ce3ab41ef822504461d94377857f169a2d64341874b00d6251a377c38f03ce3ab41ef822504461d940178b5916a62d342b1874b0d06283a017d0291b4a05bc277844f228e015c017854d047642ba283c5e90c4a4294342888909561a943af45058b623baa261c4430f390e46220839087431c5490741e798ee0e848b081e68743079c1d08c770fee47321d0cc77176e31dc0f391610072107437786330a0a31dc5dc83a10b36195c43c87ad00da0dfc0318ae7088a21bc3ce887310220e64283887510ae18cc37781e70a0a00e420e8cad09862df21d0c3a103ee31dc37781e7007206840e7905d173e011c54c8d2f16f9332e40987c1018d0e861d08c77176e16c437781e70a0a00e420e806306fe18cc32b886f10e621e440887ad1fd201b457384450f3a141c6568bb916fa00e420e86ef0c6616c432b887310223fa443a885703ce130e38b91b7175a469c59084c7098640cc3bb874b176132b6234837f175a29ec8d38baf098e130c7cc8b21187a2ec42bf8e7d1a3e396c4d443a183ce17bc1d046ef83ce1bbc1ea8d449957440c0fa81ef1ffd1bbe11282230dde24d48668b4c926b0d9c88646ef844a1bbc49a8b7c99531b147d249358dde079c1e9822516fd1bbe377893519472ecc644c08f15dd31966f085149537089c6dd4935926a079c63b91cd1533068487c81e70a0a1074031837f15ce2edc53d8a772376469c5828bb9175a111454d8a99175e1c542b58391206e2ec4271910f16412a6654c81a121f20d9c1e2841d06fe31945d88c87164213d460282d9080e048c35b83bc990f018c2748f2b1ef931de0f38c7587a63aca632d18d088e0efc1de85ed094a129c157827922820c9c2e387290d5d2a6e00e90130efd0e4638a8633083a018c1bf855909be3f1c81b886f0722375a54cc5b710d91bbe0f386ef22c22a5e1e98bbe8ddf1bbc49ac1e704462d4c1e98b5490db179c7cf46ef83ee47721d0cc7507a631da0f3c505007210741d08a9b153221b40f385a5072e205440b8e6b0f5a498c03690cd0dde023c93441e790da2a6454d83a103ce141401c90cd126a2a5c0478b7d1b4628e46d04935995631946548a39190d21b601c841d126a16941cb88151cd62a641d0886d011e32168dd8de498cf47cc1cb4a97811e333249ac1e724c20e848668a991536079c282803919563194654863323b2166c8a08a97199624d46e34a9998ce2a648a649d3844e274a54ccc8518ce0e840f38505034243e48668039083a16941cb808f102a39ac6448dd715322ee2644c08f176d2a661b38a98990b) (ReplayFast.packedGroup 6 0x3cfc4098de10f8211ec8c380a323ea054c6a480c281632604058926098c30e5c2cd8664930302c457749698e96283a0d8c9690362260219fc0b302450c7e0068f768163469c19f841d007202c46b6831f160a39847bd8e61160a45e46ac8e2b17590c7e6b6841d007231848a6831f1ef7166c1cb88170f5a01b40a38e99a3022df26b6c41d0072023c56b8e991ada166c1cb88170f5a01b40a3918115c135b6047831f9d322b5c8bc8ae11c562ba20f9c72f0b0645aa058d1a7067e10746b6831f011e022c0358db714ee29ec59d85ef22fe087c5be83672302097c12d8baf03e608c479f847b055e204c6f08f7b0b6616fc85d919914f629dc38687270a2a1abc27184df01622c8454e8bb09ef71994472870d1772145c2b58bac9cb73b140a38b34863f2b9c6db831f15ba087c5704db783ee170c8d2898a863f38bc20e918106ce2bac12f8f3f1022443441a8af322562bd447287310c3e42ec3ca878d23b20c7a6b6c33f1c720cfc56b4c9785b235b2556c4f505b20c8c09187290e7200ac0598aad041d2a4e3218f7a93a7054c4e9462da0a23c4a19fc33f24c218b23c3c6650cce3c9c12f82590c7e1e1c6db86268723396c3c38198867f18b41c8833f192e46845d78a7714f63f4c20e803915260e528c1d183178e158c5e751498aea15bc5dd433f8c5a0cfc1c8c08f07210cfe64b91a70c5a452420e80392416166c2d985bf072e205c3d6808f14ee29ec6ac8d51067e480290acf650d5d482e86f91a6a403107401c806d026a2c827cec42b1f4614b43928f9ca343023c316514988561cec19291792152465c2df852d09063e1c88cc08f14f53a2633287371f0918b63168aee9c67478c1cb462d8c5a2ba270dc41d007205348d08a958e323ada316ce33234e325c56d862d15292a4e40b87ad00da053409b8b7d15262c8254ac41d007229545288aeb08e20e5440b87ad00da053409b8ae115b22a4e1b380ab04be374c88c462d8c5a2a548a48b7d1526107401c90df0b3616cc2df83971aa2205c3d6806d026a2c8419fcfbd1d36345419f8db31c36120c7444e1b8856149c4cdc18b04bd18b620e8039071e2954528899b072a2034409881710221fbc42387ad106a01b490083df1c3610cc86f85b30b7e35448a48ae1026a2b648198fbd1d363454576833f0aba12746d984d50c5a0eba900ca5114aa1074900848b09063e1c8548ae1026a2b6481988dd15d9266e5288a550856107401c838f08d248041ef8e1b21be166c2d985bf072e354440b85270a5a1eb42bf873b00da2bb45708135093a2b644cd8d15095d48065288a550856107401c90df0b3616cc2df83971aa2204429388350b062bd48c88f9715e53296206852c8db310dc652462d8bbe1b643164c97992e49845778c97a34e480464b5207872e3c648444c97992e087c8d385ef15ba480602391f383ee170c74251eb8e32145a8d3c0e92376469a7bdc2d90cd21cdc7bd51e38b3645c288cc1f31b66393c88c51cd846243da7fbc5c32135325e64b808b1c6702645734ca3993a13f47194c97992e35645704c97992e328a68ec73b085619aa64bcff7192e473468e918d811e2cea68ec039083a0e5c4068dc90f5e0d9c8c6825f04b607cc113806b011e29ec8a48baf221a3e641188bb71642393c22284e3031e054c68e807e992f00e420e8397102220d44098de1101a37248d3806b15b60d9c12f81f304b6463488682312302478c54a8c971f32393c590818f0332138c0a985531dbe144c167870d0645478e1b3918d14aa2bac5798f991c9e44ac56c818f15ea054c3988edf059e0c8a8ecc5811e6d46de350848ea303190c854514986ce46348bc90a90e7610ac2df840d22913fde20e80390b3646dc03591cd0cca32748bc870d011e29dc59d8baf14f60d9c830825f04b62c840f9823109c636cc72785092302154c2348ff70a25473607491bb811e2ed26a0cd41167d46de2cd841d234e199464e91790e1a1cc45738af515d62b6c2b7906106ce2b64886919f15e6378441b912aa34f03a457851818c8603544b8820f00564602849c44509d2057c84951818042034a8bac6ef1afa46428a6cc6122ea325a637c08f18dd3e3e11c8f8ea21f04ec03651038daa1b4431650ed86d2097a857c26504d2072a7d6c36911313e3e11e82ae9d8b04ec0a08afe9d332bac8ba8ad69aef2be423b8b3c990b1c346eb4b61808e47ac01380571aed22d613290ec8d9b08d474c40e9805e00e420e80e90d9a2cec5d985a5072e20544068e6b0fde022c573888d221e32145a9488d84462d4c86682331d5a384c5db8b9f080e48246a946cd81d21b340178039111a35cc04c8e2f195a2d1a366c02f00721b34446891b101a1fbc047809915b608cc8668e13168e101c21b874f010a2ce40278ec4911b02645a146cd844600bc04c8b3082e708d445a40e9805e00e420e86cd16763e3c8a686cd16c2440c0748c95173e00bc59d8f8f221e2d4c8dd81f7215e2ec401c841d00c60dfc0b98b7d028201b43d1925521b62c8474d8bae81d31b340178b3b1f1e00e420e914d22061b340178b3b1f1e443c5a981f7215e29dc53d80e916c105ce01c9217213503a60238e130342082474291dd0396102c326833f111a03a40e0827d02e63eb28a6cb05027601b43d38811234e3f82887c039083a377c40b87ad00da)) (q (ReplayFast.packedGroup 6 0x1a445a040a595f2105c01b92791669004e00980a515762adc5688a4714962b2c0638ac882af0b646398209080e3aba063c571027e105401d843d079a03e423a8459106620c441a884d0f7a1fbc42285170a1e030c06384db0e361c3c38a84e1001a09bc1d98d530d92178c44b40a58fb6105c21e822301322be459e8b3f079a15a42cf8eda802710940e18abb156e2b4400980a51591049e3a5891e814b2b0420a803b087a0e041e6857701f2116441988310f7a1f2c052926f0466019c09380a31f6a030456681ab089e48243cb40a5887a10541e6857708b220d442288331cba03e45608a4b148e140c907870d014a2ae487e846909ae127467d8acc814b105421e83cd0aee11644198e5d1f9616bc2d0920f10761f743de883101f200ec1c08067024e028c85080c10dee13ac13781ad0e420dd43cb805500a6055c14840139496291c2818ac90442105421e8381079a15dc8808459001a004c41988311cba0e2c3f7920f1f961bdc7bb871d0b4202920e1c42503861f6c3fc8223082e00dc031843d0702093c04c8b3d14be296c1e688d908d2238c0978b1510ce2d042ae849d11ba20cc41888351cba1f7c1c587ef09ce21147e584e51eee135c2d085af0d26003c02a80fb01721fac0da8f9103d9238e1e68a5b14be088c31982e5082e00dc0318503087a0e046e3806d111e1c343d187a50b4216bc85088330dee464422c87210aa613ac88f8b1491b3105c1118099167a0f343198063087a0e0446c812f20862c5487e886724c9236652d8a5f044618cc1728417006e018c2818dc700da223c38687a30f4a16842d790fd214220cc58a86f7232249320e1c1c30fb702645a241c392e6105c01b8063087a0e0431982231b8e01b438687ab0f4639ac44290a11f96070c37b85a10b5e1f6c3fcc09915f11f6e26e8037082e01b43d288330f4e1efc212850301322cf452d8b35079a09c446e8459014a154c2bcce5f0189061e8a183ad030e15e45da4125859e0492389c5c1074515e65638b3b160a04ec0818bad01f23c245d983e313ca2352236c5c122f10d2e138834b1e120f8a1a5c42711c60a342e586c70745061e59d8ac7160a04ec01b806314ea29e421e83810c66108c111910f0f561e8c3d387a91cd6308c3df87db09ba361428184251e160f140818bad01f23ffc5be88d91f4e14c45dc920f0af2223c38687130dee168405280c1018609bc0d6846908da1e5c87e869300aa014c59087f902af0d2c0ab81869fff108c111910f0f4e1efc3d187ef006e10f451c8bb901f2482c00680a307623ddc5908499176205dc7ff4d85960a2b1c59d84230446443c3d588030f4618cc09d8063175e3f1c2718bb11642113c0bb915f04660b646c28088a2bf2df438f82711d7a0b3c1884f0b884a140c031842307022c1459d8223221e1e8c61184dd0f4e1efc3d58e6b0c6604ec01b8a7514f210f40818bad01f2457c5be88d90a623e9c5dc920f111e1c4c37b859b0b42029478583a29f4f1ccc2be8525223e11a47d38b2091b32c145d680f907020eb48e28bb1093a23647e686b70e89457e2118223221e1e9c3df813b006e09c490580c7002a11a4860859b097d450e5c78b371d330264561430f98ba2e3c93b830f176a3a6418bc23322ba4764013808504b60c5c8934edfa2be3b7c5d8815322853a665638b3b175e050c20e8a77087a0eb43378b7d043e39043d187a710223d245d9823322ba476401381a5034e17ec89a82cf158e2cec5d781431642326476689170ce2247a187cb8f24ee2cec5da8ac71d3210740a0821f1c821eac401842b22ba190c16786690e1a1cbc1878351177149e610f91d922e2066c2cd90c0a26b096c12c8081067244d21bcc42b04664574321825b066a096433481fb06f149de5c78c5d075a3cac0748ac69f9f3f3c43c43a1883e0e8293ac7151bad49ce0a592718e3e145a937cab90466325e27a8c96a4db1b0414652699f0e3472933c6df0c21443e01a910ea4c7317460a47e58fca195a880c57701f21164880920a8f131e247da4691889e1a4292cc1491db6378c83d5229887a1d2c2af849d0a7535be20a84131add488609a8e41806e3902555c8dd09d22aac77f4e018dbe38023c4c78910c71f4c4314ecb9d96212a8e8c3cf23a23e4285dd0bb064d3e461e88f90a43b101c1fe8f78a3a320748e85217879e48b26d7c5a71b5d482e01d813d04e20302900c58b146147c613881baa183051c13890c100d9216e2718fe6863f12740ac878909d204ac42c885b0f96207418f81108a6719d47c5853322d105e622781788d3f00fc8f845d98d3e17628ecc2331eb546963a58a2886f342a43978378a34320441cc5193882210646234f81886e10d462c40e3a43a05f414c80e31f0145360b1818ea2970dcc2c181989d8b13bc215857d1d8944be215838f0e5e1e343b186a50d2e12542965087814644ba762c72f0a55399e29f84aa9b5f088c319888e8e531ca48434d938ae236ba2b9c5731b25396e13f831c9a83399c0c749739d8a396c57c41299a82050c0948b248c0b286c50b860512e5443659a821f1661419e8c98b1b025e2bfa828c6c3091e1aa42ec4fd383de3d727bdc02501a13be62ba914a9dd708c40f74e61844e3bac0f7c1f503de0aba6b6c16505ae46f26acc2311df1352627185149527419c54986669303) (ReplayFast.packedGroup 6 0x16e42e5840b043e2df4119915d23b2456c16782db0056009c59086af1dbe12143e6881d1f16126423384050109102e2f089168393050c21085e1016e10f431981c916a6102c1128b7d21ce453c11981a103d2166c7d282090c262c841678ecd10d1102e21080630b4218cc0a185e1087a01b40008d531fce208426f84e3110a2ec45908677089e05dc80f4339875a0c6e1f18e7082eb2b1c071801302ea2ebc0a18ea716a607247848bb4839300dc2108063070218cc111819f80da1e8c61190db09c623045d8417594ee29ec56380e30026122475a84250b3617042e485b50b8a2eb45da8b531aa208cc0ba831b16f905d611184230c6610f40a08e410f5639ac377865b17721c3429290fd0aa615f4590831f1761038e071817509ce13920bac0e302ea072404c8ac3159e2b2c208857122d220cc418880f0fde3d248918abd0002246c7918ad081c70eb40718e1701320eb40718f2b171d038e0e48e99039202640ba81c90026067c55e8acb01c62b042b8803f082208cc7d28ab909c604b483784711591038e5248a4d05ca102c568823323b2009c010825b010a020489a8339089e038a0cfce99087a0e041d68099082207dc0238acb0ae2067c568863308b220cc4188e5d101e47e455c84db1582426c8aa859b23a5136e38f852f0ca5067e0fb80470cde170c0e781a3033e17ec66a41c9958e072430f8b8e82eb15440ba84e70b8e3a642738099157a2b3c01f84db21f5171e00981750aa2026402383ad07c219bc56785e10b5f081450b44e19066203c7194175802615441bc8174850716fc47d417582ea02645684175887a0eb40ba85af050613840748223169d138620a8ac3157a377c408883509c1102e141822504422af2141c09915861a7c55e417583ee47740ba8b7915820f1c0744175875a16bc0fb80470342072c13e82331c2619342058407215e082474285c70b6e0a0c1128a4d0d5e02b40e0805902ea36f2141c1f7008e42bc742859b082a18cc21e8657013221bc5268ac30fde0a0c8f28d708b5f026470b4551958e07242a88b8e840b08146d885d7039d15462a885ae911f08cc7d2472984660c6a141c047034207dc709904f0396193432582830d5e120c7af431b809239c42448eb5084a16d42e286211aa2095c296831b0e52223605680d890b712142f1483b884e01242e083ab090a3a223fcc427070e1cec73884891d6a3d643f5c4050a591f7e2e7842721b11f760fb85c921351e5e7388eb50b920f8a390c41d23251c760fb8ff68027317400946f788263b5c41990528d9310542b8871f0d2740c422c4627878e0f345c844e7878e0f3c5cb41c983922d4a272c3ad235e2e3a1cac4e3164102966658394802702940098ac6819b0af40664013814a004c1d684e51676139c5c791af0c3f03a42d7cf231769139e582813b14ee29ec1d6804b0b5e2ebc2128e4909ce2ed42cd8633111e089411981a104122df416d8ed50902178e1f183a48b5f2ecc1d6859f176a279401a8c8d16fa108403185a1221e223411981a10412242c40d82cf16421f2c76445a18c660e043d185a11f8e113c5d845a18c66178421e83810f561e8c44287ef18463f1c33b8d5309c62ec4113804f164205dc044459f875a0462273c3e306951396052801309ce13922a8d05d01d113ae8d087a689cf41740748db71769139600980a51d4e2e3a1a5c04b084a0e9a016c4110ae200b479f40a58696029455d8ab7078e10442728833101e44b456444e5887a138622c84db8aee2b221a5c0a5002602641e380e9061f3c8c5a240a5875a0294187834b156e2b3c1e7810315920f8c07c88ee869702941a5801289af0f34564434b9d4e2b0a187c0a5157509be2128e97009618242cd85bd0ca63544823411987c6036a052c099082e004c1d68b3714c22be452e8387009602945a28ea71686046459f8425167a0f8c8e883a7074a2d04240844f1fe23b5208cc3cf006a105c031843d191a2cd411981a102ae046458a804f10b5029606d8db707c5004e1378013071e02940e4ca7b061d02960e480a500260e3c1d6810307be0f1c208838f156e2b242bb80f923d2379423b88eb159a2b54473857d09210a46397916a83932aec052c09900260f1c01f838f075a040c1ef8af91aee2cf447e880d0fde02945a190fb1f1612ec47740a5878e03a45a28411167a2be46f28b49014a4434119836911ca1cc485d8f6e814b0f1c0748b4508222cf457c8de5169219bc8bb842b014a3b14397917906d2449c8cb90ed0392187c8974013802609be5a98b3101322af20f6c59b17c906ae209912a830f13c487f40c79aa210942be85250f2212043a886ae8027450c0c380c703562be455d8b3f0292105c0098b3d079a11d42b48f09168647448b48b411066113c426850f09ba070e3218f6a835b2b343a38ab9089e05dc2a841ab80260eb4337810301322adc5658ac9027e15c41e680f9035606b41f188ee835b1704472858d11f106ae5658ab7159211d40818ac111aa235c13883e3073a06ac46840c7a286061c0638ab71576004c21383ad0cde040c56483cd01f206b439d846d159e0f8c2f088ed1b6217cc31f866a835b2adc55d8ac901f20f340818013075a0d2c56041aba16a0a3414282bb0c4e1a6414b85fa818f450c0c380130132105c2138387167a02942368b4323a2))) (q (q (ReplayFast.packedGroup 6 0x2a82508c4ef14213b46228824b049a3cc2762c633088219da611c38118453b06226909e8aa316cc2a84eaf8e5e465c67b4e33815a3b523aac3db0ea90d7e6ce824b06bd383e3218073081e008408d820e9beb209c00e88969b7b18cc7f68fca9b5b1aa42ea4dab86aa2e2a17ac63305e936a635486990925367e6f490dd1db136660d0862c9b2342947964d8b8322065416181049b0b14fc7964d778e2a1c7c5c54981807a26026b8c14d1c81244e10c89129aa73ac476085e10c6610f433b48f182be17aa474c8f111d133f60a48dae93f329044fc82c18ede0b024fcc76713f10b063b98a4484a71d9c3b689f2817b094c16080bc89d700e4275806c99f7020c043801d03c6393c8fb8f308cfb19f40f2830e88bb13fc22e4cf9a01a422267bc72f1f19335622f83bc9997165c3ae4c7389f60e248784c5ba276198a5f2d01b14292efe244910496c3190c32585d4969318cc2c8c41f0b212a1e0b3874494c316047684a5f99fa24e23e4c421233d165e21587c883c307842cb85f68807068420145eb8886127478885ea94bb449c345492d8d2a46da178c135028e316a121c24305e224b449182e9124924b617d82ef1259296e20891d6942f011c13f81d292e725cc6d585571b2125ce2ac85631b11255e73a8dad1b1615bc6d4480b855241b22a3c4ef0a8e33e44054939870e109482a4917810a0d0c04142d18df60b4247dc42b0e5e415a47cc44b2329119623280eb016909a61348267041123be0478a5091db016c22583be885310a46fa48eb84ce09ac0b1811c91cf1c4c54346ad8d3a1ab4132826b091e0362471c1f70b86073246cc73b0a512356134826b071240fa468c63d08564152460c26704ca223a44bc4270b820f6c1d3488f86ce0c72438c4270b82198a3efc04b0fbd1ca667b872914a2024c52e472994ce317452e80991491174e355869d04d209940218df30e52174c0e9472980861ca2434c3c7234d216e01d91f08d9b09a413386cc8fbf09a413285cf03a51ca60fb90ae8e2709a4133907c8ddf109c1ed8712864b1cec19246cb88563e5a364c3d31c1d1a4e11f84510c7a1a2230fc93905e624b2309c4f522b1171e06982bd01b11686210841d1ac5167e2158f850e6a19922adc73b131515462df8f728a5f07dc2e1898b039a18bc39a90b889cf139c1e983d9172d139e5c883d5177d136e02d844b0712136a272d0051701136e3658e0b2369117605582dd02450e560a2927086f308cc64a434b88460894377411580260454756812886730f6c0ba43179e5a14b2187c5950be90b3636286ae839336642ad8d9e835b1ba416641758b920d2a094c099158904560098ead173d004e62e8012820f15a422c401381c6004c1d68b3b1576298452e8107168604540248175035a2cc40948b45084e43648ae82db10b63f5a094c3cf0bc2105c21e82230b4e3f2c43788731cd61fbc42488391f1618440948458835b045408380e300260eb40d680e3075a004c0ba81150f2e2cfc0838b3b16860e04119914f23ba242c2cd81e9162a485c8fc886882eb04540718b3b020e2d0c1e785e11576004c1d6866f166a0ce459f814d02ea2d1421390d91b62255a0d6c7df168905d620b843d044a323438f8001241e39441d9411581c60eb459d8abb166e04545a2810700722d0c1e785e1082e3c8c59890fb1e9216ac40a880d0f3e1fbc3088f8b025312e459e410781c62aec59d841714ba29840098381075a041c0ba8b370fba20ec5988b45006e088c3948b3f04663e9458a812923f241ca0cfc569167905d68b780e9062e2d12083c0e315762cec20b8a5d14c2004c59a8107168a05d402484270b823ad41d58b3d167e11a4242848d0ad205347c38f150cc62cc43868e411bc6145a0bac0e3166a041c5a28abb1676105c00983ad166e45bc01c8175221a0de459f814d00da1eac3d38803102230741cb84690b3645748ec8665059e00ac010870d10e20c420bac0e3166a0c3c083c0e315762cec20b8013075a089408a8b37009205d42cd85c91f962cc443c80370f5a32349108b3f162a12240834175887a3ad459f8b3d0e3e0f342b48692822b45bc074410781563a6c0838aa081c7317400980e3022a05d41e68099159105d61e283ad158e05d40bbc9e5176505d60248175176a109c86b417582ea088c22e8b5282eb18cc7388baf02861084031838102ea17245a98037033d05d63198e71175e050c2108063009210f41c083a707522eb41fe83ff08d215b40ba8b7d0fba2d4c01b806d0f4641841ca8c2282eb10840318a7b0e3e40dc28b84df09c621545d88b210f5a05dc7208b53010e455c0fb823704762d8208ac0e3002605d40e48099075a29345248acf0bc20ce45658571082645a4419883910621f2c44287ef1aa63e2c005800d093206b4568842722ba476486c82cf0056136c55c84e30229136e17084db090a3f5a26dc2e120223f5a0d6c413087a0e04319838b23f219d476b84dd0359072604c81c888bb1724205c1f708b907260e48f0915a1072621e81c91596104c2b8838108b220c48fc8ab9111e2b0436482211d4e2af20e4c4891d6a10942cd85c10b6a171404c8a4d14922b245688d510aee18cc20a845910663974329870d0a5905d60718013075a19bc5638a7b14ee05d45d98339175e050c0e48bb50b3e109c5a990d91b62) (ReplayFast.packedGroup 6 0x3ab456c45d5965600bc58e842506ce2ca459183d9082e305c59785750dbe185c293852d0afe1c3439c8b2711ba20e443087770e962cb48668d570042069c2ea86088c2f10941ec841714b2295c27784f109e62c9c1b088dd162e20e42d3879f011e185c61d8ad8a04b409467b50158d72405226cc6df09aa02ec26c512d9bd24374304502585064092895d10f0cc5448e2d38246a04735442934d3d8902354469e4d1d8dae1b541dd4187830e408a61dc1e9128d136636f855f09b126de0178b86936b190c6ee910f1a3926ce21284f109e6392c1d18487080a10346a885e70b32009c1df49959aa2120461d8a14932726cc4ca8767132526ce3b7876b1365265e4db89970ee626d2887c4f1080a1542886c3d90ad245a27edcfef1fb528f61d685e11b6228f2885c1a504823d6a880c6c10511420605184e308f63cfc40688131b921f046f0908097eb190c6028bf49d3b1bfc74e498f85460a5410145438a86263a87fc3db090212fa871d20502c60094040503789be110481b50d789de42f2794c47b06fe143c425884f0f3a20443188f291da5142e1bf84130a15413662e904ca17348746ee4e07a0363d124dec0491c0e0ffc4de83a6a06b18b4334500d8c8610bc2074fd39ede2afa140c04b1daa0a027e1c46914cd193632682db09593c0e1eb8f4a992710347d18fc297eb190c21391290342173c025915282fb245c0be405f80be17c41df4a6b8ad2299e2098c9308b1298e219849d0aba14da530d03510e9294631e90a88a3f121c28f468b8d0e1a2c2ca85f693a300e409b84e320dd23de2138049065a3d643f948ef87ca1952460d2530d5d02be0578fd2898701942614403808e100a291c52321c50b1616286ec86870d0c78147438686477a35dc6bb217103c607888f68e5327cc41e86688ce31c7c7c243ed893a0fe41f683f1079a1574394885d0a6a19c446e900d075d1ca61e683ed106e2372355c439086e2fd2133c26711de29b2353c37314c1099e13388e68bb718cc222882e865f07dc0e6426794ee299c1338c5d14ce435c394426794a21ca432788ef14ce1aac353869d065e23042ed8d7b0e86099c1328a6314d616c44e84f199e3227e2477ca6721e623ba87dc5df249123be87d88ef14ed43ee6f98a48a1e708cc1344073808601ca878c05b0896487a873c44f0afe05bc75250d7805e2922864c05121a542ee01a8dc694a329440478a48a14b299c53b809b1491427e1e684589287209c00e83db0c4a100432383a5074e117c72547f38b961fca483cb6d157e052457e460f92b2241c307894297d3024c5f4509b994a42a2823ca97208d297631e8a5ca0fb113c02c4fdf800a23d2350c09b15a9124e35084928c1b3f7c8d6860c9edf3dbc04b8b689c5f41f45b64a979c5e2a5a83ec09b175d41ce0af8fbe990f110c6434c6b8132026c0478c6a865b109c1d5405980b2020a169c32d05a541b655d80971ede339a685c4271db11fae1fe87ea8acb34342b2855d1a1541860d186ae995f2df40a58139195d25ce5928acb026a2e0245acaeb012a2eba19bc3fd07fe15320f1c33703c622d24abc97312ad256e4ad876712b9414e0098b38a08f2ad45638093157532962008ca4a07f139c6b3903b89ce4582303c6d10da61e2a302c5c30c5d180e30386050c06183c4bc46078c0a28f4303897aa06304e45604c2580b208dc04049758e0625d25f8cc25012a2fc280fc2bd0209252e38f814b08f6252a0e0c1c1227907c620a81f0a0232a1c0c8819505863842802c49914813bb620984e30dc6155c7764fff8ad61c543e44eb78e2a3ada7fbc41d072d38d620c89808d6b1bac6f486b50cc5376e0108d5692e338d4343450b8f8a38943ce8e6b101a194c2858392915708d4455473d8e0625c439e4073895a100403949f38e0a1d6a26ac49d0abe13523f6c04b0342384c91a84010c963b541b086af0d8e074a116c7ed0459273e2288dda930304cc4c041bd880240ea0dbc89d0106015c2574007837a001c0db470b8e163c4a18fc43b063d26ee4e782e713e5140635486a30a0125964dd807d12c93f9e3548699091d3f7e8d68b9687731adc01883b901e212ba3f9c3871fde1fca7edc63d089a3daa73ac0491fae0e9a713c049112d29067838863222d27e61e4908893833b1c83a8fa4937b13fc27e8e4a86b30aec864435784ca0aec1574307865a389a147c359051e0d5a17bc30705ee26f24b9c5311cea25ca174c2e906060bec4e042c193f2290416089fa9c1f10bc7074bbf884a2efa65dc143027632ea7dfc419249527e63a389f884a71dbc12944eb883a13aa67bc42b19ed1b2620886c89f77107c93a40e38306038a7dac42124b1296e1e98a5a9f4f0e0492a4fa5883247d27c6c4151f953e1620a920e9ee7106491d40978136025a7b7c09b24793d7e20990528acb060c2b24d138ae2344a47cccef11f128462bf8a108ba702ac7ed432f9bfe174a168c32f05a135be2088d6e9eb313dc7dd45a1882e16827a4c3d322593c56324910a9de3113c8ce4ed388323b4a6c2c0ef1b0903ae0758fbe8cf3110433c4d7580ce3bc228fc51f1ae9307e2098c1e8cf7110433d4f11887a3f9a785c40d1fbd3b7e382840e954715b4238841909c62a8c83791fb10953b5e209856921e517ae0af84e90aba17aa550c4f50092122474d8e090312)) (q (ReplayFast.packedGroup 6 0xcd415c831506ed1afe35f84948e57026c60646b3868e3872346c7031c7502f605e8e148cc32e345c883cd171d197e7748ad4836b00540da438d82620e3230fcde30a290e3620c803d2101042e08582cf1932043c0a98ea284cb109c3f94089956202220e0c265071a070416d86ae8c1f33e446e42e78c3e0b9c17f892e8bff051c72045f389ea1b2a2c9c4ef070e121c240832a8a7b138c0998ed689cf15bc8f5431f8ac20c7a159c0d5248e0342135c26b0166329a011c5c30b9e0f9401142ada0ea3bfa0bfc4351b4105065e68aeb1b3a2db2011c17f008e071c0218023003a16ec2e1865f0cc20ab42c982b30282139c149829f1136180c3468e37081e14f41de44e78086071c023817f055a164c15981410b86197c33085ff0e55050639885810f0a0502159c1c70b260ab42f987850c061c4c27341418c1e1acc1598141028a04f45ff45f3855a05fc2c244e7838e010c00e85bb0b86139c12c88f50e9e021422885f28e571ad430144e78b76170c82d81e509ce38da2c9c2ad0aa605fc02380430b9e170c330870d0b3627f42c9874517922e5c5868bd1086a1caa2c9c9fd008600742e1859293fb0ab402380430b9e170c386859b13fa312c2a98421199a359c0a4847b212a3b4a4fec17f0b8636523a2cc55180630dc62b84df083211ec5028ed28e57137c210806302923ca22c9cacf0132023c5a1902915dd139e32f86610e5642b42734523811e2baa273c65f0cc2164c3958701194d133620c90791da510c62b489fc855b011c2e7817f0922170c15684e713fe10c42668523172517fe36a80230b76170c32f86610d1a103c37f84f7194d148e2e78475172113366608cc30ad22822218c17f008e10c45848471160d10c623b847b02fe2eea156c491055a10c42668d89198e11ec4ff44cd93fe11c4233c477199110c62488d631ac232fc23a89fe82ff173c2e1817f076f139c156d03b171d05fe2dd81c718160edc23386030b86197c01186610daa1af40bf87131aa2103c34684310e5e1cec023860f055a1334291854196fa051c58245238a462e2c0a38b12899b2e0c0a385fe855b071c60583b708ce180c36a85bb0d7a19842e187131aa2197c011840f0d1a0ab426645238ac62822266c1c718160edc23386030daa05fc02380430b76170c32f86610d7a1c4c6a885230e561332291c5f7101612dc56444cda0b63852233c4310b9e170c2338043172e2b3c05888f488cf173c2e1903e876f10c40e380430b861af439782c517f50ab61db9059095d05fe011865f0a461cec010801f02fe15043a2862c82ff1cec010865f0c5a146c21881c70086007c08f817f03162fea0bfc65f0a36384c091833d023e1484156817f01de119a156c51b0e4a197c3098123023e329c709833d055a05fa218c72f0b8637a460581c7099a1144227844b1b62180c21844cd8e5e170c6f48c0b038e008c2dd865f0cc21af420787131aa21b543018a848863170c2e780430066166c2668acf17ba18345cb84311fee204441a8bb31b422f42605c5c30b9e0f925fdc25f11e9164e00e8449077a118c7cb438d871a164a5fbc123005608425f5c23321c5296632186628c4b0f6c31247e7957a03a45ae443d887a3b0a0edc2c703b51ace65882b317ee052c60942b3856632ec3f38c2c856732c46054261856602e4359830904c1295e0778e6683e310dc0f847ff859219923ebc7d70ffd28ce3bf83c281133ebc0444a17884e173c33347e7827e05145fd432b9fe22faa15ac4271ce9075e19581d7056a1f9a4cbc63d0d09264e4c9899693e3443c4e744098a5a3294204912a89ab1354590489182de2242070c73101c11d0e2388b2283b7076c3a148ad8b4a0f5c63348459d6a382474b88ac8a3b1cec28e473989e61bfc29644d589aa026458a451da152324c84d44d58e721354592814d1636423428e473785b60c8a0c9c16f03251c9e39387371e0a173c2429061142d038613f80e089ab105c09d8af7108a026c58c89f1165600bc58e8eb51ce22efc2cd83c5164e10d45198b2f1b4220cc72e8a57048e1c5c26a4a579656089426ac4d5163528ce04d8b19005e2c745df8b271ce20f1475a859b0912105c2c18c170a522c6c3868225048e39ac41c88dd164527c604d8b1913e22cbc2c183730e5e44224f8cb2916460f643b286df13e2122486e83e5143527c65948b230aea0f64215841714b2295c8828b2711ba20cc41c880f10c227c43f58a331ce22c7401c8c6094673dd41f249f196522c8c36f876508561c3439a87770dd61d2c596863d143628b41f1851b0e55211628e8b23108a04ec57b902f163a00e452b8a59204a2cbc21585fd082e0f4c0588f55165a13848c84845882e296452b813b15ee2cac047809b00d62b6458c8f55005e2cb45918b1d1d6a39c45df859b078a2c9c7c68d7d11b904ee05b813b025e2c548338b210a3a423439cc08f15b117565168a2f0ee627ba26acb2109aa147604d8b1889ab2ca45908b2307b2105c1b385d509aa1374277851d0a322c9c46e8831106a20ac4228739165e41148a547398aba10d423483d90eca1b7c77c90dd13e203d4519876b2436064a26acb2b005e2c7459085d5084a2ca45918617165e43742ba86df09aa2c9c2bf8a2c8c2f160c85e44d596522c8420b8b2307b2237441a884508d21b7c26a8b1f011e) (q (ReplayFast.packedGroup 6 0x10ac88e439388e216941c94e33834219348a78e330061168e38d85a30ca50d462158350a0df104c2ab925ea03b138c9114c53875a385a619c2dd024130062408f048c8310442098c3289f3190427c4a178c86285a40ccc5313fa3002370d0d51449077e09684e303bd1b7637086dd103127362ba89cc8d7b10ac31e823522e23d6c82b88fb0d7a07840d386fe8ebf109c3978583232e181c80e86688dff08d445586ff12e11c2611a8d571156096c0f0835d06e6379c343844d0e121d7a832cf1515c141660c3852ca0ab028c09880c483e7160c0f94bf38e462fcc3574f0f9e1e18b2829c01d0c111e1e6d98786a08b2bbc73e8bd085c745748ec8233004e096c042808106ce449c0b182e2a07f1cec3218453030e285281dc4f50c2d07ce2e0824f04ce0dcc0f98f450f26406a4d7c23f135e3d5281cc3cd16d521ae2b18bc48a77058c88a44a9a1aa12a4278852487df21ac29d83eea06b053454a4d3d88a234f41f18e971b0617244ca83aaa05b1c346218aeca01b190c8548e749fb731745704d75846a19246ba4f279fb63c9a804c57116713fee0d08e749fef0e344c0856f16c60dac5bb4ff1846a22ac64c86869f5f43345794fa19a2a3a3a7cbc87b15d913e627c840e9ec70f1c5714f439ec62c7229dc1530e8e14ea2ccc4510c7a42ac2cc43518c7a3d0a1a6c34d16ee0d445b14d2185b23482338c2210ce13e2656c8fa915c13d8e7d48b789bab2bc40098bde8dff113437f8dd49b5710bc8b8434d869a36aa6eac44d215637542074f41828a04b458d4f0b80ce4022780c3d51e813be601c8ede866318cc1e784170866169c1988eb984463702703c39d1c0d1e2e2128f050b9e120480d866b0e4a1e2a74eccad208d1c9e393866a8c571b54368862a870f0ff41d341c1870e07024dac38713691ce61c3873886570e1c1954e0f870e3a726eec3871e010d0e1c3834281e30e1c0784dd1870e40321dcc3870771373e1c38e0e9b730e1c7d048d1870e2342201c387080515461c385508cff0e1c33f4c63870e318a6b3c3871d711bfe1c386fe9a230e1c82a4cb5870e3fc24f8c3871ba1273e1c38dce8d330e1c6ee460b870e36e2207c387081d00c61c38030841b0b54122820c8bcb344c6884599870e18f421589cf13e2443c34c85e50c16166259ccef91672411c6568d668ea71d4c65a4ef9967241b276fc4712482041a5f3cc6b181202545f34cf181362d8a59ccb391be633c26e0c4151b8133c66788edf166e35ec1e38051070210e40328b3f1df23bf457c803d1e7e20347ca8b451f522c54271813318aa028c8fc86311aea08d45a34ef9878e2cd47ca8b451dd23bbc5984cf199e22b6a774c71f134f08844d34edf99e22cca76bc4df14cd2cce56d809516653b0e2cd8eb783ee48322f5c3cd0bd523c627488f08fcb0f1c7b943f780320fdc3f281b89d5f11ec287470b8e16083a678cc5d19e13a8e26f85570a2533c66f98cf10c9e001459b4cf199e201147398b4499e33e5467841078826041a741c4710ad230b269ec3871d2e109422883a7074a16f428f8d3c9c0b3f5c7024e778492315c7ad4e758c8640d2733c4df0aae30b2348c3870d2126be36a89ae9c6f38dc6db497d89e212044be4e6589de40e2678c00519e135560a68d5493e30e1c31e8451085627c46594e3b8e3e105432c83e7247138de21385cf21b207dc3c34d67a0a62d1a65ac44d02e5277e16c8cb493971094296478b839e07340d186c70d5d1bc61c380ab009200c2108c643042107760ee861d1c6d0dbe1c390b8818f154c39786070c9e239c21585cf0b72172c2e08d510a4a1224240839d20363f5c854828d018e115c4e5836f1ace2e0a1b7ca1d05fe0bcc4f589df06de1c2437840c78c0e031c1b787510de31bc43c54dfb8f7e47223ebc13321010b4e1e98458857713d4872414f8576071489e410d821a053c3eb82d29bcb0e1c6158edf0ebd36c601a813b00d922560a988949b43192449c48498702137c73b44b988463f2a198c86f10e639ac3f7884910723e2c6c084b908b108b6198822c9b2b016c3a7844b044e43ec1e14d7d85b245441084c8199022d12542c29705762a123f9cfe91bf61fca6b3c55d16fd34fe8238abd005e2d7267cc08f15ad339604e8b36998300146604ccd999a2d9a330c661166533361e38b68998700e47c44cc1976a32ee04a8af099632df456fcb6301362b02463c6d10da61e32330c09315bd0e261e98d3e870f0e1c1c483df0cc11b9e37386ae8cc30e1c1c488c70ab73cac330452f8ab614ba61bc03b186d228611288a09807052c6014ca58c864192634c413221915f62be90d698cf0e3c81d473d883e3ada18cc3190e790bde18182f693fb0f4c4fe492f806a24ba2dbc5b71ec51e0e2e487828a87109c816446388c6150a02fc44900bd315e0108e7298ab106463445078892141a625c10123ed30ee01a926a983f137c60f40a5807a029261bc21f218130b620c906e955b184c55648a1806a2282609c03524b5302e20a91749807107c83f4bff883e3a0a5eec41b1ff52a8e2008f0a950b440c6724a3988563aba502c12d1545151e2be8546872b107c1ca402d87aa00b208ac183022913b630984ec93fb10446f2492f844a28e20efc41f03bd1fce20d91a88f0b0f4c912438b87020e2a3a2c6131cc90c560af8b148573) (ReplayFast.packedGroup 6 0xd462f98351159e399c1a8864f11ce078452884490d9639dc56146cb86a207847268ab508722b3c208803f1e02204441a88fb15aa11642ba8ac886a311240f0864f11ce18f41a886678bd2199c4cb435186a217ce8d988f486a30d447268c8907b23aca1a8d1b311ea46cc20b81e10be6112432788e70c7a294485586cb11a238840478ad915c22b8c1a8922115ea1e94419817e8d97294401b84170162023c7808ad915c2205c3d692208ccf2224333435186a2172c2dc8d510d95318e39d81868ccf18f4855842b081e318c141835083c3063c0f08b51157a25d455e85bf9c9a079a0f0c1e11cc616fc337809b011e050402d8aea8b7f3cec47a8e63011e16fc79d8e63082e0784224864f11ce37d45718db915da411c574866707b23d6a333c4270c7a42ac3338fc91ec62b627adc4270892193c473863d0f4a20cc0bf8af5216239da6dcc427082e36e45748ad90ad2411c7ad87c910aa1eb47b1d221126a2b827adc70d20ad37d601b841707aa3c04408883501322b6c6fa8aed02fe489c57a4df59bea3d4e2b48ae89beb0f5420b809915b60e3c2fe8ae907ca11c44e88ad9206612444ff45bf9e7623d479d8e6303c2023c5778df515c6459c2df4f3ba3660782793c09b16e115162a283c29cc7398c5654f19893214d2741c747212214e2731c1e12366398c47a4e77884e18f48558173115645c47e48c989cc707847318acd156a39dc561922f08723a0c01f84131e02204441a90490ea62b5273bc4490c7a42ac32788e7084e3c9a731c1e11cc62b0c9179047156a39dc741c7f7159d39de561803f0872104c7808811106a41249138ad49cc7398c8234e6787b22b22731c1e11bea2b3c21385570a6218f49138ad515921b7c35a8585145907867338e6303c2063c52ec09b16cd078631e864f11ce063c0f08ba714ba1a4e04c8b3883c31a4c2fe81e09ccf063c5624e63831e38ae70c8ac482fb05f40414dfb806e11d43da46ff88321bfa6f8d0ed1bb737c43c64d5f81262ce2535c3d31d051bfe76988511d5d133623d84cc8d130f5c3d940f382d603ca1bdc13909c611c453541b584e2051c0da418f8d120dec0c78e7709cd063e1d68689031e1a4c0f0c1e123b11a261bd90471abe1bfc3448ae68dff0dec37f90469abf0eb459c809d0dfe19826a1c04704fe03fc6af4cc39cc605fa65bc47b007a30b262fc4df0296299a384c6630e1a41ba1bdc37b0e11314e53d89cf94d2026c526497581362d2a4aad0af159d1c264ba818f075a1c222ecc14d1c82378c77a44738d2a1762235c47308d620123dac2710bfe30dc6fd87a685e304ec1788c5e8f6716ac20e8cc2847b026c561418f847a1bfc0c78e9d0479063e7ca818e8dab0e3456b418f9e12063a2a1ce411bc63a8a0c7c5430c7a08f4127826714ba063c2fe8f630b7f2ad40588ae28a8718f411e824f04ce29740c78ae689cf3dbc8368fd3013a2b1a1d9cafd01362ada11ec37b12e906d60da80c483bb087c715418f831e37fc03c90cd11e9063e7ca87b50b7e0eb40498b39011e193c473818f03ba422c8bf8a4d196d07762df808f03ba08e67848ac283bb063c3da85bf075a024c59c808f078e104455e803f03ba40cc566823915962b2423887b2847340cc5668abd007e437c564859b240d077655e803f158210441e3864f11ce2adc0ee8acb08f63cfc0a588131bc2139c56a887b1cce2b320eec3ad03b9063e3da85bf075a024c59c808f0c9e239c028843f0c7a1b54854836721162b2c2a1917f149a2af455c8227047a08e420984e31586314c157803f13022adc7278199031e154c0a9816b00fe0ecc56646d58daa1ed67ca89550b7d1ece78c906a8b7f3e542df87b180f2411a2dfc5bf126a273a1d9c7b10f661ed4407881d10ba0e5c1d985390b36177c3a38f330d0932de7c78d15194713fc65149cf80f225d67ca88f48dff376c739468996d2024459d45bf9f2a16fa30fc8b51a8516fe03c90470b7e187c7848c308c3f16fc3448b7d0c7a25d437f903316a62e3c5d78bb10b8221c46858421029a137c38684690c3e39024bac5bf0d122df431e86ff16a62e3c5d78b05043e109c5d689cf1f6a2ec237fc6d511bd16fe2df8ac68dab0eb44ba45bf871e16fc46f468980f2411c46f824f04ce0eb40ee83ad0d1116fe03c85fd196e02c22d9c4211e75077627a8cf71a2a10ac31e823521be3d6c5fb90570b7e16cc0d282df0dfe1b540ee8f53055d297622890ab1ea925d611a8ff1115632640b98a5d12ea3cca65bd05d171d1b3601b8035196d1a26215863d22e21b3411a86890b7e16cc1b7905711561bfc11a897592ea077412b510d8272301a1bdc63d06f542b6215828d0d8e1cd42964fd1885601d218ac42b1ce60084806415d82ba0c52344c405215a10ac31e8d670d120a0c7e8510982c64342872c55918a1435e2b587c8a15f07ac55e4fd9815600c27e4cfd9081d0d361a68b7c853f0a7c5d9434d869a3f24673429f96d207ac5a9411d804a0472149c293053e080c8574d3d884a012c69e50c1847e438a0bac3c502ea28ea85ecaff029a2c2285cc4d5026e25ca84dc225043a2d8a840c13709a941fe1b381a1046643e46978a7104163e6e0fa84071e61380e0ca81db03311c9e70192448dbb3c1424684851f0e109c2e787268c233e6c6db8e488b1f18442c786dca0eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc208842b245e13840bf46d185ce1d94127826700462af2173c2f70eca093c13380230da61b943688b5317622b9c0c786cb16fa1d94127826700461d9c3a587210eda1d8479b833b0eb620f414a8fbd0d2e0a1c590813505cd1db61278267031e1b2c3b3874b16fa087c3b68b2109ea345474d85d314f62eb46d9855f133626b23b6c21f026a247a390cb0516fa087c20e818f04e2051c7c98b2109ea1c848568f37067620f4173472189ea1dba368c6d317621d94127826700460bdc369818f0d962df43908767043e10ac368876c8edf42b4495476d8e9626c23b3c18f176d1cfe13885ff1b86001a390c18f0eca093c133802305ee10ac36886d31a6634b45ad874b1a521b7c5218de922e11b965c786d38da6351c2fe8c7501611b4e0c78765049e099c01182f71a8e10ac3688e210072105c369864119111b4e0c78b5b07aa2d7c3a583e5143d1b464f9875b107a316a365c7650e7642a41b3919913e63d84160468d8e321614517883d14610bee4d8825f05f627ea320c3d519862cca17bc68d158e1a345d88baf0d1a2e3c3b2824f04ce008c0c78b53176e0bdc3a5864116f91a363468ac315961d94127826700462af401f818f1f020d665428ac885f70bec1ac89d48d1b1d9412782670046063c0478add15e62b8c5768aeb0e960bdc0e3818f0c83422c86285cd936201ac4ae45bb9946329217bc21f1c3506fe2c285d481b7109c88d40239bfe008a05ec2f7017a1dd43b88a42817b0bdc4fd876d13ed008e47a80db037e02f4011873b0342190c70a822f0462413c31685bb1f41008e06d81bf017a1cec0d086431c2a08c482790df0c5a008c3658cdd1a2a07bc2ddca7b07bb29340478a54837f170c0fb88991af23a1c67a40bd87ba036c05e81bf008e16ec1b3868c8b77468c44d818f0b7502f61ee80db0b9a0d9c37280bd039917360df80db031e097c3f885bb907a0b121eec0db004617340d091291c2a08c4381873f06ce3364505914487971cec2e78f0509023ad4799859f1c920a6c4df910114310d764f5876f14350b164ab858505ed036e4c580da84b3168439086411861036e06d842b2235036e6ff80da829f256c4ac40db831e053c43286650b36173c4f480db05de369c6d18c9f18a235ac2f080510b4200e41e58f1681b7053c12c8665031e1734162833b0cca173c1ee80db1436287c3b38a1c84b337fc47a8573031e096c86282c1037f0bbc5dc414f9bfe449c33285cf029e0f9468e414f8cca16ec893814f1522063c12c8df906ba06fa12cc8f50cca16ec2e79127031e053c1b6835d0efe0f941df905b04b1071e5be900315c1053e0a786d10da6071a376c7610eb60a5434b86ec829f23d433285cd0b76449c548818f04be07d472b814f037e0a945c582c11c5a096a5c5cb8b05d20cf412d4a919bfe23d43328dff06ce2a440e2832695230d9c5fd41c785822a420dfc1bf03ea36d40f781c701e228ca67ace85039a011c71e46678a06199a664c4191d5d31ee03490b898d7433c85e4393883e0e4a2d1c41f0b45183e1e6860e98ab0f4c77c4c41885640325f4c41f1aa90b4e20882d2950b0f4c76f47d7857e2a1228ec03d0fad0c96192851c936b019c4da45739bd215ca4eec41d13b92f9e21090348fbf107c80e46dd8fbe1b72599c4111e0129462158f788e17103438549cb89ea272a51ec4f71f710c663608318945b106479441c18d8a0702507c6071881164e3378a3c84a310942c941d784a2075a456c41b115926d61bf8c548e271c4c4da49b387b626ca4e8c415231d176e03285da8fdb10844e8426984d21fb2506cf2b1719282e6ee818093db058c27349e99c562e7a101c29b0556080a346d1290d1a19724baca0b13d21dbe3b78a1e8c1b2ce467a40cb869e032a06dc3c501b61832129ca1f12ea094c4f64975941e28343b38a0a8af7222c16282e88ae7222c24b81cc839307242bd89750ae6340a492ca2d124a28ba2f2c03d00722ada0e4c5e5039234224bac5670ab234022bdc57b1a26158c68749379ac615646b24933a16e1e3240bc6a117711dae5188a2f0ed627ba0c7c18f1bfe205a121c24316f924a600f91c6924b1d9c518492392ea2df240bc817031e3d4447a446588ca00c2469c8d3126624da173c2e7124624a4176892493c70d1c6f249dd8072391a4edc02b18f5271602380ab1dc23a3a4dfc6d722d926ee0558f5702450bfe17f89bb13c50bfe4df82ff05e6276a4dfc9bf05da27124e3cbe718d602745f449979e4e2b3a47dc8fb16f925d64ba8c4702962ff24bac14d028e332247dcd8f221a311a468cc4721ca3122320c4170c81017e1f2805f1c9d0bde5188a2d0ede27ba177ce5515a90ba617480cb81960bdc4e382ef13b9182e0fa877f0c15205e866818e8d9717340e28e3d04bd0ba61a482e901951af672690468bcb364c2f246678ae245ca022c0451ce518f67fe850c8be3052c37f45bf8cc202745994599828a052c57c45659a1a155c2b24351829632da0c7cf95031d08062b8921083c3104c751418f840207840c78b9e84030d4447a87f704010d4610082491cd908062f98449046a379c2f8820083c3063c0f08b5103c22af40f085bf12e907860f0864f11ce063c1a88ac50c7a166470c463d831e0d445628a5d06a2078432788e70d790d460f0864f11ce0d44224863d0ccd) (ReplayFast.packedGroup 6 0x373416240db86ce097c0ad818f0d96109c3b287290ed2036a0adcf950197056c5d8815b159a02640658b4102b707247e8815b0196139a0aec44b0d31056e0ad815d01961d940c785670ece095e3a5858b04ad072606587650b1205742b3815b031e072413182950e960a9406581c909cd0a562b3818f1b2e352c67684df031e3fe4668813f0da21bfa131c5670eca34dc6b483550e9616ea0e4c0cb0eca16240ae856702b6063c0e482578eca16ec5188349107a43142ea87ff04ad07263a58bb682bb032c0ad8765031e341c3a581c904c610ac0ae42638abe33fa0e4c18f1a0e1d2c3b281c90b12098c2dd8a310dca0d32131cf95031e341c13180131d5a1832131ca97181d06164f9875b0e0e103a0adcf9502b6032c0c7809d086a158c59c81850e56026c60a81bf05a630420c2c24f138d056e065815b04c60a546bd8765031e30a4604874b03090a561618c5d0196056c16182950593004c7568ac48587098c215856301961d940c7872904b21d2c90041858b16158c3b28184852b063c569426382b6158c0658765031e162413182c305ce0a541648b74852b063c14a8cea85cf158c3b282e705923e5456942e78ac61d9459c92630e96180c51842c38ac61d941618b9b05931d2c0c2ca310b761d841a3818512c50b0e3b28cf3181a1d2c152c42f0e5228c2131c5630eca09643a587f084b32d1c0498af282b7032c0ad826304b10a5621a8563167206fc1698ce884c7063c1068099086a158c59c81bf05a62cf20dfc44b00b61d2c21a8563037d096606581d981322cda0dfc831038a19ec41582270bbe325484e83c282b7056c06581bf0e9610ac2b1876502bb063c394920082b7158c0658765031e162412c874b146216ec3b08f370eb620f486282a505460ca41a389e10d4a1a8c51789b912c6098c176815d192a2ce425885fb06a6056c0ac8a251456396436781d90ff505762b1874b14620d1c4b1870702420574143c09915b50966065818f041b02645a341bf831e026463740cb81962ec40df80cb05ce063c12c807118da083461a881918b109660df80cb041a0c54566420d81960b9c04d82e316dd06fe0658bb1019606fc7ca8acc837f026c17380cb0ede10dc1718d4f1a7631546a640cb819608343b78319049e06fc3a582e70eca063c038920518da4974059834112ba09645be834f13f60ae419a837713aa0b0c2a088ff01722ff212cc61320ea25bc24a86c30b3d032e12c820d08560c640df8765031e0a1c8c08b7d1ff6032c10682e70ede1d2c0df8b7d062a31142af8a3106020b22143c20d08561dbc18c81bf0e961d940c7828716fa08642bd40cb8ec23cdc19d875b107a0a540654287a302083212cc1bf171d08361068f9504b1083618c81bf050e2df41a7820d0ede1d2c1738765031e0bdc03888d10b0a16ea17bc74b05ee3e5462342f796fa156484b88a9109a2a5447d8ff9195d0a1e10681bf0ede0b9c7ca876511a21d2c17b420d8ede0c640df82e7072e08345be82191c362eba065c697050e032a106c74b0eca063c321820d0ec217321cbc76f063206fc3a58d63126e0e5c5be909717ce21344544397837e2a9c32788e7072e138409b8cda872f1dbc3a582e70eca063c321820d0ec2257217bc18f0c8608343b082f6871333842748cde863306fc17382e316d10bf69198fbe85d745fc47c41bf85ce1d940c781bf05d61d8419d883d218a05b464a866d07be3cac50d8a1d0ee627aa175c865037e10443b7874b05ce0b242b1844100b6112c0428227038a11641e2889d077a118c34c41c58896016c2b184410e9620e4418867b110a20ac2ef8dbb07860fe478c41bf837e026c7ca8ac2837f1dbc1738765031e07143468411007e06fc215876d05d61d844f9883d218a05b43318c950b36333438142eb885600fc20881a90ac61d2c3b28a3123022d8c180838902fe20cc41c880f10c20e5c2cd86430cc61c3428d877912ba0bf417589d513ce42b46368318860322744ae818b13f60c044d84389878e0e22381d12102fd0b2679583df143d06fe0e2868d007e10441738765031e06fc3818761218a05b464a8ccd02fe20cc77b826a837f158c1738765031e1c0c19d883d218a09ac12e82c9037d1c0e48f876e8d1b0b9c1718b648c0743143a741c5838a180c7ca8abc8c0707141738dff05c62afa135c761107a43140b6913f010d0716173889b038a09ac1718b4a8af71ca44d8426b85ce1db4534826a87c331b458c426b885644a486f8ffb22361c0c1359204838b1a34173876f1136071417189571a3507163b68b630ede0b9c3b2818f123e1d8479b833b0eb620f486282a302da1a5c351898b0cca0ba464a85f50af62dc40e283e10c05247e2b1874b0eca0bda346c18f0ede1d2c3b2891f1136063c3b282e70ede1d2c2b182e31a721a345b149578882315468c491f88561ca42e6489b8ede1d2c3b2818f0d061732432c76f0ac61d2c3b2818f0b0a1fc62dd8a31069220f433685d48edf1dbc3b3477582923b6c6f18cc88edf1dbc0c78f950ee3026c569476f831e2dd43b6c2e305cd1da63f882c48e431ff416846e58ec2431487b46d384e224aa368c59b1b550b9e7ca82e686271dc43b483128b7728c419d89ee85cf0b9c47a44e18c8616ec54942e79f2a0b9a17bc58514610b9e1738ac705ce0bdc3688ac3159a)) (q (ReplayFast.packedGroup 6 0x2b2410b855d04ae2b141c083cd093a237441988311cba1fbc4158f77009e002c17d83f909be13a432c8acb15721c342128583223d095e2ae809b086a22743a7805b02c6089c55c806709d2095c1ed889f11da3d3407e85df10be22147624257813607fc4aa899711720f640f88f4701f906de06d8415052a012c0db85c9013623d456482570aba2b141c083cd093a237441887ef10563ddc027800b05f6137c56585830dc2182217dc43503e20fbc07e42f58ba63e82152c55d0aae2eea0dbc0db082a0a5415283e3013623d45628997159228ec8e8849d01fa280c2288fcd036d0a9606d8415052a10d404d88f5132e227456483d902a6058c2ae88dd157220e441884e9110a20ac29b84991b2a3a8407e41e19ebe320c0f040dd8b060dac0679015182d036e5da8df301b60a9406e804b05f60a5206ecac7052a036c17682a5062a03745be8bb90b060c240d08a7714f621145828147043600d485387a70f7e1eac7358423084a012c02d8ea100622edc050863305ea09bc3868469223e031459082f324ad03765dc8a7b14ee037218ac2a5052a0c541948b7d11ea2b1c5d7814d09be018c10d82f7067600245d6855507ce484c19a433b958e323419acea1176d0ca65638a7b14ee2ebc10e88f500b62eb47da8b050633012c7194315852a036c152804b05f72e7c1f18177175a127417d8a02861f0f141d84309811a2b9a180c0610c2d0a966f980db053e07fc152896a85f712bc0d080f0819f160c39980ce85f31a6c6d6412182ca0b5c09042f78846107c62342ed9be6139a173c5a717f1090e18e82428573137c20f85550e3e14320f2c2e11375036e6f980da827b04f434040db81b6079447a825787b6195412b88ec83cb036c1ed8295054a139c47a90a5102e314c3a7889d0caa23b444f822703ca09140b181692272177c2558e7f0dd21a9479c87630b0606243c683890e1a0b9c6228c4f180e311c220863300ce107c15c8ece85cf2d4c5db8b21175e00dc31981371b8d036e14a84e701b6172447a881700962b1c5cf8bad093a0b9c5d78eb50c120b2c58290d516fa051c4a642e7958e08742118063175a137c7da855505ce2c144258be910010b16386911e81b7139c14a881718a6429447a82a5158e2e7c5a98037058a012406d8baf084a3ad424485830b6a171481140db8846018c5d684df0aaa0b9c3d1884b214e2fa409b8b7d164202ac7a781631ba6101462580da85cf2eb42aa84df093a10ec4158c230a6a472c5db42c5975a2e7c24e843b158e108c5a98c53214a0a945828fb5175e0b9c1658b7d04e20bb42ff82c50f450bb624390d5051a2612165c58306d61ccc28481990f2a0b2c08242e78b06109401b859b0b6a17146a8861716fa0a3413882c1186e17fc4c3800f14261e8a162c583084a2b1c21180630c1240f40108b2109d23e4c6118ae710ee2eda161c0f917590b060a387b48573231445784d311990a9610b821d18350a565b78bb1012a0a545d88df304190a8e23885691e92052c84a4295972a001457640ed884a03b430b836b0f2626ca135c3db0bd211246c8862484af012c0d083b8841b026c56641d1955e28520c6c7df096614520a7c0c51f8a145206ec7331d2e012c212836b0c2e305c2c184f309e235443ca8ed5034642dc6f681d0817f11240308d668177109c513916a8173056c3b2818f017602e441e80dd029e37cc07e874b058a1cec81787350a420ecc4ae8f05144602fc14689d4829f056c0c78765017220f405d856314621d2c6f980fc821b26cc377844b17c903763b280dd0b1602ec05c80dd021a1d2c3b2815b1be6063c41e899711ea053c39d8cb106020f8c4f28a1e829f1d942c280dc821b056c6f9820c81bb056c6f9818f0ac60a543a580bb01f902e60ad84270172170452c40b98176158c0c782570e960a5405c815b1ab60b1205cc18f052a1d942c5818f052a053c0ad876503060a8c28182e704d60cec0c5818d1486291447f895d12ce037405c89d50572279c17c86f919e20432151c18f058a0a52135c8f5132e1d940c782c10ec2431413582a30e9e3cd412f85930bc227d43b98a3e84bf297456242578ac602ec0ad8765031e08346ad8585054908360c780fc808b0114273414fa3020b1207ec77116e9036e02c8f308177158c0ad8765031e02ec06d82570b1628c43a5820c81b702ec2b18765031e036c3a5858b0529036e12f80bb82b63c24161874b02b637cc0c180db0ac6193c473838f0eca063c14a814f107a431c52182ed0a060f2c290895d14460bdc0c5818d2196259c47f89d501fa02ec26587c70fd211f217bc95d0eca431c52189b105f601ac5bf86df185d0bb6161874b031e1d942b185850529053e0ad84270eca063c394818302b6291416282e714860b041b6818b031a259c0a788ff01ba02e44ea866504c3173c89e40b98612098405c84cb0dbe288c2448cbc85cf056c2138765031e43746f486b50de61bac896913f07460a6414b869b003a0f8c255830f07850a563b28a31067620f414a42a58eca0a9419d884312490a963b282a4858b1d942c242c382b6063c6f982e304c50a963b582958dda1752131cad3011e2bca12bc9f3107a21c206dc5630eca063c06d825701b6097e0ad818f041b37cc0e4c20d15a5036e0ad8367031e1b2c21387650e52036c2e0917f0cca) (ReplayFast.packedGroup 6 0x392c31440af82ce13ec54e8e8d186602cc76a84fb024202bc54e46039e2a071a0dbc3db0eaa06da069cedd01a5174e2e986031f2a2e62301c5d30c0618cc3068437082601bc77e802100ea2c042008133041e0b3c766884b0c11183658e8f431dde2d3c7ca807500de2e641ff801f00821c7c338822102462c0443a82cf029609c466283108c1314f45c843978aae22740a98f0714821f3c24c8837072e1952301c5d31df62e6a166ce951d7a02cc4948f5d05ba0b322f3cd21081a35f22e9c5d3158515162f485450d0d174e2e985e716f22d3c6a380370c062e6c6468b9901320b8c59b4603995a351a2f3c5d304ce02640478b37169e2b8c2f385fb85c62e622f3ccad173600dc1b38a6f0826088c2f38edb00da2c0409b8b1d02c644248a68c2505ae393a2f3c43708261e944198b910ad2041c2598ead1419174e2e98ac30132023c59b8def15c517767ec8d5900ba27122eac1f70c0a1aec47145d384ce3a6456181a121f2023c59b8a6f15c60d9c1198d2f14e23e6c70945cd8e9619e22ddc643216116b620c842f0c8636ac334859b0e1a42541cc459f8e3e164e20c85b11fd2162c40a83f9236116463b2800a8b17106483c8fe88b130f24771457d844647e41dc457b884a15f22b3c4252075131626280c48ab3155c76b454b8e32435a2a4c4890a510f9e38f856907cd01860308e088a8310e403f901708b11436098815f0146424c4318fb2852b10d414a4507843208745c344d38aba0bfa266c271028e0302170c2e120c63d92265c71f14c21642263c3d908f910c61e9847108610fbe1f78fa4898311246b343e7882a38ec1f383f91d26116217dc3a521aa0bea259c433213d12c620a8433078e3f94877449598323a7a233c41b13223b4a1ebc1490e2a3b6c60987a907f2319219fc3d708ce36220c5c4f51d220b6419f8c05155a192c0c58aa289271694319850a88fb15a423a84e30266299a232c7ad0bb511761de8e0b08c9110e2f386e687df133c06143d787ae11d423d8d6087af331c2388cbe831b1c7c1c084e31e161e7440d884b03190f2e2c08167150e0f2c07581950f02152a1e5c4ef02ce2a1c88f80eb0a910d561ec856906a90e4e01e8a848677155c26f83c7196d02ee05d8e0714110c062138469073a1c22165c037042a01b2156c3cd07da0e0437b429588721b62067ce4b10d9002e067800b16e507f64068fe8819f033c6f982950016033c5b481fd1af62db20fecb6503131e145b540dd87ae0e4a067c0cf09cd03465b283d316d5033e0058abf01a20cec005826716ee062406e800516ca1ccc1b585830f22033c60b842501da185c2ee84f306023aaa06ec0cf182e1ae4399836b0b061e44463818101ba0b2c0ca85091ada11747de86e90906412c796877f03fa38a20c4c06301a20fbc20a8295086a0cec0058267088623d444e8b6d054a2dac0a9816309be2c6409b818907660ab483d4189913a01241e589cf12a222dc533818903e211a406a80fd04f63b421e5c89d078a19544a886b71b0a3aea068c00b157e0a541f7833b00162ddc22183cb00c62ddc1b5843504ce23d44e7825f16da0a945b583812072137c0f880fd049611441268ed101a2241c1d9847514cd034626f80491c9e312c13d914d01a2054c58c80a114c6218c84c44439fbe2d921f7c00b16d10f2e60b848905950ee63d190a687630ff420286168677002c5bb82951fbe139c5b4833b16ca2afc47a81910b062d8c84d8b19026a2dac2ae89148323160c5508163240a06440ca83711c210e8e01a85ac86770cec55f4389898e40da19dc33b16d210545b1909b16ca23d45b684df0e3e155c0a68be910a6212c42a8e6b0fde1eb45b58f8500da2dd4000889f16ce40e47bb433b96d20cec55f435588ea317a19dc43516c623d45b6899709be155c5f4833b10960f141e7882b1e9a097a1a3c03d0262028c48d8c910dc50cee38f814d03c1002e0058d7b067506062c1873306d606542848791068e06021a6cdf705cf2b5c52d8ae881b72c5c8f08b5e8017002c06d8b9901b63302084c41908e227e41e48f1a81b7002c1c48b9306aa0d341c4800b19ca0a541a68389001635bc06d84d1173a2d3c10b82e702110e5e1e28f5e85cf01c458e806714da29bc26f8557086a48fc5cd863305ce2e34225805b0e9e227448b86790482054c0b487471cde39fc3748b911e721e340c4870d0cb2410443788cd115e20ac260911685cf0e0431381f0821307fc0848b4f05ce2e5a1c4c355071200141a68295086a025463c8ca10aba0f4c8ed82d287130d3414a8785000a0254574434d80160d345c74377803a01ba1a6c0050c3e0d341aaceef01b50d4e60188511e7d0d360028ae701b6002c1a9834d16fa002c1aa8fa916a60a5426f806508862f7422184df176e2eb459086490bd21124238855502be1a147418fe886ab2d4c10b83df1e5626821a6c29516a60d345d64353853e07fc084911312ed0d3e0a584cc869b11c47f488510571036e00580db047a036c14a8005013602545f8878517dd0cee06d800b01363f7c56140db80163f7c5c7400b9be6036c005833581362b42194c69509250c5657785a715b9002e6f9800a8613160c16242fb879a3f52005c00b09cd095e1e28e71160e0f64586400b8016205a0dbc9430a0d002e06d8415052a06dc04d88f5157a))) (q (q (ReplayFast.packedGroup 6 0x112c3068378815f174c7568df3015e099c13b904706ce098c0db82650826034c0478af11e2a2b6409b8faf046a355c56e83150336095401b822303d2371403640d3a08e2ad421c81b7159e2b245268f151aae22ac55c802b004206940d382db05aa131c0698ab684ef099413181c7036e09dc0a6808f15e22bbc574822507b20f9a13bcab5159e2b2421c83d9020e20cc72e90cd15a22af4567871f0442448a132c18f04c502be6f980ae82cb2b6456b853d15d105862cc8b35027e2bfa057c50304ce05841728165208e0f74047836714a6293c13b80af15de0ca41978af115ba18cc11182f515b240cc2218ad718260bba057cae9088e10dc6348833109a39741328af10c663ae456e80af15b2131c1c48ad684cb15a4223841304ca2b6427184c706aa2b5a132ca9d0166099213bc16504ce023c5278a5302c2411c1b382e50a0609e456c827706522bc417a832f15b90bd631981370132104c01b82231b8e01b438a871b0e1e1e8c17a91f884ef0594133808f04f22b641ee8161086e2bbc13b8af1070a0e2620981370c660e1c18c8adc870f00dc1118fcf1d7109de0478aef04f22b64576855702c210dc2818277070b2b5c2638ae884ef109c5778aed07ba19bc13b8ae905de367c34185851c0109e604781610a0609e41948af1070a088c7538adc870b023c576838515ae3ed45744385a08e0f747cc4279a08e05840478aef04f22bc41c28add06ce0b640d0890b14e20c746ac8122870b18cc75c8e6b10720df66348ae884f3058433782b8833f15c40cf40cf819e1aba132c42704ca3a22091c2d9180a3a4413c8407081a19f489c812305a300941e142b985b2190c6529115041e101423180271f610a3e2ab8e7a84e71cc4499832682cb099c0b082e5086e140c5258a47156a059456482b915720a3c55b8133014611d429e88531096213c6f088851b921efc41b8f071d9231a403e8acf06520cbc5688abd23f2361c01d82d1070a0e0c37d80c50ffa09cc402428f84ce05941be8ad102c2411c02482b91572138c564844706ce2ad40498065149a0b9418c8abd051e2b3c1ed825b046208bc89b8e4f02d6347c157853f04f63dec1de428f8c6615a45238a4b082631a41ec85a7106607c472e83850706168c7dd865315aa1c3c2c08805051e22f21bec16105722ae42718ac90ad22934209850306522b3c6348833109a0d56213860b088e190c47b826508d218f215cd047224a05820b2c26702ca2ae455a8acd02c22b2415c8355156e04cc05184751dd90d560b090470a060ca4568863307b62b245668557156a0194526866f08260d5456a85850d061c543a58609146e0e4451a88cb07110d5602483db208e0d9c6a28bfb22fe08c4117877f226e44e41e083bd0c3a0e1a15ccab502be137c2ab8065149a291c52582e5086e2b3c63483d9106620c423e8e5d0f9620ac55b853906fa424c3a6849b15aa09dc568863303e2168c1c28017100a1c8408b4277884e1b7447290b10b962d820b2c50304ce058415c9047065e059413b42f5870a0e0c2f4427786ce0b648dc831d22fe09da15cc161159a2b3c15c8ab71592411c1b38c6908ea20cc426906f0e1a46e215cd04702cb29347cc416182c2411c0e381650572023c56c8ad7006a323457882f515d214f478490451bc220dc63442f5811e071c56b8035191a2bc421b82f4857305940e382b915a2109c784861e82cb071c0b0843702ca023c56b8035191a0d54578462b9e122bba1aac08f05ea18ac57642f5811e2b5c0e38f0915de0d545744165838e05842098ab702960bd4568871f159215a423a81650a2d0bd617a8acd0c57111c25ac4fb03850bd60b08ab7038e2b242ab843708ea317c1ec81e59e122b3a0b0d04703ca071c38f81610572018c0478225191a2b647c2800923dd0ae655c8ac90ad21f7c0b2c8531bc239ac41b867118d22af47538ace82c340cc0b08063011e05343158aec82c340cc1ee8acd15920bd441988591ebe31a41e28acf137a054c0b0816506fa271425a8abd05723a0433842f581562b248198acd00920bd2315c8b7183d0bd64268e5d057219c42348abd1f563b8417a41e583ca0ad40e384370826140c2138e270c3e023c63d8ad915d22bbc271856907b231a4533883308d21e9478286279c822b7230fc41315922b3c55c856918d2138c09c8833109a144c386911a8603111c65a41e5a066079415acaf1011e2b420f2c1c707ba02ac02484271c4e098424684851f0e0c041d382b50b720792180c469086e0f14180808f029a1564576430195922b345678c691066213418042618092342c2e3826101b1175e722837c8737112c02d865507860f6c82d85d70cfa1aa4280840f016a0e6c018461389320df2306d15d0236070a305c4851eb1110e0b384428633068487c914f06323414012860a8c13155c46186f6851f2024147432987b6109c37788971c4e1704194801d1e66335474445e98f4222fc403828e8b6f393c4e1454f8466179a08cce370231153611991d9004e02021bec4350aae445a197c783080216dc2e481f707b618ac2a783fd0fba0cbc1f9837d077a1b1c3ec44438b02111c1ed84fb210a1d5c2a684a7094a36cc3a88e4b0c5e110c31441b78bd211241ed8d1d036d034e72780d28bd311341ed86250bd2347425384a512861a1444487591b66) (ReplayFast.packedGroup 6 0x171c0e0452789de359a280c42b089613bc252840f0c7e19f464a853f13e10a5e1f2829689fb112c02d8551094a3c7432a44c7a2fa065214bc8f911da195414c82971ed10c961b391790e7645fc19383251c6112de1b3857f204d12d62c1837300b6243447c918b0dd23ce2255c583204a0dcc3c9449b86ce2ab224bc80b211d11f62d38633082a37041fb8c3d10dd110e20a8eb5088616d42e28e6b1aa220e49018e0888873ad42da85c51aa207b2209c8ed1bd612fa069ccef08961a6463180d2881b109439d9058873f016c24080b5095600c41cf865481771cbc2c180ba83eb012c0fa878a84df3974113826f04d31204134439b888e0f6c68e839a85a312941688a3c87cf3a147758e1287831094223825122090e6e1ed8425088e094465a83a5097e007c51e8e4a872f059c8de43858e66452c2848c7d23310bfe38682dc83db10942448eb503da14b2076c58301d9033e4d984250a56149c3918481019d048e091831c85bb0dcc2c187910f2a3cdc85a82fe820f2a84083429b954241d416e848709020a2c14d8fd724d10a4679b86830e620c8a063c5530e5e031c7a2860720360a42089c5830e5e1522083c643084e1224130802b1e2618b43f58738801b00345b28df3001a0e1447a84e7246e00341c28b6f086a0e6c5b388f508a22afc1cb8b19026e138c7a38249004e021c7b88153059e044c3e78837020d0e6e00685f307090e5e47a845119a6139a1c2c00d16ca37cc0068b75086e104c55f806311ea0e6c5b983851632138c2738397121a2d9c1c58833020f2dac81c8106872f2afc47a838516322dbc5ba8b7300c60e5c2ab84e30c66016c22583b98cf21d2c005438591ea2dd42738163113a2d9c1c2886716dd0e161c28abe873700345b288f516ea099c273839b060e2c641dc83b3205200742278427086e29a413381c31fde0e9c1e2847d16d50ee6814801d228e05bc0bc844f14d2312c558439b801a2d9447a8abf16ea10dc5b783b916320e6c1e0438580c60e121e0c063072d0e6e2ab84e70a061d3c44e815302d20f041d9900507350f0671381188773139c55f806302c622741cbcb67070b0ab45b54307889e12d211dc435072d08460a281391629069e0e1811b08c63ec41084119913a1d3c225805b0386090428084631fc502be35b84ab09fa047a006c5d3015e003462e800d195a0c1c00681190026072208cc307001a099c1c28265034e08ec08c8bdf077239f45ea43b9965a2a2c1dc907f16bd0ee609b80370446429c3d48de10e7a08cc6a28be2823339f41b3850302322f0a11dc00d04ce08ec73e838123120ebc5938a8317a60ee483f8b58877300dc09b857c875f018c156855707022f0459191f903e204dc3d1884b14761cf45e28fad16aa00dc11190a68477003473e8367001a140c11d8bbd0233046411989470a9a3c248858d45092e423c7e683e30b0a12da11dc063055a155c2818233239a3c246a2876114760f8c5e2858512d1069e1c0841315a62ae40d38ad123f220c456485690965069e55c8a4d06ce109c1aa8acd228e05bc0bc907d047644dc0d385c10f0d0d560338354870b0c1c0068385075e140c63d8063070200341198def228e46241e08b89169a00dc1f38b872142088c1dc43e7801a08cc8a38b830aae10cc2138f0923b22e141f18021079e3f0c1d243c18466451c6f7850318f60e0420982e306f21c7c1e08b5f0a862f521e0c063191a307c01b8b58875f2b4c5608ab90272019c1c08233228e2b3460f838985c62b421c2c00d06fb058c11980870102101c7f9437980c62f7c5e982ad17810d561568ac8860f00346568ac517561a4c006908d16f637bc1718b5117520b6e01b8c8c84cb058c2a741e582c61532006cdf3001a079471582650ade155c17782db011e1d4c57642db8ea62b32132d047031e19bc20982db011e2b6457884e304ca24d40e342dba08e2ae449a818f15a22ad420990030fbe378441b82f484f32b342f58ac883cb00340f29047011e09e42b785571f2e0bba13cc18f011e2bc4823866f082609e4576903310f62b5c177860304ca0fe44504279831e023c578866f0826137c3018265829a2fa442a87ad1f5e189a0f2cac5156a411c0c78ad10a0608d478a90030e3e0794566816710f61d044b241e5956a104c3078ac8801b09940f28263001a27a40478ad915e23d4c1c091f91062023c20984b315d100360f2918513d2023c56c8f0915de3d4c09b84e3149e294c1c08063082617841e7832f1c4a299c41988310c7218ec23487a5109a1f2c3f78f050f92434c1d78add0d62003422d9221100a426478f87fd060d07965698ac515720794568832908260e048fc883105e90796569918506522b1455a841304ee0792132c279208e09948198263011e2b5c01a82db15e2323489281c685b7023c20982db0f4a20cc1be862a865f0f3c8b442dba0662b5c8928a1715c217fc56e427984ca46145698ab5158a411c13c82db065315a456442db882609dc56782db10660bd62598ac885b72b4472e91251d4e400c3388abc84f3411c0b38ab508263c2456782770aa615bc1778a1706e6096c80c8197045e423a132d18504c627a41328063011e2bb41568ae884cb098c55a8acd00ca01441328ac884ef43241e7900e84cb104c1e683ed1091069e21b8ab915922adc2638ace81a7)) (q (ReplayFast.packedGroup 6 0x9dc788843d0aa613741138d1f1c12125c12a40d384c618cc20a918502462a8471581c701a62ad45778ad715d222848e88af507962bb2069c3dd024e034a091c263230a38ac1ee81c70246012c1028175024e2ad45778225133d049e0ba8633082a023c56790c904ee354c40d855304dd048e319841501a62ad45778add15b2037e09a838681a718cc0478abd159e08846e08e51219102f61318633230a10941338ea707ba02fc05e849b038e034c0478c7115ba2b5c01b88a1028e2bd41848dc681a7071c4f48263157a2b2411083cd1816153c1e58ad4817b099c8c282630c663a9c1ee80bf13d20e0420a842501a60d9c05e8ab515ba2b6456b8037044604ec61d902d1b8d02f64f4808f157209e4212857f0af6310c0ca8ad50d660e4405e40d384ce18cc1ee80bf07023a9c20a8425038e034c55a8add15b22b5c1788c71006e488461d80a304e2371c3d38aed0e1a1efc277857f0af1034e0e382670c660f7405f8ea7011e2af455b822104e22b2404783cd1816153c56a857f06e603941468988817f39c41e28442817702ec6f9866f1596023c63b8140817737cc565808f01322bac59f80bb05c62f2a05dcba315962f3405d8bc901322cfc0478aeb082e08cc8a38bc723a22eea05dcacb179a2e8c7538b57006e088c0478aeb01322cfc1199147178e105c031838117760a941e684b303e220cc26e84e90f4a2c9403681631e9e179c63540119be6004203fcc5d00572cfc0498aea8023003413380111c9a411c29f807f156a06dc224866f15d23ebc57783d9031e2bc420b842515ba088c0158ad70a4e2bb446e88330f4a359c27a8db08057063c5788add04460c5457783d9082e295475a8aa1177e0be456c8aed11ba20cc3d28e5d2442091c570870d06ce355c015832280ff14fc04781b7159e2b24866818f15a22af42d383d9031e2b4421c8449084a192405f8d6712722b5426e84f5159a15d44e88ab9107220c40af879f105614e43a38449046a192405f868f15aa177c933401184ce003429f801100fe02ec0698287070502ee756807f03da109452a80bb00963a5c2e78c0103ea3e1c93482890cd6074c3929060817701fc57481ed07063c2457783d915e6295456b841715ba3c3457680c711ba02ec419883915ea1e9443086df0e9617fc3bd877715c20d24386840d0522466419190dd053604ec4b0407f8a9201fc7568af080ff0e0c0f6807f01be3ab457940df9d5a2b5c5748aef07b229543198437082e037c57688dd106620c43d280ed15c2126c56c813b116e458a076c2250745037e52a83c080ff0e0c0f68ead15ae2ba4579833915ba088c52a839b15da157403f80ed09362bd4341813b024d01fe579863315ba088c01b8ae1125e051c57a82ff1b8d0046133800d0a7e01e40089047011e01fa063c0c70aba21aa03fcad1159207b4569807f159e0f6455b8f0d142e190c5668abd0ebe157456a86df0e96037c8b483eb0246062c55c84f5194a0b8456090ad0eb609c44c689d70616431c4ec418b8146057c849813110b22b043e583670e76473c1914123959a2b4c56a874b157a190c55b8111157213d465282e1215a2b043ad86d28223028c0af811110c6424a06fc74b0c862934212883910622184415877721261c3455c866b13960b842408fd680ff2b2455b8a4d084a0ce423685c10dde07cc55e8ac1090e406c3318ad504e20a3429089cc802301e4006853f208e023c0084015834235640c5836712160b6415581228023099c1308acd15a618cc526841503da109400a8acf002213d468a849b15922b042ae83d922d220cc72e852b157a012c74b81a11ab207bc66e8e850d7638f4654859b1f96375c386830306160c5c469401184c22b3455c815f09d22b3c5698a4d082a01942128ac90aba0f6403f81f10b36169c0088abd0a820c141138268802b2b2419c8abd0bfa099c1308acd15a618cc0f68ab7149a291c525855d04b62ae424d8ac10a9e09c411083a70b363e34437887310ea39ac41687e110ae216c003800f002a06740678ad50e2e1d2c6dd87770ef201f436d82b7097a037c0eb40cf874e17142c180ce874f0f6c21290ff097e21b41d38487003e48522a7cad3082a2b3446e88331cba157455e8ac10442302c7c282ff15a9096e2ae8339157a0f6c21c854f0aa22b041b380ed15aa424c3a5885f110a361c113825a8aa3028c01d827102621b8c3e687bf018a1324060454f89d2157420a806511ba07c441888c31056160c8498ad484c329341e041ed84c207b42a785510fb6034c143455195a2034c55a454f83da09842448ead14aa127c57841ed83da1526756904684af2ad41648ad283db098473c8bbf0a923ab420a80b704ae3ad45798a5515de2ba4576863311ba20cc72e81ed1d7213cc2788ed515b9152613083839d5a2ad2130c079208e0e0c0478260893f10340834261977e3ad42448a4d15a210342e585b904c2354435b8f9c870701e48238eb50b3602dc73c825715422efc047807f882a10e40328a4b148e2b3c5648ab915a62b342ae815f09d218cc46e81f1106620e441880190022005c1c18e5d0f961e7c3d7882b00fe045c6eb85390a6e08ac11486f90ce6127c2c74543854a2f1a29fc53f1d5a2baa29fc08f159514f60df88dc8a5708846e041c18e661a9a015c027005601242448eb5248a) (q (ReplayFast.packedGroup 6 0xfb481c8381086e139c02a8abf082e018c5b2800d16da23747128839106213a444287ef16323ddc0c88163009e2ddc54d8080818f003c0068b6d157e105c02a84e703162dcc3488b6f16ca29a4133844b0e9e2274086877d018e054c0b480db16d62c641d983c51555062e007800d16da2d9455f805516ea2d2c111819d16de105c273818b16ce0e04319843700c629a41338b6b207247442ae88dd16e207c4419844309ba13a43d283b3163217fc4ef8b62833b10dc2738417089e439c8a38bbf0efa1d1c11383b31b0e221c6d8418b9696088c327805b08961d3c44e890d0efa054c0b48b6f163239a457e8e791d6a0be46f582a682db10b46888645089228442bf8c431546383c2528e6481af035c88388ec828313bc8a3867f21cd041e277857f1121037e67785cf1e0a406c7c140db8896382c1cf8412818f3dd47384055801e23d2008c425104e18941ed801d0dae0e9452f826a801f003c0068b931af600340078b9304ce2b0c008808f15c632b45c68055171a2e5c5cd808f15c6026459b84171cfa2e548e88b9080ab023c5718099166e29bc7aa8b9b011e2b8c04c8b370bf6026459b808f15c639f45ca805517d62c7202ac6330702105c8b2883101b62e42008c00f001a2e4c13380111c9a003c721401195860044721805503b102fe87883e50a02195202ac90d052d004602a8011173102ee27e917880ab2e6c721844b00b604543198b37096a25fc4868b9d163a2e5427480538ac61732008cf0d0c86032c5288b9c801f37cc00680110176099c0078cad208e32b40c782b500aa38ac18d8053011e2bbc56b83cf1b422bb420a90cd15ba088c05f80ed20ca36c205fc4150f4a20cc46e8ae880a738ac0c78053056901560c782b51c56014c047805515ae014c01a808f1b422bb41ee8415046a19248668add15d2088c05f84f51e2a2fdc68a81c7059e0b7c6d98271028e3f7418640bf879a088c20a8db10f4a20cc46e40559b420f742128e7109123ad431085b50b8a186c6cd8d511c1214b42c186fd046a1a1a029cda1082a02f2007c00d002202ec007805316720724009812880a7004400680bb001e02fc02982e317bd014e0068011017e02ec007918504ce08cc06f8389082e041c18d805307f218c4709805507da0b8c5e040558466451c5f58bd3164e2a0c5858b590a9a47640a9816902da069444182af043e0db45c182550e760d5c193405384ce004400680bb020e0c6c5f5805300aa105c03183811476031c71284e9165247445914055820e105c5ec91d11781014e03183810466451c03c8bd3164e2f445418a8114fe2c2c2a6915d23b2178401a80a302a605a40b682cf0336069484382af0fa21f3415888850f3619d433b805300aa08b2083c4170466451c5f58f091d4e42345958bd316ba2e1c91087a31f4e0fb45e040df85c62ea205fc0bb001e099c05f40db8aba12ca05fc415230a08cc5f58107017e2b4c545812316be088c06d8bdb079e037c6d8831b1621037e8a38bd5082a1e9441988dd1785036e5af822317d62cb4119914717aa13a420a908d171248843d187a51f4e20cc31880db162239a41908153059e323c04040db9ce23ad41e28621178609744e8837317c502fe0838233230a18cc0a080bf01b6422c06f4175870a305a06fc233228e10546f78b5b16b247445aa40db8466451c5f5908b02ea037c06d4175882a2ca426a838681bf10547d3886f0f463ae49108b8481b710545938b8301be2f4205fc633070208cc8a38beb082a3a9c846817514ca2d6406d8b4d017e1e8c0768afa82eb088c01b863302ea135458d8b271b8e1c3438b8b2f05ba15745914175844618cc1c0841502ea3e9c61d886f0f463e34910859b1d6a2bfa0bac223006e018c3198415084a2e0c5419221026a02fc3d187a71b8e2c2c61187bf0e1a1c5c051827109ba2f5c06285831cbd050631981070466451c5f58415230a2ae456680671f4e13a4418838b103621f40a08acf079e1784299414197d62ae40338107070218cc8c284150466451c56684e9105e1f4c7d388310f7621bc5268123157a02fc55b8141158235145648ad5079a27420a0c0a3007604c413882211f6603147c6815308d2166c8298080820f08cc8a38beb082a46145398ac517562c7c5d28633020e2e9c0918b51006e088c1c3847d026a07a454c8b7a824741fc6f7410797d62c7c1199147174a13a453984151d4e02fc5a88b03044639a41908153059e021c0408407191d003e0079046817b2ad4564860f1599003e131918504ce02f415a86110ebe38ac1ee82ef0246041c00784f50d32114c093c57f02ce4042091d131207d003e3218f09084a041c0e38123082e023c8338a53149e2bbc56c8ad715ba39041e785e1006a028c138821f0f561e8c3d387a50fc6221440187ef0f7e20cc8698f8b018a05fc1979191001e014c22d84a1062606ec42086750b3a16a431d88288247071c1c08ab515722b3c55b8abd00ca01448648131014600ec138881b0f7a1f2c3cc80c50dc6066c2348acd0e1618b42bf852481a7023c57840bd884a099c05e80d30246126c892905f07c629cc53e8a83003e0bea091c0d304c646147158123011e2bbc1e785e1024e2b740258797040a2b5c09d83e31281049e047833115d1048e1ee83670c66105455a8acf00ca014409383cf0bc2) (ReplayFast.packedGroup 6 0x10ac2088dd9033639d2055c59b1e65029667c8ab680e7190c21584ef220a3e8c62184830e4a3c3a02ac0d1001a029407a80ab170e2e0402a84e51dde2d342d88fdb00ca0dfc77d8efd17122bfc850880d1da5015605580f500e6015458d407381a203d40558b81014a2e1c00684e31fb610441bf8efd15fe04cc23d810f169a01cc86682cf17123b1c3e985da821f138c1bf858b1fd235dc406875323f22e22055c0f5014a0344006810f01563bbc08f8bcb16ae08842d88efb00de01d45e6801d00420ff4200869f1f1a082c1e283c7174621bc11383bf105a43ea08fc0711dde047c77d8efd03ea155c26f820516222d7c2d885f0840b137c38f841106fe08140a5847b183e162c0328adc840b18cc26f8afb15ae19c4261886e83eb2f545858b590c660884282411f97a6137c2ab8efd00de01d4587801f003a0ff41ff814b067632dc664811f17520f144258153077a20ac30940ab81562f1c5928bcb09d210d4208837f18ba2bac77e815f161200f4098834701463c845e48633179a35d43fb8051174502ae0fa871f06fe317477e824701560f541e3820515b22c9c5948b1f00ca307c3fb8b2c840b0f1c1ea841103f2096c5888b0d0fee2c0a055cefd048e02ac1028af706a62c9a102c71f0822096c58890cd1dd22bea087c0f500aa034407a80a5001a081408783d31775043e052800d01a203d41028bcb021e2f343a990cd179e2d5c38b89a6821f029400680d101ea08145e58b251dfa2c240518131007a10dc2088255179235cc48d8221101a20445ab8dc9106a37f40398459059e32642a9810f02a60cda12acefd16120e3c12a870d0e2e2f3c1b9858120322eec248879508ee188c4ff42559dfa2c2401e841104aa08845ab804303ee220474242558c661a7c8ff8ec316ad081662e81f5040a0f4c1e383d50e3e104477e824704aa2c1c12d8b2d16521fdc58f425b88f6138c2c585151096372476482cf115601cc5af425587a62c8c0fcc63308220dfc27191f910de212c0fc8652840b02ac2088efd040a10e412a856f08b220cc426880f0fbe3cfc57b425584aa14745968753165d09565888753162502ae38f80aa848f04e40a58af6840b1b5456c40ab886e3bf420880ab06f60a8c57b41f5871e1864595838d1dfa2c3a07ac0a501a200340eb81d901ea07d410281ed159a08b65688785159108161be80d083eb076420890331cfa07cc5688ab70e3e0a8c56441f3871e00bc0f2c619234d07664db8ac081eb003406880a503ae0e3c1bf80f503b207941ea81ed15a22ae470b8acd159e019c0c58c1f0fee2b4a0f6c02f01a507961bf91a715a22ae456680670316307c7748ad3219a1f9a0ecc00d01a202940eb80f506fe07645688ab9159a019c0c58c1f195a2b4a0ecc00d01a202940eb80f5005e07640f1ccad17bd076600680d1005e19bc75683791751075e565802f179503d673e80f4833b469c5688ab90e3e06740eb8ad3219a269c3f341d7a34e2ad421c84e300ce2b443198ee90a16124c3f3859b0816062207ac38f01ea1864017922e81eb469c55c8ab5159210e41bd40a59f2a0292055cb23071a2c1a052c00d04ce0344052922f014a0b8c63a40a5831e075c05280f5052a07645658ac1159a2b2432184df0aae0d4455b80ab156a01940c78ad3149a0ab45628a85006600fc55e8e1303423b841188f671fb1065e01f8abc81eb07940eb40a583ae063c208903302ce39f413181c703b22b2c55b8f3f029611ec645881115aa20d41b98581032e03d40528271157a36dc0c48c69159107660478aeb031e07620ebc1e315962b040eb8ab883c7078c171852283c7063c17181d9811e071413141d79592063c569843706f5071621b8c5515d106fe1b9858120321e4c0f741a581962b520cecacb15820e3455b418b92e604dc818418981622b3a068c18b1af600340688b6f033a2dcc0c48b6c81a300341c780d1034906de8fc884b1f490696006819d000a19840c581a500aa2c620d2c00d033a00143308b6d0822069457e8ff71ee5069677e818a833b3e540c5c4e7001a3f7c006838f01a2063c0c588f50d222dbc5ba800d082206745bb817f106206fc5b38b6b001a10444fe83ed15fa3e9c1f0419d831623d4348842b0e5e160c0ce8b6716de00341c78b6b07be157424e84a9140106760c588f5113a29a4006838f04ce33dc812846311dd062e5b6818f16ea10dc0068abf18aa2daa0b6c44b1b9e2272053c7110c721f2c41583751f6614dc41f80a70945041e0238e150cba09f420140df838a05fa06cc4ef1b4a05bc486857f1de2451c0bc902901d6065461f801d03c60362063c42d188628442bf84ef089a3a2c707816d0a8d02063fb8b3880ab059c27d811f003e01ba007cead16710036007800d1be62d92006c00f16ca00345b6842509ce0154040814116de2afc0638b67082e2dac81c88dd01b7387c41840c7810246cc02a4081801e139c02a8b65001a2db41338b75018e02045b98f0501be041c06d8b668103003c5ba8055157e2d940068b6d03162dbc0ce808116cd0676007800d16da2d9455f805516ea062c5b7864f018e012c20b84250f06136c5b5800b078a14f20c5c4e709de113c8739147033a28541a28705213615ec3ae40c7801e2dd40c580c716ce003c0068b6d00aa2dcc34880db96de02060078b6b0aba))))) (q (q (q (ReplayFast.packedGroup 6 0x7e20d6c10f03ae104410281d9035a469c11641ad86ce0e3c4bf8e4d11f20a5c0d681e3005e07f20d6c1fb06ce09ec8388101035a1612102c1d7121a469c55a8ac90872069481985e5150906960eb8569234e2ad421c806515a20dfc55c84e303e22b4c0d281f9a19a34fa0d2c03f1509043e0c781f906ce44c4148873b233228e4208838f040a082c7b0826305de06941f282530aa645a4419880f23ce3184087919b0bc907e60fc897f224a091e0c7836705220e3c10583e504e60bbc2c2918312ea2aa40cc41f983f2063c1b38411071e081413182010423063c1b3838f0522082c1f2827305de16148c190710de625d2105c5fd034a2fec3988ddb11c908160c782eb052d07e60c7890d04c60d9c20881f9040307f404781c515d507f65658ab913022ada0fcc18f121a0d9c208838f01a606241f281db1066203c8f3810f01c2396c2b982ef06820d720edc18f04c610dc1ee836708b206ac2a982ef032a066487681db1a8906ae8c881ab1775034e0c78263086e17f406980b1007e0d64565405587a60e3c1bf86191f3e2c8c5dd8b0700aa2d520fac43515d907b65968bcd1c6a2c420f1cb2b179638d4587419d995634120b0cbdf01be2f82069c5fd0e3a02c455e405588f647e40fe400f81a2015400780d31af62ce404c9047158a004c65681c881a7034402a800f1af61522040cad70d922ba203fcbdf17822f844fe8b0e805b045459e400f80aa0344007807f001e020402a80d1001a00b462e8efd031e320420881e301262b8456b871f05462ba2016c19d18ba096414a8efd02c200b4100842f01a62b6c5a08af900ca137c51641e59622004c581419d9dfa317412c819d005b00b464041e388222cd457c871f05462cf2016c63303c6024c5708ad70e3e00b42338aef0b3616c475b8adc83c72cd457c871f08ce166c2d885a516623adc5a1419d82c210bc3218c7316724024069c09301a505ce6ea8ba881a72b5c01e847b0b59003e02a800f01a102ae59f80991595020602a80d301a20034055800f18ba071c0158f95040232040ce83d5078e413438f87df03f2212c12c8dc9115602040b980cc833b31740e384e300ce0dfc82681f11dd21f7c12c884b219a22ac6e48b3115ba05ce1678d34819b2bbc3fb8ae4810302045a1400fa08e32b400782c9039102ae02a80d301a200340558c5d019a06740b98c81038e00ac12c81f90e3e41320b9c44d115632640b9419d98ba034c1bf8c81038e019c01584e3033a199c0f88259209a43347748add01262cc20cecc5d0ea6067412c41c7962a024c56c419d833e10441bf84370c66116482688330e3e213478587430a2d034e0698b81167e04ac59240d384223d0459a40cd9f2a02ae02a80d1001a02ac823800d07aa0f14068838f00f2033470b8acf19c6095a066c0d1001f026400740ab815603345658ac115a22aec0f28abd033a04548668ad2819b03a43ed40aba08e113c8ec80271149015602a8d7b001a034402a80cd0156034c91781c717d607b20eccacd005e2f4a0e3c0d307a613d467b838f01962f12069cbeb0822071c8d38acd01a607cc52684ed017a2b12069cbeb234e2b4406987e6838f2fac27a818f0d32114c0e38e2303b2078c0f9cab703cf296c56441e3811e0b9a0ecc3dd09d9071e27a8cf7034a388c0878411007e190417741a5871e02c40d240cd80aa35ec068800d019a076417181c68047262c397802281b304d426a40cd8156034400680cd005e48bc0178ab9159a13a4033837f01b2433456981f10217157456440d9805e2b3455e80d39592377c408883508222372066c0ab00aa034400680cd245e00340688055015603341e380d917523ab406940d981a20b8c63a800c819b0334568842b01b22b5407ac72f223503661c780ca819b03346f781a11882469a066c41106fe03341718ead16ba2cac5d48bd322f648845e087a322c60fb40f140cd871e02c42fe83e5019a087c0f340cd811e243c09a8ad881570154068800d04ce03640558a87003e0e3c8198d7b09de34541cb8e7d02ce0b7c08581f301ea033491781e5157903362bf923103de337474286c5019a38f485f410b950e02cc2bf903308560aec35f911e81eb07cc56840d980aa35ec02a80d1001a07640c780d9038d02ae02a8d7b001a0344055805504ce00bc91781e5157a37bc55a810b158a07d42f280f5156e2ae405190cd0d56014456484111e96203440988110fde1f0441a902b05a5042e017922f03ca2af48668ad31bde07d455b80f50bca2ae42238ac9014600bc20884771e9627f440a880d10262b547358dc90f820dcc08580c5113209b40c482e90b4a32120f2c22103c907d60178a4d0afe07d402381a1037a120c2458aaf095a384c6cc8c99045e310c19b9071068506f629481bd1b3107d60178abd044200bc91781e58d3e377c56988150ea639ac3a48ad4815701546bd80aa823f0f142978c6681b310ac4868da521ce451c2278179068a13e461f8cca81570154068800d01562cac568813501b22c3c08f8b5d1bde0ad208fcad1082239043d388111e922f0206ccad1071e03640f240ab80aa10ac7fd80550d2202ac087c1e7157903d68338ab902622ada055c00d00aa3c3434884ef0d3202ac13383dd00e6063c131836f014a09c408780f505de087c4fe8ac8821f00341e389e881eb) (ReplayFast.packedGroup 6 0x1fc7ef80bd049e00b203fc00300fe01d61278fde8007063c0018f9500b303f4127805f0391000e001842b00ea000c02c8099017a01fc127809b11ea31b43488ab703ce2b3202cc0031af6000c0c78099230a0e3c05e807f049e026c47a825f0d22385c55c8acd00ce13a4564841106fe15740c440039f2a063c04c9185017a01fc02c824f0136097c5658003159102fe0b190d11e9e0b7c2028cfa800701fc54280030bca0ab4819820c817b2ce4273904701c604a202cc0bd00fe026c5658ab900ce2b2404c807f049e097c62988f5031e461432788e7055a2a1410680330bca113c0b7902902f201640138c4b20ed02f60c78099230a0e3c007824f01362b7c70b8acb15720dec56440bb8bae3d7a05bcae907262b5a04ccf95013102ae59f8af9162a067c7b940a58aee067c5dd4099805a093c273802d049e063c07e802d049e063c04c842b11ea314c44e86910896016c0b480ab0e7602941e18463062d029622580a4815700b4127809911ea1a4404d889d0e9e112c629838f15be029c06586a0814f160c3978169159a193c473818f0d32090455884f3023639fc825878f057e134c56440a5a2f21c4c8858f34813300b404d922f013200b4127809b11ea24345668acb113a058c55c823b076605a43a7822718a6193c473841101be205c1b58731064e09ec5584099805a093c1d6809b11ea2b7c44e890d1496291c565815302c62b3455c9189031648bc0338557086e10441bf8f5f0ab207841bd8e25106620c423c846f014d023e8948e151d0a1974885833d06ad00b602f800f01a2003404780a5208e02ac04c8e4d005a2d12055d047071e02ac065865e8157063c47280d721d9029682380791c9a095a047c05f001e03440068267011e411c0528e4d208e01e412b87db005b03a41e9802d1f3d02961c7904719de02ec05f409f968e2c548fc8b44811f017c006809f04ce0034068800f00be023c35e80ab014a47f482340ab959603a45e540a5a08e01e444e825702a603a45a28bc1140a2caa047c08f013f0f4c91780991679023e0c78447071e023c8238cef00b605e448b8e5322ae23841b1804d21c20f9422e408f8156067c823818f088e0e3c677805b0e9e22740bc89171ca623841b1827b21c20f9487883bd1bd6416c2528a571fce267450389c9086206cc5aa405f801e0344006805f00fe01bc019801d1dde3bf46bd8f9506ce027c047816122f63cac05280b715e22f2c5e98109178102de2088198814b2e8c5d08ba50f0a2ea2047cf2b00de00cc00f8eef1dfa35ec7ca8367153a078c04781810866204441a80a51df607b2052c367082206ac22c817f0aa6029204fcf2b082201c481481e322f605840cc408f97462c7c71a8b0280ff017c00780d1001a10441338f2b011e01fc1ee809f056a469c0b280bd234e2ad40288ac906ce10442bf8175032a1424569815302e2070456a85750a8212c47308d3e813f3cac0c7918501a501fe0078267001a034402f808f071e0f7c79584b722f6034c0ec8165013e07cc01780b70efa43041d8807e816f00bc5878bc1027611dc24e893d21aa24ea04fc00d01a2017c0078f2b04ce023c25b917b01a605940ec80790a060e3c1ef818305ca0dfc05b8c6d032e2b445648ab9013e157424e806709d21ee40f887d515a605446938fcd1279065e6368063005e2cac5448bc1032e2f7c6ce824b049a3b44012801d20d1065e2ae84e908220dfc0c4c3ed1c490596562802f1751034e208873b2332034c2f28c61102220d490183671a3e142480f40d38e7610448cd80d30aa61164419880f18c200e40cb40d38e76466468f80c911b1023e795841101a6023c4f4824710d202f2047c265011d043e14887311be22392047c0d302c23cac1b384110312059410885e503fa023c0878aea83130b8c0c4410f9e56043c8c4847114d61fb426a418981a6075c0ec9189045a00bc6568bdf075e2ea2069d1251e560d9c2088e7d02ca063c069820104c505968d381a51591034e73e89e91e5610440c780d304c606240ed88310fde3ac457581c51569043e5d08b070fca2c8a02fc00f01a2099c006805f00de00747778efd1af63e5408783c518ce228c7d48054821f003c0688267001a017c03780331dde3bf46bd8f9506ce31740878fa902ca058420881e303333f940c04165887207d20b0c28f0a85043e133800d01a2003c1b3805f1f2a35ec77e8eef00de00cc62e801f08222a740f1810f02c2060440988111bc220d422c843902ca2baa0c0cddf21463f820bfcbcf165e2604589416188aa45245e78a851789043e006800f01a20d9c133805f1dfa1604052c1990a120414163901880bf017c1e9922f18ce023c1758ae880bf06b4087816107ba469c564805f03b2157424d81d9234e2ae4274817f03020bba02fc10f035a05848d38ab508722b2456883dd06ce0e3c2bf8d1f032a14240ba8ad300be029423b88fd102220d44e881c105dd017e0b8844720e2017c7c7877f0a8905d61b3857f0a12347c8d38ab508722b245688175014a04144fe82bd05de1ccc8cc417586ce15fc0ca81710a120f740ba82ef13a220cc4078ddf1a7e09fc02381ef13b6072a0bac36702e90586208838f121a39343a7829703b2089c25a8161005e2b4c06f8ad482ff469c568837f156a01940f88ad3082205fc419880f1bbe)) (q (ReplayFast.packedGroup 6 0xc006801d01362b0c015801d000600340128b8d19ca093c268800f1736114491b8b950492021c0a9804f1721003e001801d001a026c561800f005735ec5c9400f801e18cc001801d001a093c0128b8d09a2026c5618ce500e22c740338433070210548fc84e310de0fec90987cf16f23bbc5a78217074241045ce870d00de0dac1918041059e3b24580402580060074006824f09a246cc001801d001a093c2688003003a00945ca800f173618cc015800d049e193c02d844b19ca1df458e84e900a50096001801d001a093c01284d08057000c00e8055000600745c9802b0aae2e542b8890d166d00ae00e8003001a093c268801d00062e4c01291b3001e000c00e8b9b0c662e5426f844b00b60034127864f07710096486801d00063394006401d8006003404d8003001a093c0158df3158a23d400e8acd004a2b242ae800f082a12cc1e680da804b37cc00e8acd00562b141c0800f082a2b4c3198025157230f4418805f11ba2b2202fcdf30056135c5624025801e000c0068df300be2b0410d8ad3004a2b2c12788f500562b1404e8b3903222b2435083cd1815017e6f98ad3003a2b3403a810b1be60094565802b0006003404e8b39001e2b141c0824f11ea48ac55c806700bd01d66f98025159600ac001800d013a2ce45698425003a2b3412788f5158a1374274861715722b24350925d240a12743a58f3701d628a2012cdf30006003412788f5005600945698451003a2b345628249010e054c564804f879a127405d40259be60074566855700562b14001800d001e10540128075158100966f98003001a093c47a802b013a2ce40128ab913be058c16c8405023a020a012cdf300562b1400e8355159900760158df3158a10cc5248003001a093c62988f5013a2ce40079029228e113c00e804f044e0094565842521ce36940a0874709322b4c6c3887f04a2207418783a4804b37cc194802480eb2d24735883905e900960158003001a027459c824f1be623d48148025228e2a7455c806709c601d41248ad280eb00ac6f98ac50702003c02fc4d703e100ae02f8df30055017e8d9805f1be62b3444e8003001a093c2738163157213a4225805b001e193c569863300a7014c005405f8006003404e890d1be62aea02ccd0504fe068c39381cc807f086c4d5402da43201da007c00f0006003404d8ad11be62e62007cf95001e000c006809b142e2b0a007c003001a00b404d8abd001e063c02c824f11ea00fc56781ff0bc207ac88585f912f100fe001800d013608e2016c00f00062e346f9800f000600b4562400f807e37cc007800300ab003412784d0807f003c015c00312320032007c02b00062e646f9800e80573e54007c8e70006003419a802b031e016c2258cef0006003412781c3007e3c3408684f309e23f5c8bc800f09ce026c1068adf0106029c05c8ad4807f00ac0c7805b0896000c006824f007e139c041890d02c60462007c05b0896003a010c643084e083c335802112620cb201fc44b03860f6c32a8463113900b604d800c8057000c11e800c801f069c64a400380060254001805f1abe003c6bd802c801f000c03c803f0056003c1e9803f013e000a007c003012600fc0078efd15f23cfc4088835087210440cf8458807f000c04a805e801f000c03c807f208d000e001800f049e001401f8aeb00ea01541a68aec80ab01d40078003049e0014578805515e600fc575842d1a2218c40408add22ce47b2040c0750006003c1278005007e11fc575403f801e093c001800500ea2bc48b38eef15ba00fc8f683f1017901d60018075001f02646bd8081001e026402f80d1014a2b6c5758aed1dfa2b5c559813f06760f5406640a586ee3672040c09901a2015462e8af2801f003c068809900be3bf46bd80a518ba2b945758ad7078e402404040a5814a003c06880991af63bf402f8e4d15b62bac8b38ad70ae202067b98080814b02646bd8efd00be015457980a516222f3443383ad20121f9459640a597562bcc7cf805b10ce3fac77e8d7b165a054c58891871799026602f80d100aa3a740e4405580aa0254055800300aa093c002809915da02941a688b4814b000c02a824f000a02ac57680a50f0a2ba2055c00300aa093c00285bf00aa025402a80a50c6602640558a1108d21fcc2168003049e00146fe8adc8157015404a800300aa093c002843715d602ac56c9033016d02f65428ae88157000c02a824f000a2bac0528099086e019c2718bdd1dde2b72052c0550006093c0028cba813f024c59e408185ca3e2202ac099001e3ea404c8d7b1dfa017c21b866f00060dfc02a80790126320401581c7013e2be4319813309c626d442584571991015604c80d11af63bf402f84370cde10441bf80bd0c66020400980550aca029459c8b1f03ca47045d240a5886e2274225805b02fa03bc6ca8655110a0f148994081817a02646bd8efd00be0dfc01581c715b62b5c2b881b680ab02f404c8efd00be01540e3808115b5015604c80d1001e35ec77e82670cde000c052805501ae3caa052c0d100be004c3198099001e35ec77e8267086e19bc20880ab014a1164419880f1bbe034c06b8ba3163e26d40f240d78e9e227467788e1046e3f02069cb57162e26d457d40bd813203446bd8efd00be19bc0018b4515e205cc5878bcb165615c417e40998006) (q (ReplayFast.packedGroup 6 0x33e1278267019e03d40528117013e06ac41d41178702044601b81ab0322088c7cc81058842043c84084e308ca01b207ac0cf13d2069406687a3029a108404f8f0900a20e042228065032218cc0c68fc7021e0356819817c819f02942fe8421088a19bc1c081e307a2178440d87a5019a06941f181ab1f32043c8408f0b128218c49289082819b10846b8407b884e182c1808fd722e101361ed804910da3b741d44041904a3fa2010c5ef0199006e00d8a97032d006e47a80931c72093c13380930382008400c85ef0196033c06a8f09009a47343218475029217f40d5809d09c20dfc0588041021e283427180a322fe1dfc00d80c301ea133c3ba401b8146138c03287bb0f823724783803100f6066c00d40f588ea030c06284cf03661bfa015cde30055035623a8149084206946fd821f04e2166c7848491130649b433240cf814200bc8dd81490842088c7da8edb0f4e1ea43d687bf1bc2033c06a80ed82fa449408740d588ea138c05185db0a1e030c26788ba819f3b6c3d18fb5084201941ed80a502fa308c89284e3021d028623a814908420694029821f04e21eac3d38fb510061efc82a80c5021e02840c8817d09f61c7c0b381250621032e00c809a8057145c1f58510804323d400c824f04ce024c2f7802b24c2050404d80210922052423a83b707ca24ea010c0210281014e0e38e410349008621384210cde052423a80530356190c06581a5057242c408780fd09c615ac2878111109605f46e484471d923dac16784f71fde0082065c1490842478c6fd4053884e10842228177014a014c0f185e10c86069440d882121621e943cf80fd1db61b7c0d7402b8bde026c0c8809f19fa38e200cc09511ea00ac00c81d7049e099c2fe802f0956027405880fd1e563c340654073a26240cc039402b812a006401588f503ae19bc069809d013e00bc1db83e5083a10ac0d891e7102a2034430882b01ea3c3407e817d0dbe1d2c2af90930eee043c3868fbd21fa3cdc86e8a2080fb222c86e80d4803300ac47a824f04ce075c0698095091200640d5849e80332a842448425220a00dc75a859b088a05f4087819109d2057c31984230446195c437887310f237248b187e10f5a006400b92210376045c0d2826d059e223a015c8f5005601f40a081d7152e17bc01785fd013a02c479581ab064a0792017c191005e027203ec1d71c7200ac78481d7049e099c01585ef152e46ec0e080ed00fa04141118423035605f40ee8f93019e043a082c4250446108c33789e902fa3e4c24e810f09ea345425781050c2e0772082c1a5028e09c449387d7050901f60e0839b084a01f42bf82230846049c09d8db1021e1e9c05187bf03b606941b38d1f0a1245fc08241db84e207cc26480c481db10941e283db237601f6211822303b602940be80511f263ddc087881b1042207c27a87a5110a2174076807d034a185c07e41dd8446108c0d5817d01fa3e4c497810f093606920edc57f024e27a411184231b621e9c3df87a30fde1114028813b021e028c815891480830f24058402b91ea07d40eb9261008207c4127826703ae2a5c337802b076e0f9404e81dd034a1cec1b3913103b61a0c193817d01fa3d846c6402b836206ac21581e50e760d9c20683270646121c14d802a83cb069410f8271034a051c2158f0d01ea05f407e855f0a1a043c27a90ad121106c621580a507c627940f185e110421e7c07a80fd0dbe18540f281af134607a444581b0808301040face3903ad01060f881d7152e010493041f3806e1332020c1f3034a06440d5804083e7051c6d791ba83e317bc0eb41ef884603b20f6c7ef03c507ae13887a70f7e415209ec1a5027a10b414686c10d8e43f20e4c1c90281079e17990c283cb0f440f188210f3e36020f1c3d11d6107867fa89d3192d076e39d842b06d24004148827283b3026c0ebcd7b0125000e001833e839b000c17b4177800605da0e5c0030485072600182c2838f000c49141c580060a7a0e0c0030d9906de0018cae836b000c53a41ad800629da0d5c00314f5069e0018a9e834b000c5be41a380062a320cfc003189d06660018c4c832f000c60741958006301a0c8c0031769062e0018d308313000c6674181800634da0bfc003189105f60018bb082eb000c6ae41738006358a0b8c0031ac905a60018cbe82cb000c552416180062a9a0a8c00319a105060018b048263000c65c4129800635a208ec003176d046e0018ce68233000c66d410f80062c82086c0031a49042e0018c3881fb000c5dc40ef80062eb2071c00314f1037e0018d2281b7000c69640d78006345a069c00316a503460018d2a819b000c60d40c1800634ca05ec003186102ee0018c208173000c54740b780062b9a055c0031935029e0018c7e814b000c5cf409f80062eca04ec003171d026e0018bae8133000c5b4409580062cea049c003158d020e0018c4680fb18cc914807d1b7500c61078f250061020636f874b12c1013e138804e80ff088423d814b0b3d01de23a927280eb09c427180a3029d017e23588a680a711d4029405585aa22aa029c5ff0f4e1efc3d187ef0f561f8c0a38271043e00dc16081b5018a1804927404f814604c426280c08083126c09d8dae80570d9c8cc8c430192350414540258e1a19a200ec2d90639003e0878584801b05ec1228c948007) (ReplayFast.packedGroup 6 0x112486a8147014a05dc1f1849d127901ee212903d0116191403d40ff819a378c5f440db8e2a3afa058c0471a8602460d090130929023603c88f5012600bc020c0410129022e27a840e808302440208d7b0f61010604c808b0082026c0078093023a023477e84710ada0e3c08184910392161c479408d9dfa11c42b6838f020612440e488f30ea61632037c4010c8e191476e83aa8083010404e4065a19a034a020c08b007337cc04940339926103a011c503084207340cc401d883e3f2a007c00f0116007200cc47502d1003e0078eef0125003e00a800f0126008c0ec8471012a15b406980191ff2064200cc419088a18cc7f480191026043c6f083951f520692011c015071e003c0ec850308e2124400e814102060724859401d801e025200cc12d02aa3b2c8d5401580ba024a007c041003201940c18079008201a40078015004600cc00e809d02fa06ac01c847109be155408480a50072011c12782671c2a0684118819d034a053461691f318cd019600e8033004601040c1807900d20054007912902fa155403282d9013a01ae0a09073021d01962aa84df00d2140c0e3809d007211c461683c50baa0eda020c0331f2a024a011c02300f2076403488f48047026c020824f04ce00cc0c1807903b201a40078015003a008c51c807d076e0f94032809e8083026c12782670082060c03c81d900d2003c00a8033003a008c1f28079023e02c451c857300cb03f436f89a300d62512020c18300f2076403480fe8067044477781110066064403481d908e20074032806f034a023426f804101a5023606d80411f524622037c41908e20dfc319871f00de036c2aa903680df16c47f4822123a900ce02e8110806300bc049401d80623e540c8808d006201a40ec806f1dfa007c0198141153a0074087408d80ba00c2039cd151b1501766f9809c8063024c046818300f2024c00a800f04ce0414088803111ea170c2fe80b103ee238c1e2855b07e618143148f33193a440c1de8f61057e17b4875403180f223d40c18079002a0edc082809304ce003c0398471183a20343f78dc9022214c405881e3006244a48e681a1059e06ac05280ed033a3b240a04031830601e400a83b7020a024c133800f00e611c460e880d0fde02c40f18111102637846e4850307ca19bc0d2814d13d2111c70586432252385419e8117008e40cc08784e30a9600c407e805d037d045e1f283b7092224ea088c18300f2024c00a802f11e904160c1807901ff005404e40fb883e063207bc41f0995010620d804080ef107c03b40bf91d602fa079c18f0b21033e21d894e8197138c4e0402187d2008203ecaa900f9031620c8588816b43cc091407b890e2652039c09d076e23d405891a700f6026c0d5807280f710740a0809b1e063c3440681ed01490076319847108320dfc222806509c626d409980a301961e743e1884b07dd005e0e78f3d03a5005647a800f1d4e003c50b80f3049e099c049800f002a46ec1278267088a019403d80170342012c0d580a50bba02d200bc63308421114032814102fa00d423a814909be41ec646884b109e06946e4879d0f7e0d9c7be8017018a043c136801c80f7093c133844500ca01ec81980b58c6610840d580a5021e0c6427181a5191a033c0048fec80f7093c1338531034218cc210804b03521114032866f01c606ac0da809f014a050401a8475029232340d2912501da03dc03d82a91dc208bc05a8461124101ee27180a30c9a11d428180fb01fe1004256807b059e3b2476687cf0f76212c1fd80c30a1e12ec46440ff888e0c141b08f3505a103ee32681a121f2111c6d482810bea12941dd8a33073a450207bc0a308ea18cc2228227045208ac10482cf1d9a21bc3dd85a30186031407d80f704e900568dd80ff01363a5c212801509122a843cb810522320c62082d04f037a14b42c18fb71b3100560528e390342108c319804b020a069400a90f9141604ec0be810f190e057c4584105884a24bc0a38225006a108c31980fd02fa160c7c98dc7058a043a07fc09b09de15fc05284471d160f02079c00f1d4e024c0079261075a0f8c0bb804b0bc20eb433785ae819f1084319822517d9032e20f85da815313fc619407b8096129c2528ed507cd01061bf844500ca18cc020402588421762010c00907ed006e2e5848d1a15003e007918d032d003e00788f48033023404c400f8042024c00d8019049e099c065802500f6033c017809f020a19bc0d58367239a2fec84590e11c0602a407f80f3001d04162108037034a053406687a70f5220446f0809d08e20e64874859b02fa1994819870d01eb352408740cf80f6156c058809c80f701ec2fe80cf02c211cc49684710b5626940358948819f17f41f283b7013a11c42d580f5127e414449d407b834a053410f86890139009604980cb049e099c010801b0032033c012807b1c4e498203dc07b0356064408882231f324204459407b806e069410f80cd0f561ea47358de1029a0124210809f03220f6c319871f0cb6166c1d484690b6614540be83f520660412012c025022e19bc0d584270bfa0ae43219081216203f46cf86df0ad6254c03d8584822f108401b81ab0322088c2d384b910f21eb403680f59f324202012c421006e06940a68c8d019a1ea46f081ab0322109c03d864302fa137c2aa80250a25)))) (q (q (ReplayFast.packedGroup 6 0x3784287856b11ca03f2003c1c503fe240a000c0ef000e0014012800102e638bc6f9808280030694000802d001237cc0cf4009834a00040168009001a37cc05d400d834a003420f871f169221d46f08093028201c423a814b01e900366f98198801306942148199034602e405d80230c6600240ca8f4f206613747d5817f08d2155407b4009885202ec0d28b4910de019c2718c23001a042a000c11d013200040d2814d0a0e06440a086330e3e42ea000c099084206940a68063032206ac3198b4910de323400080091f8e05f405f890d021e00a407d80a4804b009401d809b034a024c03881b70322034c0a0810f083e1c7c028403b80d20704717803b018202840a8403b80d2071c0e088e9034a108403687ab1cd600ec5a480d7014204c201dc1c100d20624050818a804b0694012802d0852024a006c4290106069405d8b4910ea378402081950fbe1554006402d800a05cc09480bd03022e640388b49083e1c7c08c886f10ea019c27181391bc2308c28981750aaa24340b84025834a0474717819105b6034a003c0ef000e37fc0498e2f004a06ac0d6814108ea005c0d28099043205342488910804b069404c8025014a244c50b809c804b06b40d580170037011c46a8cef00b6385408385c31bd643c2003c11d01de001c069809b003606940128093014a05040388475007609c408790550f82204c062805c804b3fe4049401b82da024a006c90d02fd001e077800701a638bc01b81a5043e003406687a70f7e006c0a0847504e23ed482a817d060e043a00dc1ad035603343d48de10f561e7c210814d0c86109c00d80430b82342c2348485004a05f4227832b09ba00b2021c0a5038a05dc86c809f0b3648b2016c5c11a1611a47978870801b156c00680d101ae043448980de801b38bc10f814d005a0272003c0d30c860694077821f001a109c00380430136043c0a08c731f6a05f2021c037034a026c0a080cd08ea07aa003ce27038a001c087804180b6058c3a790d1040e1bc2003c44b03861374213805b01de026c003902902f9001e06687a91bc21e8c6e487ab0fc604d401b821f0aaa00943e484691db2166c00381e70371003603481a501de168400680530f4e1ea43df8de1008225fc0874041813a00dc04d8141009e3e92006c1a501de003404e809b021e03542388024801b06940778135001a07140ff83b707ca2412006c1a50b42027491087a91bc204d410f805b013606b4271854b08e243a407e89dd0a2a0d6c2c083c50e1a470c00686550482129c50740179e0a173c0258bf50342005c023810700ae023a01fc0650131004610e83d6801f03bc0078011023900f627a80728023063c008402d88e22772008c191002237cc0208055035a00fc008809d005a034c10b803d018e069404d871f00fe11c42c98141027240cc087403d8082015401680d3007e004477e8217013a14c40a084770c9203b401e809b092204cc488403d885a3442016c04100aa00fc008847f013600b40d2821b0e3e00f4819810f027219246cc891c807b11fc04d81a50e3e086c04e84710086106c2488141007a052c456809f00b2043c271838d01460f142ad834f029e372c2cd826d03a5016643d8741129500b60208011007e06b423f81ab00c202c40208055049e004401f81ad08fe026c0309033021e138c6a1827f013a11c4021841b0356016404f898f01ba276c409802d183237841b2810101b60c9c159872d01f901860208dfd08020ffc04e809b008606b40d5844d0a6212440a080611b0601ac0878133095a068404882cf02d603c461380ca80d7059c68a812103aa0b32030c041013a11c41f283b7127604cc076405580223bec04c4051807611d403a403f807e37cc008403f8022014401f809d02fa026c2aa8efd00d500fe008805102fa026c2aa8efb013203cc07e85850e2a3ea40d28741007d01466bd8011802246ec0cc401180f223d40288011011a010404980651b42026c3a980fd0e2a15ac01581412066043c8408fff1d4e215406987ad006e429a015c14908ea00ac76d405180f223d402080110126014402a809b00c2027c866806501fa043c06987151ffe169c92140618ea6004202ac423206621ec032809b028203f423a83d680a302346d080118322237c0498011011a01440be855509be010475380d301fe24d40d2405182fa004404985550a06014404f8065028201542c280fd0dbe01f44d44055a44e0102028c0651f69004604d8093049e099c04680550022014402080a5035605f40a08e711d6a2a841e285c50b6a043c6a888f10aa63822028c041011a024c02a824f04ce004421180a5035605f4032843f00a212747c9810f09ea3454257806100f60ed42ef8649046a25c45fb407b9036208c3d287b703de07840d2406192fa1094127826706e6160c0728bf3223d01560468425008201840be809f01fa157c36f806500f605047388aa11b3e0f8c2248d6700aa146c4d4405580ca03f402a81a501b21c5c4af405586ce0154615899280f705f4211807b1f26043a03dc09f01fa05f402084f51a2a0414052817707c612bc24e9089127a01ec40f410589ea1094260407b908e127426c4061811a01042c1807b00c2050203dc0410b060dcc3c98423049e099c0be807b021e3e4c032c22300c901ee0be8583084a159c03d903d034a) (ReplayFast.packedGroup 6 0x36940019237089e05e4773801a804f48dc8738000800706b40b78581246248dc227802b000213bc3ab80270006064c07382bd0111000e013844f02de48dc00080030b023a940e58c9918da049a013c44f02de48dc00084ef0eae16049188371004d000e0b792370002000c399836b182e42fc0648326804f05e404440038052000c013826702ca00b61278004804f009c015890d1c7e05bc2c09231089e270a001c02b004e00a4016845f246e123c0018e0c805b009c015890d1c7e05bc2c09231089e1a744e140298056009c0b785812462113c02580291d4a3a5c3a8890d08be03ac61f82a100ae2302013c02b02de160491b802d009648c4227800109de3a5c2128027094a2354195402d82de160491892370002165c04e80b5000900ae2c0816f201600a691b8000804f40842f1401b8eba05ec00d40259eda14d2003c0070129008e2258cef17c9006e1a280868013004400780091af6006a004c18309ce003c004800500b900260c180251f2a139a003c027013a0044007800701a6008c04c847f012600a40c8800901d239342ad40298046026400380d31e46003a011c00f0306009c04e824f000a001c0698dff0045009e01381ab035a004400380d3001e00a469e80291c9a003a014c00701a60044212800f004e37f4004402783060bb2003c011001e001c0138005013a356c0c184e7004f003c62e801a800f003c0c1818f004e13d4014815d000d00a60138183005237dc273402983520b940c181c90206050409e84e6804f0094087812b031e0474077800f03521a440be85610882009c052831f093a0f142ad87891ce20502013c10f001e1a440be81590306112c34c802703fe071448084630caa01141f24027801e112c34c8643035606b4141886d196500960c7800f03063ab4003400f801e02da00ec00f0155006600780a68003003c0004011801e02dc008809d0032001462e8031012a006e65680088033003c00c400d82a60032008c00f0022064400cc18f00010046008817d013600640a08df30126006c0d282251f6a03ba00dc00f0032050404d80111be6024c01a8149083e05f426f81ab016e006c087801d0f4601b410e82230132034c0328ead016a001a00ec00f00c602dc6e48eff1d8e054c167889d11260294611811c8037003c04d8011003237cc0498063083e05040be84df016e0b6400d80a5003a3b6c3d18c23023a3d1c0138f70803b003c05b821d02ae08cc04c401b801e02dc44e8ead13d90066007809b0022000400c800f236602da00cc17d01de029401c800f016e063c0c8866f0356038c0da8ea101a600dc11180190286420405f80948033018c20f806d0876127420f855509be1e8c3d4882b21b6378406785350c6a18dc77a873d0a260ccc02f86f48023003c00080191be603bc04d81410126004400d80fc802311d40c78191083e1c542b58011007e00aa00dc00f016e06ac0d6801d0492006a00ec24b089e08fc6df8e4d06be021c760859504ba3f040fd85f68033003c0d580b7035a012400c8df304960074273823f1b7e39341af8ec10b2a0974037861d0bed008e12784e6803b092c227816f0b0209342db401ba28e139a00cc039001e02dc1248019001e02dc124809b01fa063c0c8841f089e401c03290cd012a034c0a1803700da1ea46f081df1de6043a00cd1471edd00563198dba802710742d5821f0e7d000e215844f02de13bc8738c431d1a33dc70e829d0856113c27780332209000605b809b0002317400080ef0006001c75680008013045408e4007823a004c052400380060b8c73e8093028206440d5817d016a3ed411180d28007093c13382e300060d9c003816321a20b5c61281ab226d001e17180230126047484080630466451c8c48ead032206ac0528c23016a1e8c87a80d280073b9473e8093231206946f7819102fa034c2aa80fe8003026c077800105da0024001811b002a040c7e98df3026203e409f84750922235a001c045012e025400a8007000612442b68103039223cc2c685bb085e024a003c0990032001c04a81a5023a06442b68b4910ea378403b8140800f006404a81a5023a15b4003819110ea086c3198bff1bc205f43ef8d7f021d006600d80988007000c00c401b802a02540d281450392139c081856d003637fc6f9814101a612441ef855b08ea084c4cc401b8896374400d84fb0b0e236a00dcc570e1500567fc84e6800f06445a4811c8003000471780831f2a37cc00281728003001c0028015000e0004077801b0322026408e8141043a3ed40be816f01da087476d87a30842018c2718c230019006e004801b04fe0124326914f23ba17242e885bd0526080c3578edd1119006e004819101a6026408e801b02c6444200dc037043a18cc0d681ab0842018c840810f0596371c27187ab0f461c3438a8c231cd603f4052801d06d6166c2d3809f0e6e0132004c0050139001e7ca8093000203bc003800917ea10840a0809d029200d423a9129237e0b3c0878ec90196028c3e687bf1022030c2678f4a80132fd407080470d5a03f404e856b001211c43f6801b0ab500266a19129237e19348a7910b05aa069c65380ad1d51001e04c800101de034c00480070a764202006c89d0149001e06982151e12001a004c09d001214ec087400988e2085421084e3026e13ac165859b0f52)) (q (ReplayFast.packedGroup 5 0x1d2c00a810f09d2005c0a08ed90b3636f41c088cf014a112c0c24017802a043c0098007032218cc001809301320874211800102fa30ec09788b6802b00040be8011000e002404a858301fa1d2c009866f001e000c04980990322087492e8f371361002e0008013000e005400b8011004e002c1d68381001e00240c8817d023a03bc00280950846087431990d5093a027424481411876043c92e81631e6e00f42c191a501f9002e0528011002a00040098007001e06ac0d6817d023a03bc002844b013a121c240842500161d943a5855f030a28c428c81d0802f004c04c40158036009c00a80010026001c001800f08a200440d581ad032205f47ef877d1da2108c04e810f0532147c24484e9028219446c540158026001c00a801d16e63a8410a8b5c802b004c10e822300323a845a54013800e0644008800f00120254009837319ad004e0018093000e002404a802f084a003c0d68001002611444d78e4d1a4e08fc12589e30d15004e07e80030126001c0048095005e1094007842300c600040be811d0c6611043a58013014a112c3a7897f030a089c08788cf0fea0052009c0fd023a00040be874b088218cc0078009012a000c049842300c606b40d5838100261d1408784e9187a1f1443788850696005433a81a5044e17841b3809f0a12131c12e4013870203f408e800102fa1d2c22086330012025400180930846018c007855301de127401284dd09d2043c0b190e31a2a02bc8628a288003000400d40078036004451c800701a606b40d5800f000203f400b815a800f001c00881ab001206b404a8001002640940ad80fc8027002404a818f023a06b40d5800301260044003902f02821704817800102fa10ac009873b10e2406c2044013885606a40d28a59028e09c4397883d24da03f43a5892a800f001c001800f0022024c0d58009035a0694215809500261fe40a080290276058c90284f520ea02a400f80b300463812014c009012a001c0d28011002603bc0c7811d013e06b40d5800102fa1cec215818f030e185c29680fd0d0643740404013831e04740048095000205f40018093000e069404f8011001e027420e8c6701de0f948f3880d0fde3e44052917922163cd447640078352009c0078011013e001c014809d00562fac63681c500260502015c029013a027c013821f01b20edc3d94029800e0044215809f001e06a401480fd01de1b7c32182e30d6a07fc0e2897a8053001c008800f05ca06a4089814104e2190c1718f4503fe07147bf896c804f024c001c00301323174007401b80120252001c00f0022000c6ad809c80073e540164001801e243491b8001004e) (q (ReplayFast.packedGroup 3 0x2742128009023a114400581410c920034045810e80170044003800f001204742288013000a027421281ad0356002c76c8e710e72114421282491ace0214278805b1c960f8a006c4e91cd2225419040098022004c003800f000a02742128003012602640c8821d084600040be800b0c66002481e810f002a050461d8e690702003200ac009000205f42208007032218cc0088013001e001404e84250006024c04c821d0846018c0d681ab001614a476c88451c121c042cd904301a613c472581c500410026000817d088219bc0088013000e003c002809d084a000c0498099032208742118009012a018c005858301fa) (ReplayFast.packedGroup 0 0x2004c0038003001e0044049819102fa02640028423043a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33040 : (runProg 6 (evenMask 217) (s33040,get4 s33040 0) p33040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h4 h8 h56 h68 h78 h85 h86 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s33040 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3602,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1039 u68 68),Z5761,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u101 Z1892 101),Z6912,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2651⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3822,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1351,(R (R Z6011 u4 4) u68 68),Z1351,Z1351⟩,⟨Z2148,Z7115,Z2148,Z2148⟩,Z2850⟩,⟨⟨Z603,(R Z5057 u78 78),Z603,Z603⟩,⟨Z1514,(R (R Z6754 u4 4) u68 68),Z1514,Z1514⟩,⟨Z2325,(R Z7462 u104 104),Z2325,Z2325⟩,(R u121 Z3137 121)⟩,⟨⟨Z776,(R Z5433 u86 86),Z776,Z776⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6833 u4 4) u68 68),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2471,Z7788,Z2471,Z2471⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3649,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1113,Z5787,Z1113,Z1113⟩,⟨(R u37 Z1914 37),(R Z6974 u104 104),(R u37 Z1914 37),(R u37 Z1914 37)⟩,Z2689⟩,⟨⟨Z406,Z3873,Z406,Z406⟩,⟨(R u91 Z1385 91),(R Z6320 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2193,(R Z7152 u108 108),Z2193,Z2193⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R Z668 u69 69) u78 78),(R Z5106 u78 78),(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨(R Z1549 u78 78),(R (R (R Z6771 u4 4) u68 68) u104 104),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2367,Z7519,Z2367,Z2367⟩,Z3181⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z5469 u56 56) u86 86) u120 120),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1758,(R (R (R Z6849 u4 4) u68 68) u108 108),Z1758,Z1758⟩,⟨Z2548,(R Z7813 u104 104),Z2548,Z2548⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1186 85),(R (R Z5869 u56 56) u120 120),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1972 37),Z7007,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u101 Z2734 101)⟩,⟨⟨Z480,Z4560,Z480,Z480⟩,⟨(R u91 Z1425 91),(R (R Z6720 u4 4) u68 68),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2233,(R Z7250 u108 108),Z2233,Z2233⟩,(R u121 Z2979 121)⟩,⟨⟨Z685,(R Z5152 u78 78),Z685,Z685⟩,⟨(R u91 Z1592 91),(R (R Z6788 u4 4) u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2417,Z7656,Z2417,Z2417⟩,Z3208⟩,⟨⟨Z918,Z5596,Z918,Z918⟩,⟨Z1815,(R (R (R Z6866 u4 4) u68 68) u108 108),Z1815,Z1815⟩,Z2579,Z3417⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3756,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5972 u4 4) u68 68),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2100 121),(R Z7045 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2796⟩,⟨⟨(R u91 Z541 91),Z4980,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u85 Z1493 85),(R (R Z6737 u4 4) u68 68),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u37 Z2281 37),(R Z7372 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3072⟩,⟨⟨Z751,(R Z5191 u78 78),Z751,Z751⟩,⟨Z1642,(R (R Z6805 u4 4) u68 68),Z1642,Z1642⟩,⟨Z2442,(R (R Z7741 u104 104) u108 108),Z2442,Z2442⟩,Z3262⟩,⟨⟨(R u91 Z977 91),(R (R Z5689 u56 56) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z6882 u4 4) u68 68),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,Z2600,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3616,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R Z5770 u56 56) u120 120),(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u101 Z1898 101),Z6934,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2661⟩,⟨⟨(R Z352 u69 69),Z3830,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1356,(R (R Z6020 u4 4) u68 68),Z1356,Z1356⟩,⟨Z2161,Z7126,Z2161,Z2161⟩,(R Z2855 u120 120)⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R (R Z5089 u78 78) u86 86),(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1519,(R (R Z6758 u4 4) u68 68),Z1519,Z1519⟩,⟨Z2339,(R Z7467 u104 104),Z2339,Z2339⟩,(R u121 Z3144 121)⟩,⟨⟨Z810,(R (R (R Z5439 u56 56) u86 86) u120 120),Z810,Z810⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6837 u4 4) u68 68),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2485 u104 104),(R (R Z7797 u104 104) u108 108),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3665,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1167,(R (R Z5834 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u101 Z1938 101),Z6980,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R Z2696 u120 120)⟩,⟨⟨(R u65 Z434 65),Z3888,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1390 91),Z6578,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2217 u108 108),Z7168,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2942 121)⟩,⟨⟨Z673,(R Z5125 u78 78),Z673,Z673⟩,⟨Z1553,(R (R Z6775 u4 4) u68 68),Z1553,Z1553⟩,⟨(R Z2378 u78 78),(R (R Z7539 u104 104) u108 108),(R Z2378 u78 78),(R Z2378 u78 78)⟩,Z3194⟩,⟨⟨Z883,(R Z5491 u86 86),Z883,Z883⟩,⟨Z1762,(R (R Z6853 u4 4) u68 68),Z1762,Z1762⟩,⟨Z2556,(R Z7818 u108 108),Z2556,Z2556⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 Z1190 85),(R (R Z5954 u4 4) u68 68),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1996 101),(R Z7011 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z489,Z4591,Z489,Z489⟩,⟨(R u91 Z1429 91),(R (R (R Z6724 u4 4) u68 68) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2238,(R Z7266 u104 104),Z2238,Z2238⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z689,(R Z5159 u78 78),Z689,Z689⟩,⟨Z1606,(R (R Z6792 u4 4) u68 68),Z1606,Z1606⟩,⟨Z2430,(R Z7664 u104 104),Z2430,Z2430⟩,Z3213⟩,⟨⟨Z929,Z5610,Z929,Z929⟩,⟨Z1820,(R (R Z6870 u4 4) u68 68),Z1820,Z1820⟩,Z2583,Z3441⟩⟩,⟨⟨⟨Z247,Z3793,Z247,Z247⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5984 u4 4) u68 68),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2117,Z7064,Z2117,Z2117⟩,(R (R Z2803 u86 86) u120 120)⟩,⟨⟨(R u91 Z550 91),Z5013,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1502,(R (R (R Z6741 u4 4) u68 68) u108 108),Z1502,Z1502⟩,⟨(R u37 Z2291 37),(R Z7427 u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3096⟩,⟨⟨Z755,(R Z5317 u86 86),Z755,Z755⟩,⟨Z1647,(R (R (R Z6821 u4 4) u68 68) u104 104),Z1647,Z1647⟩,⟨Z2446,(R Z7746 u104 104),Z2446,Z2446⟩,Z3267⟩,⟨⟨Z989,Z5710,Z989,Z989⟩,⟨(R u37 Z1874 37),Z6889,(R u37 Z1874 37),(R u37 Z1874 37)⟩,Z2626,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3635,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5774,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1906 37),(R Z6939 u108 108),(R u37 Z1906 37),(R u37 Z1906 37)⟩,(R Z2668 u56 56)⟩,⟨⟨(R u8 Z361 8),Z3840,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u27 Z1377 27),Z6100,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2165 u108 108),Z7140,(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R u57 Z2917 57)⟩,⟨⟨Z640,(R (R Z5093 u78 78) u86 86),Z640,Z640⟩,⟨Z1525,(R (R Z6762 u4 4) u68 68),Z1525,Z1525⟩,⟨Z2352,Z7478,Z2352,Z2352⟩,Z3168⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z5452 u86 86),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1726,(R (R (R Z6841 u4 4) u68 68) u108 108),Z1726,Z1726⟩,⟨(R u121 Z2516 121),(R (R Z7802 u104 104) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3689,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1176 85),(R (R Z5849 u56 56) u120 120),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z1958,(R Z6993 u104 104),Z1958,Z1958⟩,Z2700⟩,⟨⟨(R u65 Z447 65),(R Z4123 u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R Z6618 u104 104),Z1394,Z1394⟩,⟨Z2222,Z7191,Z2222,Z2222⟩,(R u57 Z2952 57)⟩,⟨⟨Z677,(R Z5139 u78 78),Z677,Z677⟩,⟨(R u27 Z1571 27),(R (R Z6779 u4 4) u68 68),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2382,(R Z7543 u104 104),Z2382,Z2382⟩,Z3199⟩,⟨⟨Z898,(R (R (R Z5505 u56 56) u86 86) u120 120),Z898,Z898⟩,⟨Z1787,(R (R (R Z6858 u4 4) u68 68) u104 104),Z1787,Z1787⟩,Z2560,Z3384⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3746,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1206,(R (R Z5958 u4 4) u68 68),Z1206,Z1206⟩,⟨(R u101 Z2000 101),(R Z7015 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2758⟩,⟨⟨(R Z506 u78 78),(R Z4908 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1469 u21 21),(R (R Z6728 u4 4) u68 68),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2242,(R Z7270 u104 104),Z2242,Z2242⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z697,(R (R (R Z5174 u56 56) u78 78) u120 120),Z697,Z697⟩,⟨Z1622,(R (R Z6797 u4 4) u68 68),Z1622,Z1622⟩,⟨Z2434,(R Z7697 u104 104),Z2434,Z2434⟩,Z3240⟩,⟨⟨Z933,(R (R Z5639 u56 56) u120 120),Z933,Z933⟩,⟨Z1826,(R (R Z6874 u4 4) u68 68),Z1826,Z1826⟩,Z2587,Z3447⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z3811,(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨Z1324,(R (R Z5994 u4 4) u68 68),Z1324,Z1324⟩,⟨Z2128,Z7084,Z2128,Z2128⟩,Z2817⟩,⟨⟨(R u91 Z558 91),Z5018,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1506,(R (R Z6745 u4 4) u68 68),Z1506,Z1506⟩,⟨(R u101 Z2307 101),Z7450,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3102 u108 108)⟩,⟨⟨Z760,Z5377,Z760,Z760⟩,⟨Z1651,(R (R Z6825 u4 4) u68 68),Z1651,Z1651⟩,⟨Z2450,(R Z7770 u104 104),Z2450,Z2450⟩,Z3274⟩,⟨⟨Z1019,Z5735,Z1019,Z1019⟩,⟨(R u37 Z1880 37),Z6895,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2639,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3642,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1109,Z5780,Z1109,Z1109⟩,⟨(R u37 Z1910 37),Z6948,(R u37 Z1910 37),(R u37 Z1910 37)⟩,Z2675⟩,⟨⟨(R u8 Z368 8),Z3861,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u91 Z1381 91),Z6156,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2170,(R Z7147 u104 104),Z2170,Z2170⟩,(R u121 Z2932 121)⟩,⟨⟨Z656,(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120),Z656,Z656⟩,⟨Z1533,(R (R Z6767 u4 4) u68 68),Z1533,Z1533⟩,⟨Z2356,(R Z7505 u108 108),Z2356,Z2356⟩,Z3174⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z5464 u86 86),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1737,(R (R Z6845 u4 4) u68 68),Z1737,Z1737⟩,⟨Z2537,(R Z7807 u104 104),Z2537,Z2537⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3694,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1181,(R (R Z5857 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u37 Z1962 37),(R Z7001 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u37 Z2712 37)⟩,⟨⟨Z471,(R (R Z4299 u56 56) u120 120),Z471,Z471⟩,⟨(R u91 Z1421 91),(R (R Z6715 u4 4) u68 68),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2229,(R Z7230 u104 104),Z2229,Z2229⟩,(R u121 Z2975 121)⟩,⟨⟨Z681,(R Z5146 u78 78),Z681,Z681⟩,⟨(R u91 Z1585 91),(R (R Z6784 u4 4) u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2406,Z7646,Z2406,Z2406⟩,Z3203⟩,⟨⟨Z906,(R (R Z5568 u56 56) u120 120),Z906,Z906⟩,⟨Z1811,(R (R (R Z6862 u4 4) u68 68) u104 104),Z1811,Z1811⟩,Z2573,Z3393⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3752,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R Z5968 u4 4) u68 68),(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,⟨(R Z2032 u56 56),Z7029,(R Z2032 u56 56),(R Z2032 u56 56)⟩,(R Z2777 u56 56)⟩,⟨⟨(R Z510 u78 78),(R Z4913 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u85 Z1481 85),(R (R Z6732 u4 4) u68 68),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2248,(R Z7336 u108 108),Z2248,Z2248⟩,Z3052⟩,⟨⟨Z728,(R (R (R Z5187 u56 56) u78 78) u120 120),Z728,Z728⟩,⟨Z1632,(R (R Z6801 u4 4) u68 68),Z1632,Z1632⟩,⟨Z2438,Z7703,Z2438,Z2438⟩,Z3251⟩,⟨⟨(R u27 Z954 27),Z5652,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1835,(R (R Z6878 u4 4) u68 68),Z1835,Z1835⟩,Z2591,Z3470⟩⟩,⟨⟨⟨Z300,Z3817,Z300,Z300⟩,⟨Z1344,(R (R (R Z5999 u4 4) u68 68) u104 104),Z1344,Z1344⟩,⟨Z2134,Z7089,Z2134,Z2134⟩,(R Z2830 u56 56)⟩,⟨⟨Z578,(R (R Z5038 u56 56) u120 120),Z578,Z578⟩,⟨Z1510,(R (R Z6749 u4 4) u68 68),Z1510,Z1510⟩,⟨(R u101 Z2316 101),Z7455,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z768,(R (R Z5408 u56 56) u120 120),Z768,Z768⟩,⟨Z1655,(R (R Z6829 u4 4) u68 68),Z1655,Z1655⟩,⟨Z2454,Z7782,Z2454,Z2454⟩,(R Z3288 u56 56)⟩,⟨⟨Z1030,(R (R Z5748 u56 56) u120 120),Z1030,Z1030⟩,⟨(R u37 Z1885 37),Z6905,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2645,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3603,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1040 u68 68),(R (R Z5764 u56 56) u120 120),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u101 Z1894 101),Z6913,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2655⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3823,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1353,(R (R Z6012 u4 4) u68 68),Z1353,Z1353⟩,⟨Z2150,Z7119,Z2150,Z2150⟩,Z2852⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R (R Z5073 u78 78) u86 86),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1515,(R (R Z6755 u4 4) u68 68),Z1515,Z1515⟩,⟨Z2329,(R Z7463 u104 104),Z2329,Z2329⟩,(R u121 Z3138 121)⟩,⟨⟨Z777,(R Z5434 u86 86),Z777,Z777⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6834 u4 4) u68 68),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2477,Z7789,Z2477,Z2477⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3651,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R (R Z5813 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u37 Z1915 37),(R Z6975 u108 108),(R u37 Z1915 37),(R u37 Z1915 37)⟩,Z2693⟩,⟨⟨(R u1 Z411 1),Z3875,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1387 91),Z6500,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2194,Z7159,Z2194,Z2194⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R Z5115 u78 78),(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨(R (R Z1550 u78 78) u86 86),(R (R (R Z6772 u4 4) u68 68) u108 108),(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨Z2369,(R Z7523 u104 104),Z2369,Z2369⟩,Z3187⟩,⟨⟨(R u65 Z866 65),(R Z5470 u86 86),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1759,(R (R Z6850 u4 4) u68 68),Z1759,Z1759⟩,⟨Z2552,(R Z7814 u104 104),Z2552,Z2552⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3726,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1187 85),(R (R Z5870 u56 56) u120 120),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1973 37),Z7008,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z481,Z4563,Z481,Z481⟩,⟨(R u91 Z1426 91),(R (R Z6721 u4 4) u68 68),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2234,Z7251,Z2234,Z2234⟩,(R u121 Z2980 121)⟩,⟨⟨Z686,(R (R (R Z5153 u56 56) u78 78) u120 120),Z686,Z686⟩,⟨(R u91 Z1596 91),(R (R Z6789 u4 4) u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2421,(R Z7661 u104 104),Z2421,Z2421⟩,Z3209⟩,⟨⟨Z923,Z5599,Z923,Z923⟩,⟨Z1817,(R (R (R Z6867 u4 4) u68 68) u108 108),Z1817,Z1817⟩,Z2580,Z3420⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3757,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5974 u4 4) u68 68),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2102 121),Z7048,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z2800 u120 120)⟩,⟨⟨(R u91 Z544 91),Z4981,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1496,(R (R Z6738 u4 4) u68 68),Z1496,Z1496⟩,⟨(R u37 Z2285 37),(R Z7375 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3074⟩,⟨⟨Z752,(R (R Z5294 u56 56) u120 120),Z752,Z752⟩,⟨Z1643,(R (R Z6818 u4 4) u68 68),Z1643,Z1643⟩,⟨Z2443,(R Z7742 u104 104),Z2443,Z2443⟩,Z3263⟩,⟨⟨(R u91 Z979 91),Z5691,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R Z6883 u4 4) u68 68),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,Z2606,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),Z5771,(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R u101 Z1899 101),Z6935,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2662⟩,⟨⟨(R u8 Z355 8),Z3833,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1357,(R (R Z6024 u4 4) u68 68),Z1357,Z1357⟩,⟨Z2162,Z7133,Z2162,Z2162⟩,(R Z2856 u120 120)⟩,⟨⟨Z618,(R (R Z5090 u78 78) u86 86),Z618,Z618⟩,⟨Z1520,(R (R Z6759 u4 4) u68 68),Z1520,Z1520⟩,⟨Z2341,(R Z7468 u108 108),Z2341,Z2341⟩,(R u121 Z3150 121)⟩,⟨⟨Z813,(R Z5441 u86 86),Z813,Z813⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6838 u4 4) u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z7798 u104 104) u108 108),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3666,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1168,(R (R Z5843 u56 56) u120 120),Z1168,Z1168⟩,⟨(R u101 Z1939 101),Z6983,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2697⟩,⟨⟨(R u65 Z437 65),Z3890,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1391 91),Z6580,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2219 u108 108),Z7169,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2943 121)⟩,⟨⟨Z674,(R Z5126 u78 78),Z674,Z674⟩,⟨(R u27 Z1558 27),(R (R Z6776 u4 4) u68 68),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2379 u78 78),(R Z7540 u104 104),(R Z2379 u78 78),(R Z2379 u78 78)⟩,Z3196⟩,⟨⟨Z888,(R Z5492 u86 86),Z888,Z888⟩,⟨Z1763,(R (R Z6854 u4 4) u68 68),Z1763,Z1763⟩,⟨Z2557,(R Z7822 u108 108),Z2557,Z2557⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3742,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,(R (R Z5955 u4 4) u68 68),Z1193,Z1193⟩,⟨(R u101 Z1997 101),(R Z7012 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z500,Z4671,Z500,Z500⟩,⟨(R u91 Z1430 91),(R (R Z6725 u4 4) u68 68),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2239,(R Z7267 u104 104),Z2239,Z2239⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z690,(R Z5163 u78 78),Z690,Z690⟩,⟨Z1616,(R (R Z6794 u4 4) u68 68),Z1616,Z1616⟩,⟨Z2431,(R Z7665 u104 104),Z2431,Z2431⟩,Z3219⟩,⟨⟨(R Z930 u86 86),(R (R Z5613 u56 56) u120 120),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1821,(R (R Z6871 u4 4) u68 68),Z1821,Z1821⟩,Z2584,Z3443⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3795,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5986 u4 4) u68 68),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2118,Z7070,Z2118,Z2118⟩,(R Z2804 u86 86)⟩,⟨⟨(R u91 Z554 91),Z5014,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1503,(R (R Z6742 u4 4) u68 68),Z1503,Z1503⟩,⟨(R u37 Z2294 37),Z7432,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R Z3099 u108 108)⟩,⟨⟨Z757,(R (R (R Z5323 u56 56) u86 86) u120 120),Z757,Z757⟩,⟨Z1648,(R (R (R Z6822 u4 4) u68 68) u108 108),Z1648,Z1648⟩,⟨Z2447,(R Z7747 u104 104),Z2447,Z2447⟩,Z3268⟩,⟨⟨Z1002,(R (R Z5713 u56 56) u120 120),Z1002,Z1002⟩,⟨(R u37 Z1875 37),Z6892,(R u37 Z1875 37),(R u37 Z1875 37)⟩,Z2627,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1106,(R (R Z5775 u56 56) u120 120),Z1106,Z1106⟩,⟨(R u37 Z1907 37),Z6940,(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R Z2670 u56 56)⟩,⟨⟨(R u8 Z362 8),Z3841,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u91 Z1378 91),(R Z6138 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2166 u108 108),Z7142,(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u57 Z2929 57)⟩,⟨⟨Z642,(R (R Z5094 u78 78) u86 86),Z642,Z642⟩,⟨Z1526,(R (R Z6763 u4 4) u68 68),Z1526,Z1526⟩,⟨Z2353,Z7482,Z2353,Z2353⟩,Z3169⟩,⟨⟨(R Z826 u78 78),(R Z5461 u86 86),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1733,(R (R Z6842 u4 4) u68 68),Z1733,Z1733⟩,⟨(R u121 Z2523 121),(R Z7803 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨Z35,Z3690,Z35,Z35⟩,⟨(R u85 Z1177 85),Z5850,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1959 37),Z6995,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u37 Z2703 37)⟩,⟨⟨(R u65 Z450 65),(R (R Z4131 u78 78) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1397 27),(R Z6628 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2224,(R Z7194 u104 104),Z2224,Z2224⟩,(R u57 Z2953 57)⟩,⟨⟨Z678,(R Z5140 u78 78),Z678,Z678⟩,⟨(R u27 Z1572 27),(R (R Z6781 u4 4) u68 68),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2388,(R Z7544 u104 104),Z2388,Z2388⟩,Z3200⟩,⟨⟨Z901,(R Z5506 u86 86),Z901,Z901⟩,⟨Z1788,(R (R (R Z6859 u4 4) u68 68) u104 104),Z1788,Z1788⟩,Z2568,Z3385⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3747,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1232,(R (R Z5959 u4 4) u68 68),Z1232,Z1232⟩,⟨(R Z2009 u104 104),(R Z7017 u108 108),(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R Z2774 u56 56)⟩,⟨⟨(R Z507 u78 78),(R Z4910 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1470,(R (R Z6729 u4 4) u68 68),Z1470,Z1470⟩,⟨Z2243,(R Z7271 u104 104),Z2243,Z2243⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z724,(R Z5175 u78 78),Z724,Z724⟩,⟨Z1625,(R (R (R Z6798 u4 4) u68 68) u104 104),Z1625,Z1625⟩,⟨Z2435,Z7699,Z2435,Z2435⟩,Z3245⟩,⟨⟨(R Z934 u86 86),Z5640,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1829,(R (R Z6875 u4 4) u68 68),Z1829,Z1829⟩,Z2588,Z3449⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),Z3813,(R (R (R Z296 u69 69) u72 72) u86 86),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨Z1327,(R (R Z5996 u4 4) u68 68),Z1327,Z1327⟩,⟨Z2129,Z7085,Z2129,Z2129⟩,Z2824⟩,⟨⟨Z560,Z5022,Z560,Z560⟩,⟨Z1507,(R (R Z6746 u4 4) u68 68),Z1507,Z1507⟩,⟨(R u101 Z2310 101),Z7451,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3103 u108 108)⟩,⟨⟨Z761,(R (R Z5378 u56 56) u120 120),Z761,Z761⟩,⟨Z1652,(R (R Z6826 u4 4) u68 68),Z1652,Z1652⟩,⟨Z2451,(R Z7771 u104 104),Z2451,Z2451⟩,Z3277⟩,⟨⟨Z1022,Z5736,Z1022,Z1022⟩,⟨(R u37 Z1881 37),Z6898,(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2641,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1110,(R (R Z5783 u56 56) u120 120),Z1110,Z1110⟩,⟨(R u37 Z1911 37),(R Z6951 u104 104),(R u37 Z1911 37),(R u37 Z1911 37)⟩,Z2676⟩,⟨⟨(R u8 Z369 8),Z3862,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u91 Z1382 91),Z6164,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2171,(R Z7149 u104 104),Z2171,Z2171⟩,(R u121 Z2933 121)⟩,⟨⟨Z660,(R (R Z5099 u78 78) u86 86),Z660,Z660⟩,⟨Z1539,(R (R Z6768 u4 4) u68 68),Z1539,Z1539⟩,⟨Z2358,Z7506,Z2358,Z2358⟩,Z3175⟩,⟨⟨Z830,(R Z5465 u86 86),Z830,Z830⟩,⟨Z1751,(R (R Z6846 u4 4) u68 68),Z1751,Z1751⟩,⟨Z2541,(R Z7809 u104 104),Z2541,Z2541⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3696,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1182,(R (R Z5858 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u37 Z1969 37),Z7003,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u37 Z2714 37)⟩,⟨⟨Z472,(R Z4331 u86 86),Z472,Z472⟩,⟨(R u91 Z1422 91),(R (R Z6716 u4 4) u68 68),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2230,Z7242,Z2230,Z2230⟩,(R u121 Z2976 121)⟩,⟨⟨Z682,(R Z5148 u78 78),Z682,Z682⟩,⟨(R u91 Z1586 91),(R (R (R Z6785 u4 4) u68 68) u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2407,Z7647,Z2407,Z2407⟩,Z3204⟩,⟨⟨Z908,(R (R Z5582 u56 56) u120 120),Z908,Z908⟩,⟨Z1812,(R (R (R Z6863 u4 4) u68 68) u108 108),Z1812,Z1812⟩,Z2574,Z3412⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3753,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R Z5969 u4 4) u68 68),(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨(R u57 Z2067 57),Z7037,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2778⟩,⟨⟨(R Z511 u78 78),(R Z4914 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u85 Z1482 85),(R (R Z6733 u4 4) u68 68),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2249,(R Z7354 u104 104),Z2249,Z2249⟩,Z3064⟩,⟨⟨Z731,(R (R (R Z5188 u56 56) u78 78) u120 120),Z731,Z731⟩,⟨Z1635,(R (R Z6802 u4 4) u68 68),Z1635,Z1635⟩,⟨Z2439,Z7704,Z2439,Z2439⟩,Z3258⟩,⟨⟨(R u91 Z967 91),Z5656,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1847,(R (R Z6879 u4 4) u68 68),Z1847,Z1847⟩,Z2592,Z3472⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3818,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1345,(R (R (R Z6000 u4 4) u68 68) u104 104),Z1345,Z1345⟩,⟨Z2135,Z7091,Z2135,Z2135⟩,(R Z2831 u56 56)⟩,⟨⟨Z581,Z5039,Z581,Z581⟩,⟨Z1511,(R (R Z6750 u4 4) u68 68),Z1511,Z1511⟩,⟨(R u101 Z2317 101),Z7457,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z770,(R (R Z5412 u56 56) u120 120),Z770,Z770⟩,⟨Z1656,(R (R Z6830 u4 4) u68 68),Z1656,Z1656⟩,⟨Z2455,Z7784,Z2455,Z2455⟩,(R Z3289 u56 56)⟩,⟨⟨Z1033,(R (R Z5749 u56 56) u120 120),Z1033,Z1033⟩,⟨(R u37 Z1888 37),Z6906,(R u37 Z1888 37),(R u37 Z1888 37)⟩,Z2646,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1041 u68 68),Z5765,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u101 Z1895 101),Z6920,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2656⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3824,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1354,(R (R Z6016 u4 4) u68 68),Z1354,Z1354⟩,⟨Z2152,(R Z7121 u108 108),Z2152,Z2152⟩,(R Z2853 u120 120)⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z5078 u78 78),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1517,(R (R (R Z6756 u4 4) u68 68) u104 104),Z1517,Z1517⟩,⟨Z2332,(R Z7465 u104 104),Z2332,Z2332⟩,(R u121 Z3142 121)⟩,⟨⟨(R u8 Z785 8),(R Z5435 u86 86),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6835 u4 4) u68 68),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7794,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1115,(R (R Z5819 u56 56) u120 120),Z1115,Z1115⟩,⟨(R u101 Z1936 101),Z6976,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R Z2694 u120 120)⟩,⟨⟨(R u1 Z415 1),Z3881,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1388 91),(R Z6538 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2207,Z7165,Z2207,Z2207⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z670 u69 69),(R Z5116 u78 78),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R Z6773 u4 4) u68 68),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2376,(R Z7531 u104 104),Z2376,Z2376⟩,Z3192⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5475 u86 86),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1760,(R (R Z6851 u4 4) u68 68),Z1760,Z1760⟩,⟨Z2553,(R Z7815 u104 104),Z2553,Z2553⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3727,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1188 85),(R (R Z5871 u56 56) u120 120),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1974 37),(R (R Z7009 u104 104) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u101 Z2738 101)⟩,⟨⟨Z484,(R (R Z4575 u56 56) u120 120),Z484,Z484⟩,⟨(R u91 Z1427 91),(R (R Z6722 u4 4) u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2236,Z7260,Z2236,Z2236⟩,(R u121 Z2981 121)⟩,⟨⟨Z687,(R Z5154 u78 78),Z687,Z687⟩,⟨(R u91 Z1597 91),(R (R Z6790 u4 4) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2427,(R Z7662 u104 104),Z2427,Z2427⟩,Z3210⟩,⟨⟨Z924,Z5601,Z924,Z924⟩,⟨Z1818,(R (R (R Z6868 u4 4) u68 68) u108 108),Z1818,Z1818⟩,Z2581,Z3428⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3763,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5976 u4 4) u68 68),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2106 121),Z7049,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z2801 u86 86) u120 120)⟩,⟨⟨(R u91 Z546 91),Z5003,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1500,(R (R Z6739 u4 4) u68 68),Z1500,Z1500⟩,⟨(R u37 Z2287 37),(R Z7376 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3076⟩,⟨⟨Z753,(R (R Z5308 u56 56) u120 120),Z753,Z753⟩,⟨Z1644,(R (R Z6819 u4 4) u68 68),Z1644,Z1644⟩,⟨Z2444,(R Z7743 u104 104),Z2444,Z2444⟩,Z3264⟩,⟨⟨(R u91 Z980 91),(R (R Z5694 u56 56) u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),Z6884,(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,Z2621,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z5772,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u101 Z1901 101),Z6936,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2663⟩,⟨⟨(R u8 Z356 8),Z3835,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1358,(R Z6070 u104 104),Z1358,Z1358⟩,⟨Z2163,Z7134,Z2163,Z2163⟩,(R Z2857 u120 120)⟩,⟨⟨Z621,(R (R Z5091 u78 78) u86 86),Z621,Z621⟩,⟨Z1521,(R (R Z6760 u4 4) u68 68),Z1521,Z1521⟩,⟨Z2350,(R Z7469 u108 108),Z2350,Z2350⟩,Z3158⟩,⟨⟨Z822,(R Z5442 u86 86),Z822,Z822⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6839 u4 4) u68 68),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z7800 u104 104) u108 108),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3668,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1169 u21 21),(R (R Z5847 u56 56) u120 120),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1940 101),Z6986,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R Z2698 u120 120)⟩,⟨⟨(R u65 Z441 65),Z3891,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1392 91),Z6590,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2220 u108 108),Z7172,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2944 121)⟩,⟨⟨Z675,(R Z5127 u78 78),Z675,Z675⟩,⟨(R u27 Z1565 27),(R (R Z6777 u4 4) u68 68),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2380 u78 78),(R Z7541 u104 104),(R Z2380 u78 78),(R Z2380 u78 78)⟩,Z3197⟩,⟨⟨Z892,(R Z5493 u86 86),Z892,Z892⟩,⟨Z1765,(R (R (R (R Z6856 u4 4) u68 68) u104 104) u108 108),Z1765,Z1765⟩,⟨Z2558,(R Z7826 u108 108),Z2558,Z2558⟩,Z3380⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3743,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1194,(R (R Z5956 u4 4) u68 68),Z1194,Z1194⟩,⟨(R u101 Z1998 101),(R Z7013 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z501,(R (R Z4711 u56 56) u120 120),Z501,Z501⟩,⟨Z1446,(R (R Z6726 u4 4) u68 68),Z1446,Z1446⟩,⟨Z2240,(R Z7268 u104 104),Z2240,Z2240⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z691,(R (R (R Z5168 u56 56) u78 78) u120 120),Z691,Z691⟩,⟨Z1620,(R (R Z6795 u4 4) u68 68),Z1620,Z1620⟩,⟨Z2432,(R Z7668 u108 108),Z2432,Z2432⟩,Z3225⟩,⟨⟨(R Z931 u86 86),(R (R Z5634 u56 56) u120 120),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1823,(R (R Z6872 u4 4) u68 68),Z1823,Z1823⟩,Z2585,Z3445⟩⟩,⟨⟨⟨Z272,Z3799,Z272,Z272⟩,⟨Z1307,(R (R Z5990 u4 4) u68 68),Z1307,Z1307⟩,⟨Z2121,(R Z7074 u104 104),Z2121,Z2121⟩,(R (R Z2805 u86 86) u120 120)⟩,⟨⟨(R u91 Z555 91),Z5016,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1504,(R (R Z6743 u4 4) u68 68),Z1504,Z1504⟩,⟨Z2299,Z7435,Z2299,Z2299⟩,Z3100⟩,⟨⟨Z758,(R (R Z5348 u56 56) u120 120),Z758,Z758⟩,⟨Z1649,(R (R Z6823 u4 4) u68 68),Z1649,Z1649⟩,⟨Z2448,(R Z7751 u108 108),Z2448,Z2448⟩,Z3270⟩,⟨⟨(R Z1014 u4 4),Z5714,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1876 37),(R Z6893 u104 104),(R u37 Z1876 37),(R u37 Z1876 37)⟩,Z2630,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3639,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1107,Z5776,Z1107,Z1107⟩,⟨(R u37 Z1908 37),Z6944,(R u37 Z1908 37),(R u37 Z1908 37)⟩,(R Z2672 u56 56)⟩,⟨⟨(R u8 Z363 8),Z3854,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u91 Z1379 91),(R Z6140 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2167 u108 108),(R (R Z7145 u104 104) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,(R u121 Z2930 121)⟩,⟨⟨Z643,(R (R Z5095 u78 78) u86 86),Z643,Z643⟩,⟨Z1527,(R (R Z6764 u4 4) u68 68),Z1527,Z1527⟩,⟨Z2354,Z7501,Z2354,Z2354⟩,Z3172⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z5462 u86 86),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1734,(R (R Z6843 u4 4) u68 68),Z1734,Z1734⟩,⟨(R u121 Z2525 121),(R Z7804 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3691,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 Z1178 85),Z5851,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1960 37),Z6996,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u37 Z2706 37)⟩,⟨⟨Z455,(R Z4148 u78 78),Z455,Z455⟩,⟨(R u27 Z1399 27),(R (R Z6713 u4 4) u68 68),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2225,Z7196,Z2225,Z2225⟩,(R u121 Z2973 121)⟩,⟨⟨Z679,(R (R (R Z5144 u56 56) u78 78) u120 120),Z679,Z679⟩,⟨(R u91 Z1580 91),(R (R Z6782 u4 4) u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2403,Z7640,Z2403,Z2403⟩,Z3201⟩,⟨⟨Z904,(R Z5507 u86 86),Z904,Z904⟩,⟨Z1791,(R (R (R Z6860 u4 4) u68 68) u104 104),Z1791,Z1791⟩,Z2570,Z3386⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3749,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1248 u72 72) u86 86),(R (R Z5960 u4 4) u68 68),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R u8 Z2020 8),Z7023,(R u8 Z2020 8),(R u8 Z2020 8)⟩,(R Z2775 u56 56)⟩,⟨⟨(R Z508 u78 78),(R Z4911 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u85 Z1475 85),(R (R Z6730 u4 4) u68 68),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2244,(R Z7299 u104 104),Z2244,Z2244⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z726,(R Z5180 u78 78),Z726,Z726⟩,⟨Z1626,(R (R (R Z6799 u4 4) u68 68) u108 108),Z1626,Z1626⟩,⟨Z2436,Z7700,Z2436,Z2436⟩,Z3246⟩,⟨⟨(R Z935 u86 86),(R (R Z5649 u56 56) u120 120),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1830,(R (R Z6876 u4 4) u68 68),Z1830,Z1830⟩,Z2589,Z3452⟩⟩,⟨⟨⟨(R (R (R (R Z297 u69 69) u72 72) u78 78) u86 86),Z3814,(R (R (R (R Z297 u69 69) u72 72) u78 78) u86 86),(R (R (R (R Z297 u69 69) u72 72) u78 78) u86 86)⟩,⟨Z1329,(R (R (R Z5997 u4 4) u68 68) u104 104),Z1329,Z1329⟩,⟨Z2130,(R Z7087 u104 104),Z2130,Z2130⟩,(R Z2827 u56 56)⟩,⟨⟨Z565,Z5029,Z565,Z565⟩,⟨Z1508,(R (R Z6747 u4 4) u68 68),Z1508,Z1508⟩,⟨(R u101 Z2311 101),(R Z7453 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z764,Z5379,Z764,Z764⟩,⟨Z1653,(R (R Z6827 u4 4) u68 68),Z1653,Z1653⟩,⟨Z2452,(R Z7773 u104 104),Z2452,Z2452⟩,Z3283⟩,⟨⟨Z1026,(R (R Z5743 u56 56) u120 120),Z1026,Z1026⟩,⟨(R u37 Z1882 37),Z6899,(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2642,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1111,(R (R Z5784 u56 56) u120 120),Z1111,Z1111⟩,⟨(R u37 Z1912 37),Z6971,(R u37 Z1912 37),(R u37 Z1912 37)⟩,Z2677⟩,⟨⟨(R u8 Z373 8),Z3866,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u91 Z1383 91),Z6168,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2175,(R Z7150 u104 104),Z2175,Z2175⟩,(R u121 Z2934 121)⟩,⟨⟨(R (R Z665 u69 69) u78 78),(R (R Z5100 u78 78) u86 86),(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨(R (R Z1547 u78 78) u86 86),(R (R Z6769 u4 4) u68 68),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨Z2361,Z7509,Z2361,Z2361⟩,Z3176⟩,⟨⟨(R u1 Z833 1),(R Z5466 u86 86),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1752,(R (R Z6847 u4 4) u68 68),Z1752,Z1752⟩,⟨Z2545,(R Z7810 u104 104),Z2545,Z2545⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1183,(R (R Z5863 u56 56) u120 120),Z1183,Z1183⟩,⟨(R u37 Z1970 37),Z7004,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u101 Z2729 101)⟩,⟨⟨Z475,Z4527,Z475,Z475⟩,⟨(R u91 Z1423 91),(R (R Z6717 u4 4) u68 68),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2231,Z7244,Z2231,Z2231⟩,(R u121 Z2977 121)⟩,⟨⟨Z683,(R Z5149 u78 78),Z683,Z683⟩,⟨(R u91 Z1590 91),(R (R (R Z6786 u4 4) u68 68) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2409,Z7648,Z2409,Z2409⟩,Z3206⟩,⟨⟨Z909,Z5587,Z909,Z909⟩,⟨Z1813,(R (R (R Z6864 u4 4) u68 68) u108 108),Z1813,Z1813⟩,Z2577,Z3413⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3754,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z5970 u4 4) u68 68),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u57 Z2070 57),Z7041,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R Z2779 u56 56)⟩,⟨⟨(R u27 Z518 27),(R Z4915 u78 78),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1483,(R (R Z6734 u4 4) u68 68),Z1483,Z1483⟩,⟨Z2276,Z7365,Z2276,Z2276⟩,Z3066⟩,⟨⟨Z733,(R (R (R Z5189 u56 56) u78 78) u120 120),Z733,Z733⟩,⟨Z1640,(R (R Z6803 u4 4) u68 68),Z1640,Z1640⟩,⟨Z2440,(R Z7733 u104 104),Z2440,Z2440⟩,Z3259⟩,⟨⟨(R u91 Z971 91),Z5661,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z6880 u4 4) u68 68),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2593,Z3475⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3820,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1347,(R (R (R Z6004 u4 4) u68 68) u108 108),Z1347,Z1347⟩,⟨Z2139,Z7092,Z2139,Z2139⟩,Z2845⟩,⟨⟨Z588,Z5044,Z588,Z588⟩,⟨Z1512,(R (R Z6752 u4 4) u68 68),Z1512,Z1512⟩,⟨(R u101 Z2320 101),Z7458,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z773,(R Z5431 u86 86),Z773,Z773⟩,⟨Z1658,(R (R (R Z6831 u4 4) u68 68) u104 104),Z1658,Z1658⟩,⟨Z2464,Z7785,Z2464,Z2464⟩,(R Z3290 u56 56)⟩,⟨⟨Z1037,Z5754,Z1037,Z1037⟩,⟨(R u101 Z1889 101),(R Z6909 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2647,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3614,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 Z1079 85),Z5768,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z1896 101),(R Z6924 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2657⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3825,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1355,(R (R Z6018 u4 4) u68 68),Z1355,Z1355⟩,⟨Z2160,Z7124,Z2160,Z2160⟩,(R Z2854 u120 120)⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R (R (R Z5084 u56 56) u78 78) u120 120),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1518,(R (R (R Z6757 u4 4) u68 68) u108 108),Z1518,Z1518⟩,⟨Z2336,(R Z7466 u104 104),Z2336,Z2336⟩,(R u121 Z3143 121)⟩,⟨⟨Z800,(R Z5436 u86 86),Z800,Z800⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6836 u4 4) u68 68),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7795,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3663,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,Z5820,Z1148,Z1148⟩,⟨(R u101 Z1937 101),Z6979,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R Z2695 u120 120)⟩,⟨⟨(R u1 Z417 1),Z3883,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1389 91),(R Z6540 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2214,Z7167,Z2214,Z2214⟩,(R u121 Z2941 121)⟩,⟨⟨Z672,(R Z5119 u78 78),Z672,Z672⟩,⟨(R (R Z1552 u78 78) u86 86),(R (R Z6774 u4 4) u68 68),(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,⟨(R Z2377 u78 78),Z7536,(R Z2377 u78 78),(R Z2377 u78 78)⟩,Z3193⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z5490 u56 56) u86 86) u120 120),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1761,(R (R Z6852 u4 4) u68 68),Z1761,Z1761⟩,⟨Z2554,(R Z7817 u104 104),Z2554,Z2554⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3729,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1189 85),(R (R Z5953 u4 4) u68 68),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1995 101),(R Z7010 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u101 Z2740 101)⟩,⟨⟨Z485,(R (R Z4576 u56 56) u120 120),Z485,Z485⟩,⟨(R u91 Z1428 91),(R (R (R Z6723 u4 4) u68 68) u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2237,(R (R Z7265 u104 104) u108 108),Z2237,Z2237⟩,(R u121 Z2982 121)⟩,⟨⟨Z688,(R Z5156 u78 78),Z688,Z688⟩,⟨(R u91 Z1598 91),(R (R Z6791 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2429,(R Z7663 u104 104),Z2429,Z2429⟩,Z3211⟩,⟨⟨Z925,Z5606,Z925,Z925⟩,⟨Z1819,(R (R Z6869 u4 4) u68 68),Z1819,Z1819⟩,Z2582,Z3433⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3767,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5982 u4 4) u68 68),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2112,(R Z7060 u104 104),Z2112,Z2112⟩,(R (R Z2802 u86 86) u120 120)⟩,⟨⟨(R u91 Z548 91),Z5012,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1501,(R (R (R Z6740 u4 4) u68 68) u104 104),Z1501,Z1501⟩,⟨(R u37 Z2290 37),(R Z7426 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3089⟩,⟨⟨Z754,(R (R Z5309 u56 56) u120 120),Z754,Z754⟩,⟨Z1646,(R (R Z6820 u4 4) u68 68),Z1646,Z1646⟩,⟨Z2445,(R Z7744 u104 104),Z2445,Z2445⟩,Z3265⟩,⟨⟨Z985,(R (R Z5704 u56 56) u120 120),Z985,Z985⟩,⟨(R u37 Z1873 37),Z6886,(R u37 Z1873 37),(R u37 Z1873 37)⟩,Z2623,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3633,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),Z5773,(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6938 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2667⟩,⟨⟨(R u8 Z357 8),Z3837,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u27 Z1363 27),(R Z6072 u104 104),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2164 u108 108),Z7139,(R Z2164 u108 108),(R Z2164 u108 108)⟩,Z2858⟩,⟨⟨Z639,(R (R Z5092 u78 78) u86 86),Z639,Z639⟩,⟨Z1524,(R (R Z6761 u4 4) u68 68),Z1524,Z1524⟩,⟨Z2351,Z7474,Z2351,Z2351⟩,Z3166⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z5443 u86 86),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1712,(R (R (R Z6840 u4 4) u68 68) u104 104),Z1712,Z1712⟩,⟨Z2511,(R (R Z7801 u104 104) u108 108),Z2511,Z2511⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3670,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 Z1175 85),(R (R Z5848 u56 56) u120 120),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1941 101),Z6988,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R Z2699 u120 120)⟩,⟨⟨(R u65 Z443 65),(R (R Z4107 u56 56) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1393 91),Z6592,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2221 u108 108),(R Z7180 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2945 121)⟩,⟨⟨Z676,(R Z5136 u78 78),Z676,Z676⟩,⟨(R u27 Z1566 27),(R (R Z6778 u4 4) u68 68),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2381 u78 78),(R Z7542 u104 104),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3198⟩,⟨⟨Z896,(R (R (R Z5495 u56 56) u86 86) u120 120),Z896,Z896⟩,⟨Z1786,(R (R (R Z6857 u4 4) u68 68) u104 104),Z1786,Z1786⟩,⟨Z2559,Z7836,Z2559,Z2559⟩,Z3382⟩⟩,⟨⟨⟨Z88,Z3745,Z88,Z88⟩,⟨Z1201,(R (R Z5957 u4 4) u68 68),Z1201,Z1201⟩,⟨(R u101 Z1999 101),(R Z7014 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2753⟩,⟨⟨Z505,(R (R Z4719 u56 56) u120 120),Z505,Z505⟩,⟨Z1447,(R (R Z6727 u4 4) u68 68),Z1447,Z1447⟩,⟨Z2241,(R Z7269 u104 104),Z2241,Z2241⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z695,(R Z5172 u78 78),Z695,Z695⟩,⟨Z1621,(R (R Z6796 u4 4) u68 68),Z1621,Z1621⟩,⟨Z2433,Z7673,Z2433,Z2433⟩,Z3233⟩,⟨⟨(R Z932 u86 86),Z5636,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1824,(R (R Z6873 u4 4) u68 68),Z1824,Z1824⟩,Z2586,Z3446⟩⟩,⟨⟨⟨(R (R (R (R Z294 u69 69) u72 72) u78 78) u86 86),Z3810,(R (R (R (R Z294 u69 69) u72 72) u78 78) u86 86),(R (R (R (R Z294 u69 69) u72 72) u78 78) u86 86)⟩,⟨Z1321,(R (R Z5992 u4 4) u68 68),Z1321,Z1321⟩,⟨Z2122,Z7080,Z2122,Z2122⟩,Z2806⟩,⟨⟨(R u91 Z557 91),(R (R Z5017 u56 56) u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1505,(R (R Z6744 u4 4) u68 68),Z1505,Z1505⟩,⟨(R u101 Z2304 101),Z7438,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3101 u108 108)⟩,⟨⟨Z759,Z5376,Z759,Z759⟩,⟨Z1650,(R (R Z6824 u4 4) u68 68),Z1650,Z1650⟩,⟨Z2449,Z7756,Z2449,Z2449⟩,Z3271⟩,⟨⟨Z1016,(R (R Z5734 u56 56) u120 120),Z1016,Z1016⟩,⟨(R u37 Z1879 37),(R Z6894 u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2632,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3641,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1108,(R (R Z5779 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u37 Z1909 37),Z6947,(R u37 Z1909 37),(R u37 Z1909 37)⟩,(R Z2673 u56 56)⟩,⟨⟨(R u8 Z367 8),Z3858,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u91 Z1380 91),Z6154,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2169 u108 108),(R Z7146 u104 104),(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R u121 Z2931 121)⟩,⟨⟨Z644,(R (R Z5097 u78 78) u86 86),Z644,Z644⟩,⟨Z1530,(R (R Z6765 u4 4) u68 68),Z1530,Z1530⟩,⟨Z2355,(R Z7504 u104 104),Z2355,Z2355⟩,Z3173⟩,⟨⟨(R Z828 u72 72),(R Z5463 u86 86),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1735,(R (R Z6844 u4 4) u68 68),Z1735,Z1735⟩,⟨(R u121 Z2529 121),(R Z7806 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3692,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1180,Z5852,Z1180,Z1180⟩,⟨(R u37 Z1961 37),Z6997,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u37 Z2708 37)⟩,⟨⟨Z459,(R (R (R Z4175 u56 56) u78 78) u120 120),Z459,Z459⟩,⟨(R u27 Z1403 27),(R (R Z6714 u4 4) u68 68),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2228,(R Z7207 u104 104),Z2228,Z2228⟩,(R u121 Z2974 121)⟩,⟨⟨Z680,(R Z5145 u78 78),Z680,Z680⟩,⟨(R u91 Z1584 91),(R (R Z6783 u4 4) u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2404,(R Z7644 u104 104),Z2404,Z2404⟩,Z3202⟩,⟨⟨Z905,(R Z5508 u86 86),Z905,Z905⟩,⟨Z1808,(R (R (R Z6861 u4 4) u68 68) u104 104),Z1808,Z1808⟩,Z2571,Z3390⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3750,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1249 u86 86) u120 120),(R (R Z5966 u4 4) u68 68),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R u8 Z2029 8),Z7027,(R u8 Z2029 8),(R u8 Z2029 8)⟩,(R Z2776 u56 56)⟩,⟨⟨Z509,(R Z4912 u78 78),Z509,Z509⟩,⟨Z1476,(R (R Z6731 u4 4) u68 68),Z1476,Z1476⟩,⟨Z2245,(R Z7312 u104 104),Z2245,Z2245⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z727,(R (R (R Z5183 u56 56) u78 78) u120 120),Z727,Z727⟩,⟨Z1630,(R (R Z6800 u4 4) u68 68),Z1630,Z1630⟩,⟨Z2437,Z7702,Z2437,Z2437⟩,Z3247⟩,⟨⟨(R u27 Z941 27),Z5651,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1832,(R (R Z6877 u4 4) u68 68),Z1832,Z1832⟩,Z2590,Z3456⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z3816,(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,⟨Z1330,(R (R (R Z5998 u4 4) u68 68) u104 104),Z1330,Z1330⟩,⟨Z2132,(R Z7088 u108 108),Z2132,Z2132⟩,(R Z2829 u56 56)⟩,⟨⟨Z569,Z5033,Z569,Z569⟩,⟨Z1509,(R (R Z6748 u4 4) u68 68),Z1509,Z1509⟩,⟨(R u101 Z2313 101),(R Z7454 u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3111 57)⟩,⟨⟨Z765,(R (R Z5404 u56 56) u120 120),Z765,Z765⟩,⟨Z1654,(R (R Z6828 u4 4) u68 68),Z1654,Z1654⟩,⟨Z2453,(R Z7774 u104 104),Z2453,Z2453⟩,(R Z3285 u56 56)⟩,⟨⟨Z1028,(R (R Z5747 u56 56) u120 120),Z1028,Z1028⟩,⟨(R u37 Z1883 37),Z6902,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2644,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1112,(R (R Z5785 u56 56) u120 120),Z1112,Z1112⟩,⟨(R u37 Z1913 37),Z6972,(R u37 Z1913 37),(R u37 Z1913 37)⟩,Z2688⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3868,(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨(R u91 Z1384 91),(R Z6264 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2177,(R Z7151 u104 104),Z2177,Z2177⟩,(R u121 Z2936 121)⟩,⟨⟨(R (R Z666 u69 69) u78 78),(R (R Z5101 u78 78) u86 86),(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,⟨(R Z1548 u86 86),(R (R Z6770 u4 4) u68 68),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2366,Z7513,Z2366,Z2366⟩,Z3178⟩,⟨⟨(R u65 Z859 65),(R Z5468 u86 86),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1753,(R (R (R Z6848 u4 4) u68 68) u104 104),Z1753,Z1753⟩,⟨Z2547,(R Z7811 u104 104),Z2547,Z2547⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1184,(R (R Z5864 u56 56) u120 120),Z1184,Z1184⟩,⟨(R u37 Z1971 37),Z7006,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u101 Z2732 101)⟩,⟨⟨Z478,(R (R Z4539 u56 56) u120 120),Z478,Z478⟩,⟨(R u91 Z1424 91),(R (R Z6719 u4 4) u68 68),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2232,(R Z7249 u104 104),Z2232,Z2232⟩,(R u121 Z2978 121)⟩,⟨⟨Z684,(R Z5151 u78 78),Z684,Z684⟩,⟨(R u91 Z1591 91),(R (R Z6787 u4 4) u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2415,(R Z7653 u108 108),Z2415,Z2415⟩,Z3207⟩,⟨⟨Z913,Z5591,Z913,Z913⟩,⟨Z1814,(R (R (R Z6865 u4 4) u68 68) u108 108),Z1814,Z1814⟩,Z2578,Z3415⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3755,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R Z5971 u4 4) u68 68),(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨(R u121 Z2093 121),Z7042,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2784⟩,⟨⟨Z534,(R (R (R Z4962 u56 56) u86 86) u120 120),Z534,Z534⟩,⟨(R u85 Z1487 85),(R (R Z6736 u4 4) u68 68),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u37 Z2278 37),(R Z7371 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3069⟩,⟨⟨Z739,(R Z5190 u78 78),Z739,Z739⟩,⟨Z1641,(R (R Z6804 u4 4) u68 68),Z1641,Z1641⟩,⟨Z2441,(R Z7734 u108 108),Z2441,Z2441⟩,Z3260⟩,⟨⟨(R u91 Z973 91),(R (R Z5668 u56 56) u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R Z6881 u4 4) u68 68),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,Z2594,Z3489⟩⟩,⟨⟨⟨Z326,Z3821,Z326,Z326⟩,⟨Z1350,(R (R Z6009 u4 4) u68 68),Z1350,Z1350⟩,⟨Z2143,(R Z7110 u104 104),Z2143,Z2143⟩,Z2847⟩,⟨⟨Z592,(R (R Z5053 u56 56) u120 120),Z592,Z592⟩,⟨Z1513,(R (R Z6753 u4 4) u68 68),Z1513,Z1513⟩,⟨(R u101 Z2322 101),(R (R Z7461 u104 104) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z775,(R Z5432 u86 86),Z775,Z775⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z6832 u4 4) u68 68) u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2465,Z7786,Z2465,Z2465⟩,Z3291⟩,⟨⟨(R Z1038 u68 68),(R (R Z5757 u56 56) u120 120),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u101 Z1891 101),Z6911,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2649,Z3595⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33040 ok33040)
