import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s26805 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224555201) (lf 57349) (lf 57349)) (node (lf 1384489) (lf 1135014321366990912) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 9371954901322555981888) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474179749) (lf 120958896275516) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10268778631) (lf 3359035) (lf 10268778631) (lf 10268778631)) (node (lf 97318524477583) (lf 1008916277895102488) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966972615) (lf 127552476479496) (lf 14966972615) (lf 14966972615)) (lf 59930565189677)) (node (node (lf 12147957893) (lf 3391859) (lf 12147957893) (lf 12147957893)) (node (lf 16711622837) (lf 9150539909450900865052) (lf 16711622837) (lf 16711622837)) (node (lf 6510256153) (lf 122055320911886) (lf 6510256153) (lf 6510256153)) (lf 1153051262549885104)) (node (node (lf 52228882882575) (lf 1008893187278503966) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341883) (lf 8486511172588747358248) (lf 8523341883) (lf 8523341883)) (node (lf 140202699612319) (lf 127555966140476) (lf 140202699612319) (lf 140202699612319)) (lf 68727329366109))) (node (node (node (lf 1204359) (lf 3326217) (lf 1204359) (lf 1204359)) (node (lf 101716705222821) (lf 1026937276360065108) (lf 101716705222821) (lf 101716705222821)) (node (lf 1044949476249731208) (lf 1117018065336205412) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13208364209366475784230) (lf 122059750096976) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 1155085) (lf 3342661) (lf 1155085) (lf 1155085)) (node (lf 1369121227842879528) (lf 9371657643955939688476) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 15101206733) (lf 78074720927756) (lf 15101206733) (lf 15101206733)) (lf 16980484269)) (node (node (lf 10268893319) (lf 3383707) (lf 10268893319) (lf 10268893319)) (node (lf 137451705696443) (lf 9372062967922403770396) (lf 137451705696443) (lf 137451705696443)) (node (lf 14698569883) (lf 103364428267546) (lf 14698569883) (lf 14698569883)) (lf 8121131061)) (node (node (lf 11208532131) (lf 1135014319756378152) (lf 11208532131) (lf 11208532131)) (node (lf 70922862567473) (lf 1026930677746794540) (lf 70922862567473) (lf 70922862567473)) (node (lf 70925010329681) (lf 130855172161606) (lf 70925010329681) (lf 70925010329681)) (lf 139104664527037))) (node (node (node (lf 11074084997) (lf 3375389) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 1135030264486920288) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794243) (lf 9150621011627589025888) (lf 1794243) (lf 1794243)) (node (lf 57731273498665) (lf 8707854091473201627184) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7600842271574514024582) (lf 3342673) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1482805) (lf 7822194192156302082076) (lf 1482805) (lf 1482805)) (node (lf 5704933445) (lf 96766418878476) (lf 5704933445) (lf 5704933445)) (lf 16040911023)) (node (node (lf 32437673631771) (lf 1008913529116033048) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738221977629) (lf 900825489194090526) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053766869) (lf 103365099356196) (lf 139103053766869) (lf 139103053766869)) (lf 16443416757)) (node (node (lf 95119098552483) (lf 109962840858670) (lf 95119098552483) (lf 95119098552483)) (node (lf 1153027620096901296) (lf 1135017068938100782) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7181492323) (lf 130857453863016) (lf 7181492323) (lf 7181492323)) (lf 140203773386943))) (node (node (node (lf 4765048839) (lf 3211569) (lf 4765048839) (lf 4765048839)) (node (lf 130304812884133) (lf 6641539518842936737816) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898083468) (lf 107761266884616) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136904835899561) (lf 9445723872015111913552) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1204243) (lf 3359079) (lf 1204243) (lf 1204243)) (node (lf 1564823) (lf 900822190524940316) (lf 1564823) (lf 1564823)) (node (lf 52232641470535) (lf 108861181181966) (lf 52232641470535) (lf 52232641470535)) (lf 16040730801)) (node (node (lf 51131384569869) (lf 1008892087766876188) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472885) (lf 8264979106917989695528) (lf 139101174472885) (lf 139101174472885)) (node (lf 69825498701855) (lf 1900648) (lf 69825498701855) (lf 69825498701855)) (lf 8523833403)) (node (node (lf 8412526040113556504708) (lf 109964250529850) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377215173) (lf 8265105217603160948794) (lf 125908377215173) (lf 125908377215173)) (node (lf 64328745918533) (lf 8191147092427720228900) (lf 64328745918533) (lf 64328745918533)) (lf 70926620958785)))) (node (node (node (node (lf 90119) (lf 17248821441) (lf 90119) (lf 90119)) (node (lf 26940786647049) (lf 123158725222496) (lf 26940786647049) (lf 26940786647049)) (node (lf 110514274869385) (lf 1008922878186094676) (lf 110514274869385) (lf 110514274869385)) (node (lf 134705543946405) (lf 130854501072956) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 92919001325701) (lf 3522875) (lf 92919001325701) (lf 92919001325701)) (node (lf 131404458745999) (lf 8265096191712208519192) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966972559) (lf 8560081958509419560968) (lf 14966972559) (lf 14966972559)) (lf 1639370194860933164)) (node (node (lf 810733705035399300) (lf 3408249) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12416524441) (lf 9298122869240100470812) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 8781442890692871716878) (lf 1794139) (lf 1794139)) (lf 1007699)) (node (node (lf 87421577519247) (lf 1144021518340046878) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575611) (lf 9298275998224501112872) (lf 12953575611) (lf 12953575611)) (node (lf 140202699514015) (lf 114362363281476) (lf 140202699514015) (lf 140202699514015)) (lf 114852675792889672658288700))) (node (node (node (lf 1335443) (lf 3260685) (lf 1335443) (lf 1335443)) (node (lf 128105521160357) (lf 1144030866671910996) (lf 128105521160357) (lf 128105521160357)) (node (lf 647179) (lf 1144040762612105318) (lf 647179) (lf 647179)) (node (lf 131407277777063) (lf 130856648556636) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9887652997285959254020) (lf 3260743) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879702701) (lf 900812294920142876) (lf 11879702701) (lf 11879702701)) (node (lf 1712329) (lf 1146892) (lf 1712329) (lf 1712329)) (lf 9298226494919463764140)) (node (node (lf 10671546503) (lf 3277185) (lf 10671546503) (lf 10671546503)) (node (lf 1548349) (lf 9150341752166807830558) (lf 1548349) (lf 1548349)) (node (lf 68725987057755) (lf 127553684439066) (lf 68725987057755) (lf 68725987057755)) (lf 7852564565)) (node (node (lf 1351717) (lf 109964250415148) (lf 1351717) (lf 1351717)) (node (lf 11806492703664705601584) (lf 8265105209906579554348) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 8657838161) (lf 130855843250256) (lf 8657838161) (lf 8657838161)) (lf 9445872513900345131196))) (node (node (node (lf 13221601413) (lf 3490079) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416781) (lf 1135032463510175844) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925259) (lf 9372081021903331885156) (lf 1925259) (lf 1925259)) (node (lf 1621353597059760168) (lf 8560280145480326545468) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 11879440521) (lf 3178845) (lf 11879440521) (lf 11879440521)) (node (lf 103916265447589) (lf 9371720694350722990108) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308438262509879364) (lf 122055186694156) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 140203773485231)) (node (node (lf 85232590957989897410068490) (lf 1135014318682636312) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 68723839311901) (lf 8412724190796216795166) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890928797) (lf 122056797306916) (lf 123709890928797) (lf 123709890928797)) (lf 8121032761)) (node (node (lf 125905692565667) (lf 1008913530592428078) (lf 125905692565667) (lf 125905692565667)) (node (lf 811075) (lf 8264979113515059462196) (lf 811075) (lf 811075)) (node (lf 15369789603) (lf 140753461313646) (lf 15369789603) (lf 15369789603)) (lf 1153061708313116862))) (node (node (node (lf 13355786375) (lf 3326257) (lf 13355786375) (lf 13355786375)) (node (lf 1062946280693858444) (lf 8264898033328603856920) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449747535) (lf 127552476479496) (lf 7449747535) (lf 7449747535)) (node (lf 136904835670185) (lf 9445732885811436437596) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1728659) (lf 3211625) (lf 1728659) (lf 1728659)) (node (lf 4362543157) (lf 9150422815860589019164) (lf 4362543157) (lf 4362543157)) (node (lf 122060220809414) (lf 127552879132686) (lf 122060220809414) (lf 122060220809414)) (lf 17248919761)) (node (node (lf 14832345243) (lf 1116978478823964700) (lf 14832345243) (lf 14832345243)) (node (lf 139100905971885) (lf 8265006128515753967656) (lf 139100905971885) (lf 139100905971885)) (node (lf 105785658228184424664186958) (lf 107763951239216) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 16980598971)) (node (node (lf 6912548903) (lf 1116994971498381370) (lf 6912548903) (lf 6912548903)) (node (lf 8412670170696942895236) (lf 9298167921729048674362) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 107598678076773038304034852) (lf 103365904662576) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 14167680481138641207360)))) (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (node (lf 57727649128457) (lf 126457260564582) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035269) (lf 1008923977697722454) (lf 128107132035269) (lf 128107132035269)) (node (lf 9003056068993060733092) (lf 120959433146436) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 110512261243017) (lf 3440961) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071961176731410574) (lf 8412724187497681911832) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 184724396580942) (lf 9445615746041636225032) (lf 184724396580942) (lf 184724396580942)) (lf 15906726117)) (node (node (lf 954862087519223940) (lf 3539321) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1531963) (lf 9150593952646429409308) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 8781587005880947834894) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2007251)) (node (node (lf 122606218043535) (lf 878307491728326696) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325103) (lf 8264952087519248678956) (lf 12819325103) (lf 12819325103)) (node (lf 9371954918371161129118) (lf 129755526299716) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304224768221))) (node (node (node (lf 872488965) (lf 3211535) (lf 872488965) (lf 872488965)) (node (lf 128105521160329) (lf 1117010368419266646) (lf 128105521160329) (lf 128105521160329)) (node (lf 1679555) (lf 9150548947436481200212) (lf 1679555) (lf 1679555)) (node (lf 131407143297191) (lf 140753461313646) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046286980775231620) (lf 3195211) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953460911) (lf 8486258964412544385052) (lf 12953460911) (lf 12953460911)) (node (lf 6107619411) (lf 108861046964236) (lf 6107619411) (lf 6107619411)) (lf 69826438291503)) (node (node (lf 1253401) (lf 878297595049787416) (lf 1253401) (lf 1253401)) (node (lf 68723839311931) (lf 9371720695450234617886) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057693) (lf 114359544709146) (lf 68725987057693) (lf 68725987057693)) (lf 16712114405)) (node (node (lf 55528357437477) (lf 1008900883859898412) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197744829) (lf 9298167914032467279916) (lf 141300197744829) (lf 141300197744829)) (node (lf 141302345474257) (lf 129757136912476) (lf 141302345474257) (lf 141302345474257)) (lf 9445872510601273245884))) (node (node (node (lf 1105927) (lf 3375401) (lf 1105927) (lf 1105927)) (node (lf 59927477723149) (lf 1135043458626453624) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906513101) (lf 6493893499862860808200) (lf 15906513101) (lf 15906513101)) (node (lf 128108608659657) (lf 8560289157077627813956) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14026907785) (lf 3162463) (lf 14026907785) (lf 14026907785)) (node (lf 16443154597) (lf 8264925057125391384604) (lf 16443154597) (lf 16443154597)) (node (lf 134705007206597) (lf 8781496932788888633356) (lf 134705007206597) (lf 134705007206597)) (lf 17248936173)) (node (node (lf 8043492070650799079562) (lf 878300893853155356) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115557187765) (lf 900814494748737576) (lf 106115557187765) (lf 106115557187765)) (node (lf 8265136760400524181660) (lf 140748495257636) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 140754200461496)) (node (node (lf 125905424130181) (lf 878307492533633076) (lf 125905424130181) (lf 125905424130181)) (node (lf 1859779) (lf 8265006135112823734324) (lf 1859779) (lf 1859779)) (node (lf 8634112179769926238370) (lf 108862657576996) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023841377))) (node (node (node (lf 13355901063) (lf 3473717) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 9150395792063801491480) (lf 1433647) (lf 1433647)) (node (lf 5302181903) (lf 90169080578056) (lf 5302181903) (lf 5302181903)) (lf 8255283307)) (node (node (lf 12147957907) (lf 3195245) (lf 12147957907) (lf 12147957907)) (node (lf 4362543145) (lf 954873082634993692) (lf 4362543145) (lf 4362543145)) (node (lf 999917328870719638) (lf 8117306060842591354894) (lf 999917328870719638) (lf 999917328870719638)) (lf 17248886961)) (node (node (lf 12684861581) (lf 1144021518205829148) (lf 12684861581) (lf 12684861581)) (node (lf 9298010295745849426076) (lf 1026930677478359080) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 123710025195735) (lf 122057602613296) (lf 123710025195735) (lf 123710025195735)) (lf 16846250171)) (node (node (lf 11342766215) (lf 109964250579008) (lf 11342766215) (lf 11342766215)) (node (lf 12027664488512300269574) (lf 9298276008120105762874) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 130307497681093) (lf 120958090969136) (lf 130307497681093) (lf 130307497681093)) (lf 17249067233)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 97318121824421) (lf 139651400097918) (lf 97318121824421) (lf 97318121824421)) (node (lf 936859236700815496) (lf 1117015866312949856) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 61029942616135) (lf 114362497499206) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 221195) (lf 3195205) (lf 221195) (lf 221195)) (node (lf 35737416622125) (lf 7822131141761518780444) (lf 35737416622125) (lf 35737416622125)) (node (lf 22549364817) (lf 8707854069482969071624) (lf 22549364817) (lf 22549364817)) (lf 16980484325)) (node (node (lf 5838675991) (lf 3391869) (lf 5838675991) (lf 5838675991)) (node (lf 138001528627387) (lf 9150611967044938924060) (lf 138001528627387) (lf 138001528627387)) (node (lf 14832853147) (lf 9445777878926756741134) (lf 14832853147) (lf 14832853147)) (lf 137455329886418)) (node (node (lf 999903581552459926) (lf 1008898681950724136) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325167) (lf 9297996777246626889772) (lf 17114325167) (lf 17114325167)) (node (lf 6510338141) (lf 120959567364166) (lf 6510338141) (lf 6510338141)) (lf 141304224653533))) (node (node (node (lf 4630618117) (lf 3391763) (lf 4630618117) (lf 4630618117)) (node (lf 8560118009301034123400) (lf 1026943873429831776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1695939) (lf 8412724221582542372950) (lf 1695939) (lf 1695939)) (node (lf 1071984270166769830) (lf 8781532981377116962864) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 9961593105864873598986) (lf 3211601) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1450157) (lf 6641602571436743295004) (lf 1450157) (lf 1450157)) (node (lf 14430134419) (lf 129751768203276) (lf 14430134419) (lf 14430134419)) (lf 13503584176538181550126)) (node (node (lf 10268893321) (lf 878307490654584856) (lf 10268893321) (lf 10268893321)) (node (lf 33539064438813) (lf 9150395795362336374814) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839492374438441861148) (lf 8560226083593100328986) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 16980549845)) (node (node (lf 88255274414894044227608610) (lf 1116999921515298860) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9445602264933595545776) (lf 8264979110216524578862) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214564942032) (lf 129757271130206) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 14093889002893577273406))) (node (node (node (lf 1543626759) (lf 3408175) (lf 1543626759) (lf 1543626759)) (node (lf 103915728511117) (lf 6862891440528599253016) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758931085) (lf 90169080578056) (lf 13758931085) (lf 13758931085)) (node (lf 15638257833) (lf 8781650087062056714310) (lf 15638257833) (lf 15638257833))) (node (node (lf 114358739894408) (lf 3342687) (lf 114358739894408) (lf 114358739894408)) (node (lf 1564857) (lf 7084360458003596869660) (lf 1564857) (lf 1564857)) (node (lf 1098999269653364932) (lf 1163278) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16040927441)) (node (node (lf 1286173) (lf 954848892238331932) (lf 1286173) (lf 1286173)) (node (lf 103916399665309) (lf 6862999535715749363752) (lf 103916399665309) (lf 103916399665309)) (node (lf 9298167940976408625308) (lf 1622086) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 8523849851)) (node (node (lf 6641602578041397330052) (lf 1116999922052169780) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1459221259480481796) (lf 8265006138411358617658) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 59930162520101) (lf 129753378816036) (lf 59930162520101) (lf 59930162520101)) (lf 70927023611969))) (node (node (node (lf 1188963496369373188) (lf 3408183) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 61027123585039) (lf 8486340027006813945880) (lf 61027123585039) (lf 61027123585039)) (node (lf 14027448519) (lf 103363220307976) (lf 14027448519) (lf 14027448519)) (lf 16040943843)) (node (node (lf 14295670931) (lf 3162479) (lf 14295670931) (lf 14295670931)) (node (lf 8120639529) (lf 1117002669220626460) (lf 8120639529) (lf 8120639529)) (node (lf 8120967255) (lf 107761669537806) (lf 8120967255) (lf 8120967255)) (lf 1153052362330144944)) (node (node (lf 990895282651873420) (lf 878300893987373086) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592287) (lf 1144024267790204968) (lf 4362592287) (lf 4362592287)) (node (lf 140202833862863) (lf 107764756545596) (lf 140202833862863) (lf 140202833862863)) (lf 68727732019293)) (node (node (lf 11745419399) (lf 1008913531800387648) (lf 11745419399) (lf 11745419399)) (node (lf 127008023044231) (lf 1135017070146060352) (lf 127008023044231) (lf 127008023044231)) (node (lf 130307766132933) (lf 130853695766576) (lf 130307766132933) (lf 130307766132933)) (lf 141304224751841))))) (node (node (node (node (node (lf 90117) (lf 17249018081) (lf 90117) (lf 90117)) (node (lf 22542605918217) (lf 1144021520621748288) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466157489704943750) (lf 9298276011418640646208) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 134706081079493) (lf 122058407919676) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 92919001325703) (lf 3391803) (lf 92919001325703) (lf 92919001325703)) (node (lf 105015240155279) (lf 1117002668952191000) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040714439) (lf 7231916385199915925512) (lf 16040714439) (lf 16040714439)) (lf 68726792478765)) (node (node (lf 14295441541) (lf 3539315) (lf 14295441541) (lf 14295441541)) (node (lf 12953526441) (lf 9298113862040845713436) (lf 12953526441) (lf 12953526441)) (node (lf 8120868889) (lf 130851414065166) (lf 8120868889) (lf 8120868889)) (lf 1007733)) (node (node (lf 52231030431759) (lf 1026927928028200990) (lf 52231030431759) (lf 52231030431759)) (node (lf 4228243487) (lf 9150593959243499175976) (lf 4228243487) (lf 4228243487)) (node (lf 140202699579599) (lf 129754989428796) (lf 140202699579599) (lf 140202699579599)) (lf 68726792364093))) (node (node (node (lf 1335431) (lf 3178765) (lf 1335431) (lf 1335431)) (node (lf 97318121808009) (lf 1117009268907638868) (lf 97318121808009) (lf 97318121808009)) (node (lf 647235) (lf 1135032463845720164) (lf 647235) (lf 647235)) (node (lf 131407277777123) (lf 127557308317776) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1206980094170578948) (lf 3162439) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1369129474381430828) (lf 6420223628153316507676) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1712333) (lf 84671790792716) (lf 1712333) (lf 1712333)) (lf 15906480301)) (node (node (lf 14429659287) (lf 3408255) (lf 14429659287) (lf 14429659287)) (node (lf 1126004373065261210) (lf 6862945487022662680606) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16846119067) (lf 107762474844186) (lf 16846119067) (lf 16846119067)) (lf 8389566565)) (node (node (lf 15235063971) (lf 1144021519011135528) (lf 15235063971) (lf 15235063971)) (node (lf 11806208975238779568176) (lf 1144024268058640428) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510321745) (lf 140750776959046) (lf 6510321745) (lf 6510321745)) (lf 139104664395965))) (node (node (node (lf 13221568645) (lf 3490077) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416805) (lf 1144037459983581280) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925315) (lf 9298276029010826690656) (lf 1925315) (lf 1925315)) (node (lf 66527500754985) (lf 8781641067768174051376) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9597722761) (lf 3490133) (lf 9597722761) (lf 9597722761)) (node (lf 11363716799950966136868) (lf 8264916049926136627228) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 51132995625029) (lf 103363488743436) (lf 51132995625029) (lf 51132995625029)) (lf 17114718415)) (node (node (lf 50029859659795) (lf 1026927927625547800) (lf 50029859659795) (lf 50029859659795)) (node (lf 68723839311925) (lf 963880282023968798) (lf 68723839311925) (lf 68723839311925)) (node (lf 121510733455517) (lf 107763145932836) (lf 121510733455517) (lf 121510733455517)) (lf 9298276040562678857908)) (node (node (lf 99517145063587) (lf 109964250431534) (lf 99517145063587) (lf 99517145063587)) (node (lf 565315) (lf 1144024268192858158) (lf 565315) (lf 565315)) (node (lf 6913024035) (lf 140753058660456) (lf 6913024035) (lf 6913024035)) (lf 1153061709118554334))) (node (node (node (lf 9597689991) (lf 3244337) (lf 9597689991) (lf 9597689991)) (node (lf 130303739076749) (lf 6862900447727854010392) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 108860778528776) (lf 1695823) (lf 1695823)) (node (lf 16712016073) (lf 8781650092559614853200) (lf 16712016073) (lf 16712016073))) (node (node (lf 1234031379621265427) (lf 3408231) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 1368215) (lf 7822257242551085383708) (lf 1368215) (lf 1368215)) (node (lf 122609976631495) (lf 114358739402766) (lf 122609976631495) (lf 122609976631495)) (lf 17248919785)) (node (node (lf 1279072875734867994) (lf 1008892084880957468) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 106115557073053) (lf 8486340035802906968104) (lf 106115557073053) (lf 106115557073053)) (node (lf 52232909938719) (lf 1933420) (lf 52232909938719) (lf 52232909938719)) (lf 17114833147)) (node (node (lf 8412526040113757855876) (lf 963877535123947578) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412670172896167502018) (lf 9150548933142830039098) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 59930162274341) (lf 8117459195324550135844) (lf 59930162274341) (lf 59930162274341)) (lf 14167680482238421467232)))) (node (node (node (node (lf 155655) (lf 9482770506747171569856) (lf 155655) (lf 155655)) (node (lf 57727649128485) (lf 123158724870211) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035271) (lf 1026937276695609428) (lf 128107132035271) (lf 128107132035271)) (node (lf 9003074085041039229124) (lf 140750105870396) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11342651529) (lf 3350935) (lf 11342651529) (lf 11342651529)) (node (lf 855780697969049742) (lf 9150539907251877609496) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16040714383) (lf 7231970428395444469768) (lf 16040714383) (lf 16040714383)) (lf 1639378441399517228)) (node (node (lf 954848893111255172) (lf 3424633) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 16711622825) (lf 9371909845535072895004) (lf 16711622825) (lf 16711622825)) (node (lf 6376104027) (lf 7231970431693979353102) (lf 6376104027) (lf 6376104027)) (lf 1666398940121808978)) (node (node (lf 105014032031887) (lf 878296496611885096) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575599) (lf 9372080988917983051816) (lf 12953575599) (lf 12953575599)) (node (lf 9371954918371161194702) (lf 120959433146436) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 114852675792889672121417788))) (node (node (node (lf 1597587) (lf 3293453) (lf 1597587) (lf 1597587)) (node (lf 128104447385737) (lf 1008923973604081750) (lf 128104447385737) (lf 128104447385737)) (node (lf 876635) (lf 1144050658216755320) (lf 876635) (lf 876635)) (node (lf 128108608413863) (lf 130856782774366) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11610988677) (lf 3293511) (lf 11610988677) (lf 11610988677)) (node (lf 11879702697) (lf 7822176177757792567324) (lf 11879702697) (lf 11879702697)) (node (lf 1843409) (lf 96766418878476) (lf 1843409) (lf 1843409)) (lf 1957999)) (node (node (lf 14429708439) (lf 3309953) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026805) (lf 7895981169550786134046) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718605853) (lf 129752707727386) (lf 68725718605853) (lf 68725718605853)) (lf 7852564533)) (node (node (lf 24741763391523) (lf 954857688331354156) (lf 24741763391523) (lf 24741763391523)) (node (lf 11806492703664705568816) (lf 9371909854331165917228) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 123710025212113) (lf 140751448047696) (lf 123710025212113) (lf 123710025212113)) (lf 9445872513900345000124))) (node (node (node (lf 1351813) (lf 3195173) (lf 1351813) (lf 1351813)) (node (lf 33538124849165) (lf 1117019164512288870) (lf 33538124849165) (lf 33538124849165)) (node (lf 8634058124478226382986) (lf 9372081032898448162936) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1621361843598311464) (lf 9445777904215524180028) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 14026924169) (lf 3195229) (lf 14026924169) (lf 14026924169)) (node (lf 12416622757) (lf 6862972507520915324956) (lf 12416622757) (lf 12416622757)) (node (lf 121510330785989) (lf 129751768203276) (lf 121510330785989) (lf 121510330785989)) (lf 140203773452463)) (node (node (lf 120407194837147) (lf 1144021517937393688) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661785629) (lf 8486511167091189219358) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103322218653) (lf 127554355527716) (lf 139103322218653) (lf 139103322218653)) (lf 13872528070710125199416)) (node (node (lf 125906229436579) (lf 1026927929101942830) (lf 125906229436579) (lf 125906229436579)) (node (lf 1614019) (lf 8486340042399976734772) (lf 1614019) (lf 1614019)) (node (lf 15772475619) (lf 96768029491236) (lf 15772475619) (lf 15772475619)) (lf 1148555359906676926))) (node (node (node (lf 10134610055) (lf 3375413) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877965025420) (lf 6862972505321892069400) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5436465167) (lf 129751499767816) (lf 5436465167) (lf 5436465167)) (node (lf 9150634525732254580904) (lf 8781713149551467921500) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10403111059) (lf 3228009) (lf 10403111059) (lf 10403111059)) (node (lf 3825639465) (lf 9297996768450533867548) (lf 3825639465) (lf 3825639465)) (node (lf 122060220809366) (lf 129751902421006) (lf 122060220809366) (lf 122060220809366)) (lf 17248919729)) (node (node (lf 103914386186381) (lf 1116999920441557020) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808194401697964) (lf 9150449844055423057960) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 105784551419033653416149022) (lf 108863462883376) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 17114816747)) (node (node (lf 6912598055) (lf 1116999922454822970) (lf 6912598055) (lf 6912598055)) (node (lf 8412670172895966150788) (lf 9150611983537613340730) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307766132963) (lf 107763951239216) (lf 130307766132963) (lf 130307766132963)) (lf 17249067261)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 136352865214584) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455598217) (lf 1035945575461994582) (lf 114912455598217) (lf 114912455598217)) (node (lf 9003074083391570215076) (lf 127556503011396) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7379454317793297612932) (lf 3522881) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8781505959783715618958) (lf 8486511163792654336024) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 22549241934) (lf 8117459179931387346952) (lf 22549241934) (lf 22549241934)) (lf 16980484331)) (node (node (lf 954862087519273092) (lf 3187075) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1414197357364871227) (lf 9298167905236374257692) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14967087323) (lf 8560280120191559106574) (lf 14967087323) (lf 14967087323)) (lf 2056419)) (node (node (lf 122608365592719) (lf 109962438205480) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325087) (lf 9297969755648862617644) (lf 12819325087) (lf 12819325087)) (node (lf 9371954918370892693662) (lf 130855037943876) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 139105067180253))) (node (node (node (lf 2483101701) (lf 3244303) (lf 2483101701) (lf 2483101701)) (node (lf 6789194545579406164104) (lf 1135024766928781398) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1794253) (lf 8412724220483030745172) (lf 1794253) (lf 1794253)) (node (lf 1071984270166999238) (lf 8781496952580097933360) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1171471) (lf 3244363) (lf 1171471) (lf 1171471)) (node (lf 1450159) (lf 9150341751067296202780) (lf 1450159) (lf 1450159)) (node (lf 14430150867) (lf 120955675049996) (lf 14430150867) (lf 14430150867)) (lf 13503584176538450182222)) (node (node (lf 1677910025) (lf 878300893584719896) (lf 1677910025) (lf 1677910025)) (node (lf 33539064504365) (lf 900815593589293086) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718556701) (lf 130852219371546) (lf 68725718556701) (lf 68725718556701)) (lf 16712114389)) (node (node (lf 55528894308389) (lf 1008913530458210348) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197728433) (lf 9371954890327439704108) (lf 141300197728433) (lf 141300197728433)) (node (lf 1153045214564942032) (lf 130856648556636) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 2089087))) (node (node (node (lf 1006706695) (lf 3408169) (lf 1006706695) (lf 1006706695)) (node (lf 103915728511141) (lf 1144050657881211000) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027432077) (lf 6936615357632695353352) (lf 14027432077) (lf 14027432077)) (node (lf 128108608659625) (lf 8191291226307494019142) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14027202701) (lf 3211615) (lf 14027202701) (lf 14027202701)) (node (lf 1098981675520925860) (lf 9150368772665060474908) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14832804037) (lf 8560289126291302236172) (lf 14832804037) (lf 14832804037)) (lf 16040960209)) (node (node (lf 8043618172539944263818) (lf 878307490923020316) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557187757) (lf 8264916056523206393896) (lf 106115557187757) (lf 106115557187757)) (node (lf 9298167940976811344028) (lf 1441840) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 136905574121656)) (node (node (lf 99517413499013) (lf 109964250480692) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 9298023803242437673012) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 114360215797796) (lf 1876069) (lf 1876069)) (lf 70927023841345))) (node (node (node (lf 13356032135) (lf 3506485) (lf 13356032135) (lf 13356032135)) (node (lf 26941189316623) (lf 900822190256504856) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449862223) (lf 6936714436824497684488) (lf 7449862223) (lf 7449862223)) (lf 16040960235)) (node (node (lf 14295441555) (lf 3244397) (lf 14295441555) (lf 14295441555)) (node (lf 4362543129) (lf 1008916278163537948) (lf 4362543129) (lf 4362543129)) (node (lf 6510272597) (lf 8781388847497343172622) (lf 6510272597) (lf 6510272597)) (lf 15638077617)) (node (node (lf 14832345229) (lf 878294296917508126) (lf 14832345229) (lf 14832345229)) (node (lf 1564735) (lf 1035937876733116456) (lf 1564735) (lf 1564735)) (node (lf 140202833862875) (lf 127555160834096) (lf 140202833862875) (lf 140202833862875)) (lf 16846119099)) (node (node (lf 15503532199) (lf 954870336271843392) (lf 15503532199) (lf 15503532199)) (node (lf 12027736546106338197510) (lf 963880284305670208) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130307497681061) (lf 122057602613296) (lf 130307497681061) (lf 130307497681061)) (lf 17249067201)))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 1335429) (lf 1335429)) (node (lf 92919941079177) (lf 963886881576763476) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560226109437932765320) (lf 1135030264822464608) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 57731273252903) (lf 129755660517446) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1155211) (lf 3227973) (lf 1155211) (lf 1155211)) (node (lf 35737416622121) (lf 7895918118056491204636) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027448521) (lf 9445723832432693313544) (lf 14027448521) (lf 14027448521)) (lf 15906676941)) (node (node (lf 5838725143) (lf 3416479) (lf 5838725143) (lf 5838725143)) (node (lf 138001394393243) (lf 9298185919634883772444) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967070931) (lf 8781713106670514438158) (lf 14967070931) (lf 14967070931)) (lf 2007157)) (node (node (lf 999903581552459918) (lf 1008913530189774888) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325151) (lf 8265006130714777223212) (lf 17114325151) (lf 17114325151)) (node (lf 53332690051153) (lf 122059079008326) (lf 53332690051153) (lf 53332690051153)) (lf 141304224653501))) (node (node (node (lf 4630814725) (lf 3490073) (lf 4630814725) (lf 4630814725)) (node (lf 8560118009301034107016) (lf 1035951072684589152) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1794255) (lf 9150593984532266614870) (lf 1794255) (lf 1794255)) (node (lf 1071983720075411622) (lf 8117504237917893689392) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10671480967) (lf 3244369) (lf 10671480967) (lf 10671480967)) (node (lf 12953460905) (lf 6862963500321660567580) (lf 12953460905) (lf 12953460905)) (node (lf 14698569875) (lf 130851279847436) (lf 14698569875) (lf 14698569875)) (lf 16040943847)) (node (node (lf 12416393353) (lf 109964250251288) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860077) (lf 8264979101420431556638) (lf 68723570860077) (lf 68723570860077)) (node (lf 12839492372788973043740) (lf 9445723842328297963546) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 16980549813)) (node (node (lf 88255274378863047984037892) (lf 1135014320024813612) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231151800) (lf 8486340039101441851438) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668560) (lf 130856782774366) (lf 140752589668560) (lf 140752589668560)) (lf 14093884496544365527102))) (node (node (node (lf 2617368583) (lf 3440943) (lf 2617368583) (lf 2617368583)) (node (lf 130304812916909) (lf 900805697581842456) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906611405) (lf 1114120) (lf 15906611405) (lf 15906611405)) (node (lf 16712016101) (lf 8191345275000580702288) (lf 16712016101) (lf 16712016101))) (node (node (lf 114361021612172) (lf 3514795) (lf 114361021612172) (lf 114361021612172)) (node (lf 1515687) (lf 9150395794262824747036) (lf 1515687) (lf 1515687)) (node (lf 1761367) (lf 96766553096206) (lf 1761367) (lf 1761367)) (lf 16040927409)) (node (node (lf 33537051025421) (lf 954870333855924252) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399599773) (lf 7084360464600666636328) (lf 103916399599773) (lf 103916399599773)) (node (lf 1826911) (lf 1704016) (lf 1826911) (lf 1826911)) (lf 8389615707)) (node (node (lf 8412526040113757855906) (lf 1135014320561684532) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953940565910645915652) (lf 9298023806540972556346) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 59930430971973) (lf 130852890460196) (lf 59930430971973) (lf 59930430971973)) (lf 70926889590881))) (node (node (node (lf 1188972292462395396) (lf 3424567) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11142112670088899641358) (lf 9150422813661565763608) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14966989007) (lf 114358336749576) (lf 14966989007) (lf 14966989007)) (lf 16846282987)) (node (node (lf 10537345157) (lf 3285391) (lf 10537345157) (lf 10537345157)) (node (lf 8120639513) (lf 1135017067730141212) (lf 8120639513) (lf 8120639513)) (node (lf 6510272537) (lf 108861181181966) (lf 6510272537) (lf 6510272537)) (lf 1071986469257216176)) (node (node (lf 1302559) (lf 878307491057238046) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 8265096200508301541416) (lf 8523358271) (lf 8523358271)) (node (lf 140202833862815) (lf 108864268189756) (lf 140202833862815) (lf 140202833862815)) (lf 70926889492573)) (node (node (lf 15503581351) (lf 1026927930309902400) (lf 15503581351) (lf 15503581351)) (node (lf 8486466157489772093634) (lf 1144024269400817728) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 130307766132901) (lf 140749300564016) (lf 130307766132901) (lf 130307766132901)) (lf 141304224751809))))) (node (node (node (node (node (lf 286725) (lf 17249018049) (lf 286725) (lf 286725)) (node (lf 26940786663433) (lf 116561655914580) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614661) (lf 9372062987713613070400) (lf 114912455614661) (lf 114912455614661)) (node (lf 134706081079461) (lf 127555966140476) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 110511187370119) (lf 3440955) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403519221903) (lf 1144024266716463128) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893165199) (lf 8117360100739585015816) (lf 13893165199) (lf 13893165199)) (lf 68726792429613)) (node (node (lf 14295670937) (lf 3252619) (lf 14295670937) (lf 14295670937)) (node (lf 12953526425) (lf 9371900838335818137628) (lf 12953526425) (lf 12953526425)) (node (lf 8120967193) (lf 7231916388498450808846) (lf 8120967193) (lf 8120967193)) (lf 958563)) (node (node (lf 10551960982613777399830) (lf 1116999920575774750) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341871) (lf 9298167911833444024360) (lf 8523341871) (lf 8523341871)) (node (lf 122609976598687) (lf 130854501072956) (lf 122609976598687) (lf 122609976598687)) (lf 114852675792889672658419804))) (node (node (node (lf 1597575) (lf 3195149) (lf 1597575) (lf 1597575)) (node (lf 128104984289445) (lf 1135023663659057236) (lf 128104984289445) (lf 128104984289445)) (node (lf 745551) (lf 1144039663100477540) (lf 745551) (lf 745551)) (node (lf 128108608643271) (lf 129756331606096) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1206988890263601156) (lf 3211591) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1369129474381414440) (lf 6862945485923151052828) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15101206729) (lf 8559982881516640485388) (lf 15101206729) (lf 15101206729)) (lf 139104127590605)) (node (node (lf 10671546515) (lf 3441023) (lf 10671546515) (lf 10671546515)) (node (lf 137451571470490) (lf 900812295054360606) (lf 137451571470490) (lf 137451571470490)) (node (lf 9224371956933029675162) (lf 114359544709146) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8389566549)) (node (node (lf 15235080355) (lf 878300894926897196) (lf 15235080355) (lf 15235080355)) (node (lf 96718788228421268288241712) (lf 8265096202707324796972) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8657838173) (lf 120960238452816) (lf 8657838173) (lf 8657838173)) (lf 139104127525053))) (node (node (node (lf 1155205) (lf 3359007) (lf 1155205) (lf 1155205)) (node (lf 33538393350157) (lf 1144037463741677664) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925339) (lf 9372063005305799114848) (lf 1925339) (lf 1925339)) (node (lf 66527500738601) (lf 8560289146082511536176) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11879440525) (lf 3227993) (lf 11879440525) (lf 11879440525)) (node (lf 1387172460931514421) (lf 9150359765465805717532) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 6241820741) (lf 114358605185036) (lf 6241820741) (lf 6241820741)) (lf 17114718383)) (node (node (lf 85232590831888008332066826) (lf 1035935126880305176) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738221912093) (lf 1008916278297755678) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709890928845) (lf 108862657576996) (lf 123709890928845) (lf 123709890928845)) (lf 2039929)) (node (node (lf 125905424130211) (lf 963877534318641198) (lf 125905424130211) (lf 125905424130211)) (node (lf 581699) (lf 8486511175887282241582) (lf 581699) (lf 581699)) (node (lf 15504023779) (lf 130857722298476) (lf 15504023779) (lf 15504023779)) (lf 1153061709118554302))) (node (node (node (lf 10134560903) (lf 3260721) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884109) (lf 7895918115857467949080) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465223) (lf 120955406614536) (lf 5436465223) (lf 5436465223)) (node (lf 16712016041) (lf 9445732879214366670928) (lf 16712016041) (lf 16712016041))) (node (node (lf 1237139) (lf 3457383) (lf 1237139) (lf 1237139)) (node (lf 104465954029718) (lf 8264979100320919928860) (lf 104465954029718) (lf 104465954029718)) (node (lf 118211661586583) (lf 120955809267726) (lf 118211661586583) (lf 118211661586583)) (lf 15906709713)) (node (node (lf 10537361549) (lf 1026927927893983260) (lf 10537361549) (lf 10537361549)) (node (lf 139101174472877) (lf 9150422822457658785832) (lf 139101174472877) (lf 139101174472877)) (node (lf 69825364451359) (lf 1949806) (lf 69825364451359) (lf 69825364451359)) (lf 16980599019)) (node (node (lf 1368103) (lf 1008908580441292858) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 8486511182484352008250) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 107598678076773038304280612) (lf 8117504231320823922724) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 14167680482238421270592)))) (node (node (node (node (lf 286727) (lf 3162371) (lf 286727) (lf 286727)) (node (lf 31338833158153) (lf 123158725681248) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455614601) (lf 1135023667752697940) (lf 114912455614601) (lf 114912455614601)) (node (lf 9003074085041039229092) (lf 108864805060676) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 13490135177) (lf 3375425) (lf 13490135177) (lf 13490135177)) (node (lf 1071961176731410598) (lf 8265105198911463276568) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1712209) (lf 8560136001704948105224) (lf 1712209) (lf 1712209)) (lf 13429788191944845590572)) (node (node (lf 954862087519273106) (lf 3449251) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 16711622809) (lf 8412724189696705167388) (lf 16711622809) (lf 16711622809)) (node (lf 6241869851) (lf 8560136005003482988558) (lf 6241869851) (lf 6241869851)) (lf 2056437)) (node (node (lf 122606218076303) (lf 783718703467708456) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575583) (lf 6862999537914772619308) (lf 12953575583) (lf 12953575583)) (node (lf 8265145767599913156766) (lf 122058944790596) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 114852565098911132447113276))) (node (node (node (lf 1597603) (lf 3326221) (lf 1597603) (lf 1597603)) (node (lf 128105521225897) (lf 1008923977362178134) (lf 128105521225897) (lf 128105521225897)) (node (lf 12175328519692063621130) (lf 1144052857240010876) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 131407143526599) (lf 140752387571806) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11611119757) (lf 3342663) (lf 11611119757) (lf 11611119757)) (node (lf 11879702697) (lf 8264898035527627112476) (lf 11879702697) (lf 11879702697)) (node (lf 5839167571) (lf 103363488743436) (lf 5839167571) (lf 5839167571)) (lf 61030076833839)) (node (node (lf 14429642887) (lf 878294296514854936) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026797) (lf 8264916051025648255006) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725987057749) (lf 130852219371546) (lf 68725987057749) (lf 68725987057749)) (lf 7852433461)) (node (node (lf 55528088969251) (lf 954870334929666092) (lf 55528088969251) (lf 55528088969251)) (node (lf 11806492703664571351088) (lf 8412724198492798189612) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 141302345490653) (lf 122060555403356) (lf 141302345490653) (lf 141302345490653)) (lf 9445872513899808129212))) (node (node (node (lf 1613957) (lf 3227941) (lf 1613957) (lf 1613957)) (node (lf 59927477723173) (lf 1135033563021803622) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027432133) (lf 76974940848136) (lf 14027432133) (lf 14027432133)) (node (lf 1621361843598295080) (lf 8781713131959281877052) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 14027202703) (lf 3277149) (lf 14027202703) (lf 14027202703)) (node (lf 12685058213) (lf 900815593455075356) (lf 12685058213) (lf 12685058213)) (node (lf 14832804051) (lf 130851279847436) (lf 14832804051) (lf 14832804051)) (lf 9372022478413690945710)) (node (node (lf 102815008776339) (lf 756690508633669660) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723570810925) (lf 9150611968144450551838) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103053717661) (lf 129753378816036) (lf 139103053717661) (lf 139103053717661)) (lf 140754200461544)) (node (node (lf 95119098552453) (lf 1116999921649516590) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630403) (lf 9150422829054728552500) (lf 1630403) (lf 1630403)) (node (lf 15504007331) (lf 103365099356196) (lf 15504007331) (lf 15504007331)) (lf 2105473))) (node (node (node (lf 11208351879) (lf 3391797) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763625100) (lf 6862999526919656341528) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6375989319) (lf 130851011411976) (lf 6375989319) (lf 6375989319)) (node (lf 1925227) (lf 8707908159957497610334) (lf 1925227) (lf 1925227))) (node (node (lf 14161240211) (lf 3309929) (lf 14161240211) (lf 14161240211)) (node (lf 3825639449) (lf 8265006121918684200988) (lf 3825639449) (lf 3825639449)) (node (lf 118211594469526) (lf 130851414065166) (lf 118211594469526) (lf 118211594469526)) (lf 15906513073)) (node (node (lf 121506572230797) (lf 1134992877333479452) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298023808194401697948) (lf 9371810772940340330536) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 105785658228184424664121374) (lf 114361021104176) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 17114816731)) (node (node (lf 11342766243) (lf 1135014320964337722) (lf 11342766243) (lf 11342766243)) (node (lf 1630279) (lf 9298185936127558189114) (lf 1630279) (lf 1630279)) (node (lf 128108474425541) (lf 108863462883376) (lf 128108474425541) (lf 128108474425541)) (lf 141304359002305)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 89464347826477860678582308) (lf 138551888470140) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 128106595131529) (lf 1117010368754810966) (lf 128106595131529) (lf 128106595131529)) (node (lf 9003074085041038983332) (lf 129755526299716) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 106507) (lf 3547567) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 9150593950447406153752) (lf 1450033) (lf 1450033)) (node (lf 184724396580942) (lf 8191345235418162102280) (lf 184724396580942) (lf 184724396580942)) (lf 139104127639781)) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (node (lf 11585104751533025091610) (lf 9371954881531346681884) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14832853203) (lf 8707854072781503954958) (lf 14832853203) (lf 14832853203)) (lf 2056403)) (node (node (lf 855771350710796430) (lf 109964250382376) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325179) (lf 7084387488397454164012) (lf 17114325179) (lf 17114325179)) (node (lf 9371950412022486253726) (lf 140750642741316) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 139105067180221))) (node (node (node (lf 4630585349) (lf 3293455) (lf 4630585349) (lf 4630585349)) (node (lf 8560118009301034123428) (lf 1144031962425442390) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1925325) (lf 9150593983432754987092) (lf 1925325) (lf 1925325)) (node (lf 1071984270166999206) (lf 7305793455477668479024) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 9961593097067773902854) (lf 3342667) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12953460909) (lf 9297915703657241051164) (lf 12953460909) (lf 12953460909)) (node (lf 14698586323) (lf 122055186694156) (lf 14698586323) (lf 14698586323)) (lf 13503516619794991923246)) (node (node (lf 3825410057) (lf 837753102903230488) (lf 3825410057) (lf 3825410057)) (node (lf 33539064504349) (lf 6862999530218191224862) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839492374438441861204) (lf 8560172040397571784730) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 16712114357)) (node (node (lf 55528894341157) (lf 1026927928967725100) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197695665) (lf 9150611975841031946284) (lf 141300197695665) (lf 141300197695665)) (node (lf 123709958095056) (lf 140752253354076) (lf 123709958095056) (lf 123709958095056)) (lf 70927023726687))) (node (node (node (lf 2617319431) (lf 3457321) (lf 2617319431) (lf 2617319431)) (node (lf 97318390243469) (lf 1144052856904466556) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738501) (lf 84671522357256) (lf 14832738501) (lf 14832738501)) (node (lf 16712016103) (lf 8781587036667273412678) (lf 16712016103) (lf 16712016103))) (node (node (lf 14027202697) (lf 3277151) (lf 14027202697) (lf 14027202697)) (node (lf 516153) (lf 9297942725255005323292) (lf 516153) (lf 516153)) (node (lf 16443482325) (lf 8707863078881247084556) (lf 16443482325) (lf 16443482325)) (lf 16040960177)) (node (node (lf 8043618171440365453450) (lf 109961632899100) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557187741) (lf 8412490009113151242280) (lf 106115557187741) (lf 106115557187741)) (node (lf 9298167940976811278492) (lf 1540156) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 140754200363192)) (node (node (lf 125906229502117) (lf 1008913530995081268) (lf 125906229502117) (lf 125906229502117)) (node (lf 1459221260487139394) (lf 1144024268595511348) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 57731139264581) (lf 120957285662756) (lf 57731139264581) (lf 57731139264581)) (lf 70927023808609))) (node (node (node (lf 1122313) (lf 3522869) (lf 1122313) (lf 1122313)) (node (lf 61026184060943) (lf 7896044216647034552344) (lf 61026184060943) (lf 61026184060943)) (node (lf 6375989263) (lf 8117306057544056471560) (lf 6375989263) (lf 6375989263)) (lf 15906726115)) (node (node (lf 12147990675) (lf 3309933) (lf 12147990675) (lf 12147990675)) (node (lf 8120705081) (lf 1026930676673052700) (lf 8120705081) (lf 8120705081)) (node (lf 8120885333) (lf 96766553096206) (lf 8120885333) (lf 8120885333)) (lf 17248690353)) (node (node (lf 14832607389) (lf 878296495940796446) (lf 14832607389) (lf 14832607389)) (node (lf 4362592315) (lf 1117002670025932840) (lf 4362592315) (lf 4362592315)) (node (lf 140202833862871) (lf 129754184122416) (lf 140202833862871) (lf 140202833862871)) (lf 9372081034554964132026)) (node (node (lf 11745419427) (lf 963877535526600768) (lf 11745419427) (lf 11745419427)) (node (lf 127008023060679) (lf 1008916280579457088) (lf 127008023060679) (lf 127008023060679)) (node (lf 125909316706469) (lf 127555160834096) (lf 125909316706469) (lf 125909316706469)) (lf 141304358772929)))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 1597573) (lf 1597573)) (node (lf 128104447402149) (lf 1008922874092453972) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044945627757707400) (lf 1144037464077221984) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13208364209916567371814) (lf 130855172161606) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 1171595) (lf 3260741) (lf 1171595) (lf 1171595)) (node (lf 35737416605737) (lf 8264852999531353325596) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101206735) (lf 9445732839631948070920) (lf 15101206735) (lf 15101206735)) (lf 15906676909)) (node (node (lf 10268893331) (lf 3539325) (lf 10268893331) (lf 10268893331)) (node (lf 138001528610971) (lf 9150620974244193681436) (lf 138001528610971) (lf 138001528610971)) (node (lf 16846151899) (lf 90170288537626) (lf 16846151899) (lf 16846151899)) (lf 8389599349)) (node (node (lf 999903581552427150) (lf 1026927928699289640) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9371810785588751483038) (lf 9298023798844391161900) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6510338129) (lf 127556637229126) (lf 6510338129) (lf 6510338129)) (lf 141304224522429))) (node (node (node (lf 9463472261) (lf 3162395) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 1117015865977405536) (lf 1417261) (lf 1417261)) (node (lf 1925327) (lf 9150612004428334268512) (lf 1925327) (lf 1925327)) (node (lf 1908841) (lf 8560226095687728234544) (lf 1908841) (lf 1908841))) (node (node (lf 11745353871) (lf 3260753) (lf 11745353871) (lf 11745353871)) (node (lf 1450153) (lf 7084324429206577840156) (lf 1450153) (lf 1450153)) (node (lf 8043744303020015894674) (lf 140746884644876) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114718443)) (node (node (lf 101165338640520) (lf 954870333587488792) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723570860061) (lf 8486340030305348829214) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839492374438441811996) (lf 1343524) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 16443547861)) (node (node (lf 88255274414894044026257412) (lf 1144021519279570988) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231151792) (lf 9150422825756193669166) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140752589652176) (lf 140752387571806) (lf 140752589652176) (lf 140752589652176)) (lf 141304358887647))) (node (node (node (lf 4764852231) (lf 3506479) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577741) (lf 7895909108658213191704) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832738445) (lf 96766150443016) (lf 14832738445) (lf 14832738445)) (node (lf 15638241481) (lf 8707854109065387671632) (lf 15638241481) (lf 15638241481))) (node (node (lf 114361021612168) (lf 3391845) (lf 114361021612168) (lf 114361021612168)) (node (lf 1515671) (lf 9297969746852769595420) (lf 1515671) (lf 1515671)) (node (lf 6376054855) (lf 103363622961166) (lf 6376054855) (lf 6376054855)) (lf 17248936145)) (node (node (lf 51129237069837) (lf 963877533110681628) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557138605) (lf 7084387486198430908456) (lf 106115557138605) (lf 106115557138605)) (node (lf 69825498701911) (lf 1802332) (lf 69825498701911) (lf 69825498701911)) (lf 8389615675)) (node (node (lf 8412490009117514285188) (lf 1144021519816441908) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747322053) (lf 1008916280176803898) (lf 117111747322053) (lf 117111747322053)) (node (lf 59930430971941) (lf 7674638258362913259556) (lf 59930430971941) (lf 59930430971941)) (lf 70926889590849))) (node (node (node (lf 1188972293469052934) (lf 3473719) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 11142328850567662002214) (lf 9297996766251510611992) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16040730831) (lf 120955406614536) (lf 16040730831) (lf 16040730831)) (lf 1126030764565946594)) (node (node (lf 12147990681) (lf 3309935) (lf 12147990681) (lf 12147990681)) (node (lf 12953526453) (lf 1144024266984898588) (lf 12953526453) (lf 12953526453)) (node (lf 8120885273) (lf 114358739402766) (lf 8120885273) (lf 8120885273)) (lf 1153052362329948336)) (node (node (lf 52228882915351) (lf 109964250300446) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341807) (lf 9298113868637915480104) (lf 4228341807) (lf 4228341807)) (node (lf 140202699612375) (lf 120958896275516) (lf 140202699612375) (lf 140202699612375)) (lf 70926889492541)) (node (node (lf 15503515783) (lf 1035935129564659776) (lf 15503515783) (lf 15503515783)) (node (lf 7896134315035445444742) (lf 9150593972437638709312) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134705812644037) (lf 107764756545596) (lf 134705812644037) (lf 134705812644037)) (lf 17249050849))))) (node (node (node (node (node (lf 548869) (lf 141303956119745) (lf 548869) (lf 548869)) (node (lf 57727112241161) (lf 117661167542358) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 9372081002112122585152) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307497435301) (lf 129754989428796) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 10268778629) (lf 3506491) (lf 10268778629) (lf 10268778629)) (node (lf 131403384938639) (lf 7896161310237346398232) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040845519) (lf 8191147077034557440008) (lf 16040845519) (lf 16040845519)) (lf 1639378441399517284)) (node (node (lf 14295670941) (lf 3375481) (lf 14295670941) (lf 14295670941)) (node (lf 16711688377) (lf 8265105201110486532124) (lf 16711688377) (lf 16711688377)) (node (lf 1549291054145634328) (lf 8560081961807954444302) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 1007715)) (node (node (lf 10551960982613777367054) (lf 1144001176099864606) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8523341855) (lf 9371954888128416448552) (lf 8523341855) (lf 8523341855)) (node (lf 140202699579551) (lf 108864805060676) (lf 140202699579551) (lf 140202699579551)) (lf 114852675792889672658419772))) (node (node (node (lf 1335435) (lf 3244301) (lf 1335435) (lf 1335435)) (node (lf 101716168319113) (lf 1135023667417153620) (lf 101716168319113) (lf 101716168319113)) (node (lf 876623) (lf 1117019164847833190) (lf 876623) (lf 876623)) (node (lf 131407277777095) (lf 129757136912476) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1206988891270258698) (lf 3227975) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11879702701) (lf 7084306414808068325404) (lf 11879702701) (lf 11879702701)) (node (lf 15101206729) (lf 90169349013516) (lf 15101206729) (lf 15101206729)) (lf 139104127590573)) (node (node (lf 14429642899) (lf 3539327) (lf 14429642899) (lf 14429642899)) (node (lf 137451705688218) (lf 8264898036627138740254) (lf 137451705688218) (lf 137451705688218)) (node (lf 1810525) (lf 120956614574106) (lf 1810525) (lf 1810525)) (lf 8389566517)) (node (node (lf 124255955353763) (lf 878307491996762156) (lf 124255955353763) (lf 124255955353763)) (node (lf 11806492703664705601592) (lf 9298113870836938735660) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 70925010313297) (lf 129756331606096) (lf 70925010313297) (lf 70925010313297)) (lf 9445872513900345131228))) (node (node (node (lf 11074117765) (lf 3440927) (lf 11074117765) (lf 11074117765)) (node (lf 59927477755949) (lf 1117018065000661092) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794187) (lf 9372081019704308629600) (lf 1794187) (lf 1794187)) (node (lf 1621361843598311524) (lf 8781713125362212110384) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 14026924173) (lf 3539291) (lf 14026924173) (lf 14026924173)) (node (lf 1387172460663054372) (lf 9297933718055750565916) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 7852433477) (lf 120955675049996) (lf 7852433477) (lf 7852433477)) (lf 131407411994799)) (node (node (lf 85232590957988797898440714) (lf 1116999920173121560) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723839311917) (lf 1144024267119116318) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103322218709) (lf 120957285662756) (lf 139103322218709) (lf 139103322218709)) (lf 8658034793)) (node (node (lf 99517413499043) (lf 1008901980485607470) (lf 99517413499043) (lf 99517413499043)) (node (lf 680003) (lf 7084387492795500675124) (lf 680003) (lf 680003)) (node (lf 15772459235) (lf 140753327095916) (lf 15772459235) (lf 15772459235)) (lf 1153061709118423230))) (node (node (node (lf 11208302727) (lf 3309873) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877965025444) (lf 6862945483724127797272) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6376005711) (lf 122054918258696) (lf 6376005711) (lf 6376005711)) (node (lf 15638012073) (lf 8560289170271767347292) (lf 15638012073) (lf 15638012073))) (node (node (lf 1269907) (lf 3539303) (lf 1269907) (lf 1269907)) (node (lf 1515577) (lf 8486340029205837201436) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 122055320911886) (lf 122609976533143) (lf 122609976533143)) (lf 15906709681)) (node (node (lf 12684861595) (lf 1035913685531148316) (lf 12684861595) (lf 12684861595)) (node (lf 139101174472861) (lf 900825489865179176) (lf 139101174472861) (lf 139101174472861)) (node (lf 69825364418591) (lf 2097280) (lf 69825364418591) (lf 69825364418591)) (lf 16980599003)) (node (node (lf 3154452519) (lf 1008913531397734458) (lf 3154452519) (lf 3154452519)) (node (lf 8412634141899923931268) (lf 9150593969139103825978) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598382910851810972958756) (lf 8781641061171104284708) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 14167680482238152835136)))) (node (node (node (node (lf 548871) (lf 3195139) (lf 548871) (lf 548871)) (node (lf 57727112224777) (lf 125357748936804) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 1144030867007455316) (lf 128106595147913) (lf 128106595147913)) (node (lf 8707908163813707907236) (lf 114362363281476) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13490266249) (lf 3408193) (lf 13490266249) (lf 13490266249)) (node (lf 1071953480082833550) (lf 9150548914451132366872) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 184724396580942) (lf 8781496930589865377800) (lf 184724396580942) (lf 184724396580942)) (lf 1639378441399468076)) (node (node (lf 954862087250788484) (lf 3473785) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 9150449853405299277976) (lf 8486511165991677591580) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6376087579) (lf 9445615749340171108366) (lf 6376087579) (lf 6376087579)) (lf 2007267)) (node (node (lf 122608365592731) (lf 878300894658461736) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114341567) (lf 7084360466799689891884) (lf 17114341567) (lf 17114341567)) (node (lf 9371954918371161194654) (lf 127556503011396) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 114852675792886373586534460))) (node (node (node (lf 7158066364012550996100) (lf 3162383) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104984289417) (lf 1026938375871692886) (lf 128104984289417) (lf 128104984289417)) (node (lf 1695949) (lf 8265105231896812109908) (lf 1695949) (lf 1695949)) (node (lf 127008828350631) (lf 130857722298476) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 13758734477) (lf 3162443) (lf 13758734477) (lf 13758734477)) (node (lf 12953460911) (lf 8412471988117571960860) (lf 12953460911) (lf 12953460911)) (node (lf 6107603027) (lf 107761535320076) (lf 6107603027) (lf 6107603027)) (lf 69826438324271)) (node (node (lf 7895918115861830975622) (lf 878296495538143256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738222026781) (lf 8412490003615593103390) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555767837) (lf 96767358402586) (lf 53332555767837) (lf 53332555767837)) (lf 16980582645)) (node (node (lf 29140078370853) (lf 963877534184423468) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115691421873) (lf 8486511174787770613804) (lf 106115691421873) (lf 106115691421873)) (node (lf 141302345490641) (lf 127558113624156) (lf 141302345490641) (lf 141302345490641)) (lf 9335178535360133824700))) (node (node (node (lf 13221798021) (lf 3309861) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 1144040762276560998) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832771277) (lf 78074452492296) (lf 14832771277) (lf 14832771277)) (node (lf 15638257893) (lf 8560280149878373056580) (lf 15638257893) (lf 15638257893))) (node (node (lf 11879424137) (lf 3342685) (lf 11879424137) (lf 11879424137)) (node (lf 16443220149) (lf 7822203199355556839452) (lf 16443220149) (lf 16443220149)) (node (lf 14295916741) (lf 8117414146134136815628) (lf 14295916741) (lf 14295916741)) (lf 16040960233)) (node (node (lf 6862900449933387776138) (lf 878294296783290396) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570745373) (lf 9150620975343705309214) (lf 68723570745373) (lf 68723570745373)) (node (lf 9298167940976811344076) (lf 130852890460196) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 1153058410180968632)) (node (node (lf 125906229469349) (lf 1135014320159031342) (lf 125906229469349) (lf 125906229469349)) (node (lf 1728707) (lf 9297996781644673400884) (lf 1728707) (lf 1728707)) (node (lf 15772442787) (lf 107763145932836) (lf 15772442787) (lf 15772442787)) (lf 70927023841401))) (node (node (node (lf 13355835527) (lf 3424565) (lf 13355835527) (lf 13355835527)) (node (lf 8707709976289488437388) (lf 7896017195049270280216) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731143) (lf 140746616209416) (lf 7449731143) (lf 7449731143)) (node (lf 7449976939) (lf 8781713150650979549278) (lf 7449976939) (lf 7449976939))) (node (node (lf 10537345171) (lf 3178861) (lf 10537345171) (lf 10537345171)) (node (lf 8120639541) (lf 9298023790048298139676) (lf 8120639541) (lf 8120639541)) (node (lf 122060220711062) (lf 140747018862606) (lf 122060220711062) (lf 122060220711062)) (lf 17248886993)) (node (node (lf 121508719730843) (lf 1135014318951071772) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401632412) (lf 1008916278968844328) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 105785658228184424395685918) (lf 120958090969136) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 17114816699)) (node (node (lf 11745435815) (lf 1144021520219095098) (lf 11745435815) (lf 11745435815)) (node (lf 12027736550504854511682) (lf 9150620990736868098106) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 128108474425509) (lf 114361021104176) (lf 128108474425509) (lf 128108474425509)) (lf 17249067257)))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 89464347826474012186542088) (lf 139651399639166) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1044949476249747652) (lf 1144031966519083094) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1892455) (lf 130855037943876) (lf 1892455) (lf 1892455))) (node (node (lf 122891) (lf 3178821) (lf 122891) (lf 122891)) (node (lf 26941189365801) (lf 900806797361922076) (lf 26941189365801) (lf 26941189365801)) (node (lf 184724396580942) (lf 8560280116893024223240) (lf 184724396580942) (lf 184724396580942)) (lf 139104127639725)) (node (node (lf 2080579607) (lf 3375485) (lf 2080579607) (lf 2080579607)) (node (lf 1414197357364863002) (lf 8486529180390187106332) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 16846135515) (lf 9445723835731228196878) (lf 16846135515) (lf 16846135515)) (lf 1859795)) (node (node (lf 999886538786652302) (lf 954870334661230632) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819226783) (lf 8412553061706957799468) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 114362497499206) (lf 1843297) (lf 1843297)) (lf 139105067049149))) (node (node (node (lf 2483134469) (lf 3326223) (lf 2483134469) (lf 2483134469)) (node (lf 8560081976655523119240) (lf 1144031966183538774) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1679499) (lf 9298185950421209350228) (lf 1679499) (lf 1679499)) (node (lf 1044962122311188646) (lf 8560172052492199690288) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 9961593105863866925062) (lf 3178833) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12953460909) (lf 6420241642551826022428) (lf 12953460909) (lf 12953460909)) (node (lf 14698602707) (lf 127552744914956) (lf 14698602707) (lf 14698602707)) (lf 13503584176538449985582)) (node (node (lf 1261038683667218440) (lf 878304192119652376) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 68723570860085) (lf 8264952079822667284510) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839366271999406669852) (lf 8560181047596826542106) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 16980549861)) (node (node (lf 88253503491431971867082756) (lf 1116987274916986924) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 869299194305118384) (lf 6862999539014284247086) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140752589668572) (lf 127558247841886) (lf 140752589668572) (lf 140752589668572)) (lf 14093889002893577404478))) (node (node (node (lf 4764803079) (lf 3522857) (lf 4764803079) (lf 4764803079)) (node (lf 130304007577765) (lf 5829873772398985314328) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906480325) (lf 6493947543058389352456) (lf 15906480325) (lf 15906480325)) (node (lf 15638257865) (lf 8707854103567829532742) (lf 15638257865) (lf 15638257865))) (node (node (lf 96766553849992) (lf 3318163) (lf 96766553849992) (lf 96766553849992)) (node (lf 1396149973103722518) (lf 6862999529118679597084) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 16443416773) (lf 90169483231246) (lf 16443416773) (lf 16443416773)) (lf 17248936169)) (node (node (lf 8043618172539877081226) (lf 109964250284060) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103916399665325) (lf 6862972514117985091624) (lf 103916399665325) (lf 103916399665325)) (node (lf 9298154428528259072156) (lf 1605700) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 2056315)) (node (node (lf 125906229436549) (lf 1026927929504596020) (lf 125906229436549) (lf 125906229436549)) (node (lf 1459212463387459588) (lf 9298167918430513791028) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 59930162520133) (lf 127554355527716) (lf 59930162520133) (lf 59930162520133)) (lf 70927023808577))) (node (node (node (lf 9740061028098481635332) (lf 3359031) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61026049777679) (lf 8264979098121896673304) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731087) (lf 96766150443016) (lf 7449731087) (lf 7449731087)) (lf 16846266603)) (node (node (lf 14295474323) (lf 3342701) (lf 14295474323) (lf 14295474323)) (node (lf 3825541145) (lf 1035937875927810076) (lf 3825541145) (lf 3825541145)) (node (lf 5839167513) (lf 103363622961166) (lf 5839167513) (lf 5839167513)) (lf 1153052362330144976)) (node (node (lf 121508719730829) (lf 878297595452440606) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362592303) (lf 1135017068535447592) (lf 4362592303) (lf 4362592303)) (node (lf 123710025162911) (lf 130853695766576) (lf 123710025162911) (lf 123710025162911)) (lf 2072701)) (node (node (lf 15503515811) (lf 1008911876090257472) (lf 15503515811) (lf 15503515811)) (node (lf 127007083520135) (lf 1117002671636545600) (lf 127007083520135) (lf 127007083520135)) (node (lf 134706081112293) (lf 129754184122416) (lf 134706081112293) (lf 134706081112293)) (lf 17249050873)))) (node (node (node (node (lf 1138823) (lf 3227913) (lf 1138823) (lf 1138823)) (node (lf 128104984289447) (lf 1008922877850550356) (lf 128104984289447) (lf 128104984289447)) (node (lf 1044949476249747592) (lf 1035953272043389028) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13208337187768711561254) (lf 120960238452816) (lf 13208337187768711561254) (lf 13208337187768711561254))) (node (node (lf 1269899) (lf 3293509) (lf 1269899) (lf 1269899)) (node (lf 11215908654132681343016) (lf 9150296715071022415900) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1712335) (lf 9445777875628221857800) (lf 1712335) (lf 1712335)) (lf 16980484301)) (node (node (lf 10671562903) (lf 3359103) (lf 10671562903) (lf 10671562903)) (node (lf 104466222637210) (lf 9298275991627431346204) (lf 104466222637210) (lf 104466222637210)) (node (lf 14967070875) (lf 1261594) (lf 14967070875) (lf 14967070875)) (lf 8121131109)) (node (node (lf 1335331) (lf 1116999921246863400) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 1008916279237279788) (lf 1581121) (lf 1581121)) (node (lf 8657838175) (lf 129755660517446) (lf 8657838175) (lf 8657838175)) (lf 139104664527069))) (node (node (node (lf 1122437) (lf 3195163) (lf 1122437) (lf 1122437)) (node (lf 33538393350181) (lf 1135030260728823904) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695883) (lf 9298185957018279116896) (lf 1695883) (lf 1695883)) (node (lf 66527500755045) (lf 8560280138883256778800) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13892837519) (lf 3293521) (lf 13892837519) (lf 13892837519)) (node (lf 1581233) (lf 900814493943431196) (lf 1581233) (lf 1581233)) (node (lf 1744981) (lf 90169349013516) (lf 1744981) (lf 1744981)) (lf 17114718439)) (node (node (lf 1269787) (lf 963877532842246168) (lf 1269787) (lf 1269787)) (node (lf 35738221977645) (lf 9150422816960100646942) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709890978005) (lf 96768029491236) (lf 123709890978005) (lf 123709890978005)) (lf 16443547829)) (node (node (lf 88255274414894044227608580) (lf 878307492130979886) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1153027620231119024) (lf 1008916279371497518) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6913040483) (lf 129757942218856) (lf 6913040483) (lf 6913040483)) (lf 140204578824415))) (node (node (node (lf 4764917767) (lf 3178801) (lf 4764917767) (lf 4764917767)) (node (lf 103915460010125) (lf 8264843990133075312664) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480269) (lf 103363220307976) (lf 15906480269) (lf 15906480269)) (node (lf 15638241449) (lf 8781641085360360095824) (lf 15638241449) (lf 15638241449))) (node (node (lf 114361021595784) (lf 3457381) (lf 114361021595784) (lf 114361021595784)) (node (lf 1564839) (lf 7084387479601361141788) (lf 1564839) (lf 1564839)) (node (lf 5839052823) (lf 107761669537806) (lf 5839052823) (lf 5839052823)) (lf 17248936113)) (node (node (lf 51131384569883) (lf 1008892084880637963) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557138589) (lf 900822191330246696) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332690001951) (lf 1818718) (lf 53332690001951) (lf 53332690001951)) (lf 8523833435)) (node (node (lf 8412526037914533249156) (lf 878307492936286266) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840344261) (lf 1144024268998164538) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731139018789) (lf 8117360116132747804708) (lf 57731139018789) (lf 57731139018789)) (lf 70926889394241))) (node (node (node (lf 1188972293469052932) (lf 3522871) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 91277957943850287122137102) (lf 963880281621315608) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448463) (lf 122054918258696) (lf 14027448463) (lf 14027448463)) (lf 1941613)) (node (node (lf 14295474329) (lf 3482023) (lf 14295474329) (lf 14295474329)) (node (lf 12416622745) (lf 8412670146501176623132) (lf 12416622745) (lf 12416622745)) (node (lf 8120967253) (lf 120955809267726) (lf 8120967253) (lf 8120967253)) (lf 1153052362061512880)) (node (node (lf 52228882915343) (lf 963857191004717086) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341791) (lf 8265105207707556298792) (lf 4228341791) (lf 4228341791)) (node (lf 122610245099679) (lf 122058407919676) (lf 122610245099679) (lf 122610245099679)) (lf 70926889361469)) (node (node (lf 8486285992611741450374) (lf 1116999922857476160) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486430125394151096454) (lf 9298167925027583557696) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134705812644005) (lf 114361826410556) (lf 134705812644005) (lf 134705812644005)) (lf 17249050817))))))
set_option maxRecDepth 524288 in
private def p26805 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f0e25987189f83174c3264fbf84223a5a480c9010e153ef6022816501ce0442424c8db10913eee6ac84651ab53e563bb8f949f730f2c20a8f4c9f6f00e42ed88109f6b00942254fb38a6e3ec646588b891e323c448a88b89f373ddc0c88f9a9f4b00e47b580a480ff11547d2407d80fe000403e4faf898a3c2a7d2c3cb1f4a153a781c4d109963e5a211c0390852108c2aa854f02b212fc78180a89f4f0f2c7d34fad89a6153a7d5c11f1cf13ea6214842700723aa474180a89f4f01341f54fa589a2132c7ce4f098f7a3c227d1c58b025613b27d0c1ef05193e7e2898f949f3b3e5c2254f9b8a2616b43de854f1f333c1c2c54f978cf619e438c4f9582e615527c9c05100f13dee04e8f7a9e133c242c54f9185960b92729ce591caa11cc7294e5988d2119c72c4eeb8a263ddc77585909f1f00ac2254f8d8262042a7c5c7c10b212fe62548bf88ed31da41904f8987a21c627c3c13b05c93e163b783209f070f2c2098f4c9f03222c41648cb922a232a7bfc48d1efb0a5406f4f7b81823de603180de9eef144c3de85ad0b213dd639c87a89ee70f2c22c80490c020f9a3d8c09f01ce1ec27b8c0311c8d3dbe2d484989edb039c28f81509ed720b444588c109313da601880a49ecf12647b2c2a51ec7219c45f4e47884e3d5a719ce331ec609147234f639c9a38ce12482511c653d861138092907b028c41188251226245441e881d028a002c03d4f5f806201ea7aec5a319653d6e02180929eb301a420483fe9d67082c7594f579ea202927aac78304a205847a9c68b1d06029a7a8ce830d153d3e2d18dac9d6300c41088eb09cd3189c20383fe9ccb1ddc345486791ae219a730c8c1119e124421285369cb7396c730859d0b4639a2730ce5b1cc216647324e5b8b3e16a42d28e5a846308c409d80929e9b013422a84d307c93d2e0f48e709e93235c47a4f4788b202c27a2c04f07d1164e184813c8b1f164c21d858e9e8710f4222858c9e831b0c35e844a9e7f049c2754877872a21da1abc35705a60c7c02581c701ce00ba417c82f1226206a79eccab02ba35ba79dc0a5104a245440e8078916b22d42164f39913222e279bc0391e6b0294799c4911e6320b444588c09e5f0c04084488187260c7a420c881124221040b14f2d80f6207e482881e9e570c1c794c6630ea93c8e16682369de3111c21f85911e46162a48fcef1123d3c9e48a88f09de7026c04e8ef29e4b0c3474a4f23813e02741c6812b03293c563328f149e430e3c3f983be9e3f06bc6e54f1d82820c5278dc09f013a0b7416c81949e33248448f4f178136027406d4f1586161d3a789c50f02fe0512788c2e1077d3c3e4188899922a2262786c8a311dd3c2e1e180391e06028a334c6691d7d3c260958f07896613b2782c3c3014a3c0e1eb8f01905a222c4504eff914e24144194efd91a2244c45b48939126225448e486f921a21ba77dc92111013be615e80da9def196477b4c5582ba315277bc1f30c6d17ae2f587188cc319843a7487586fe050417d811710e93b0639b86990f4d3a3610a82d71d1a214243ac18505ae3b044234817902e21d277ac09d01360afc06b4ef38956036a778c921120d215647f88549ddf0b6c145490b921a242a776c65d09521c02771c09f1dc53bae3b187a8833721b44844197832e0b840cd4ee98e761eaa773c81711253b962e2860a9dc70e2418f48e591fe2392770c73506021d3a470c5c50c6d21b648d886c90ef1dbc3e34819903221dc16b483b9242238240ac81510753b7e3b787189dbb372c6fb824f19813b6e1288de89db30df476bc75d06250a463b187c4851f0a3c16f829096bb06840ff47b18a3205423d6c7b10e1a1eb25adcaa716b60cd45ae4ed582463b4e25984ea96db1c4c306488d8e721eba1d5c3770756185616b8e8d1119183e0fb85cd0c690f06307870f0c290ef61e082d907792dae5b68b690faa2daa768c0e702a13b3e39e860a9d9b1fd4765c38f0f8d08e618482389d93227c476c6491027204c4764ec79d523aac479c8f31137241444d4ec5860e1d5273dc0491cf509fe13f8ec385ae216c760c90d10f50ffe1e683fe9d7f0c2c3aa48e98c9a23c448a88e89d7b1af422584b70afa1db454ac4eb05c21f1a547c70d0e2a1362545c123027908ee0f98638846f08dc16d823a95132a245458a8f09e62a5275dc30d0ea92a36186875295132a1c54684f515112a1e27c84ff150d3ae60fd8eb78b8a18d275ac7310e993ace01b82411d630294757c2a11d5b209448a88609d570f0c2ed803507b1204605288271022226c1ec4ea98bb61a22753c8291d4b23ec4664ea38786178c01d83d89d4300cc107807a9d3f19cc22541bd80760f0c1ec81bd113e213e46b884e9d3b017474dc275016d3a6628f844a9d0300dc74080a5812a029274bc05700f53a563978750816f025c05b4e93860a0efa748c91b1201228e48988a29d1f0b5c4358e8d924221da745c05d016d3a264118e87922620ba742c91310793a0e47a88d710553a060dd8827109b241442640fb8a5a1c943c440ef81de03ec0174e7f83e60b92191c3950ede0c8a73ec48b018107460e281d1005d39ee22c83e69cf30c1409e46cb8d9639de0fd863a9ceb07cc31a422d824613aa10fc22d043e0b92739c37506ee2ef2738c5bf0c3907360e081cd005d29c617482f314e1) (q (ReplayFast.packedGroup 6 0x3b541fe4fe582161cfc0ea82ff05a53f8e44b83d69fc3014c74d4fdf82ba029a311c1a30c453f763e082e49fb723744714fd980723f5e26283d69fab06840174fd1899e1c627e7c5f50c121c627e6ce850a1a3f340a241479d0a14340a38fcd802221e27e4c61907e53efe47e88aa9f77014c03c4fb781ce05427d7c03101453dde22a804d09a60faa789c03907ad3c2e26e89129dd7101c7484ebd80a602d2734c2491ed1396624183fc8c4717bc31185d0950f014c05b492b890a01bc06049298ede0e54190492184ea3a2a475c17f11d6002c05a491b8052042248cc66f04ea1ada48ac62707fd22560378894922701741f8490d80a6208c74380b6920b1b0c75e490388ca3baa480c465092523fe04a8fae91f70f0c7db48f9812a3c2a408c3c3102108c601f823091d7026478948db8a0a2a1a1ebc3c307ad0f6e1e183da87ab0f0c1ea43d987860f620a4c0990291051e04c814687df0f141f743f3878a0fca0a2c099028902e604b80b8816b025c05a43f1878a0fc2051c0950145029e04a80a681530254054487f90fe119472c4895890639a2445c4871eed222644a888890af225442b4839921a20e241bc88b106d21ee48a887a80272454009484b922a212a461c8db1185210e46d884291bf23fc46f48dd92362402071c91b01c5235e48d891891a3246c46e48839236220a422c9211089231e46b892a918b23ec49448b3920a23aa458c9051189229e48288a690f3244c43c480d92262032457c91311f121f648988d08e17240c3854511918e1442216c8b3085921ee458842c90f322bc21642d790fa0b5a41cc87b05ad203e43c82d681c720e40714013901e004a406c80d00253a2e23880971d153d1e02183e69e7f026c7a34f2b900a3caa330c4b91e7d0c2e18586609e8b0f2c7a24153813e054a0a7c09f029d055604f815482af027c0ab4403879a100a1fdc3cd07f539f604e8e7c818302740604a7185ea29c20a8c09f02a112f61e784bc8163026c05843e587960f92200c3cd08010ff61e683fc8ba30f442e843e387960f8a1f5c3cb07d50fa61e583e887cf0f2c1f34fa387963e8a73dc3cb1cf53eb625f855091ab23ec46a4fa9913220727d1c04f08aa134430483ea9f37120c2254d258a2e349247ec8d711f917f62f685fd0e313e661e5841f07cd3e2e3da86b69e9b0f2c7a64f8580960772408c039049e178c408406780ca019a7a6c41f1e993bae04a8eea80cf019c17246478c32191a7b8c8f30d113c2627b80789ca700e47294eeb8062394a748c3cb1e99208644588209ca7028c416c82d111623042494e4d8e6e1ea2719c7830a71369602b8f5e9afb0b5c3858e9110f108a611482e483c709ac0edc1e30036076a693c18905c9349628a8718991f00e4408487f9ca611b42378e62907f0b5c44a887e8d93245441f45af9b4a057c69244a18052043a211cac10e5e13fc56240ed879611341f240eb8b5e35642388cdd0b5e35642368d7f08c63eec2118159013a16bc6ac846f018e323c6c28cd10a3e063469381510942008401580ed01d613b473e844b0d921652668ccad1afa05746904c8f9f76032c0638463084605642d78d5908de113c28985ab0aa2155439c8777191e3e647754cc38492330a647c2951c9a33446478e331ee1108e2d78d5908da108c7014e49842201f247ac81d104b245441244239f76031c2114429879e112a211c5af198635647dd85af0846360c78484290492029c4128915103a109c41588d711ea1a2c25186890ba6032c25486dd0db239247d485dd1c9635e46398f6d8796013c1f34e4b80623efa724ce4b0ef63922784c46f1b09108e2d78d830b5e330c7dd85af0a2616ac2278429084e0924053882b11ae23d434587771e12108c6bc4f098a263eb2768c09f1ed93ab64fc8a030faa27fa466c8cd11f622726dac5130aa1345e3b687c697f31e0c3454b8b806208440528ead054920f6018883c97132e245c287d5171516be6ac85af08da357a2d7cfbb1ab211bc238829508c636d468b85ab0b5e3c241de87ad1da2031c5fc4ed182b2328c7c5809f0a3e06340a88153004203b40758e7d09da0a242ca87bf0641345e14a8ed11e123e1436e83bd0f5a2fe66758cef1a2e0e845fc4f8b99ca05846504f8582b2349c0638ca29a4f147c0c6809d02a616447c58f849947349c0b0815f1945349e659815b1a4d3c267e48db302c232ea768c159089e144c2aa85510e723b447758f090f521c543df8fa29f3306447cd87a90f7e3e627cdc7bd1f313b462898ced1da2031c65d4ed1813a05640ad8d2d031a3b426dacdb51ab211c466c4db59f76031c6da8d629a2f1df43c18d169ea7135438c8f9707a2112a6dacfcd1f7635642388f531b6a10a42138ca11eaa33926dac0cb0dba10a42138db518ca3d546264db5848e0a541de87ad1b6a3dc465e83a104d62e726dac77d0f0636d27a9c2471f9a3eec6ac84710852109c7cd8ca11ea61df436e8cee9f3716ac2278247084e3f3c7cd868b11ea235c4158fd09fa70f3c2764fd18852032c0538c4c9f3716ac289844f08c61ddc7cd8fd09f9f091c7e78f7119513f3e04e851308c61ddc7cd84630eee1df465e807f1f9d3f463bb877d0a9e32f42698fcf884636527e6cd5908de35927e5c2db05193f260638cec9f8f19740ef4869911621a27e2c2cb03b1) (ReplayFast.packedGroup 6 0x2a0e093802e950318b42014a7f94fe305454084f91505305627e84fb183129fe6088a7f0a0a30521d5c29b03ce0eaa8b2c59d22c7119c24b516188d6124a8afcf3909250f5679c83d4a1571c848554f0580723c1261dc05300f530d60ad80a6986301c41ff4c2f80a6448a544c04b0211236e54488db185e13ec27b8c34985f30c42808c3a91b7140c46d84fd185d194632888e0a2bb019c049515b87ca184a8acc66f08d221e22b7c17b09b615ba87dd0fb0929455e124868aa2ab05ec2c6515382ba14340a25151917245328a7c50b08ce21ea798cf312285156602e83f28aa7154c2198558a29b168c248514b8f6a15b27a8cf51015123361eb88cd0a6d452602b83f0a28f168c2628491228b3ce41eb51438072028a8a0c1e90c82085a89fc1d903ba196c770513d8d8244ee0fd863482a7147c0a94ecd8aea3b3438a822c8ecf00bc0fa82e48ecb1d943b3844aa2730c3409e5137870a1eda89ac63f1ce144ce00a802303c144c62078069122944be1e584550895437e01b85dd21bd323e1e18c8ea25b1c942998788a2570d7c1dd47eb8e4a0bcc1a182c485231fac1cc86c5052144a63e9837b074d2a5638687110aea2a52610c6bf0f91307e1bc83a696eb3d043e24b73889a3d1a5b8cc1f16ea2dcc31f8b70983f30843228643183d308661386411841449e7558ec71136449621388bb0925448e2358493118202da890c513090e112a88fc037049e029288ec4690925446e02b9119a22e3f22455c8131155445e8778900a22b095405847cb87361f2a247c5a7091d3d0e21e8f430b160e6c3e2511390aa21c2851d0a31f6d444610a91110bc943b628990eca2232344429510f888a1542886c04502e602c2885c6770cea442626b8fd0a20f05947db51058092180411283eb04aa076c08380b0a20705ec19081569fef43cc248481b9fee206a880c849030943f641290fd1172124287fc6770cea13442658718a1fb015c41188271146207c03c84fb07e143e623590f90921230641b88c0a1f721e445b50f9916e3a1c75e50f7916e123a87ac03320b7416c48090f390422302071c01301c6203a86ad0d507e543c63cc854ea0e3181c83850ef914e22ea876c4890b1943ae34490e991e22402873d0291f2d439634490e39e9222fc24950e18062437e3448e830149437601890db9202436679880a4a1af143443d50d58c823a5a42fce8710bd434e1e685c90b8a00bc20083ff090219827b0c13b1ec143462d68554a15f0f3485750cf8c560b92866c48107fd432e28f819ca19307540864fd7806a3f5a863c18d1da13f960248fe4a1671cfc859484f87b2227c450884f104206ec862c00d00f5107e20f8e7aa1870c843b8844aa18313742b550bf904201ea85ec51d0a36427285dc83f122142e60fa81a6a16f00ec2f183daa16b017423880b4885b229c2164f8d806a0f5c03c84bf1f194046808844a9fcb039c7de8fe51e7d42ce0ea82d2a16317140fb81c9034d411e20a9046a15f120c7ce50ad84ea02e274dc4771d3542ae177874aa1530b8c14650a78aaa154439c87650e3142963b783950f89428e1c98154a143235c3c3509f8a46148484ec5f10c061c6284dc1f70b9a069a84cc4091d21425e046810aa12b05ec7db5093825613ba848c66f0d11423e39b860ca11b11cc43c508b87220c82143c28705120b92844c4cd2075421e0c8908583260b92841c1692103039c0aa507f8912112a83ec44b02aa1dc4190507b8a26153a83cc81d104a3eba83bc0e909c612f283ac6011eed41ce0e5802e91132224385406d85b20662035c06b00da0b927e4c46f1f91349e0c58d26a0e3095c0ed506fa076112a836c6890cda112a835c02303bd41a67cb8e98a0970f3482550678082024c11180daa0cb04e4172506380e60b92744c0b51d12028a830c45b0f3e13542ab505f8ce63a6604f8e98a0bb155c0aa876987261da282dc20f1d2d4166204804d09a6415e0858111023e415617f813ca0a700e42ed9051a07e028a48ac4831229413e02280b0a09b117c13180470161412e3398f9aa0930904052502b8e6a40aa823c4570bf23d1a81ed03d1d150fbe26e83ee9827137430c8c12a08b11d40bf80b8a08704243a0810a87df11bc30c83eea08300e412085df014a40fe78083d8a07b20c441280a4a07719dc33a8718a0730424085874105a540de26e83f0a06b349438c8677089540ce2fc8f76a0630f2c22b844aa05f1c5c275502d809a0f9a812c4572049405623a9014a0570c043a8502981d212f2813c02903b940963038f6ca04700c412082091ed220ac413884f103e226c7af807d07ae003409884bf022706dc160810d822600640865021847a029280fc031041e400c7d48f5ea03b115c2f8860307c234942ab86950895406e290871888531e7c3c98d2508521c6280cce4b202f23d47b4501582fe02d2809c6071eed404628e8718a01f115c20486071e8d17de027860707d517ae2fb85eaa01b239416b500b8eee14ea7f0c4771fc13fb62858feca0133e04051500787e240161eb88a3112d400e2ef83d8a003115c30186a90e720faa7ffc8a5104a028a7fec7390f553fee451881a9ff300d444d8fd69fef3a1c05a4ff58a12154425f83d69fe71ddc3464ff18ef61a3a7f7c62707f53fb62cc85369d33121c74c4feb87ca3fa639e860c9fcf))) (q (q (ReplayFast.packedGroup 6 0x3ce48b14127824e3e328dcc25123710eae17883aaa0b3416474841478132051a7e6c0991f992e36391921c91271f74449432f971a0cba86fc24f21bd3f967f2919c891f11a42474f55812a3d520cdc2ef033525b60ac896c9e1711c47854c3584a230d25ccc32917313b6e1248edaa2570bf4895510588b2441293ac03b200549ce0199002a38300fc8e051c38082470a900c37b240115662388558a3ef0e048fb51b58c8246d2540c483150144e609191389e9719047a54f719ee20f628f3c48903260e64060510d88ba4432792c45d23cd1fe63fc8f24a33f01248cf519d88b24672938c1231e0d188e33c862286171cc4185526f859a076a936d269092549ae28c8f9aa4d33ce41ec52678eee155a8f8c7a523e149961ec91d59e7244722b5c50b0ad53e3609184e523a939d60258f8c8ca717143298e74a4c711ac8a351c9809647227a2c6011e893eb67898fad22853cfe0248f3e8f6305a43d8526188123d1a5b9c41316e5497e02b916aa4bb11948d551f18a3205bc2ab4e9d80ba11c48f88e9ca4b70c343a8525988d6453292bc47907f94956240844aa4a703c40174ff99ff2209a928c4bf1e093e467ea8f90a49f092447d524d88963e261e78f88a17f084485f8eaaa0bb11740b980e70a324174883524b806a451a924c2630d51491e0b290c6a48b00cc1048ffaa4871ccc3a65241801a06ea7cec3cb099614fc7ce523f8ba6424291ec4110c023db247ac0311c9623d48d3523b878a142c2368878a47315ec3e34f99809a3e6291bc4571f4d48d602b9036a467115c20885f907cd48c629b846723273a948c9515182ba3ebc41291508bef115c2fb522f808610241f2522d841e00cc8e5522b81ce055a914c475016942fe85f88a0a44f1044748520f896613a2846c50b2119066e907819b2155489622f80b0a447039c0a74fd5879a01cc7ea503788da40da910c61108ae1832690cd2102fe35fa90fc75d0f11334639582c49947328c668521d868e1a143c3521b8e3e191490cc2f90e95485e16681e0a42b079c10a52138e4e0b12449c2f50e3a0cc43ae83a711261e1a908c6651d7d483e39082c2a41b1cec16947fb8ff60c1c74a520b8a9616f2904c027002e088c0ee52078e761ea2902c86f0589480e3ae8314a4031f4c3dcc7590f710e461c88326a3ff1e2446b89088d6f11dc35b51fd8dc61d424b3c64312cd47ee4609044a3f33ce424a51f78ec21ee283cc03100a641e403d47538e6a1d4a8fac05900b620e23a9c3010ea528fe180873505a528961b48556943b20e442d827c92db25b451f8533143901de40f807692db25b42978531144925b64ac852d12d925fe2ae856112fd47ce1e683cf23112a363998a8ca3e33bfc7e448d9906e23628f7c363077947b6465853890bf217c15150c18a1643028f5c0410592089c0ec51e985420bc415151e782ee477a8f2c16d0161412601b90488f471e8c38c483d812a20f28f1cfe104ea47828bcc47522f1478642f82a0a3bf011c12f80b09ff7015c7fd89009ec301047b051dd834e00ba2b6c06f117e15b447e842b0d651ade35b80b6a3b701747e451d99f6214e28ebc443005d475682184d902151ade41a88fd0d6d474e011860f07fd474623c840d239f01a41ff51cd8b8a18ca8e5c46b00a6124c7fdd0f300f53a5e02b8e971ff63f228e4c2cd03b1471e0378914a38b059c86351c3843606840ec51c181ca04e408751bf9d4e029a8dec6050be61c622b6c485117e22dc47e887d0ada15a40bd84db0182100c13886170d71458e2cd9162a377010c1f451b98f0619bc7a851b786fe20fa8dac1e90c3f16fc30f51b3891601bc31683fea1ab00d445c88b711762264451881f21aa0f628d8c46909293e3e04f852306363e3a489c47112253db62268f6c924b24943dc515fa2be459a8d7c03507ad455620a8f468ce316fc2ed86711fb639c2489c8a31d0e017448980b509b6455280fc053203d46b622d84450d26155a8d5c05707e546a6104807aa34f09240524fad82b23eb2723c2491c8d46963b58b74a34712cc8d0c12b09d54026226840507c9233e80488cea1e3144c2d690f0a0c7101c7b6407180e2418a8cfc45907c9125e2d48496a33b01241f543f188de0fc28cdc0290036043a250c04b094207828ccc59f1b71465e88982c6a32b0c840aa5193917a1242810c82520413e6e1e68f9aa323014c2358ebd105e45aa8c7c5bf1af94636037848507f93fbe2418feea3170c141dd5189824613b28c3c2e105b204f27c7cf8f02a93fde029846b1fee01e2835c01520d53cee02980311e75461622a83eaa3070fcc8778492856b0ad41de51818052077a8bfc4db22fb11c4489517b88d612428bcc17f1d7945de12580a8a2eb05d408651738af60e6c3e45171857e12ac06d83bd0b7a45be22e8177016145b615f83bea19b13b486684ea9bef0bec08b8838973b040c079802e972b13ac46d4b8f9f9e013c1f54b8d868a0d2c19c8bc6957b2e341978ab906562af2197cb8d065e0cd45c7481b80a6206c03d4b8d95762e341a08b949733091476d8df6972745b45ce8b9306562e628b6d16d172a0cdc5c7516d86620d0c5c64121848e090c6e6411d82420474017516b806a01e28b4c03901491e763ce855291d73a14743847511d5459e2ed83d89e1f3c3c75550518072414260ac05d2245) (ReplayFast.packedGroup 6 0x1b6c6b252e3844a00e46aa92e322394d464088d3ca69f1494225534d8eee3c2286ad0d512014d2e3be9308a6934cec47e88bf22393eb67d68fd6a68f4c7488e440180d21002999c7b50d6d4c963378686a643142c29a422984524472961c2cd2585006e014801b02214b8e45c889907b2174c8fc52c7885614d2961d32123914a9e45292349f4b16a47d251f984a649ba8f3c46b21b13f66232868d8b4647e47ec40a9812a227c44b88a11e9221e47c0868d0a5602a28dcd29702ad3f6e3af8fdaa28b4514249516b9066229c7854f01807213140b08f00a1db05848dc507b82ba41e27d6d325112d3e4641288991f5917fe2ff85ef0e313cde03783fc9e1300e42a78555097e05647804e47859a4b0a696c169258d118e22785ab20f5078e99984ea81d703ac6a94113801a044a0a2d2a700ae3c22075cd5b01d600e46b191a7104a22e4413881f10463a1412493470142449486d90d91e0a447424c842508c6119c72384bf0b2e14b43bb850103c6353c6dd8db31b42012c289855300de3e440ac8d2d028a43b42c880df09ce479c867414580de05ec0c88193028a433c005916b18d9078e07580391ac6469c41288b9093216a4892934703c61b5c6a841e381d6358c1248f050072469c41288b9093216a486c8e470a5a119c86d882711364d1c05093491b36368c0f18d98843b119c2ce8f3683c7012c01c83d90ba60284445819103260874971802303c54d2689880dea68f03ac9a2cd630072469c413889b22ce35829a1c15b1b051e760ba879ca637039498d534184223a5a99fcd2712554cf61e881a3005d3abe75791a6a67711a499a533985fa0b9299bc6590df539be2338e6e991f174c64750218072487448085d3117240840ee4dd984823762952c47325494cd633786b4a66712cc085533188d2451a997c4db02f615aa87bc46921ed4cb68b290ef206d4cae12387830d1d4ca63c1815f0a714c9e45d916481d703ac6ad5205a40a2212992c8a3246936ae1d08daaa64712cc1168108a64300a4544531f8cde11bc43c52f98cde11bc43d508590120ef2808c4dd140d1f261c787c88c533e5c80841e38c520b2c84281e281d74b6407592f8a4cf499c34540eb81d6354a98ac63108053e5626285a3252103ae0758d63224a34f2075cd6318b603ac7ca8499224f168c6ae4f958932165c2498467084e447422e8f25224e36ec6c28513048e4c548d7889f1e923e54345531588ba12fc98a51279e4a449c6b08f6f26271b5c6b35127a24e4c1e1238d5481d7316c45c80eb11323f5c6ae40eb98b6358c0759313117222648d784bf1e4e22dc1e18d650cde289473293071a3d4c4e45c8899235e12fc793848500de011c04e845d1d560f346b08627080605cc545851326264482075d31f1202124c24c80eb1e4a168c6cc531f9ab24c7645c8899235e22ec40f88b7114611948a484f724bd4c6e0738198a63322647eb531788ca451a98ac1730aa12a2e330811102160bfc54553138cda39968869303047a3992862c267221906de86281b6a623068c2e8530f847a443297bc09925ed4c362d18498a1a3144c868530b848e1e0c984c66f0d154c1e284809922b14c163df8774a60711740b98556a603044401481e0a103059484052ff91ca243a97ec247247d4bee46e88e31e954be696c80dea5cb22648d7508582ea0b341eb83d9097e174c96981110612460209dc13b25c918a61438e7d0c52421297bc50d22b14bd633792f2a1530b848544d4b8bc6176c6a5419b8686066a96dc5e325b54bce01d85e304863dc2978c03b228d4bbe2498f6305414bb601f813901ca042a93acf3924e935f63ad8d7ca5d7089c10d82e4a5d3059c0aa52e7823e0b92972c2cb15114b8e0ef81dd059a09aa970c13901ca04ba96fc18d19694b760ba8550a24b3a8c01d85e30486226c8928f70a5b719bc7b852d9818632a296bc4c51ab9433e2078231219e0ffa7e2c041044e3f1296ac02903b14b4e1669174a5a3064c967c28912553e4604e81690f62039c088818903163e425fcc24717f14b363be868aa0bb19840174a259f7a059422e8519221a289482e52cb859a0daa8f2c45d23c94b2614481931cf908a68ac88b6843b087411452c78a32155a314c62916b94b16073816502154b0e073816715114a9604c92a4a457147c91552c18bc6090c34452bfa14e112a95ecf6105c949ae22e926aa577010413450838a32420a839c1d720e5409e00c9026a573088416581daa56f48ac0bc52b58a1a057429c51ad88b646b435452b39b0a05846d952b18966136224bc469092d3c060548f0107ad4abe2cd85a71939436686c8492a55b11a42328da0a55737242d08dbaa553166c2d38dbca06b116c81a52a788de452286ac46500ae4352952c50f10f14a8e02b8fc8824b049408f8a88a543351c68ec15d1a394a7e02581db03c208040148a89022204c425f807d1f5246ba94ec4c51e094a6e244818d054e030284ac16721294a66073816700960b3408852978a46406a94ac18d0f614a4e4129286a5230f5c947cf3909314a362339146a51710cc944c4450d514a1e45c9162a50b3ccc051528388420ffa940c0a508d220b293fc48901810b2616481daa4fb10bc21e86a8a4f71cfc16952798e1a1c4c308527782560b92934c5df24c93e2e2398f8aa43b00e493489009f1b)) (q (ReplayFast.packedGroup 6 0x505606280eaa82709d48914fbb892643cc7dd4529917214a48d85027991e03aa73ac899103e409c73a460d8e2e183298ccfe1263220c2a08c04d2785455e3379156a81f09d475953d9849e19bc9ec4fa79d6a490c7d34c278c32309aa06c4d32817013480450ad88ee42b2a04c3fb1da730c476954078aee3b4aa02c46b22be00048914dd984923762a01d02b02113c061228f009f7f476c7df846f8c3219bc23786b4a8031b141cc87c4855b0ab47d04293872e0a4a9ffc7cf0faa2ffa8f0d1e1016d28962698a24a7fb14640b485508d8f1b1c0fd939e8637148c18d53fba4c2102403490d327d94fe62ce849121de3c2a9fbc5d323391a9e8ce8f3f0d4e155a9fad09d1cf51ef624386cd0f7a1c0221ec677087a01a491793db09660ff20a9d2b702a5495628f809f079a49529f9c26522dd413e132904ea6e3026c886817326e14b762d592dca7e300540398eb707cd4fbe0c685909e073c0c9eb53eda4c23fa491753eb82ba3eba9b8d3710aa94fa60568ab4a7cf05ac8ef50f188b643c293fc06324fd4f960fb85cd0c6d4f8e402865b0e9d4f860fb802e83371f740cd53df8586444c10b52fb85da0b1a8cac65b1d69391e2df92fa95bf039c09d809f151e01040338adf020a04e417292eb0342077c017873d1f112b7e0738a8f2086391c26c84b523292af63038b72865f2af41978adf15ae0cb456c4adf867e0ccc56f424b849637a290bc04b242d4f7633a85d0a7b7427493053d98ef63d5a9ebc3cb08aa44829eace9b118212629e9c761062515e62bc857308954f460ae80a2a22b011c88a522980a648a29e7c7330ea1445e88b925ca79b10d4219838f07121dd29e5c037049e437c21390d8a79301bc24283fe9f6b02742458fb51cf94f1e339845b22414f1606480eaa787115c2fc840707cd4f0605980daa77f0224041802e9ef33de473e4f639ec612620a5c14b02f14ef624680de884b109446653bb82e23cfa9dcc2111ff54ede215853aa76b00c486c53b3806a498a9d8c04d005d4ebe22d904a95df2bbc19b8adea75b1c9c90f51dd84ca489279bc06f090a0f3404e8f3707fe198431591dca0bb01bc24283cd013a41729d5c06f090a0f3404e842120bb3cdc8e9905ca75308b420153a7800e4562004c009001e45627f9c5d31fe6153a9d2c4d31eee11540ba851320ee44bc2ab85c70f2d4ba62e984bf07d10c6e073831b25d14e8e159892aa7433b4c2ab539f8b9618d29c4c60127114e761cd892a86e303141b8539b806e436a88dc6071f310dc60648c5b06e2446c6ad437186e232a46ad90dd27364e349cc8031272a34f29cdd39904a23552874d0e926110dc66ad83712237446c6b0437186e24e663738d6286e3032465483711aad4a0601892808a2320fc288423b8476473430781dca72f19bc8755395849e4a029c9c457079605d43d28e9109a63ddc80e93918876155a9c7c031059a012c02b8da500f20804098891b23914e36112860123f122f63f488c511794a1e8a79286a71706340605389809e11541f353278f4a46b229ec7770a7923569939234915322a446a8568a4570634915538580664e129c3c0e725d14e161078e96a7070f14285842d24694c963bd93249e1b3f247868688a70304140ed5177806e45da9bfc60f034e40bc201537d8b8e19f4386860c87df0fbc993c8a7264d4dee2349379a1b2000488c49b5934a06cc4da53778e2a1ea29bac12309dd22ce47890908c93192445988baa4d300ec93451d5a3aa3a8a96dc03b25b54dce2cd8cb4a6e31e4c3cf869724994dbe0988506a35b00e4412889901460f641eb815923594db633b87c48f4715dc27547978f2e1e8a980c2cd00964c029a1d3431a55432e8658154a6d700840844219844208641724d839b0605846d8530187b20f5c2e984bf26014da6286853aa4af01a42069256a35b174c25f91aca6cf119424841f98ece07e417252af84b633da64ad2af192a168464d4d7f9c1616846bf50fd88ca43f29b2c4450aad36d62d58db4a6c7057468f53619b620574695535d881e0ff29abcd6125c71b9c8b3528fa4c635728b3cc8f1ac5452e94783d8a0a71e9422d86a898ab31546324f3988ee143c0bf914a99ef1e948d64c8fa0a6035464747b19d0e1ec2647cc8f25c64d5a647cc8f20a609446ff80c904a24b8c647803919ee3ce48b34cf784a2458467b5167a2ce3812971d05325c603546ad535189e645f2647d35120a6088c9ae8c8ea6bf059c7db535da0a603249ae47b18f6205ec85a535da0a6035401c9053253e088c8fc85d307b2226c45d8cd922c2356a9acc82511724582829cc5b06e30dc49ac80cd20a54a7e1278d3ca0a723ec128935119b2355475588a11042014c7af820111f608f482981590c7a19fc1e9929ea6b7056486347698f62420c3b48d2ca6b3358437983719ab60dc462d5353843a36da1b8d35306e24d5e47d8d6086e34d4c11e825126a24d5c1b8529f80960b348fc91c90052068c767811086e319fc01c83d31ac235542ed8eab22be414c932921d113e226c213846b08ce05646b28d591e9222ec66c8d5f12564b443438499031a1ddc29885971aba154c166929f06e23b3c3898326a6af00e41388c2f1ac233642ed828524ca35929a9d2e31ab5323e64791f8a5c74b8c01c928126a54d5698e8900a5c74d4412892e326a7) (ReplayFast.packedGroup 6 0x6f42978531186d06f66198533187d067e0ac8553033e380410c8ba0833f067c160823d038e06f46a344bd829a515c1c6815924460414a2f855305fe430ca2d946302020afc1de8bed0e1e18dc91284bd279b4f4c06e463785fe04f417f90b302b2488c082855301360234040808b0dae1d4c7718b7127ca18dc1e881f0a18746748598f3e8e1f518c0ac945f029a515c1c69223057e0ef45f682ff218612f4859945d02b204142a982ff209a0b4c51f808d01161c3c31d86e316e23b8a25ec09b01e204041c68105016210c42199459279a02049ba81f128a612f4168946983461c62a2ec10501360bfc859945d038e519e040946585a203c408081f1267a110422191f31891517617f82d3147e1c3c31d86fb011a022c33550c3a8c60564082945f0aa60534a2b838d2446040415f82ff2186117c22c945ca8c303ac06e50c382b2154c1de80b101ba42cc8ce945b01d6413486188050dc63b8c20d9460a8c70bfc068813ca8c318e45b8545f857e1ffc1de545d81ba03aca2dcdfd1c22057c6914b7b96f614cc5c25459885e10cc2c8545785fe0afc1db5455857e0bfc1c583b6a8a70bfc16981f10e1e069aa28c38d033125664ac8968a89f0cec56153158f9e2c52571c07309064c524b0cae315d213fc572495992b213fc4b0544d82b6348a9b2c1a103b9494e9a18cb8a3170dc463150cb886a4d927e4cac115c60cec5814fb795522bd40d88abe9f574d5c7094f85996e34a40ad8d809dc73604694815f1b5d2bee57d8ae106762afa57bcaa90c862bda24ec085027910ee217843b093a155c2de4c49897a1dd438c4bed871e4ce2585c7d50fb631220fec1fd03292a860468e7892bb2aa43228af886732c743208ab284330d3c19c8bec83fb432c0a741f783ee07f20a6c2ff07120534a2682d283fb07f40f8414d87120bfc07e8aa1029a019c7d5414d92ba3b8c17f838905ca0edc07e8aa1063e05340808fd50432462c92981ff056e1bc436f91cd1f09257617f8389055e0eda4adc95d12b613d44b54aa187122a847db831e954310ec2208fc895372a6c5508b070ace2c52550c5610abe2c2a54dca9d15361574550544d8e1a0c82a25cac3158e14b4560525383420b92149d07324f507c6080925283db07c40f641ef83de02f4149544991062162a23d13b080543be48090ef22f949d693a9164a88b1b1414654438cf6112aa0cc03b24c522ce459911ca21f0fec1fe85c503fa1c6475b85230cf63e6a878d077171d428626b8b8ea0f31204726c5130796117404d81731eee134c3538551260616b43b28e4c9f9310cc87b4ba980ba2ea47e4503f806a40fc7b441ed83da00ba761c76b0f853a7e0ba8cf6884b1314212914690c7116c289879921e2155425f907884f73b0c13d4861813a122c74f454b886a443a0dfc54b06ce1eb20dcc7212156428448441b780662184431884b103e06da002c1bf000a06e263ad4411bbe506463a5441a88238fc1048c96a883082c1078c849c9f178c2ee8e4ea5bb4b746c7543f89ae46725b6c70d16d950f62e481a6a8772f5c1958bfea12715dc84954398e2e1c4c292538387a6352c96e8dbea69f11b49c145cf805a069c38b87130b9e4d3aa1bc7170e1e1362a1ac11f26cf15ec0cc52e1879a4b8296ed2dd1a9a177c6c852e188f2112a96ec5db0bba350a939c661005e0fe409684eea49b01d409e51078366375a51ac171146943de18f832101ce148c83e50c385be0b6411950bf806a42fa837c3cb217a41ba0c7c51f220e42040c793e721852cb6254902491f323e44128b2d21ed456685a88c126cd43de45c93668f271e4c349879f249941e60ac88f8a09f083c83c4fff80623ffc2ac502d8ce6121c818446388aa144c7bb84d3079611ec96e8463225e1cdc3b286950f51407622b922e9cfb013484e83e6978f456487b4bb3887640725d5cefb25c12ea68779160966322cc8d84b2da6a2208a144c2891cf9290e29185210bf928d622f904e9457113481649879876207444c92728f1f0594826478b8c8a06cc0cd47038f161c0c3c743ad871a06721d4c37f1dad0b561d682d507510d2e4c38333069a0d2c5754987930e2b5c1a78bce930f0cec19c8adc93030d3419d8bc692ff25fc5218a2b0ace26024bfc97f146a157c4c34b2b96562ea4596856717652cae5d58b2b0aba2cc25d5c55f0ac22eaa196c32d068e0cfc5e7543385b60b8c09e53fb80864fea9edc45727b550c6021840900d2024a639cc7328530824a0cc2111bad31ce646820b18e52e665cc9428a7ff1f5c9ff53ad866e4eb2a0ac2f3183d092e120824aa4d7027c935489386ea224a7f2c1651fc9246623b8918a7c717cca0c53d3818e505297dc30727c5428e07390a28e5b1cb497d52e187024f4a83bc51b20ed019603292e0a80f1ccc9584f9d8256501a2a2c5451f3919c62f08670a0fb027c83e501d879640722b6c4730ad9429e22290a6a85f1dac225542d906220948244077841200c48248e81104e003403b542b899e17f212ac25522194d464519350a7f311ac9fc50cf80d2433a98fc3c5263d50a676d8e06a327464c29b5427892a12fc7d954258a56455aa11c03921b53f9e93091bb085e3f9a7b9c4151ee5508693a8492a35300cc8d4541f88be181c3678f98a83b098c886541b80924f0aa0cc1a30c5a4f72a0bc8470309)))) (q (q (q (ReplayFast.packedGroup 6 0x257482a84bd219616ec3fa83b1010a0b3c078810106a20d8417f81a5219e4dd4624408781e2021a37bc0c9077d021e3b0808506be0d8437c80870b56113c11684b72741021e17f808506c20d7c3b0810512ba1be48f9810106a2420c1ae9055097a1bdc4b4945126ea16ec03483b10ece021a4b4c5ad0aee0efc1c580868def0bfc042836106be1d84082895d0df247cc0808ecd20aa12f486581c307660ebc99c806703ee1d9c36686f68df31d8437c838f05fe1fd48b646f9810a0b3c37c495b807a45ba043c08722de1ee237cc08506c20d7c082895d20aa12f486581c306a20bfc4ad8101034a0e2c1d883af01021be24b3cdd91db91be61e8802f0b9a1b3437c49618896165422785ba834b0f4499c8067034a00ba4aec437088e155a4adcd251891253610d93648ec302141af8361020a154a0e1c08506ba0d7c0e1810519ed070e042835f06ba415447087610385238601e92248ec302141b0835106ba4a2c9c341c3810a0d841ae81c317da1d8417f927d2516415447082bf129a1ee41c59338929b02041b0835d076e0ce422886a90cea245e16681a703e123861c692770b1606623dcc0db010203023b0c809093b12ac2de43f79a520fdc6d741c3857e041417f808506c20d7416f83bf0dd20fd4043829306be33dc91281c326ca023403386e3100a4a2c1db833924fa0d440fb938716e20ffc6eb8fb71b5e0fdc69c8d37194a3f6469a43f782ba32da1faca3501bd0ede21b84490d510ce621884430d510a4e22b83ea843349f4a2c92890b21070e16f808b0385075e40483be83870aec04282ff077e1b8c791419f96362bfc2968b0c82fb10dc21881ec810b0afc17f808505be0eda0a6c37f1e3902262b083870f7102160be863d0ea605f410c80fd01e2067c15f82ff0112075c21b8431010a0a4c19c4085833e03c410c80fd02fa0afc044814d010a25720a6c2ff029a067c07880fd02fa517c15f808928aa42cc24e8aa915f62b3455f82971bd1022631e82ff046a08e404480830122070c19dc95512ae00ba0ebc17d043203f40cf82bf03ae0ce64ae808d06750c5e18b833916310c5e18b8aaf0c7e2ac218bc6430c8a2c5a0ebc21901fa517c08282bf02fa18f4078819f17da053417f81d7062e0fd404282ff24f6072c082946487eb25a44b3894c810b021419dc4a901bd0c5e39f88e10b8a3adc1e683f707ea1aec14984471891075e17f873f24f6075c15f817d0c7a03f40cf810507ca2bdc7728eb705a71b441de417da8be05f2137c2bf077905f607e819f17da053408282ff067642cc18b8a9705a609bc0be895b16022ba458f8b21162214b43b08bab122e487a4adc105029a2fb4a2b838d033e03f417f833b21660c5c54b82d304de51541b9895b12c22b945898b150f9e39e4564809115e52586082819f01fa2a5c0a6831712c204145f6819f01fa0bfc19d90b3062e2a5c169817d04de2adc3ae8e7915322eac27f8b0495331f6c4838917243203ec0458aaa85a72bfc58c84ff161905f654b831701fa067c5f6810502fa2adc3b09315162109be38f8729160105f654b8105029a2fb4a2a945706e60e340cf821901fa0bfc19d831712b60afc73c8a9b05a609bc1de871b0dc608d42a98961156e2b245628a99160a2c040be8aaa95932a745888aad02fa2c52562c52d1b5d2ade5818b1309fe2c7a54dc105038e03f44ac946500d20ef40e380fd020a154c17f90b3071a2a6c55b858f16122b14371826a958b399c6698e451e021e0c72892371cd92ade08293751de2519a54dc55b26ea2a6a54bc2ff0e6a2b2a4adcacf15a213fc569880520550c5e15f908482fb1d740f382f92432241c77d8f1910321ee40be83168677086407e819f17da0afc0a68a97067642140828fc90aa630344ad852d1be1256e17f8ac709fe2c7c39a8cc11bea47f45cc433b829a51540cf821901fa0afc5f68a9712b604147e4833b048a0a5c8428553181a331c2968ab501160ef406f86ef04710cee082814d033e086407e82bf17da2a5c7e48ab7067613fc8428ac29583022c09e4a97820a2adc56a8ac715822b2455d8ac50eba1f3c7058bab122e03ec54b4ad595c22b541de4ae19bd2330c7034ad58dc63812565c8050ea12ade40283bc86772ba458f833b15892a5e4048ac292b72b2c56a833b156d086607e8219057e04141de87ff210a154a10cc2ff043203f4906904d0ffe1eb210cc2bf04320ef23b0c7db0fa22c8210cc19f28ae0e3407e90550432023454b421997da067ca2b80fd20aa08640a682bf06e62b84068809b011a02044ad81f128a6071c3e68afd0ec230cc8fb892311062bec1894c338ab6158451fc5b515e5256e080809b020a00b4218946504ce02c210cc105209a28fc040821923e6256a570c08d15c12c2658f8b0909ea2c0a606cae5289e2c4a57bcaf715f125764ae8af498132c44586864515591c3e1c69222833f0afc842819e897b10bc9c8419f82b2515c1c6814d2446067c6aa8d1f02b632a20cfc14d28ae0e340ac922301e204045f6810505fe026ca2f855328c6430ca2d84bd079a4154034829303e202340cf8219069f36c4703815f1a55086604d904d28a5067e0ac8553033e178c10c8d47038e02c4a2c8e010b5e0d3c31bc59d1e9d0d3e5cf834f1835086610c852f0a66306a10ccc090a6230320cfc19f037b) (ReplayFast.packedGroup 6 0x246415187d92361150e8e59123092612f4101820d116e3a1c05a8383022e287203fc5490a86153403f4987841e261a541c25d221926de3378f0c8a8b13442a249b1889a2dcc2e293ec9357169c24c497f889a10441f3490d82b20574486496d8a1a05742d18095078a124445c8825119621ec05386838d064ad24b4c45727b6133c917496792ce1314789889b1176458c6af49678b4613144b080390142123406d842526b6347a4b0c03902ba1434466429388ae01341499077010925761078d4c92b310848c649258f2a1c62486d0c71a3d23c62338d5e8ebf0de4747875e916b0c1c3a747b9871e345a3cec45b278e4db42bc47678f72037a1cbc39725cd1d7e393834305851c5e399925a825b04b454142178e5606cc8cb82168b9312fc9fb458f8216043c16681788a5f152426c44498a8e136221dc66f08ee22d2112c22503b5093612692da876701bc2429282876319048834361921a3da216ac4ab183908ce5b58b890fa61f743ef8c4483ef00c49a041f59ed207b6741909083af09d423b91e0817311a447788af11ee21a4743827512323a6c05c82a323d20dec004856523ea1d7c49241c388d23a1c13a89191d3602e415191e90eb20dec004856523ea24920dec5a31661069644782d4833f101473d419591e21252080c587073604ac3e3871509e102461c1811710310216301906e8103169c6c4406780ce39e203bc57d1a2d019e04282cd0122021403383b30876075c03b873f06ba0d7c1b081050f3a06540cf80810201067e4ac896d038626ac4d884ff136d06561e583d10c221b8c309410180ee0bfc0788101005e17240828091010a019c21d873f1582023411986ef0dc6456c3ce83b106a210cc9c3933907660d741af836103ea06546ae81ed12ce11220cace2706ba0d7c1b081ed03ee067c7128edd052e168c568409180ee1cfc042835d06be026c01e80b1010210c4048876703790246166808480cf021416680770e7e0414080809100ce02341194067810a0d4403b82ff0e1e0d7c0788101020a022c38b83d10b8a1724297819500ce0e3c040808506be0d8421d855303ae00bc4ac896d1de208b44bf8dac80cf4ce403381fe81230bfc03b8091057e0efc16f943c81230bfc078810108760afc1df838d1e4202442c78ef123e60204017409185fe02141a8835f00ee03c4080836106ba075c21d81050cba0afc1df838d1e42193c2a9873f12ba020404380910eea3e24017843f013625b41ff81c31b5a4dd40d2495d820a25640408087012200bc4a6c7751f111d9e2e481f0833f067c9b18ca888770bfc042836106be0d7408288090e1e040415f83bf071a04f4040843b018245c2297c52f24451c3e1c582b1077d1bde15f8f208a5f0e348b6449d894a16ea189c37d062508ce308922107c9075e03b873f25f5070e6638df1048237520deca351e7e184a0d2c55b1d962caa0cfc1bd198d05f606e852f01ad01de0828076810701044a640778106070c042835d06be0d8417f8aa1020203c416681a500ee026c058843108a6127438782bf02fa067c3b38a970cd6426c0f880810ded067e0cf81d682fb022c0be82328e1f021408081c3093a2a841f482cd0df34e0c96e449d810a0d7c0d28aa106c21c3a0cfc3b10b7901de0d2808501060d7c1b082ff00ee067c24e819f07660ec40eb4077838601dc04282cd154204041f486f888930ecc224476783da06c40fb470f95ea302c2998c228df332e465785e3194d069604181c31b621be403b8083034a033c65941a5810a0d740418aa10e1e2e8416681a48df31d9c03b808303861be49e98cb28df301dc0418cc70e1e021416681011542020c1ae835f026202c422980dd1baa1be45d04767954204041f480831c211c3e550810107d2021416680830386384471385e31ba9112676e8243197d06966f882431ba901de3b38aa10106070c042835d06be0d8408083e900ee0afc0508e15122e12ac0f68db080ef0afc550810107d202141668767152e020c0e1835d06be0d441b082ff157e1c3c4b0807712ba3c8425586ef077e0e349118d8b034a178c95041a5972e2ed45d68b0b165e050469d4077810a0b3c16680f1020202841af835105fe04c46eb8e3f07ee393c03b809f2446112464b838d0349258617f808506c20d441af835d03862a843b3810107d22afc387808311f6362a4aec0a1122e362a387c1ed02ba028438784ab122f037c9e280da8e1f348c38781d68ecf070c04282cd0ec34a7c6b146f98df200cc63e46f9849e331c63e80d3018a387c25e8cfe8def3cfc058845301ba4f4c6e7452f88a602c225ec46b1f7506f66ea824f1c4d067e0de819e83db512c25e81ed176112f62998531174907de25e81f70a6214b455544bd96fa2e142978ab488934e1c18d901a83ef2dec55641ed8a5e2e9a048c44923ad021e2238441005d020e3b088090ec2020c28984ab0b75020e0428351270e02141b08761020a0d7c2ab843112ba415425e90cb05fe1be42d6810101e20b340ca81f7010e020c04881ed277e2fb44b0891721361c5c86641f780c61d9c0604087810a0d841af8761020a1be482a85ad2056155c218808712ba1bdc1d7933903ee1fd237bc36106be155c227835d12b6036a0cac38d0dee06523fac08d0cd51d9e1c587668df302141b08761020a0d7c2ab844f010e)) (q (ReplayFast.packedGroup 6 0xe3c3f985310b123a4c58783530af61efc2c189e70a0a24da49ac7c70af6161c49a8a7709f229d249ac4fd0a0a2f822c4c38f057e1fcc29883bf060e3a4c587835314f616243e3857b0b0e2f9c27d8be28b132c3c194838f057e1fcc29883bf05ce0c1c1ae8353179a0d945f887271d260d8c162886b107627ac1818b651e360b6c16e87130eda1dac5378bef0b061aac3df8f411e9606740cc84a3015e1a8c5f580bb02aa037c77680190125160e3b5876d071e0afc3f983bf1e361f242c48a628a632c3c1b2835306520afc1c787f306ba14c42c1879d179a27ac59f8bf113d20bb4909886b126a1c4c3b6876b13c62ef44f28bef14de0b6c79049e38fe60afc36287c90d221bf4351907f051d24d6a0087c5177a1afc4f28bee8f3b0afc1838f208ea30c1c3a845838fe62c3c1a982bf071e3a4c2988a7b1e5629ca298c38f0fe60afc74985830f8a1afca0087c7161e0d941b1835306520d741df82e7060614c449a8bc11de61e7427e89e2926b24d45ac8b35179e2edc5e58bc9022e1c740f383830c861f6c85d874a926b1c84162886b126a2d8c5918b5713cb07ac04849358e420b144358935167a2eec0f38090926b1c84162886b0e8a29840f480910a0a2ee2298c6bf0d5629b449b8a5914fa24d45358a7914ce079c321879d14ee14c43ed870721564bfc30e479d8d7a12ac2bc80af1ef2036a2c1cb0f06a60afc1c787f306ba160c17782fb14d9160e5878353057e0e3c3f9858309563bcc4f289370b7a16ec3ce87bf0df9279627e85bd0b7615d43df89e30f3a1bf22c1c76b0eda1d5c3898b0f06ca0d8c1a98329057e0e3c3f9835d13ca0efc16d830314de160c2988b3715cd14c6282853114f1160e15f838f0fe62c3c1a989e50ed61c4c3b683bf05b629bc1818b3b0b062f924f2c9e50a0a24d259bc7570e8a2c3c1b2836306a60ca415f838f0fe60d7453085830a62141452c45318a0a299c5368a7d0c861c843ed853123fe1d2a2c1c76b0eda2c3c1b2835306520afc1c787f306ba2f245b089e714ee2fa40f4921317ba13f443584a917c202445dc86c50f921bf42c186a308952c3e3f982b494bb297427c8a5e954707a40f58aa2953f07a443a4a9d8056007408443b996962e045e283b9161d25163488a4b147614144a24a6f8d7e308431d83cd0902298e22586910d461bf2530cb3f1676141453148e383d23d2c47391b7022e046c5378f4b11c621b40d9872b058d295e19e8e0a866b3d2c471886d066a298459c8505166d0cd639581b305860cd454e8a9f0a0a295a1dcc1e710e90d7617e835d07712f062ba8eca977f07ec1724bb5894a197420b470588ae39f22f4c4cd1ea5179e2f387050bd12eae13a8e1695730cdc55c40ed808603b20cac5a7032a3fc25d3d1fb22c52afe55f90ca922b24547f7801515152e967bb85f31f9d2e8628b87650aad2e667b59048961b1e543d085f70c0e133ca348b0c972f168c5c4c46b1e69134638c831906d9132e7999048888f115491784cb09a2498403484090086111c28b90d30e312df675a924323092dee79991a696d73a1c3378879001e3a6a597c4cb1657349495f4b21988a311c3ee8c00963f18b498846a585ba0b640ce46958d2a1a942254b1ba17a40b258bc2fd0606077a589d12519ad2c361309216961705c48ef484f806a213a584c20900662a62582c04502ca2c0e57480dc960305ac12c8f3e95ff1d947ba4afb8afe468257bc1eb0d6239c218ac37f062a0614424888695eb079c14d82148d731ed47c586b90856185c2b484db08010f8e22683e295e70c9c1b64ae984ba4892572c59b0a1643ea570c51f02a12b562cd850b24612b4e33790de959f092484888ef11ee3a1c7c08e9b0002469a565c069081e024a562c2430412478a486c4212365227e85a88c112011e6e3ae814c8d2311ec251844a8bf71d8465443b784920edc6b145f381d2012c0ba82cd099a0442247c47b0a36112a1dbc3b7048234f43cd85fb1ac2174c3038d57091e356c01c83d920a2227c44b88131d0e17cc62d82110c9a1d1c3748d668be717ec6b284510be6181414a890d0196336414782751d1627046ac86990d2212ac9708bc1177e34942988d5c921b35846b2840d1ab23a740658cd88f370edc2e982411a7a181c6ab848f0da6356a247c03924ca487482883d91aca356444d83cd1176124c8b0846719b2357c04e93c7121a35721dbc24504820a5411e8ac51aba34f46aa83b70eee1e543d0879b1f12359c5658d5b091e359456785a708ae17dc25f89ab1172232c95a85351a3e142c82f8d5e891f169c24788b91196485c95a81a31a3e1c6494c84cf159f259c6ab4acb8da63594565847908fe1b946ac8cd9159b3a746b04acb9a7a2b343698d650196336437284a91ac22b2c74e8d58959b34f43698d6518b61b942548d6103ee3564565d1d3242d0ede14a83b71ab61b946b086e91ace1d1c3698d6524fa0b3490b81db0c1e3afc25491d3184e35621dbc3b7251649f44b38d570bee442c8184ac995922c843ec8b1095931f5c3f08b14958b35540ba905319ee2afe222906121112ade8d688b890c716b44314ab18422478a039c0730c620ffa557c5a3232501fe245807e95573e6454dc4fd1f812a660298c3b105e3a6a54bc04d246522be31394088a9b09d447788f71e9202e44578869117e) (ReplayFast.packedGroup 6 0x281a35ec93b0a0a284a1adc44106b5191677f8a868bcf23e48a1459384222a622c4ca0723e624ea2c2c66f1a963dc22b9ca1f144615861e783cd0a0a13e449e91891435157e27b89468a6313d4281893e8a5b254c4ef833d1401074e244809d0a3a510a042c4570109071e0e381d3005d132616e8f10894701a49ae449f95de0ee6195834315d50eb6388937686b700ac0a8835b02ad0e9e275925509d90e5e2af8561182d0dce28d91bc866b14748de43159636115c1f341d78492075c13a80011d5d0c262038fee85db022c2c942bb86060aec79042c78f9e1d6489642c583621a1439186452436243c48488df11ae17943838b8c817302e498442b59ade168c6b64217939e1f744e641a59f8a00a409d413d8a3e12249f74137823e0e6c2bd819910ee420c2dc41238246047c2ca41038e4e06bc1619113062902ae40287510e361cd43988bd5184a02ac186813717f60ad45bc81a51d7618f432a8c2903d21c3c5e181b305d60b1c10b886b00ea040c09e42b5a422069609b880517f504de3988c250e6a2f543978c2d05d20d0c66880ab026e3aec0d2866516f10696435883b034a2d1c05581371d761cbc616873517aa0ba43988c250e2206cc32a8c29236a07a41f6875f2312046c60b41a5815604dc75d863d0e6a2f54174830d0e62309408f813d00ea0ad40d28b78856b0e5c10b41378f9a1cbc616873517aa0d0c174871b058a21b44478137183e2d1a09bc71b0e5e30b439a8bd506860ba41628817123a21cc461887110aa1f34055830d0e6230943998c0f0e22047c09b8703275a1e245ef87090726132440185db0bc630742798c17045a46242c2807107fe39fc5df8b7915ea2f0a09bc733181e1cbc616852d10063072055c73517aa1ccc607872f185a1c4454280ab0f9a0ad409b8bfa856b02ac5428733181e201c15a413786861fac436888f09ee505460b82ed168d02ae0558bfb150a0c2409b8b4686131ccc607871109ee305c176c205056b140460e420582561e8a09bc73517aa1ccc607872f185a1fac436888f10e620541a182ed0e62309408b8379026e0e8c9088b79036608143af40ab8e6a2f5454287330e5e30b41838ec5061202ac438881711be247419a810d06c60ad219ac63d0e62309439a8bd50e66303c3978c2d0e362e8c34281b50bca179c38384c50f190c26194833717be0e241dd41a586120eb2079cc2b01e62f5460e8335183a13fc0828c0e81e730ac60e8bfb0fc20ee439082f501e60b1443681a481e730ac5fd8c1d07721c8417a82c510da223c14a8bfb07721f8417a8c1f074e2d1c1b98377178602f477780f287730d0457e850509fe2a1407f8c0e866b14145424103822a047c19a881881e7286450b84ff0a0a13e46078a85182e49c409184b3020603cc03882e527c243321cbc1e503ce0e5c5e143ad823e2b0219ac383168d0c5614b921484cb144c2aa41fd905a029a05fc841240502eea178b74815f050418a406b80d60302055c2ed242501de7479212802f02ec05f82bf071e1fcc7498b0f06c60d7400b809b04ca097c05580af03fa1bf403b849f0ae61ee203bc7f3057e2c3c00b8265071e0d741b180bf0176097c05580af03fa1c0437e86c30d8a1afc355809b077e0c1c18182e705ba3a4c19483ad0cba01dc25187b90a3e156c19a80dd26d6030219ac63d00ea0cd41dc89350b0614c45a643b98a0a13e452e858314c90cd61dc83350b12238c5bf8a6909fa2e0a2c4cc3d152213f461c433596920cd459345838282347a298cb29066a2d3a1dccc4107722a4a251c38f057e1fcc749849f9e8200ac08440778d7a01dc7a08f9b1fa50eb615f87f30dfa1af4362809b071e0efc1818e93075a01dc7a08fb5004a024c06e43ad8fe60afc1c783bf060e3a4c53f41fd81360e3c15f87f3077e0c1c16e8e93095212ac24f81fd075a1f1438a876d0ed6128c2c643ad857e0e3c3f98e93077e0b741818307013612a425581fd075a15f453f43ad8db21af435f855b095612a47a083cb078225145b88dd7075a14c44bc898f12662a7c4ec45318a62267c4968505133514c60f481b31306250c43a8a46875b253c4a881b312c907f63f987b91d961f2438a876b1f3613c453f4017871e0afc3f983bf060602ec74981fd075a12a400b85310f723b2c3e4876b0d8a3d047da8025003a024c06b4531857e0e3c3f98e9301760efc16e8303060e07f41d684a9002e14c42be84ab14fd14c62988443234914c6255849f0b1a1a441e784a2802f007c00b80931de9128e97084ec875b0e3c15f87f3077e0b6c05d80df01b60eb43e4828d24fd0eb63628f7883fb02ec3f982bf086e10c4219843509461a8c4f180db1ef21bf205dcb0f06c60d4c3f9838f057e0efc16e8f1b0a621af405d81fd075a00ac2c08f410d2202bc06d40bb8a620e3c15f87f3077e3c6c18182dd1d262c3c1b1835306ba02ec2c187c70b02246c25180af0d461c0406f92bb0b11246e54e8f408b13024c32e891b0b1124d658e8ab316322a8c56d872b8e5606cc9ef4589962e09a22c1c6c30d7a1db43df89e5033114c61c782bf0fe63a4c587836306ba1f1454e8582817f1624298838f057e1fcc1df830305ba3a4c587836306a60d7449a876d0ed624dc0ce8199017602fc4f2c1551f1e006401484a3015e1a8c06f870104d23f1c0494937857e))) (q (q (ReplayFast.packedGroup 6 0x13f427a84171292289c33381050e6a276c0d98af4817f01dc52a8d67055a21c41cf8a5105ea0ba45248709105a28cc25283cb079a42944f684fd09ea106420b8949144e01d432b8667020a1c6c39a80bf13b50c4635586c50d7e085c38d81eb1ce10ba66b3839f055a0ba4384430b8c9e18ca174c2ad1ace21c41e583cd17690ab615482ac830f00740158717279e061c79742ad80ee0ab4167c66314290ab603b8a55055a29347708a150cd2276c524802d003a26840ef83b0855b195431941e58cc6490a05fc64103d20cac39540779ace1f7c05f807703ca0b3c49694010e1a3c5415642cf83ca02fc03b830b0552278c49a8a19105a500438687570ede496c78a8995140a283c49d8a0713c2284417881e90e4a04642568375231d079605f807703ca0b3c18582e90622278c50c4311905a45cc50b875713c60aa43558995140a283c50386bf0e4a12b47238a1085d319a450c8a170e1a3c52167cd670fbe0b3a0f2c0bf00ee359c3ef81e5059f24b490882ad85d20b3c51c82a985520ab2174c66314190b3e2e9899b005a0074770863303be27541d88a3a83cb02fc03b9211017e01dc0f2823d055a0d1c4f182cf0c7a195417489cb133a0bc4081902b13ad0ba6391868505d10c2e1e583cf0e66061c4b784d885d326544e18a1105320bc40f381b10b7e4442167c0bf03ca08f403b82ad13c63b845078347143226544e189d30c660bc4081864114210ab6185865b0f11079605f807713c6255c05f807713c6009421c80c103ca26a2154c69d0c15061e1e583cf0a9226ca080c3d1079a284477b899480ef359c3ee839f004a10e44b5887111f201dc4c2810113d61dbc43b8395280215d43e28217018228c435f811b0e3607ac0c389b903cb12ac15c80ad01b5061e1cf88f9072a1dbc43887dd12520c9c1ac816b13b20ba43af81af09563be439a410180ee359c1cf87dd0eba0cc40808855030e0ba407e89d8830f359c0f28871062223e41e883cd030e1b2c1cc82ad13720aa4383828f1f4212ac05680eb0dfe037c34e87f4855b359c47c8871073e1c1c2218431047a26fc39a829d09560acc14780eb1bd21bfc354836f07e9061e438898506f20e7c21c82170956061c4dc82990626220c44783a283cb21c44c2837911f20e7c21c86ab0d7e1b1438d821703d612ac0c389b905320c4ca24827c830f0ae4056876682030e7c6b387dd11f201dc4c2837905e6045c0808839026f04dc35f86c50e3607ac10b413783ca359c1e883cd0c761c6c0f581e9042e1cd41cc82ac8203359c3ee8077130a0cc41bc88851dad01de6b388f910e20e7c1cd88e30af63084362871b042e07ac6b387dd12ca27ac19888e30d8a39cc1e68101146201dc0c384ab026d061e6b387dd0abe288a03bc0ff020e251c53889d9023201da05fcd670fba0e7c00e802b02b20d2452e887111f227a40c381092086042c16789eb06ea02fc4c2839b0af6308452240bf87960f3c0a080bf0a4e13620c3c1591ace297443888f913d20e7c1a487dd079a29644c28a6106f2041493889d90f3628c4174921313d6046c435886d0ede21dc40c8845111e50042ad8187074609cc10b4a618692056400e802b0222288c167853313d60dd40a080be94bb056400e802b14ba1c5c815811094bb056400e802b2805291638d8a4502b2359c43888f913d20e7c1a487dd07a20f3c29384d51dbe27ac1ba879b020a251c17980bf028226144718f9d0d8a28c410b811903d620e44428ed88f370d240ac801d0056276408482e9242621ac77d879b130a29661cd9434948b359c47c8871073e1f741e583cf09b22a3c3a08a9528022764518821705d2484c1bb81eb10d6206408d8985142f0e6c91c49c987960f344e449fd89ee281a4f3c92d140628043e889f88647279c75642cf87a20f3c19182cf1dbd27a6220802b02aa25940a848f991f21f743eb8a548e631ce41e583cf09b1182e1e883cb0e62196c30549e793ce29143eb8a3c93cf1f843ec8a5293cb28e450789e387960f3433189c9894a105a416c3cf079a20b24dfc3990d8a0ab24dac73f0c2526ce39984d892df359c2208431003a00ac4b785570fba25ac38b9402932326cc4cd89c913aa040c520498382120c1479049658af621da319c3d1079a18ca4a8c2fd021124c627e8930929f0d547498108928b25144a78a450f9e29024a7c7d50fb629524a2ca5114a61f4451e49379bfa08fc6e7493587a20f343608e76926726d40d781b113ad0dbe00e80250cba1a74049836b01fa0dba496c92d14aa1f64520492d8fbe1f4c522487190e229443f08a4092370074015810e921f3b849218ebb021d242627a8a2c88931ce422448f994a61f4c52848e39ace21c43ee87d322e6294a46fcd67140227fc3e787db140645cc4fc48c399f22eac6f5416d888200ac0b6815090eb35e41d08d6890e713d44f948718fba1f7c51e4855928e1f7449c484189ea27d2319c6bf0c6520b62ba84e8902b1d8c7c44807888610e415d83030e1e1b323f5c4a9082d1f26046810e8f8f190c50947b987960f34047841a8f47284c50a87cf1431085e10b89be8e6b1cd44d0478987a20f2c016801d227e1cc43084751941e18fc509471b8e36293239ac9910fba267a38dca4b0fba27f2384c9f114261f7450a40818102362a383c3cb1aad1c0e50986c389f2) (ReplayFast.packedGroup 6 0x20248b84157886a429a0a6c4651ca502fe22a86a6815700dc9ca4091878a4be200bc091057e00b405f801d0122359c0558017128a0aec79082fd03b20ef419482e705b60e3ca2281570d7e05344cf89b9139a0ab44ec41579ace02ac00b894501220e3c79082db288a0ef419482fd05ce02fc15d83d1079a18ec0b1814d8fb6266c4c88643147502fe0488d670156005c4a2838f003a00ac15b91ef06ba260a00bc017017e048e1e684a50796040e0468418802f024400e802b057e0ef400b81b306aa042200bc0670122040c00b80bf094a0afc0a6817b0e0e110401589ef02ae160c4b8812307161c3c0d782db01d60a2a091c0250872048a0a6c3bd02f647bc1a9835b12e2160c4f740178122005c012810302f610e404882bf029a048e060812282c70ac44e64123803a45c2081c0bf094a024408181b5057e0e3c4f4912b05760ef40a691ef02de058c09141b5820602fc25280ab0122019c529894b13120afc1c683bf042a06d43524215831a16ea081c0ab0122019c0818a53129626241c682bf099206640dac57709fa28da0d7c06701220efc18189a305b60ef40558a53017e110c2208431005a00741e783cd225627748f78355137a07643ba81af0d5217ac3288dd70c86293a081c09102060afc1c7912b057613240a691ef26ce048e016801d03b225cc4ba8977055a25e2081c091003a00ac15f89511e4102fe05580911ace02fc15d87a2817f02ac04880bf024626541858a1314220be43e382bf002e3c841de814d13520bf419489c30206274a0b1c57b0b71053679082db071e5112091c0ab0f46359a05fc067143202fc00e802501221bdc18280930e0e005c25580df06724f3205fc2bf012102be499899d131e06d44c540ab8122019c3ce8f2b0155024603b8091015e024403b80be8123359c03b89ff0fb627e4048849d0e1104560bf8d1e812301dc6b389ff0fb627e404889d105de019c50185750af627d44bd812313be1d7419b811509fa24e2091c11b00ee27fc6b3806714060f441e7876f1dbe4294a0086ab0d7e085c38d838303d60b5c472913509ea27ec39e89f2822b01dc0338a031ace27fc3ed89f90aea27d42bd811501fe21ca08ac07712f627fc04889d105de1c9c16189528123019c03b8a031ace0f441e7902b13fe1f6c4fc8123029a3b7c08a857b0121045603b83cf07a2019c501814d1dbe277c81589ff0e3a359c3ed89f9024614b47c4875713d21c1c0b1897b11be0e6c52c81970d561b1435f8199127202cc10b871b022a0bec255837d03d620fc2dc827f123a149c14a878d0cfe03aa0b1c3cf07a2019c03b8a03029a3b7c81589ff1ace1f6c4fc812302f602420a6c077205627fc6b387db13f2048c22084310e82155c3848137894a16f2091c07700ce280c08389f313fe20b442040af93f202bc1868f2913e102be49c80af0a0227ca057c1e513e1024603b897b13be1d744a9852d029a0504442888710de210c0b1853313e6024449c810513a20bbc909409186fe019c03b8a031ace04dc6fb406780ee359c3d98215128a048c3e789ff00ce0afc0488389003a00ac4a783bc8123359c3e789d90eb211041e8802b079a27ac1c082bf077a02bc1b1896b02aa02444cf83031dee201c38783bf149627341c686b1130a0504699409189920cdc39382eb062227340f38091077e0e344c282c3a40a0532048c2d9060a251c909886b01220b0c40c431185d60cdc1c589350e1e292c18281e9128e484c4358efb10320534161c119130a28c42bb8198815f359c3e789eb057e13244ec833707021c9c3ac83cf079a26e416189cd071624d43878a4b05b60b9c1818305015e0a344cf894710d61aac0f48f190f7620642ad811909e228c2161cd670f9e0afc1e883cd05623bdc4038a4b0d623592158c9b913b200b400e899f03b20ab614b8f1e815f0b9c18182c3035e267a033c21500ee359c09187cf13fe019c1af826e80cf0bf40d98d670f9e27ac4b582bf077e13241c68067130a251c08b80ae83670bf41c48351077502be3ac83cf079a0cf4057855b0ace13a451841239ace08543d9894500ee280452881b3055a289c15884a502460ba628189488247110421c8067024616ea158cd67042a1ecc3d142ad80ee280415f87b300ee28040d98741055a0bf41df42ad888611041c4894c836708546b387b303660ab433387a2855b359c10a87b3055a25120d9c2151ace1ecc4a281b3055b27243d141b39342085452889db0e420bbc03b8a011ace1ecc4a283cb079a18f41568a4903661e8c32b84a5149a10642df807522822144429883b11a22bdc7a585e5139e1aac33f82b10df90ab610a8d670f6619743d142a985be0b6c8b64215855a3cac50a82a91ace1f444f282ad1e56359c3e88215030f28340c38a04842b359c3e882ad079e0f345068ec50c7a19543328a11132a07a481589d305d606cc10a8a0709da47cc8498115127625f439683871d1d08560d982eb03d2359c3e88a0d0e461d6425682e9102e215c161821506520a5484242e98b7e1c2a156c7b300ee359c4f380bf93c627c203bcd67073e01dc3d987d313ce23e44f18a1480ef0e7c6b3807714aa0ab452882e9149202fc31e863f0c661c6a05fc07714aa359c1568871073e294417a82e914921c244168a33094a0f2c1e680bf0d8a0c4410b88e710ae)) (q (ReplayFast.packedGroup 6 0x5c03b802509521b8c00e802b212e040a05bc0670202005c03b87cd144e27cc5108a2314521c8c17a874b123e4802057c025095207bc080801700ee1b8c378829d00ce0f2c016801d079e00ac05b84d906b6077c8218917011205c405780fd1b9902de01283cd095207bc080801700ee1bc437180eb0dae0f3c0b1880b0b2e16b4274887f02da075415480b700ba0a4472a42a9852234420eac2911cc502de0ea88ad106e02da0eac3cd03aa0a461478353139a24c44e241d59e16395205bc0b706a636a20b6c4a90202005c03b86e30de203ac25f86d7079a21fc48b8491252222dc0008e871146075405a817b02da04540008df327aa38aa0eac3cd19f640dc68041638952040400b80770dc61bc422084310fe215540b9891680cf0b1c32e8024802f058c00b80250952019c0f7835082c704040b18a5103aa0c1c40293ce82c704040338a41079e0f341488a332312058a148c067020213e452041638a0a2522033c101004a0f2c1e684a7082e106403a808f0c7a0afc40482a90cae197426483bd002e019c5268a4917da0ca44d081e902c6276a0eac2c703aa0e3c08087f3057e005c74982cf002e04041488a50858f00941e583cd0fd50a461748a2683ab0754080880900cd075601284a903de0bec080880500cd042e1e783cd06f215cc17d8a3d09e646245184101820212a401241018796007401583cd004a075408581010522359c191866303ca106c77087c8852300941e583cd05221062044c2b901110a46012810b011a1fdc148410182020d9ca2f410387960f3420d86f128c10406012801d0056040c0f782c7021204043c8902a858f042c01281ef052307541894103804a0f2c1e6810302160754188410b80560a4401281ef003a0d7c085429d8cce1ee2148c7fd241507561ae81d483df0f2c1e6810283ab00941e583cd02061d8c080891a81fb075450080fd13a107560ea89db067e26ea0eac34706b106fe2d78dfe837305ac8ee419b935e24bc27b89ac830f00e481e416385d61caa080c3d1079e0e2207ec2c1069a0d6207dd0b711e64b02044c0ad122d00960b18101004a02243f7836300ed02260808089141900964f88a0d14320094044ca130d7a28341e684ff140a49c436140258fb2359c016801d004a00ac3fb8a1501120d241a1833b13a603f449d81070a022812044c7d91ace1fdc50a8089124e3b9c49188d70eb203ec502912905e20bcc4ca893b0cca2a32044d2010112156c2ae897d0672281a0b1c10102c60afc0c3838f0fda3a4c1ba8814830f058c0808a0d14321ffc6b387d50ff6284a0b1ca15002e1fcc50a8017020228341a088050e0504060b189950202075450981870f9a20243fe87f113e2285450c87590372197c0df830d0336270a0c3c163132a07545098d67002e28540c389f10fae286440a8739073107564019210837f005c3e6871d07a20f2c1e7892311ae0e54502873d09b23b3c293867f0f09066e1bd8759002e1f341e783cd2402066c3db41b986f61d6417a80170f9a1d141e783cd141e1d441b7890710763c6457b92010f6e270c0cdc55b0d5613a40f78a070ace25f20c3c7fd07a20f3477b82bd09560ef42de88070f4a1bf20b1c4ab003a061c50982c7052a066c0dc8a150ffa359c0df89f1077a16f41b287a501d6058a0dfc7d70536286414889c28373061c5098a0f079e0f3400b87cd10121fc490d89f11432241c14d883b1e32270c90089350ab6284427490112369066e0df8a15002e1c743e688090fe227c450c829b053a1d641bd89c3135224d434e8a1103aa190c4e99219068606e40cd890725e63c6433787b6858f061c50982f9005a0074012802b074606fc50a801710121fc44f88a19058e0cec1cc83cb079e1cf429742c786f61d6400b87cd0e3a0f441e58349074a2244447890b11ae1d2c16387870c7a281433f8ece837f12ac21887fd0e6e1a641c08d67102a28643eb89f1057e06fc48b91df07790e8e0c38a13141e0e8c1d8835f14290ec617c802d003a009401580170f9a20243f8921b13e22864488878b06f63b9c4e983a5020e0d2419d43a3830e284c1ccca05072b13d42818588830f165c1e783cd1006061c00b8a150ff23a5449d82dd09da27f21c4c73b0e310c461a0873106210e061e883cb0d32184a1bfc2471ac50de617d857323e613fc48443758e721cbc17d436f8e3e18fc3a543638e5e20521afc3cb079e11221aec73910290d6e1e583cf0e8213620eac1d507a20f2c4da4359934e0d0c4d24355948e250c27e8a2e86a737bc13a8cfc85f715cc17d85030a0228f217dc94105f6251a188c353127e0c4449e435386a60c4427d8a1e86a728b42808a1a86a320143f9831386820d441898a2d0a0a28c21a8c941128e13e449f434188820f3c21c83cd09d213b4095859086730f3c1e6812b09e10cae03a841c862713f427d8a3c862313dc2798940861b1ac489b407780ee005c5004067802e019c52a430b99661e0c65642fd888a3d0a0a6c09502990bee27f856085870d041dc42bb879e123a15bc45f24910ac61a389808553202415442ad80720f62044c7d101110aae300906284ff113c6da4217808a4b120f7c2ab03dd06fe40081be81db104c0764215896e2bea039c48300e5005e3bb8016836b117c9b841b389024e920d7c66f0ce105be21a843c82c7) (ReplayFast.packedGroup 6 0x17ec86e436386c61b541744363842635646b293851ac10d7e9ab8d8a86bb4d5c6ab43398672358c54182e886730c34109803305d2356419c905b1b7d0ce636a80c508ca0ce41ae835f229a095604b803308ca0f1445c88b71d0e228c74590b524ba45247fd82770d5a09e408d820d10f6423412a435fa45a37021aecce9270a33b21adc0c505d107ae8a680970066015c23283c5117222dc45d8e871146207c74590b524ba452403d81eb0706046c1068839107e211c473861d0b8221ec8a7850d03090c369cc82e884ab20e42869416842734f46ac8213061a09541ad8075091a3d321adc9011176207c6ae8ca9120643740ac8161047a4e3c6aa43599b5e44646d942139ab20ba412a80c519b20a5418684591ac201d424682131f310d5636a8d628427174c617889f0706445c30d80572232240445d881f117e204c044827d0426216c03e8df70c990c3618686db05d10c361868075091a0364167c2e9059e3592191d3f91a910c3612a82e9220a34f212acd57061a095418882e91ab2119419191671972457c65b432384aa0c4417482951ab219fc1aa430d9aae35649a38255061a0ba46b18c8f0db632ea035d08700d50c3637382e884ab0c341748255064635621abc6df0b790d56232926d228a240486a91171ff616fc39488bb03d2207c88882f724bd0d0687e911e85d3354c6ac92451ab20d5c174835508ca0d046538901117e22dc45d88131146207c8a49075196e084403e8a9b1eed0d5e018833a86830ba46ac834106aa0d5c1ac8f2500ae01d42468901223222e4793835b20ea360497e841e86b741d46df435988ca3534480866f117222dc79388a3229213742698e650a2635221abcd5905d20d5448088bb103e0d5c1ac821100fa04c488684d302e643247bb43599ac20ba46ac835520ea0d5e6ac8901116e228c174834106aa353c00b809b08aa353491a910d1eee352411e85d3224219b48754355a6aa355a1a0c3411aa50d461d082a486830d049228d5886830ba46ac83411a7e0d448098d6886a30d446558d3f0062015c23289011ff6436c481926d117222ec100823d02b2174c73a4351a83a34fa1a0c34105d235641a883550062404c65343559ab20ba41a0835127720cec8198cb686a30c44480833b263a32ba1a0c2e91ab20d0405fc09b1d22134c0b98f77176602fa1a0d41d0647240498e8d4285d33564232848d05d20c8c1a08033248a32ac6ba824f056a3cd21a0c351195634fc1a08d6e86a3358c48088b9104a39a465443239ab20c8c6a98d5905d20d441ab800306aa358c69e8d5d1ab2240445c8f27222e185c22c8b0b1aaa091c5fc87830cda1a3c2e9931106b10d5622c8465078a240445c88b71e4e3a1c6b18d3d1aba3594337892125ee4c2c5728d1f27ce0d5466e435786ae4ee41a88d3d1ac218043118359802e467422c809b11aa357c243943f099e18a21abc35108b20f1448088b9116e3c9c7438d5d1ac6359449092f72616347c69e93e719ba23541aad2471c050d461a88d5c86a7471468f4351920222e444c8fd71aad0d268b18d70868300c4232848d056a453487e8f3511763ebc11e881f02b205849c78de885d30ba403a93bc86770edc86d4311806200d465742e99ab20ba418880330d9e491482d8d7286230c44174845f1ab2119403a848d0d9e0cec1a08901042222fc45b88bb1026228c40f9149155601f21a0c075091a507c69f433b80ea1234a0f8dd686230ba46ac83110d9e0cec1a093171ad10d069dc93171b1d0cee6c590d51b5d0ba66ac832305d10ce66d993851b5d0c8e0198ffb0412354a189d19d097e117c79f86a902b214f2174c30d08be356402b8075091a0ba418991192236375a189d11b1a9d0ba66ae846505d2098c69e42e98bf2467425f8f3f02b2168c1749192861b0c34188c0351aad0c366ab8d59262e11946c5931d09250c1e879916285f7058471942f980a611ac019854285eb1c4429242f393560e847b242eb876e4362174c1650a1a347a167c48d06e23562163c0c9231631b2162c01701ce4ec2154c8c510c90a767f58f46852305fc23a815d1d11093679f8107233907be33a9031286d07561db9168833b027c29190ae83371cf47e1416da4ae47445b980ed0ca63b54a18412982e6443404d85190251058e7d885348253005c073804521020544851819d0d4a047c094904306ae0422091cbf717ea13e45f9410b88b647c43b441039ef6036a080c465230503f679e8d1e8113227c8778c150236022205bc409231902be23c844d080a0ff49f883fa81130e0c50e4077a8523914108820f1bc1019e5d78bad0c822d4a016c66f0a9a1a22012c8c32675005e00b8706803b166c8ac4017858e005c3318024802f0f2c1e680250952105c01284a9053a019c080801700ee1f342208431079e0f3437886e3015e0074016812309d2245c2da8557015a066c0448355016e289c4f98a23058a265a05bc53109ee28c2044c93d128e13d449f402d815e042a015c03509790076057810b0056156c0578101002e01dc378802509521b8c07586d70c7a0a74033802d003a165c3f885ad016e245c04481dd098a05c407e8499117222dc44c8e87020637a47218ddf049a3902081c3cd02063a8c72b8e6b12423452081c3cd19e2379c4908de281fb397c72e8e3b25ea3792015c0af0202))))) (q (q (q (ReplayFast.packedGroup 6 0x3241638255052d0b1e11182ef23f10a5e6a78ba919ad097e36a82c682e3358c002814d04e605c43d28d5704be08f4a11425fa35a22e4480417184be355a0a6cd5702e209cc14b91670daa0532177c5d3243905361679357029a056431e8257008208ec111863d008200e4232848d243a451481085d3097e006c3a9841716e10b1e009848d058e31b46278ba926ad0bae4b38dae852f00e419d8d5284bf00e423282eb035706ac6b741719aae05c4033801304e6097c00b8c591a9a3504064935708b6335c5d485e71a9e056c68f905f064509ce0028ca882e3019c002801302e232bc6308d431af2362c064816119be4d648bb41af8da236520b8c067002605c40d7825fa6ae09562ef921c835f31646a08d47019205842f38cd682e3001465381711965019e00280668357259c655417188ca4bc20b5c9671a8d019e2328ca91aa6355c016c03905d500762628364800b001406782ce800b354c002845d04aa123406e803d0136007479293f302ee45bc11e802d1ab2119466c80671ac607ac24984870a264f5c45c88b7122619b4793854524cd019e02e94131ac900b66b18d3d224a355a00ecd59000a095424680dd003a00b414b816b1ee61234033889f03d605ec445870082d700140168297218a019e00b809b278e07aa016c297000a095424680dd003a11741a0832506b600b200ecd5904aa001417c8297003a355422e809b00ce24043d888b680cf347c00b837f00ba240445c88b71ac63c9c74390b5202a05ec6af9121111619b49668d66803b123406e803d1aae005c04d93c7003a098c82691e502b2347c48088b711d6357a00ec01d08ca50843678d60803b005c04d93c7064500166a9806704aa123406e8a3505f2007414b8d591aba11ac02e8d6308b20ca40d58d1f02d64f9c79f8d3d047a05c46b0889f120243bc60a81010c3617741058383117222fc08d81951096219c4098005054a19341778615183d05c62358170835714340d78f730356090c69e41af80ba0f142358097091a227c4808c15020205fc45c82710c2e357c43d866d0f7906ae235845902e345542e98195262500766ac8297003a05ac6b18d571202449445b8d3d1d0e477c85a8433212900766ae8d1f052e358c286805d078a11ac04b8d57003a240489191251abe22e445b82711a7a121c43d8e871146097c33690b50ab245f40bd861709b605c416680650d9a06948e18fdc80cf354c03381ab05f206bc6ae82971ac6005c2358459092622e44658f271aaa0dfc3c18bf90d1e10ac33685d31d32467425f85350b363d3a0d7cd5d052e35646aa837f08d6124c45c88b71e4e3a1c45190b51d1615648be817b04e6355c6b1878317f21a3c0b280e7035e2b842708d5e805b0c346b2802d1ac50c369838d628357019c12a848d01ba0be46ac801704aa117c82f81ab208e07ac3398ce519ba339c674859b120222e4465831319ae0c341b1431384c6181c189436384160bcc3688cee83570d8c6ac801708be417c0d589011aaa005c22f905f117e22dc4638e8711461b4485a917d1ace4aa46af877f0742159c3f2436384aa33846728cdf08ca059482683628683411c12a8324852f095466c406784aa123406e82f900ce0a5c68f82551aba14341a08d7b1b3e338419cc15f0f0611ac19c43419a3e11941a08d5506de057c286805d08ca0f1404c848d1202305408088b9116e09c430b887b11d619b43de8d5e86df057c2868415233e12fc1b2c5a31f6649621a0c50d19ba33ac0af8340853323ac45b429784aa357468f8cd91aaa057c28682970da2359a033c0671aa50a5e3bf85a723b245ea033c25500ce35746ac8cd91a3e14346aa8d6302be1e0c48088b9116e232c29d93510a71019e17c82551ab2123406e8d5d19b2347c14b801700ba1194339845f0136355c00e8d5f090e112c28d851d0d9e3584a1090ef0202305469e84db0c2e09c413191bd0d9a1b442c087c10af2359c03292eb0b4e019a00ec17f00390a5e68f8017047a23840ac805d08ca19cc22f809b1aaa08fc69e849321de040460a88b709b6185c138829705323a1c47590b51abe05ec24380650d9a1b443e08579077a359c97585a716d10d8e9788cd686b7174c8aa43418f060ce624988b90b4647b2192ccd91aca2b346ac42f984aa0be2186ccdd047e335a17cd2ad19b235946ac8d531242230424942e98ee60c92167c01318b5095600980c318b5084e25d91bc80ff005c7d18455091602741f383e50bea01fc2a28b2e83531b7c6b340139ab2084c87a8d611ab2084c0d48033068232a417486db002507ae9fc8d5e836309649dd41aba7f236b2009c1a9042600cc1748d5900ae11941e280130a4e0d6c98781ab25b6447487493971ff622e445b88bb0ba606b4101820d1d0e228c40f914900f204640d88097224642d4048880d04f212c40a185630eb614420d8cf7719bd06ae14a82f919d9004e0d482130066356402b8465059e004c0d5911d21d24e5c7fd88b9116e22ec39185d904060834451881f229201e408c8cd9012e448c0488279096235f20d5d0f508ca36cc0f58cec802700cc02b8465078a3594337911d1ff622e445b88bb040608340d881ab1e4e3a1c451881f0d0e452403c811919b2025c89190b50122004c13c84b10286158c3ad82550a2106a619c82130352356418683631972) (q (ReplayFast.packedGroup 6 0x396403984b30daa08d2294c2dd2071149601d8cb5196e14467c690028a0b115c220926089ff28d406d44fb807a06e227cc48f09ef00146cb44898912149425b8ae289eb177c93644f38b463daa278c15f0a1a131455744ed88d65082274c073046b3b54a18823505ba13aa270c15f05310f3e45c88cb079d13660b091771d4e3fb2164c2610591134611d8ee8897b1e5429244bb88b6146419144b1905e45e2252c05d094912b605080da894b45ac80a449da7a2347a219c4570ce6400435486d10865123e1cc8d5a88df49e423744898a4a173c25d802e88df50e429287110c21119605980d6889703a40738524889350e40314445813e039c01742a987421dfc2d2874706a20aa43f44443815a2ab217ac23b05ea1eaa220c09f213e018a21ecc731bd110e621c8dfe81133ff404444399b5635b2219c23b0f5510c663d94291c7a083c6ee43738646074c1b9441f86822e3a20ec09f01ce013c12982cd08324cf42fa913287e7134c1f9441ba58637a21f9c25307e5106618d9109253105362fb84d7099e40ec22b86070299105e5648aec882b135484443f3a39205d4166801a87df134c69290e7225d0f56269834117490f462ed84c507a90f3e2cd9320879b143499443cb803246021c4c67707110eee25b84e88773080483d43b18f064edc7aa43ad8a16166c8ec9162875300d44c342998532458a1d2c50900c50e8e0228b0287330fb400243958f064b1c5fc4371890e0dc21c4c51d00c50e16244938a87030984937437b81ce46e44948edf253212d49af4379961638121bac03523950dc628e867b00c5036624680d886df059488a4363890e144c22e809b046219ec0b985e90a950d6e2e88d2486ab123406e42f188ba026c177c5130912018a167c697157d09f605981c684e7133c18d85fc84bf039c0e8d0a303a1085e2c892770b1507ae8ce943f1fa1046e0618cf880c301848ae4101946a331a044c2171f7a0bfc90640678132435a009c131042d00166ac825f00260a540338005059e010c06482ef044632a46b082730daa33641ad8355120222fc46388b9104a0174080861b113e43bc08d84db22460e0c0bd86ab04fa07ac044885910ba4fe4243851311161d2444188490b1a16546b38b7d030a165c3d987bf0f8204fc61a87e30fce0c9c1d482f116c90d56009825f059e03241aa827286b7017435582951ac6227c89190ef0202046c30d8d5d0706119413e885d27f225b488042ef84be001465482ef06c60d6c69e43639bae36fc01b824f21b50bbe12f8013059e1b54177435ba796358a177c0c904e733646b08ba91ac9097e00986db00ce0b3c20a801304e6097c17793891aba35943378f55271a3552177c25f1f72357469e82ef1ac9071e24680da8027004c246800501b5004e6a9801304e6019c0e3835b06c63e8c1db848b013a3ddc2e985f5120222e479386890cda34948974363876e436c0008363265a357a1b1c46503fa05648638d1f12da35721adc1c7076e122c04e835b21b600047d1845508ca3ddc26986070bea07f40ac8d25265a0d042a885571b723f3c5d285ad07590d6e0e383b721b60004232835b265a07f46dc8159218e4d821adc46508ae0c8c33985f70c0e12d426b890103fa22dc45183f30c2e4c441ad836302ba347c291871886c74cb46d6435b83a61c620e3c3b721b600dc69e4013800a123400980da802f005c0e341d3802e074a1acc0170d290d0600b8ba08677005c59540bb802e02ea194c01715fd0c9600b869083f3005c0fc412d802e04b20c7c017031d047600b811c83e3005c0f84323802e2182189c01724e50c3600b90f685f3005c9e342e7802e41ca163c01720690a5e00b8b9c8477005c3b24231802e44820e8c01720f9073600b906882e3005c74c40ef802e2412055c01703a1018e00b844a80c3005c077405f802e0732017c017005d004e009800500ce09cc0b882c700c6010c33f80b3013a119424682971aee19bc88e80ab117e34fc47e82311ae6186488c83ef08de1acc000806100be35c4138838521b21224081827b047a064c0c882e704760b949758b5c84630014246823085df19bc04a8037049e447c7ab8823104a14a498f429782e209cc0338465000a0edc17782f9052e436c88e81fd000222e40ac932d1e4e36dc84890c70ba63ddc1fb42f9802e027417c890121b6115445c80011e4e4cb46dd8f770912144c2e9906c85df05c41398013000a019c16380630cfe0274246841505de08c600b8415008608ac0498601237603fc1188b9d09ae133c09c81050342068c0ed863b04d619ac37e88050fee134417242f988ca36cc86d896d03fa000468f92b3265a47146dd42ef876e0be474882ee85f34e6c6a742ef876e0254232911d015607f445c8d471e4e509404842c788ca317463683b7052e31a486d80ab03fa000462c8159265a18046338f77218e315214bd11900020cea0b8c27300ce004c62d8d5302e2097c1db82971b8a4dec6df4297876e119430390d9092607f400088b702b2228c1f98d610c324cb46dd8f77218e4d8c1ac425fa08e358a0b8cd53076e097c823939b02e1097e1db939b1a9905c61db84651a9e4de46eb414d84c22c343544067829a09cc0b8806684ab09246a94171991e355a0a6c27302e205348b38d90829b355c0b886d504e605c40a6825f26ae) (ReplayFast.packedGroup 6 0x2c1466b8d4902b20a6468f4233847a020436a86d12552126445f88671a7e35046a8942906a102060d68a35010107ae3d0871883cb0f3c8b14081800a06040b586d5035a026c22f82c30d9e08dc1b8808109060bd40248b1b062a46742198c7703d608f462f809b08be412c03786cf150215f42b886d10d4207941de8c8104160c1c1198c9a860f0bcc63742f582d606b4161809b08be412c36783d8858705ac36a81ad060e0b0c36782370102026c22f904b09060ba463c8317047e320410586d1192a0bd42d98b6116a62e1419e8442862f321462b8c5109c2321a161c1ad0d9e0e9c18380810daa05ac18b816b058608fc2108c7d0da232542d9843d173e1dfc3508c1a85870b0c64244478da20bd221ecc91193e144464e431798a6322c2768c8c860f06b403780810daa026c22f904b090605ac18386cf046e0c5c024846f0e1a1db411d85b50c6e111c3688c75087a0ef43a6844b16421dfc9ff8c428897327c1058dfa888f16d431b86d1077a06dc6374317835a026c22f904b0d9e05ac210918d27920854360892a860f06b4037809b08be412c241816b0ce61b3c160804908950b0e6418c890a22321a160c16509d106de1838b68810302040c0c6d502d60372044d2d1090618c4360806a810302040d6809b090601242448b1b086608f404492d1063e117c0e9816b0daa412c03786cf046e19cc0f5862d150215f42b886d10d9a1a841de8fa704e202b40c08ee3041e08cc7058dfb054206dc16082c316b506062238317030250a415a418183022ad2244c1ad0136117c825808900de0204024846f0ee6120c11d876d02d61b5436782370cfe16d431b86d1077a3e9c244807716c22e145c1889316d11226771820f16c208cc52b8b8488df120c244408182d606b404d845f20961b3c04083d987661b04495857f12b106061de8aa5154e0cc46c040818da21b540d683bd02d6026c22f904b01121b3c11b84830ce611bc2dc808105ea1aa411e80ad07b2177c77184bb00ef50a463a8077087a06046fd44bba7d22ab455387df1b8502260d68089074f026c22f904b0ce605947f2852509ae1a7494b83a70c5a008c9ee444b888210cc05683a780921484291851f03d6112c540822d0a520e9a223caad1812038ea148d7281131b3c36881ad0136117c825851f0daa05ac04484bb027e038c11e852481c700cc22385df098600cc0718209239634641798d0c897712ec292823d1c2638449168d0f1a0a0bcc6854525808a059491244c3a882130a044c16b0daa1b3c11b86d1035a026c22f904b0a3e022404044e980de120c29684e8810316e41de84bb01022da443a8d94811306b4368809b08be412c28f80330112174c8a5926d2552119c6d64089835a026c22f904b0da2148c24185250a620224945453180de02b4296c5210a46147c22580452086021c84d93a88a4b06b404d845f209605ac36784e9921a4a5a261d1cb1a2512eea14820f1c6d111e427820f109e50a40718c74810302046ca40e39a0e038c72243d9909e50a41078d7287433f5c7d491a886934a5c8254307970a1f4c5c342eb801a46a2120c475103508d61d085a11ecd08360ae850d1079080e26d8568835b05ac0c1c6d501bd06063bf83ac81c70f0c0198053012e166c8b190f9117222ec0c081831132207c8d783d91876130c1068203035a038a0d7c3071d4105ae6ad81af018608d40d7809d04820bac1a4816b05f2329c29e8d4882d708d417581af069203240b58cbe869302741a493af088e350a1a4c09d0692350c6538d4708ae48bc25d8d1d097e2b546a44349891619cc2828dce85d7123c11a8dd08483032469f4235835e030c11a8037000a44c40d780c9013a0d2412082f903564124413889b20060baa120c349046a00dc00284e920920904413889b200644c49a944e9869206bc0029131019235c493a8d72869308d401b8005069206bc04e84e905f212ec68f8d8b09e64f42274c235000a13a48248825117214b48b28d8c89d313a400281af019202746b78d69088e4eba274c005035e149c064852d09d108d600281af013a08d417c8cb30976152c65744bb8086151211ac005226206bc11a803b196e155465a4235a2620324245809d0ce632bc22b922f081240c405b8073096a08d21a4c1af097603242458673000a44c42828349031a3de41388525035614c41758cb68a633acc65445259b1e35a47598cae8693001489880c909d21494175803b2006228444d8f81117607541a48d6e8a4b149465944e99b1635a46578d8d252641220d7cd5b09f244c4298809b035e13a42a882f919ae33a493a8ce68aab177c233926c8aa313a40d78cd719ca152e01d8f9489d313e40d784e90a9344c46b044e988d6508469e41af89f214c40d784e919bd06be27c86730a62117c04d8f9b035e111c6ab41af8a6206bc27c454388de1aa411d8488835f13a489881af1b1d13a604d803d0a8a13a20d7ca35013600f406785430a8a362c6a18d691af208fc10582a9035d151620483148a87150c68f84e91b16516c14c8d8c89d319cc22f809b1f36033c8988069245e102425a84e91cb1150e339845f01363e6c6ab909f24c114f61db821c8a2300ec288403f807e111229dc51f28b224a40a9452f807e14ba299c0270b9d14c636a80da8a5f426c222452da26201a422b922f0812))) (q (q (ReplayFast.packedGroup 6 0x22407741378136036a044c69900ee09840e281cf06d6022404e809b1df103be34c807700320984032869b01de4b2c00c86d5008e13fa077c69901de01da092c2610ce602347cd8027239102268258773011103be02093e30c0a052c166826103b20dac01383270ee6412a049c7a11249023628d833480e30c0c16440658daa0fd400c404787264b3a00cc07727c6120c33980650136117c131904b008e0064368851b06e246f438c82b705a21ce409d808b09410066032804700ee030c034845f0136412c131904d0906149417481970126023436880ef232a09bc2dc8071011e006472d812505ce05aa038c48300d2473c0398f610d820e748328070811b120c034904b047602248de81cb02e212dc0468e588127117c04d8673088e0ada023c077008e1814032845f0136412c131904d27c61b5406e806f06e6052c17486d10d3209bc04981550b7204dc8ca8dff1c1635fc03540938d8a4e7468b404780ca117c04d8077008e098c2418673056e1b5411d86d102763ff477481e1034208e4250408980d201040178213209501c60348041012639640e2812d25d5019603286d505a50196038818300ee01943a980690082072c22286d502f21a6c36880771946036c04e837301de0222038c07100ee019430293e30d36052c0bc417180d20104302860701d2043c25a92b106b20ff4013808f03b101c60c1807700ca181436a86d10d3a06943a7807727c6181434d814b0d3a1b4406d8ca3013a0c8c1b980ef05d216e41978070803303d400c415581ea0b9a00cc01925a9052e04f834881df01a424186bf01de100a09dc6a10d3e13440ed412f8cc23962040c0730101049e24184e30a36100c35f8594824b37fc70585a900d502b628e930480cb1b540c1806900ca02b40bc80db03160a22056c06500ee1b4405686d527c6049c77082d107260554651839b01124b4406d40898b7a0ef472d84171acd019603b84830da202b477082cb05a21b541de804b27c619cc032817901ea027c94b8fd51f361a7c2de80db1a4e0dec2c88e5b1ace01ae59093ff18861f4c5fe406583061b440568ee100ee0b2c80786d500d6120c06d8103013a0a1c072806480d701dc807812519461b4416580db00d6086c0df406b817a0b2c034806b0052039498d82e5011207fa035c5bd013a02f4165804b09063f54040927700d6023472d812e824b0b2c025809f01ce3f541728adf25d902b636a8125015a049e96780da815b049436a80ad027605e2056c1250daa060c056807700961b4409d8ca307260e6c80783bd0cfe036c047808b25a24634544810d0b72501c01481e10d42049c038c0711bfd02b603480770096120c0ed81df0d4600a4013904b02120854056413b8316036a092c6730daa01dc025818300d2403c36883bd024a05640bc809f01ce00fc7ea814101fe052c0b885b90276017c97581ad151e1ce4190928b256d04ee25f900f03b62a3c72d823d0d420c840db813a829701dc0c18673009604940bc809f01ce3f540a58f9b0d46076c11381bf811e02020aac0e7252e05520b8c5bd0a7605c20a8c0e702a106de0db943b17d106de0db8343066e2f620dbcbc906622f4209dcdff1c06119c56a81fd199d04e652d8af90a062bc2092d00f02724bac034804b024904e602581df00520684084813b20c904be5838b1109fa297a093c49f15b62b6456e889315ad04960728127027204940974151a52e05420d6d2b1025d06061a58ac715722aea038ce031c16168420b406580963f541728071024e0ff40328420826f04dc5c982b117a60ccc5ed416b82d606045eb833f17fd06061a6834717a105ae5c88bb106862e6a0a0d19b23823e1a09bc39f065a2e4a056c08d07f9020693b80711cb101de03b848f1c321b3c0d68a3500ee05ac63d8081035a02fc03b816b035a020436a867324d6026c17c845f209604dc1748dd3015a10c411b8421006634c45af814119fa090471040ad886208dc0b980ac826f02040d681730136117c825867324d60ba403b8dff02d61b542188237015a1084241845f013619cc8d98b5f08520cf45bb40ad88422aa2040c6cf035a28d409b86d5030206b403b816b086208dc04d845f2096120c0df808106e21b4428d82c308720ef40568aa6810301dc2da86d10101060603b86d502d610c411b86d108720ef42108b66826f04dc0b58b05035904de0d6809b08be412c29085230a3e01dc0b586d5086208dc16093f50da204dc040c439077a396c5b440778d9e34f40d68a35035a01dc0b580811902026c17c86d518ba082c0c081b7047e1b4463f823518dd06de05f8c8a830350842338c7e810306b451a81ad00ee02fc0d6809b00ee1b5417c8d611aae083c01985df109e49b42338e03047e37ca03bc1ad146a123c0408dd10d9e0604040816b18e201dc36881ad0136117c82586d50a360dc42418081036e08cc161c09b00924274219423380ee06b422f809b209605ac1ec41b79baa08f46e594291a820bcc6a8407780ee02040b58c7080ef1b3c0408dd5058606b417a82331e7e056404d8483009210cc040845f209605ac339806f018a110411b830708de1db411d85b50da20ef403b81b71acd0c1e2cd8d4885eb05ac36a80dd046601bc0d6809b08be412c241816b0ce601141608542846702041198d46858706b40b580810746) (ReplayFast.packedGroup 6 0x447489188b904f2232c2d183cd028d0836106941b1ac508366b1804915d2080c2fb8107057a41c2101cd61245a34f20f2c4cf20ed038681d84408017002c6b240b5831a48ac8e2908b1255002e6ab80b50016001407080c51951038601882851256225407081e509e612720f2c527031a18dc6db93cb1a921074701825105910386018859b0a164a4c0d7911f093a34f420e8d548017123400c80c519960a140f280c51256123400c81eb2526083410185a3091a00642939361050a03140f58827103e208c7428f81006224ac0bd8d1f1cc2454c25f80e1001601e4098808a841b24ac0bd889504ba123400c8d1f041a0a664ae8dbe84bb24ac101c48d003206346dc41eb8062149c7d7849d03d610746c141eb8bf63da20f2c48d0032080a0e6c4670b3615aa05ac0b51aad072e1cc8e1c835f09440e540b5816a036209fc41d093902d6024809b091a06bc28680b5000a0bcc09f8dc504ba48940ac8365053212fc6dd919d20ee0ac209fc053000a143409f84590136149c246801902e236fc0d8834f053249641b28db9117612fc1b8881f20ee3a845c78d4c816b06bc2868cd9016a06c419c8d84816b00140b885a324b222e445b88cb079a02d40d88d80816b11ac0298e87016a0014286813f08b2026c91681b11a82348488a837102b2464c0f584bf20ee3f3a0d7c1e51a3e001424682f500a606bc5828dc4835f2c0422c848d003205947f2911509ae133c0b88d4d039a36fc0d78db885eb123417a801919d50bd65828d1a85e733ac00c8cec83cb347c0028b0108b2355466c878305e607946b28171880e39ec2f6919f08b2026c184817106e2066a179d22d06de34f20f2c4591b823f9426784bf09ae07340f28db6828f19bc286846923622f1c45c88b707920f1c46581470a723b5c3c0877911110ba63378f5485a71dcc03142c58902103c8e780690a5d054e28f815281131434044424582c20914053882b10523d2475282c485a3196432f8f59085e4982164cf550856072a162c16126564ba41d840a9815242da161c4691a1102e605c911c85832adc88e408f8b42023a15bc24900b20292077c0ef20890166415805910450ac62408084811f023c24a42898b521d1c45e8f6e83fb109c0fe42878262086a137c2df1d6d098622a8ff32309091e798911c84830e646f6423f887e17147ac4239848e37f202cc86711fa3a1c02c4235995e51346bc4233825208ae08a80b4844f44946eb421b84562b2a10cc66f01f5084e26290051e15078e1cc8e0c82970f0c0a58fe082ff0fec618817e811b078c04642038732386a055c06901ee03fc05541c389a6070a0ffcf3f21924672001c003000e4a1a0f5d4272339078e48c85652159078699585c90729076e2ee92411d41075e8c6932f1255073e33093230221072e0b091bf05f50716388860c83873e8c8ce85f51a4a012422c809b02e62a2c814841e837f142c2cc87830a69044e0988112836f3e5c58f41ada1360c4a0d2ce7b233e4f242e28fe8815702aca18418f9daa46ea0c5c4d5099a0cea0c1d2630002504a0bfc66103c505c6203862709063b4c18440b9917e02e445b416f84ea4cea0b5c459090a101c03783ff0c4a0aac0248f36817302e443388fd03850166124866f04ea11dc56781d71d36246449090ad23d21ad40f491b500b20e1c8064155a3a60c4a0a5c837011105063d7888d0c120faa09dc60724f504de387838b1f9504be76187c30eda018a047c8bf116e23f443e808e824f00646664103890a01bc3da84670b4222dc081856d10fa09c430b892b0ade100a092c0191ac9040e242806f0b4211cc3da88bf116e15b447e887d0c2e3e2c201842b040503f68bc80ef91b23ce200cc01909f1037e05080fc815b027c1624093813e443a047c4730d71023604b8b6a8117012c2c74089812e10ea041c9b123a1020604f818e80ef168c2124071881205ba032cc1917ea1f5c079405fa67a4422013c0f9079500663678019004e0be404e86d5026d009e36a8f1700ee009c24180690032116c33993e308523e6c28b8515237a1b443548d2500ca017c047812e80cb145c28a91bd00ca0b4426a874280cb145c28a91bd00823b843aa924303be0b6c16c8140804f1b5400c845b00ee4f8c2418673004e3c5c21440479a3e05fc6af402780ee006436a8673004e0adc06f402780ee116c9f186051a4a4ebc1918136803301dc9f1801904c2019403480270da202042de804700e20e0411183bf071e0e340448219024e07aa023c0770116089c130808300d2011c04782e509ce3962045c38100ed020633980770032009c045808d00e21b4403284830e1e0e041118081071a040a046d04d06ce0ada045c019004e0194056808d008f01dc1118069011e022c72c8093096e011c34f904b0646026c833409380ee4f8c049804780ee098433982b701b6011c96540ad8032009c032808d010301dc241806925d6089c1118673011e473c72c808109ca1b04081809b08be4f9c15b84bd2095023603b8019004e0e02044c6730f2a0c64056402780ca01dc00c869b004e049411180770ce60dcc04681371f35009e00c8089004e0ebc1c692cf09fd009e03b801904c2019434d86d10c0a022445a85b9201e1b5426483bf23d60c14013904b01de46f425b84b511b503be38a8a8f1729022600c869b00ca)) (q (ReplayFast.packedGroup 6 0xd040e28ae315021e5ca1e83ef2606021c39f80e522ea461c5508af282bf123400c90c482a322542468019013a144c1788f030cf246748479302821f05240138009021e02fc6ba410f821e35da0a6c45507a9052601393bc828f009c1aa413b9e4a41e2004c009004e37c207ac3b3084203d48c6402798b600240138d5d0572443209cc37103ca02f2087cf77221a174c11e88b2804f355c0028027021e04ae24680191ac5043e01380d9001232a40878d5d11e222546b093cb276a124c45c88251f5e056412884550916027469e83d51aa9043e04e8d5d08aa3c0c1b8810f279643c469e410f912a358207ac45b090a027428980630cea1b1c49584150271009e6ab800501b200246ae812b1dd604ec08780f52026009a07ac14901ea124445c88251f5e0564242806f009a134c7bb8a8b028e100c75c892a828f01342698a8b20b2051c201414988d239ba087cccb202604ec013c48500de027402684d31eee4e4c30185f1058e03a40178027021d04ee7758485013a144c897814d029238bc2348485013a144c897929503ca134c7bb81b326fa4d0c09d8faf0b2e3cca0a6c485013a144c8978cb9029343fc14941398a26138c2bb82c70f3e153a095cd5d090a01bc04e867f1dd632a40a68139009e3e8c2698f77025617d44958d25225e19f438a813b040a100c3078147005d04ae242806f1eee3ae40958402827304e40a4414d9aca02749408251036635520a4cd4f279637020a3cf7704de4c6a095c04f1f461214037809d0cc24cf4692912f0cfa1c54275812b274504ee22a8b8f0476153a09cc0310cfe11a42fd90d8823308041f940f58b3a36e2078c115245103864128fde801300246a940bd971e3f3c26b81b72211005e00b80f501e203e40ff4017802e0b9c12640b182be347a014c029017a02c4854903105be0464a1c944680531214037809d125600a40cc82df01c2046633084eb005e133c2fb85328207149c24682b4816342a4242806f013a0a3416d81fb0161039e02481b902ca039a05ec04d0cee19d43639109080617dc33090b9005d02c6201866103f1026623582c28013002462d4027a822121403781bd04ae181c95c400b82c23d5412881fc8013355c00580b1018a355c00580b1000a002401340119dfa0732007c77105a5002600480050162040c2d191c51a3e143404c848500de02cc8d88bc7117222fc45d8007001e004441286c911fa207c9f5807900f60bdc09993a302f602f40a481390aee463420184070c2e32dc99d8207023104e65e389c703ce04661be827a8207168c00280b100124714242809d08d2040c68f91511971040e293825b0526053c25f8509217a4a2c3bb81632239002600280b10276123429385b50c6e1aac8d888b9116e22ec412887d103e4e8c0bd80bd0272347c28692f727d6002400389c7196a0afc15e8103039a27dc4cc807902320eaa09dc005016211a435585270c6e04ec24888b9104a07ac65c413b809a1214037809d08ae50440a6813b274600a40cc82df0a6600bc33080e181c2100a09dd3a30273059c09d4027804e19bc23486ab0a4e4e8c8a688b9116e209409c8159194604ee0c4848500de431c056813b231a100c203860e827305ec2938faf1f9a0c2c68f83ad25bd038631a939f287240c205ac4570c060382014c2e30256100c31a939f0891009e037809d0a4e013405a81791946051c20393c327924634703862b02a2139c09c88810326421c10f8029005e068407c818104da18040134181865e06041da87ac8343193c1f440298b0e0854312804d278600a484d90570556442421a87750de21eb209cce07279201bc04e892b05060abc1538bbf063e0cbc17f82cb0602426c01780f9027105462468637147d051e05a81471ac602742938ca3090a11a4149814f097e1424557414f88ae0e2414981ef2211051e2938ca302f20134242806f013a11a4355848d0c6e16d40d8895f12c600bc3308491080622e44128faf274602f498d8ad105be0e6c31a939f162a50e481886af250e335209dc04d1516041e26784ea816b01343558527016a056407393c31b0632e2073d0c701ce01bc056804d090a183c8e9840315160f7426784eb05c20624186814e816b1aac234806f015a054405a840727924634315909b1e8a18042678107044a4a6c27582dd054e4cfa05ac06f015a1214355860f23a6100c09d818d016a4a6c91584e712561c4c3b8831d050242e492a82e507be4ae209dc06f015a11a407385270c6e124445c88251f5e04ec03780ad0d56121423485270c6e06840a382b3267d051e056860f0806039c16e82d90596088427590710e2a1484881814682771aac24284690a4e18dc24888b9119601bc04e81bd1996115c08784bf09ae133c29b903b0749043e0269237287a04eca19810e837b0b7416d937e82a301bc056804d218e06c420393c9231a18ac84d85cd1516073c16584d71a4e05420d8c5270c6e0134242806f0c1e100c2488a8b117212fc4128ad51f5e32d20a3c60f0806124426d88b9116e209443e8faf0ad63352058ccd901b2001410181b1041a101c29381d11cf6174c0588159028d02c60248459037a02c20e8c4071cf6174c024845902ca039c058823d166218dc521848103a106f611e81bc8407001406c820d08b2080c88a815902ca051e68f8053012e) (ReplayFast.packedGroup 6 0x11e0048d4d0b4600dc942803f26c100ae00490471a9a168c01b9285058a4d82001c07d0056123400180b701b5000e6ae8d650056011c04380f905d219bc8d888b9104a35546af8003027d021e00480cf1951011e023867f0ec20362023c02b008e19fc00480e7010e03e62cd8d5e81cf033c2fd4047801201a4204822f019e3d6c65a804722c6174c45c8f27264a1bc465e4087801201a420480431662174c7a3842f086e3d640aa83fc808f01a42048fe680573594023807d0056021c6f89127236222e4412911f1baa0ae40624087805600240148cc6805700ac043807d0cfe036411e80c50ec1036604a9127236222e445b88251e4e029c05293090a564e9a062c009081201a42408029008612341119067017e18048e981d9020a07c421b922e817f10249c091ba810f002401481c700fb19fc00480c9010e011c05f846900f902fe00480c9008e02fc6f8866f001210249e486170192030c0348103236222fc45b88fd0d6a09c493f838502f632ac06f8fcd1a5d02fe023807d801203246fc4047808e0a5424680db00fa0a5405bc67f011b0024204919f1cf601a424686fb05a2193c7ad8ed50801021e0048409279202dc034848d0df64cdc327818f1eb5011e0238009081201f406180871aba35943378d5f0b36000c5bd4087998e4f2430b9373092a22fc45b88fd10fa333433786b501b2332203ec047001200a403e8249195101f60048029052a123489380db0012102424a88b9104a00ac6ae8009008609147ef83531aa900ae0048ca90053102403484811eb2026c73d919f0ca63d6c07f829721623cfa009d165117e22dc47e8e870119002662d801300123dfc24680bf00560314073848301f200a47928e4d038500a607c80290cfe004c0048295218a03e4073807d005219fc0d2806f0906026c0d9808681f3357407c8029002600242d1930d1172232c79381e11aa903e622c8b0b01f23574009800900524c3469e88bb103e22e44258211048600cc0ed40f980fa3582073c48d005219fc03e801300120a5437d407d81ce01f207bc2eb0375039e01580131aae039c0b5800481cf01f401580c5000a01bc04d84810026002401482950cfe012422c840707ca0aac1f381e507fe174c2f685fd0c56147411d81a700c600bc336877101f203dc79f823d04ce1a241b688f7073e21a415282091a7902fe1cc84f6805300140148c5a80bf3d8c15040298056358c062805f00fa02fc0098009052a123400c941b0092115c0378485013a039c014405f818a115c0378485013a0e2403e8049020217dc82680f700bd040603e80c5020202fc6ae4101820212340924101818a01f4a0d801300120a5411b9429020224ac0c881930a4e506c0248485013a115c1c4806f029e0a4c884857f0806185c84d862f223a00bc14b82e5117e03dc07c886710263cfc11e82a5073e0c3c3a2864b1ac10406a0d942904e211a42938485013a053c1498509217a12fc88e92ef117208f44658f3f2516056480540d984e2075a062c0131aad01f624680131efa0022009c01318b5009e2d183d10931004e2468027052a004ca30405b84ea501404b839908d20f0c88e941304524d2445f800100b623f49369145123217842eb861f095e3f6a009c01318b500460089162805700ac09d4013800a0404009810f283a043c0898013004e03640628035091a00640b9910d255608f49488499097e22e445d884b103e01f46ed40c5821e031400940d98026043c062810f008a123400c83d301b1043e0b3810f0227009c0098163283a4c3c88e8469006a451445c88bb103e212c25f81731a7a01f610491a9022601f2087c48d024d004e0098101804e00ae14a8354802700ac0098167091a006451a8cba8057123400c80131c52004c24680192496119c6dd848d003200d40138f7f00563612009c1670026043c08040138026043c7004013804e12347be8169006a004c998878f1a8d004e88e88bb103e11a401a9145097e0824009807c82d311a468f84f11ab9059e0508163891a3df4013415fa1c63aa20a8c51902d2097a0a3c07700c504ee0138c5a821b12340758cf481b31b8c9d540c585e201de0b982cf2219009e0138d528057491c0588076804f009c0628027027600240158005091a00646b280d919521b9c375848d00320f4c2dd8421231a4174086804b01e9043622d8497274622e410a8f9081eb370c9348d5081b3001424683d30dce03d2023c4691ac900ae0048d63191e32a2013ccd90056036409d80090252011c013402b99b204ec06c8a83001204ec06c802b028e09646b2845d01360dc42438513006a05cc1b185970b5a3fdc2f481312606481c086414781b2443409d402b8056358a08bc3450511009e23590f92322009c75e402b88d2447445b8e87006a457c8ea805306ea00ac8918ebd022e0bdc13c82771d1904ee09d80c5028e33620a4cceb23aa335a0a3c0092766357209dc48d001204ec0a3801922cd051e004813b028e05246598035251a32d20a4c0050db60a1449583d3091a0ecc04e801908c210848c6857f0d763e6a0a3c009198e4ecc650413b801235746b2810f88d2492a013c50125ca20c2004c0271bd6009c0a38149021e00241208151091604ec0e14151912a123400c81a500de122c04e815102be021e0bb804908b2134c7bb8a251516)))) (q (q (q (ReplayFast.packedGroup 6 0x462358011004e004424680010032000c0048d931b1636346b4802504ea13ec5d38d1e8023002401e800127e6009469e801124d23582012c48d000200640018d931a86363c6c68d690b3a082c13a893700bd005e043827c802711ac0098071002e0024067802500764a3a009c0050902000422d8513002632a2013c0250076451c2768dae802312340008019002100962468001003234fc6a781831a8d005e65392f11965004e04d8146802313b46e040018002358a005c08f001100060008071091a028448b800122ce01c2000c001195200240618cd8800300040058009000a44c46b2400b8022002c6af846b002500460438d528003002c0388ca91abe123400493c51ac23364013846722be124c00088b71d0e08ca005c087091a005c05b800b01d600240028069090244c420784a307fe136c30b8011004a00a401e85a319b200142408009081e01a41ff86170946136c898846b092a22fc45d88fd116205bc02d8287008500a605b848d010e005c48b800a804b33940148db28023002400291311ade040c0d58099098a00f48a680ab1176086c458936e8017002402380110012168c01281c7001601a42409131081e0ffc30b80b90006046c00440b9800611ac24a88bf11fa05bc70b40258012168c00183991c6a01a42409131081e0ffc71c8617236222fc47e8024816f01c400b80279aba009c6b0401181860042055cd3f2832336a023c0031b15010e2628506802f123400b8087195201c407580431e4a011c589810c808f117404d82310012256c11e8f250cda11ac0af8047000a44c41134047801200148988d728087123403880eb19b201c404d845d046219b4021846b00120014983913102be3582021c46b00e2026c22e82310cda002412091311bea4c3c0af4017891a021c00b8043008e03ac0558f25016e340c22e809b0a261204031866d261e11ac22e849311723824793868b0eee1df40b990d11c6102de02181ca81571234021804701d61174004809b0a2635dc0e5848100c619b405b846b017202ac20791cf0c4a19f4886826702ee0d0425f80fb1bb502e611e895b024102de8928cf28157352c872405ba24a353a023c0031c2d010e246804301d6011c02d8cd8808f010c120930f008e117404d85130902018c004848d081e473c2e5867d04763e7c03ec5ad0df9011e45985db1be9010e00180090186337c0018043008e01f47928d790a9a4d2c05c407d9e4a08e2021c009018601c402191d51b9501c60018d56808f000c6f5404380b60522014c2752691005e043848d122e00460018cae8017078c001c003091a00646b180470006002400b800509063d6431680690812396426d9131001600440bd807c801701c40048005000600a402385a3008610240058245015609242418f590c5a380c24c84191172038468f40ab800600140048017005202aa005c00b1aa502ae2418f59008601a42048e59013a06b2014c009000a01a420480031cb2139c039801725920b947b080710012001405f80290086102412280b70006005c89880ab1732375a055c249093202ac45c8d41104a47147ef8d1e817f00240028409000644c4005806900e239642738073002e4b2417280091ae64f2c7b08d3e816f168c01440aba1be109c2654029891a0024002840900d2000c8988019002e00a40388e5909ce01cc96482e5001236bc9e58f611a8d01f689e892a80e300240018005002e01c406180ab09063d6431680690812396426d9131227a24ac0bd8011199101c60048005002e000c03e8070815712340048005002e030c00180190052331a038c48d0012000c002913109063d6430b8017018601c400c80291eba32dc653820b0bba192424c407d80d2102472c80732592139c95e40718012005c061800b198100a62049131008601fc014406782ea053200bc009000a019c00184831eb218b403484091cb201c404d84591cf6467c0cd83710156198476a8017151101c6246800b01b5019e001800909063d64316913108121234005801900860a7422c80da8017000c0958071001600ae00480c919b1002e0048005091a002c03e8253019201a404380a10812000c8338223008e02fc2e9846b005606540d4402b808e149c03e808708d600242468003000a102400585a324b200ac45c88cb083a347c3418066811b00fc68f407d80fa021c0468d3d006e2e5a046c009091a000c00c80e680fb00140048003091a006431e8029010e375401b824f224e2e22038c00500121524001400b810e011c0058d54808f002400290991ab900ae1ab8a0a800700140049099000500a622a926127f608fc9f64003800a3574014802b00121024021848d00060284023904720ba036a001c029001210240218003208e417400480030056123406d840908ae3d1c03881590d3a3cfa038c0030012407401484bf15aa357a001c02b0052000c0468cb88053011c004840900d212041fe84e3005200ac24684570e0a036c04e838880573574043802b008e002480e84bf1abe2b540ae81611a3e355418d8968808f000c6b1402b9aca357400480cf0192000c015900f018a08f412980471b06029c41288b924b233aa023c009201e332a015c469010e0024204806909020ff42718f59000600ac8e9804700e2407422b87050a0a3d1c1c48d1f0ca605747ad80ff12a9) (ReplayFast.packedGroup 6 0x35446a68c590cde1dec01885fb1ead01f63778b7301da411c2e980d500fa02ac0618acf1ac5030e01b8d751bf619bc127877b1ea243b406f82731bd102ae6d88acf1add02a6054803d0156363c6b9931918d102aea078c5d203e35a2054cfab1aae407c62d403d9b5e362c8208d6e80771314054401f9a86459c01e40098012005c0088477003e34f46ae803b1aa609d41db940f06c231a203bcd6b00ee02aa041c3ed01564e145848d7280771bb401b803b1b7e4f6437a8dc2807700dc23b8ad318d60a64827881b02b24d840bd8ed0803f34f406a8d53281e3582004c017002200746538cb7003e32bc262803b07ae225c45191db196200241d48c4c801332dc657803b23a2185c06a80091955007e65b8ca7018632ac13a820b003e2c24626401f996e11ec3558b730ba6020c37485f1217a32f43a3801f196247440a7913b0ca62632041ccb71972020c7df8cb0818732dc06a8c4d01861bb465c40c3841e177406186f5197902a61e180370cde093c2f180a881c304b408340db841e12ac5b740458966011206cc08f018a476c3578644819f11345048c1b04763b043d3873907c501de01880768193324c7df8c98818b11dc8ed84dd1151030e3a388e9264902fe1e28477012e14340ae93d11ffe208c74388790d5a2a1a047c477012e0f1421691da8023005c04780bf0a4e00440618d3d0dca00e406282b71ac503164088d748187489c6ab40bfa44e18f4293835d002102e6a168920811f005c2938011011e358405c8d3d1aae41046a940b99f065034055803100ee02de6b98d3f270a35aa055cc6918ba3a74631403d8df201f401b803d1b7e0adc6b9403d8df201f401b8099208235d4127803c8133364415b8d68811f149c008808f01323eac2938011011e026469e901f1aad02666b0940d1a7a4e146ac408f81aa316a03ecd3f159e353203bd429153101c65698d6280cb35ac6098d7080c33a746a2405fa41e304a022c12d09d500f601d8584805f11e41ff9409002a4022014c479080a3db402780af201217d425984eb05c618d461840279382183c0178313097216ac289860f064a4e7c2e582db05be07cc0308156804b16ac132401f8c8e22ac8ed401d9aba00460148ca9004a009c3728cd900e2009c23c80d11aa609d4886823d244e05cc377845d01360044792805f02a2347c00f801d007a3f8441a88fd10ce20c4793827502964c2448c82a30a1e1f4c6de401f8b5609fc1948264802301c401380d11aa609d40228173221a1bbc22e809b002204a468f801d003e00f66dc8dc7233203f200fc2750cde2b1401e401d98de00746334011a44e019411e840b08f21bbc2d5801104fe062c13284bf003e171c2e58329011e0ffc1b491e30042080408491390cd501966308d91158a350a02fc27518c236546bc8fe110ea0dfc42f403d98b235246a880532665009e03880dd00e2009c01e805b04ea1aac02f80430252065c032405f82e6117404d86ab0902004425191cf00ee138c312807d02ad009e20780dc804b32a40438cd9004e005c06886ab00be489c0948d1f032e026413a80251b36019608a828f16650096032892118ce36344188833006a009202fc5ab08f60344913805e804f005c24d84a708220344886817300be04a468f8099004e01942878c631b0e052c5848d9f04c63512013c45d18ce363458480271a9241346dc40999ad612946b8405f82e61174289827f036a12fc04c805f18c6361c0138d9e80bf144c02f8d62813335ac62e8d69122600d47f1408f98b231ac10c8c5c810f32a4038c0d3002d009644c881f114e009200fc3fd07f6007c312818a80cb45ac490405f8cde09d402e89210d6e20cc3d988a722fe162a000c0011b4d016e0008dee808f0004707404380023882020c0011c4500f60008ce2805b048c07987d900c900a66ae80171ac200a4654910d01a6336411e8d531562316a015c23d0056318c5588d6a80573a746a9402981a232a2013c0351fc220c444c8ff5029500960a283d6803b167c07740178002356a009c00118f50046240851300c500262ef820b1d920f6a002c0011c3d000e6628001891a002400280c9002e004400e80010032000c6d989671b2500460098017091a0074000801900060edc6c980111f4a372200ec469002601c40168017800a4b640044005800a3362009cd5300560016002848d024a0002005d1d3007d001600280b30026005a002c01700e211ac002868d1ab9001600580090446000412b8041002e01c401c92650ba607740d1911d1172123422d800505821e7c3cc85bb1a4a3e42002c00500121204289800108b6002c12b801700e200e493282c10ba648243c940178166123400b808701b601c4000800b209a0564131801d0a1a149468f4017810e3574000800b01661234a0e80da802712342564011891a000400c821d10c636ea005c00b00e2004c00880a10072009400b81aa804b00e4000916123ce22e411e93270495005e1db91e68023002c03880110027002c038846b002600b469f401380e2002c971800b00e200e423591e7228a12fc009868d1a8d004e24680010032353c6eb824702b208f401c92650ba60b0437592af0eee03d408b8d40802300e423584f526ad002e0098087002e004424680010032357c6b28d5300120014207846b04ea002c6b386e30001)) (q (ReplayFast.packedGroup 6 0x3574009c0051aca0194009803f002d004e0098e910952005a009c017002601d403280b302e604a468f8019005201a200cc0191ac1004e00c801300ca02cc0b9812901a2347c6338c69094a00a4631401380ca02cc0098043008244c427b805d1e1622b441b812900bd006603280b3011a0064094803d1a3e011c6ab821100a600d485f8c3b096236e2023c0531ad235c46ba8f0f00bd0066044808d00ca02cc00c80470002010c75588971d0e04a4078408d80ca005c0688c5a8113034c0324087800a3592032c00500ca3592042c8f51ab101fe370801680cb01940598077002d01f603f8ca880ef1b8406b406580ca3e0c00b4065807a005c36c806480d3357c2528d5880cb01dc6548d57268a354a030c519013e018c20a810a80b7026c22983710015007e04d940d02e2007a02ccb2516660a6c5a0403f8b560d8a015c44f02ea17cc3cb80248053102c48a847d081622ba004c5ab089e11f404f8008804f17cc3cb401f88fa0124229819f080a40240e2873d1fd242bca1c85c502ca024c116817e803b08ec032400b809a1134208897f28560f92004c3710a32027c2f493fc800f113400f940b007e133c05e4005816600a400e80a10012001c03e86ab0096002c00b828f18b6026413a83b71aba00140c380271ab1001601480b3003a001c0508009001600146ab4027881a474403492570dca009a002d013204a00142098c64801702cc014801d01420024003807d001601840158099076e09d402d8d5703aa061c02c8d9e80b709d423b91d10c2e355c0ea882b11fa4cd46b1402b80b60004015804680c331746358c61005701640ea400b801600ac5b98f830ba602aa015c0a12781002e62e801318d609d456785d3001500a600b802901a2001c62d4029813202cc0048029002e32a400383b718b62af494e8d568053026400380171952316c6b182b7159e00e42e98b731aad002e91e8f6d1eee2dcc202800a800f02640038477016609d498c80870039001e6ab8091011e001c04c8b09165a012491986ab1bae00ac0304007811e021491e80991fc220c4793883701221134059808d003a01d403e80a90b2600a40038d630112347a054c379261636fa042c099161234f2015c0492466026c0cf8479080a402405791d3099e04b404284ea805348f4024844d0d5602cc0b2817d005200aa04cc07d1aa5024603a807d08c900a623c80810051023e03a807d01660372046c07500fa02cc05080d6810f0edc1b0408383da029a03ec0170dda01f4043807fa2ce355a03ec0170dda01fc04380a10166002400b923d00fa1aac0468479080a474c7b685d31ac600c43378d5d21c243b411e8d55083a020c8e4408d9ac600c46ae8d5921da02fc6aa841d1a3d020e1dc8d1e80ff021c05080b30012005c91e8d61002e5034043807d014202cc0048d631eee174c018866f21c235641288e970232355203ecc5b00ef035400b4071919e3fb2032c04f0281017e23a822a808b0abc09b403f8e2a067201ec6d3003100ee027807e806f1a7c3c9402f9db63da200fc7110e1a4282008c5a500d5002e0648c968013004400b80091952007c6ae8d3d0016357c01780d70b3247440348d57098a25842978d1e805f00dc01782131ab100be6c380b91ad1002e654800b0132007e0058017152e004400b8009001632a46ae86ab003e05b437980d6803f007c0178d5f1ac6142c04b866f049e00ec9a78d58807719bc04b8c63263e0134477897f0ba61a22017c03716e603b401780d50076367c05c8d74807712fc26c85d3012e19bc5678de91ad609cc91d80df11923fb2017cdb9056e03546b8401f9a8e007c54b8d4c803f35242cc850b0d56007c0b68c5900a600c40d782911a82347c026897f04e6402200fc66f0b32142c23b80971a8a024498f934f11a6232462c90c105f62dcc076811504e63502005c009002e0044654802f001602a469e400b805e007c355800b007600f423c840d00d203548e9803f1b6e363c2cc84c512c2023201fc037281e35a46b884c50a161664466803f01bd00f601b803d1b6e363c1098d9c807b00dca0786ed1ad235c41098d6a8077035401e400b9a8e35246a18599007213144b082131a3e351423c840d00d2002a017c01f0076017c6ae8d61281e00bc04182371ae2317403b8599080a036a017c0370d56011423c8405015e474c01783f918b6357c0298291015a347a022c0651ab216642858045018a1ed43758c6e80cb319c9c28d9a80bf1aac0b68b73239a017c6ce80d5017235ca02fc6ab02da03b4907841301aa017a01dc4510d56351c6eb8d490a16166401d8c5900a600c41488d1f009a01146a28479080a02bc80483e7096602d2022c47701b100ee6a48dd70d56104c0b68b7301da00ec6a2401f808a007a02fd40f00c901160388d60803f1aac6a38dd7003e35346a4866f0a16023c6a2847902da10140578c5923a6014c01882911a3e013404f8045201100ee8e6805e8013005c008800900fa00ec65440c391423e040ea8d5280771b9401d40998c7a0d7201dc477018600dc073809901d600ec6ba83b7253903ae6d882b71add039e061863d01ce03ac23b803b1aad03ae9ab8d9081cf18f41af40c39a86353401c82b7191e34fa03ec009002e2a5c0088017001232a403e86ef1aba358c01b93d91acd01f603e86ef1a8e) (ReplayFast.packedGroup 6 0x21e8c680048107016c85440819256001203fd1c7000901e6044829680eb431c002407381820012038c05b1ae901be02d8d7080cf016c6b7406580b635da02ec05b0519013e02d826a8087016c6f5403b80b637b200ec05b1a7d006602d8caa801b1214002400b88fe0012004c06f0009001e00280c7011e316c6548005001a02642e983b7000e002c00484052792185c00c8dbf04223da4476882a8033016c006800b0132181ca14807500e600241db8099080a1a745a840098016003405080990ba600243039429013e0edc7b49019003a209a005c0990bf200266b18007801a02642e980871aca00140048411000e00347348823114611348e380191a8a48d40058d48803300140048411238e00347348827103e08246d28d588013001c0068e69104e207c1db80990ba650a400c8da50012007600e8d448013001433f8099080a4f243168080800f022491e8019001a0edc01880a1089a0024053940d0272001ca058daf07ee01fc6db4009800a022491e8019013217d4304804f001a39a4413881f1046228c4158f49076e00c4050844d0076367402b923500f236dc098800903a6442438c851b057603a4336808b0b56098201dc3b72032356200cc0990ba6003404383b71b8240640538da0801b001402d80a10132174c23f80ab1ae600ec6bb80191aea0034027804300de10148e9940d088a037c02e80828087016c0448d77006235ac02b89b71d2e3b6c033809a8033016c03a80990c0e019400c809c8077016c01d803d1ae900ee002805b015600c404c85d3089a010c6b880ad001a013c2fa803b07ca35bc25f850b0b3206bc0388de90832037a006c05b1a7e019400640ad800a022402d8031013211fc20283e11ad648d44528825223e00bc0518d3f00ce4a6406f40438112016c0558d7301321b7475a8dfb0e8e010c2d284631add02ae02d800501321134208923d0bf234fc6ba911f1046228c0558d77238e35ac91a8d710017074c00540ab80b602642fc8d75247a34fc88f882b1e92093c91f40a980b6354a053c005080a463401880990ba61134052882b1d623d241388689125619b410a80628137016c01882010422026c6bb8d6b2546015c45288ad104a208405180a500f205640b0823d0262106a04fc05b1ae6367465b8da5076e405a04ec05b016e35da04dc05b1b6636640fb8d6e80e3016c6b780711ae102662548a2a80d701ac04c87db0faa1f84603409981321f643ef8c4a8133300c3e88c0480cb016c032409780b609a2019c005011211fc2d58513006501b616e806c8127116c03040738c0e17e411b406580ca038a034c0691add00260028017018e002404984ab00e5024e8e280048123358c02ec2551951016e02d80048027156c293801322ce000a009c005089e01042d585130d263c22001c5ab089e144c00080471aca354c6548d6300720172000c0051aba357c0008003018e32a2001c089000a0be49e980028003022400282f90026409c000401381120be4009866d011e316c04883b70db2358c7638d60812300140668d52811f032c002408d80ea0a5413483c1046e50a437c8b54811302740024087849207d2042cd2d1a3d02067f4940a801b093c018911f1d020034413405d8cde017203fc4bf00e101f616e82e105c602ec10b407789520b52039c18d027a24a40a94063813a11fc03140699ad223fc6554065841e084469f405f9ff2075202ec249269a3d5a02dc0cd002d007e23f809d006e007a029c47b002d0136023801680930e4419383930181011e0638004808712a42558c18808302741774005800a336201fc021002a0422014c249005100ce03182fd0b1614743b580628053029c7419156803f113c2a7400d801a3cb200ec2090066207c42680f680332a5c0268451080a11e4a05902507ce133c11b909d13260e24026840508f2502c05791d301c1004e2278230800b021c01e8d63002e00a401f80050032316c0298049002600746ae801f1a7a35848d4824312fe20742e98f271fe21bbc6b3401d802e00a402180199ac600740298005002e011c06980191aa634f42ee8ea1048620747938ff10081011e00980170052001400e844d1aba007c1088b0b1aaa4c1c15480418dba359a00fc017000a034c6a94011876e4062002c01f008217ec008803f000a025c62d8053195200c47b48823104e3a1c451881f1ab20f142388e8b216a48d46d291ab22923cec1c181e905ee137c41f883911ce211c30e81850b861704406814310f101060148017247a358400fc07f007e004462d8d63195202146a9401d807e316a008c01700520104008801d003e016c6b04043a47a3582008c0170052101423e8073089a004c31e80410136067c8cf80d30e7a00740e28b6d1fd2007c33c85c50dba42bc1fd8eb50f4e15c42be86cd01660a2c1c580110031007600b80290082067c202919f0e7a034c04d847d089a004c36e9195099e2c2c05e8139215e00741de876d0b6e3574008c0111acd010600b803f016601da01fc03d0032358c009801708fa00a420986dd1ace16943bd84ab019d00a66ab803d0052010400b845308fa00fc00c84c51ac6316c6a980531fae22741d08ea51a7a2c2c6aa8783037e357c0408d1f01624da2020c0d1002d00fe00b80d30053355c01480131952357426280c31e2500a636a807c8033))) (q (q (ReplayFast.packedGroup 5 0x154c21180a90eee00a400b80010f521f340084023802e0004024801f000e12fc7828d56804312ac00b401f808e32a200ac0330071000601e845b002e1ba402084ab0002144c01780531e0e007a000c01709560104000920f0776007a000c0170dd21b940008755007a002c22d80ad0956014402080070656008400a8a7f023e4932010c7551c5a29fc92680a700590056255806100ee0e5c5a34001807a010400b86e505b618e416e84ef05b2002c22d86e9015a12ac00380510656000402b80151d760274176809301e601b403980590046017401b806b1c59005601e80170dd20144372800700820cac00582dd09de015c255809300da01cc0108015121e29fa020c0170952005c02080870116005c37284ab007a015404082152346007a02ad13b010640ba022c0a7008a514403940518112005a01dc09b05d900e605080131abd00ce22781d510563d241db93090eee19bc78284bf10460f0c95280848023004404480a10026075441188a30dde38b491a805a8023358404480a9076e40fc78284c1098e0754413881f1056204c05080130072002c0068011004a175403d8135026614042818055007600cc028864b06ee0b5c40788dd11ca1d5c31086ab0d621f2c03b4051801a00cc7af827100a201ca031cf970009018602e8b430aba2d1202ec567072e304201bc00b0f3e1a4c34c835b006d004e0098ca8803302a40ea8827103e493c00c8d9e802702a41db8f0500264b5a024c04d00f9003e007804880b7372403f8da28083144c2d5844f0082105400f405785b60b6402e405380a6018a015c02b002d004600880a880772e2c05440339d6202a2017c44f0065009672480a8803b113c01240199c9602a2006c21101510026004800d0805000e2e581568003005c02380190006000400b804700860f4c033805b02b201d49b140038002010c01d80671f5a01ba000c017089e011c0218035001600ec00c8057000201bc23680031a3e018403884dd246a204480388a5003a12fc4129299005d000e02b800100de11b428792a70086005c0238019012a0f0c412889910f6450c8b48f13055a056c11e84bf0ba61a0404c8e9f00e1000600b80470032113c29380430ab616ac2898f910002000c4528065011e0fc426d8032811f1ba400b40438086001c00b407f881601fa044c08f18b501a6138807280b7016c034407d80b60242001c05b0005003e044800e80c7022403e400580c60012024c049000901060208004803f007c002402f80b600ba056c089025d02ae044818a814f016c264409f81120d0204ec05b1d25026e044811c806f022401b409980b637a2045d3c90009) (ReplayFast.packedGroup 4 0x5c02380010022025c02782cd00a200c4413881f00360094544803f0092008c00380210006080400683cb0bde363a001c827103e006c0008017008e00440278097059a01440188025007e002c227800f1512039441588670092008c021804b0be6369400e85470a8200140018013002e001c0e780091b0d007600b800b003a0db41cf945100d20a7a010c0170016113c0078001008e004402780970be60b340104025802e011c0008011012e012c0128027038200ea013c017008e000400880970096013c2f982cd089e002c0ef906b0346003c010c02b004e02ac1b685b100420112012c131002e011c0008011012e01440e48f9300f1006e0008049002e011c0088097009e008c028804b0be60b3422780070016027c969801b022204c401d8025079617fc709402380960b347829169097e209c969801b0222226c01d82ad0ba60f2a010c44f09aa14fc031401180420042009c017008e001c0098d568043005c0038d5700a2005c0238ca9000201248b488271136208c4518007062202a481180392602353491a808d002a351403f8d4e802300040248017008e001c028801124a602a41888ca91a3e08d4052815b0026208c70188a3246a23ec00a8d7b1f0a01fc6c24011802e002c2278023013e0004024801f000e358c6ab80211586)) (q (ReplayFast.packedGroup 2 0x56400b8001009a32a405180390032208c4518009002a002c6d086d91b39002e451923500a100260288001246a367a001c003002e001e0038d568007005c2558003002e113c0008049000a49449fe4005803e005a001c017008e32a40008017008e004402780970092001c02880230086000c7348d908007) (ReplayFast.packedGroup 1 0x5c0028007011202a4000805f1ab9000600b80070002358c00280030152005c9278015002e359403f8d608007014401a80a90006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26805 : (runProg 6 (evenMask 217) (s26805,get4 s26805 0) p26805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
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
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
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
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h44 h72 h74 h80 h85 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6297 u16 16) u21 21) u80 80) u85 85)
  have u89 := (R (R (R (R Z6298 u16 16) u21 21) u80 80) u85 85)
  have u59 := (R (R (R (R Z6299 u16 16) u21 21) u80 80) u85 85)
  have u123 := (R (R (R (R Z6300 u16 16) u21 21) u80 80) u85 85)
  have good : Claims4 f s26805 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3306,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z989,Z4548,Z989,Z989⟩,⟨Z1815,Z5737,Z1815,Z1815⟩,⟨Z2583,(R (R Z7582 u21 21) u85 85),Z2583,Z2583⟩⟩,⟨⟨(R u72 Z172 72),Z3589,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1180,(R Z5014 u36 36),Z1180,Z1180⟩,⟨(R u101 Z1995 101),(R (R Z6814 u21 21) u85 85),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2760⟩,⟨⟨(R u74 Z499 74),Z3835,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1424 91),Z5162,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2236 44),(R (R Z7102 u21 21) u85 85),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u120 Z2911 120)⟩,⟨⟨Z742,Z4226,Z742,Z742⟩,⟨(R u27 Z1566 27),Z5398,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2424,(R (R Z7440 u16 16) u80 80),Z2424,Z2424⟩,Z3175⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3359,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1026,Z4600,Z1026,Z1026⟩,⟨(R Z1870 u108 108),(R Z5776 u36 36),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2620 u59 59),(R (R Z7607 u21 21) u85 85),(R Z2620 u59 59),(R Z2620 u59 59)⟩⟩,⟨⟨Z247,Z3641,Z247,Z247⟩,⟨(R (R Z1224 u8 8) u56 56),Z5072,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u72 Z2052 72),(R (R Z6886 u16 16) u80 80),(R u72 Z2052 72),(R u72 Z2052 72)⟩,(R u120 Z2794 120)⟩,⟨⟨(R u91 Z546 91),Z3881,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1495 u85 85) u89 89),Z5191,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u101 Z2320 101),(R (R Z7296 u16 16) u80 80),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z859 65),Z4308,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1621,(R Z5467 u36 36),Z1621,Z1621⟩,⟨Z2443,(R (R Z7459 u16 16) u80 80),Z2443,Z2443⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3451,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1107,Z4668,Z1107,Z1107⟩,⟨(R u101 Z1898 101),Z5844,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2651,Z7675,Z2651,Z2651⟩⟩,⟨⟨Z352,Z3696,Z352,Z352⟩,⟨Z1307,Z5093,Z1307,Z1307⟩,⟨(R u44 Z2119 44),(R (R Z6959 u21 21) u85 85),(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u120 Z2839 120)⟩,⟨⟨Z621,Z4096,Z621,Z621⟩,⟨Z1512,(R Z5258 u36 36),Z1512,Z1512⟩,⟨Z2361,(R (R Z7400 u16 16) u80 80),Z2361,Z2361⟩,(R u121 Z2982 121)⟩,⟨⟨Z910,(R Z4382 u36 36),Z910,Z910⟩,⟨(R Z1658 u80 80),(R Z5549 u36 36),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2499 57),(R (R Z7484 u16 16) u80 80),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3257⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3546,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1139,Z4924,Z1139,Z1139⟩,⟨Z1957,(R (R Z6783 u16 16) u80 80),Z1957,Z1957⟩,⟨Z2688,Z7807,Z2688,Z2688⟩⟩,⟨⟨Z406,Z3784,Z406,Z406⟩,⟨(R u91 Z1388 91),(R Z5128 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2181,(R (R Z7073 u16 16) u80 80),Z2181,Z2181⟩,(R u120 Z2895 120)⟩,⟨⟨Z691,Z4162,Z691,Z691⟩,⟨Z1539,Z5356,Z1539,Z1539⟩,⟨Z2392,(R (R (R (R Z7419 u16 16) u21 21) u80 80) u85 85),Z2392,Z2392⟩,(R u57 Z3118 57)⟩,⟨⟨Z934,(R Z4476 u36 36),Z934,Z934⟩,⟨Z1752,Z5680,Z1752,Z1752⟩,⟨Z2558,Z7507,Z2558,Z2558⟩,Z3283⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u120 Z3310 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1001,(R Z4562 u36 36),Z1001,Z1001⟩,⟨Z1848,(R Z5754 u36 36),Z1848,Z1848⟩,⟨Z2587,(R (R Z7586 u21 21) u85 85),Z2587,Z2587⟩⟩,⟨⟨Z181,Z3596,Z181,Z181⟩,⟨Z1194,Z5022,Z1194,Z1194⟩,⟨(R u101 Z1999 101),Z6825,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R (R Z2776 u38 38) u56 56)⟩,⟨⟨(R u74 Z506 74),Z3859,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1428 91),Z5170,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2276,Z7116,Z2276,Z2276⟩,(R u57 Z2924 57)⟩,⟨⟨Z761,Z4252,Z761,Z761⟩,⟨(R u91 Z1580 91),Z5415,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2428,(R (R Z7445 u16 16) u80 80),Z2428,Z2428⟩,Z3181⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3376,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1030,Z4620,Z1030,Z1030⟩,⟨(R u37 Z1881 37),(R Z5782 u36 36),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2627,(R (R Z7621 u21 21) u85 85),Z2627,Z2627⟩⟩,⟨⟨(R Z272 u38 38),Z3647,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u120 Z1231 120),(R Z5078 u36 36),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u120 (R u72 Z2056 72) 120),(R (R (R (R Z6933 u16 16) u21 21) u80 80) u85 85),(R u120 (R u72 Z2056 72) 120),(R u120 (R u72 Z2056 72) 120)⟩,Z2804⟩,⟨⟨(R u91 Z555 91),Z3890,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1500,Z5205,Z1500,Z1500⟩,⟨Z2332,(R (R Z7303 u16 16) u80 80),Z2332,Z2332⟩,(R u57 Z2954 57)⟩,⟨⟨Z883,(R Z4332 u36 36),Z883,Z883⟩,⟨(R Z1630 u16 16),Z5481,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u44 Z2452 44),(R (R Z7466 u16 16) u80 80),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3206⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3465,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1111,Z4688,Z1111,Z1111⟩,⟨(R u101 Z1903 101),Z5862,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2670 u36 36) u56 56),Z7719,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R u72 Z385 72),Z3742,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1344,Z5101,Z1344,Z1344⟩,⟨(R Z2142 u10 10),(R (R Z6966 u21 21) u85 85),(R Z2142 u10 10),(R Z2142 u10 10)⟩,Z2847⟩,⟨⟨Z644,Z4116,Z644,Z644⟩,⟨Z1516,Z5292,Z1516,Z1516⟩,⟨Z2368,(R (R Z7406 u16 16) u80 80),Z2368,Z2368⟩,(R u44 Z3072 44)⟩,⟨⟨Z916,Z4396,Z916,Z916⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5591,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u121 Z2523 121),(R (R Z7488 u16 16) u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3551,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1144 u85 85),Z4945,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1961 37),(R (R Z6789 u16 16) u80 80),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2693,Z7836,Z2693,Z2693⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3794,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1395 27),Z5135,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7078 u16 16) u80 80),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u120 Z2899 120)⟩,⟨⟨(R u74 Z704 74),Z4178,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1544,Z5366,Z1544,Z1544⟩,⟨Z2403,(R (R Z7424 u16 16) u80 80),Z2403,Z2403⟩,(R u121 Z3138 121)⟩,⟨⟨(R u27 Z945 27),Z4502,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1762,Z5691,Z1762,Z1762⟩,⟨Z2567,(R (R Z7567 u21 21) u85 85),Z2567,Z2567⟩,(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3322,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1008,(R Z4572 u36 36),Z1008,Z1008⟩,⟨Z1856,(R Z5761 u36 36),Z1856,Z1856⟩,⟨Z2591,(R (R Z7591 u21 21) u85 85),Z2591,Z2591⟩⟩,⟨⟨Z187,Z3616,Z187,Z187⟩,⟨(R Z1198 u85 85),Z5036,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6847,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u120 Z2780 120)⟩,⟨⟨(R u74 Z510 74),Z3864,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1447,Z5175,Z1447,Z1447⟩,⟨Z2299,Z7150,Z2299,Z2299⟩,(R u121 Z2933 121)⟩,⟨⟨Z768,Z4272,Z768,Z768⟩,⟨(R u91 Z1590 91),Z5436,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2432,(R (R Z7450 u16 16) u80 80),Z2432,Z2432⟩,Z3187⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3384,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1035,Z4640,Z1035,Z1035⟩,⟨(R u101 Z1890 101),Z5793,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2639,(R (R Z7632 u21 21) u85 85),Z2639,Z2639⟩⟩,⟨⟨Z298,Z3663,Z298,Z298⟩,⟨(R u120 Z1236 120),Z5083,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u57 Z2076 57),(R (R Z6937 u16 16) u80 80),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z2824⟩,⟨⟨Z565,Z4068,Z565,Z565⟩,⟨Z1504,Z5221,Z1504,Z1504⟩,⟨Z2345,(R (R Z7324 u21 21) u85 85),Z2345,Z2345⟩,(R u121 Z2974 121)⟩,⟨⟨Z896,Z4342,Z896,Z896⟩,⟨Z1636,Z5492,Z1636,Z1636⟩,⟨Z2475,(R (R Z7476 u16 16) u80 80),Z2475,Z2475⟩,Z3210⟩⟩,⟨⟨⟨Z88,Z3508,Z88,Z88⟩,⟨Z1115,Z4724,Z1115,Z1115⟩,⟨(R u101 Z1934 101),Z6736,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2676,Z7759,Z2676,Z2676⟩⟩,⟨⟨(R u72 Z392 72),Z3750,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u74 Z1353 74),Z5108,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2160,Z6990,Z2160,Z2160⟩,(R u120 Z2887 120)⟩,⟨⟨Z666,Z4140,Z666,Z666⟩,⟨Z1527,(R Z5317 u36 36),Z1527,Z1527⟩,⟨Z2377,(R (R Z7410 u16 16) u80 80),Z2377,Z2377⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z925,Z4428,Z925,Z925⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5601,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2537,(R (R Z7492 u21 21) u85 85),Z2537,Z2537⟩,Z3267⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3568,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,Z4988,Z1148,Z1148⟩,⟨(R u37 Z1971 37),(R (R Z6793 u21 21) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u37 Z2708 37)⟩,⟨⟨(R u74 Z488 74),Z3811,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1399 27),(R Z5148 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2222 u123 123),Z7089,(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u120 Z2903 120)⟩,⟨⟨(R u74 Z714 74),Z4188,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1551,(R Z5376 u36 36),Z1551,Z1551⟩,⟨Z2409,(R (R Z7429 u16 16) u80 80),Z2409,Z2409⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z970 91),(R Z4516 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1787 u36 36),Z5705,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2573,(R (R Z7572 u21 21) u85 85),Z2573,Z2573⟩,(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1016,(R Z4588 u36 36),Z1016,Z1016⟩,⟨(R Z1866 u108 108),(R Z5771 u36 36),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2600,(R (R Z7597 u21 21) u85 85),Z2600,Z2600⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3633,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1203,Z5064,Z1203,Z1203⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6871,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u120 Z2790 120)⟩,⟨⟨(R u27 Z522 27),Z3874,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1477,Z5180,Z1477,Z1477⟩,⟨(R u101 Z2311 101),Z7169,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R Z773 u80 80),Z4287,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1597 91),Z5452,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u44 Z2436 44),(R (R Z7455 u16 16) u80 80),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3198⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3403,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1040,Z4652,Z1040,Z1040⟩,⟨(R u101 Z1894 101),Z5817,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2645 u123 123),Z7650,(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨(R Z324 u8 8),Z3690,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u120 (R u72 Z1243 72) 120),Z5089,(R u120 (R u72 Z1243 72) 120),(R u120 (R u72 Z1243 72) 120)⟩,⟨(R u121 Z2106 121),(R (R Z6943 u16 16) u80 80),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z2831 u56 56)⟩,⟨⟨(R u74 Z593 74),Z4080,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1508,Z5244,Z1508,Z1508⟩,⟨(R Z2353 u38 38),Z7373,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z2978 121)⟩,⟨⟨Z905,Z4360,Z905,Z905⟩,⟨Z1654,Z5525,Z1654,Z1654⟩,⟨(R Z2485 u80 80),(R (R Z7480 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,(R Z3234 u59 59)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3538,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1135,Z4909,Z1135,Z1135⟩,⟨(R u101 Z1938 101),(R (R Z6779 u16 16) u80 80),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u120 Z2680 120),Z7789,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3757,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u91 Z1379 91),Z5116,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2164 u108 108),(R (R (R (R Z7069 u16 16) u21 21) u80 80) u85 85),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u120 Z2891 120)⟩,⟨⟨Z671,Z4154,Z671,Z671⟩,⟨Z1532,Z5340,Z1532,Z1532⟩,⟨Z2381,(R (R (R (R Z7414 u16 16) u21 21) u80 80) u85 85),Z2381,Z2381⟩,(R u57 Z3106 57)⟩,⟨⟨Z930,Z4460,Z930,Z930⟩,⟨(R (R Z1735 u36 36) u38 38),Z5656,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2548,(R (R Z7498 u21 21) u85 85),Z2548,Z2548⟩,Z3274⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3574,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1168,Z4997,Z1168,Z1168⟩,⟨(R u101 Z1985 101),(R (R Z6807 u21 21) u85 85),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u101 Z2738 101)⟩,⟨⟨(R u74 Z495 74),Z3818,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u27 Z1403 27),(R Z5154 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2229 44),(R (R Z7097 u21 21) u85 85),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u120 Z2907 120)⟩,⟨⟨(R Z721 u80 80),Z4204,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u27 Z1559 27),(R Z5381 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2416,(R (R Z7434 u16 16) u80 80),Z2416,Z2416⟩,Z3166⟩,⟨⟨(R u91 Z979 91),Z4528,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1811,(R Z5715 u36 36),Z1811,Z1811⟩,⟨Z2579,(R (R Z7576 u21 21) u85 85),Z2579,Z2579⟩,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u120 Z3307 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z992,Z4552,Z992,Z992⟩,⟨Z1817,Z5750,Z1817,Z1817⟩,⟨Z2584,(R (R Z7583 u21 21) u85 85),Z2584,Z2584⟩⟩,⟨⟨Z175,Z3591,Z175,Z175⟩,⟨Z1182,(R Z5018 u36 36),Z1182,Z1182⟩,⟨(R u101 Z1996 101),Z6819,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2762⟩,⟨⟨(R u74 Z500 74),Z3841,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u91 Z1425 91),Z5163,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2239 44),(R (R Z7105 u21 21) u85 85),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z2915 57)⟩,⟨⟨Z744,Z4232,Z744,Z744⟩,⟨(R u27 Z1570 27),Z5400,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2425,(R (R Z7441 u16 16) u80 80),Z2425,Z2425⟩,Z3178⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3372,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1027,Z4612,Z1027,Z1027⟩,⟨(R u37 Z1878 37),(R Z5777 u36 36),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2621,(R (R Z7608 u21 21) u85 85),Z2621,Z2621⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3642,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5074,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u120 (R u72 Z2053 72) 120),(R (R Z6917 u16 16) u80 80),(R u120 (R u72 Z2053 72) 120),(R u120 (R u72 Z2053 72) 120)⟩,(R u120 Z2795 120)⟩,⟨⟨(R u91 Z548 91),Z3882,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1496 u89 89),Z5196,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u101 Z2322 101),(R (R Z7297 u16 16) u80 80),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z866 65),Z4312,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1627 u16 16),(R Z5472 u36 36),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u44 Z2446 44),(R (R Z7460 u16 16) u80 80),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3456,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,Z4670,Z1108,Z1108⟩,⟨(R u101 Z1899 101),Z5850,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2656,Z7676,Z2656,Z2656⟩⟩,⟨⟨(R u72 Z380 72),Z3713,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1329 u25 25),Z5095,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2122,(R (R Z6960 u21 21) u85 85),Z2122,Z2122⟩,(R u120 Z2840 120)⟩,⟨⟨Z631,Z4100,Z631,Z631⟩,⟨Z1513,(R Z5269 u36 36),Z1513,Z1513⟩,⟨Z2362,(R (R Z7401 u16 16) u80 80),Z2362,Z2362⟩,Z2998⟩,⟨⟨Z911,(R Z4384 u36 36),Z911,Z911⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5550 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u57 Z2503 57),(R (R Z7485 u16 16) u80 80),(R u57 Z2503 57),(R u57 Z2503 57)⟩,(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3547,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1140,Z4925,Z1140,Z1140⟩,⟨Z1958,(R (R Z6784 u16 16) u80 80),Z1958,Z1958⟩,⟨(R u120 Z2690 120),Z7810,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z3786,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨(R u91 Z1390 91),Z5129,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2207,(R (R Z7074 u16 16) u80 80),Z2207,Z2207⟩,(R u120 Z2896 120)⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4163,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨Z1540,Z5358,Z1540,Z1540⟩,⟨Z2395,(R (R (R (R Z7420 u16 16) u21 21) u80 80) u85 85),Z2395,Z2395⟩,(R u121 Z3132 121)⟩,⟨⟨Z935,Z4484,Z935,Z935⟩,⟨Z1759,Z5684,Z1759,Z1759⟩,⟨Z2560,Z7533,Z2560,Z2560⟩,(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3313,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1002,(R Z4563 u36 36),Z1002,Z1002⟩,⟨Z1850,(R Z5755 u36 36),Z1850,Z1850⟩,⟨Z2588,(R (R Z7587 u21 21) u85 85),Z2588,Z2588⟩⟩,⟨⟨(R u72 Z184 72),Z3613,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1195 u85 85),Z5026,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z2000 101),Z6829,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R (R Z2777 u38 38) u56 56)⟩,⟨⟨(R u74 Z507 74),Z3860,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1429 91),Z5171,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2278 37),Z7118,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨Z764,Z4256,Z764,Z764⟩,⟨(R u91 Z1584 91),Z5417,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2429,(R (R Z7447 u16 16) u80 80),Z2429,Z2429⟩,Z3182⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3378,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1031,Z4622,Z1031,Z1031⟩,⟨(R u37 Z1885 37),(R Z5787 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2630,(R (R Z7625 u21 21) u85 85),Z2630,Z2630⟩⟩,⟨⟨(R u72 Z285 72),Z3649,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u72 Z1233 72),Z5079,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u120 (R u72 Z2057 72) 120),(R (R Z6934 u16 16) u80 80),(R u120 (R u72 Z2057 72) 120),(R u120 (R u72 Z2057 72) 120)⟩,Z2806⟩,⟨⟨(R u91 Z557 91),Z3891,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1501,Z5214,Z1501,Z1501⟩,⟨Z2339,(R (R Z7304 u16 16) u80 80),Z2339,Z2339⟩,(R u57 Z2955 57)⟩,⟨⟨Z884,Z4334,Z884,Z884⟩,⟨(R Z1631 u16 16),Z5487,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2463,(R (R Z7467 u16 16) u80 80),Z2463,Z2463⟩,Z3207⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3489,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1112,Z4700,Z1112,Z1112⟩,⟨(R u101 Z1904 101),Z5872,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R (R Z2672 u36 36) u56 56),Z7729,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R u72 Z386 72),Z3743,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u74 Z1347 74),Z5103,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2148,(R (R Z6968 u21 21) u85 85),Z2148,Z2148⟩,Z2850⟩,⟨⟨Z648,Z4120,Z648,Z648⟩,⟨Z1517,Z5293,Z1517,Z1517⟩,⟨Z2371,(R (R Z7407 u16 16) u80 80),Z2371,Z2371⟩,(R Z3074 u59 59)⟩,⟨⟨Z918,Z4400,Z918,Z918⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5593,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u121 Z2525 121),(R (R Z7489 u21 21) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3563,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1145 u85 85),Z4967,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1962 37),(R (R Z6790 u16 16) u80 80),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2697,Z7840,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z443 65),Z3795,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1396 27),Z5136,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7079 u16 16) u80 80),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u120 Z2900 120)⟩,⟨⟨Z705,Z4180,Z705,Z705⟩,⟨Z1548,Z5370,Z1548,Z1548⟩,⟨Z2404,(R (R Z7425 u16 16) u80 80),Z2404,Z2404⟩,(R u121 Z3142 121)⟩,⟨⟨(R u27 Z954 27),Z4504,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1763,Z5695,Z1763,Z1763⟩,⟨Z2568,(R (R Z7568 u21 21) u85 85),Z2568,Z2568⟩,(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3326,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1009,(R Z4580 u36 36),Z1009,Z1009⟩,⟨Z1857,(R Z5763 u36 36),Z1857,Z1857⟩,⟨Z2592,(R (R Z7593 u21 21) u85 85),Z2592,Z2592⟩⟩,⟨⟨Z191,Z3619,Z191,Z191⟩,⟨Z1199,Z5037,Z1199,Z1199⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6850,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u120 Z2781 120)⟩,⟨⟨(R u74 Z511 74),Z3866,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R (R Z1469 u21 21) u25 25),Z5176,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R u101 Z2304 101),Z7159,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2939 121)⟩,⟨⟨Z770,(R Z4274 u36 36),Z770,Z770⟩,⟨(R u91 Z1591 91),Z5441,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2433,(R (R Z7451 u16 16) u80 80),Z2433,Z2433⟩,Z3192⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3385,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1036,Z4644,Z1036,Z1036⟩,⟨(R u101 Z1891 101),Z5796,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2641 u123 123),Z7641,(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨Z300,Z3665,Z300,Z300⟩,⟨(R u120 (R u72 Z1237 72) 120),Z5085,(R u120 (R u72 Z1237 72) 120),(R u120 (R u72 Z1237 72) 120)⟩,⟨(R u121 Z2093 121),(R (R Z6940 u16 16) u80 80),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z2827 u56 56)⟩,⟨⟨(R u44 Z574 44),Z4072,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1505,(R Z5225 u36 36),Z1505,Z1505⟩,⟨Z2348,(R (R Z7330 u21 21) u85 85),Z2348,Z2348⟩,(R u121 Z2975 121)⟩,⟨⟨Z898,Z4344,Z898,Z898⟩,⟨Z1647,Z5493,Z1647,Z1647⟩,⟨(R Z2482 u108 108),(R (R Z7477 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3509,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1132,Z4728,Z1132,Z1132⟩,⟨(R u101 Z1935 101),Z6737,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2677,Z7771,Z2677,Z2677⟩⟩,⟨⟨(R u72 Z395 72),Z3752,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R Z1355 u89 89),Z5112,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u74 Z2161 74),Z7027,(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u120 Z2888 120)⟩,⟨⟨Z668,Z4148,Z668,Z668⟩,⟨Z1528,Z5320,Z1528,Z1528⟩,⟨Z2378,(R (R (R (R Z7411 u16 16) u21 21) u80 80) u85 85),Z2378,Z2378⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z926,(R Z4432 u36 36),Z926,Z926⟩,⟨Z1712,Z5606,Z1712,Z1712⟩,⟨Z2541,(R (R Z7493 u21 21) u85 85),Z2541,Z2541⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3569,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1154,(R Z4992 u36 36),Z1154,Z1154⟩,⟨(R u37 Z1972 37),Z6795,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u101 Z2729 101)⟩,⟨⟨(R u74 Z489 74),Z3813,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u27 Z1400 27),(R Z5150 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2224 44),Z7093,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u120 Z2904 120)⟩,⟨⟨(R u74 Z715 74),Z4192,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1553,(R Z5377 u36 36),Z1553,Z1553⟩,⟨Z2411,(R (R Z7430 u16 16) u80 80),Z2411,Z2411⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z971 91),Z4520,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1788 u36 36),(R Z5709 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2574,(R (R Z7573 u21 21) u85 85),Z2574,Z2574⟩,(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1018,Z4592,Z1018,Z1018⟩,⟨Z1867,(R Z5772 u36 36),Z1867,Z1867⟩,⟨Z2604,(R (R Z7602 u21 21) u85 85),Z2604,Z2604⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3635,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1206,Z5065,Z1206,Z1206⟩,⟨(R u72 Z2044 72),Z6873,(R u72 Z2044 72),(R u72 Z2044 72)⟩,(R u120 Z2791 120)⟩,⟨⟨(R u27 Z531 27),Z3875,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1483,Z5181,Z1483,Z1483⟩,⟨(R u101 Z2313 101),Z7170,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z2946⟩,⟨⟨(R Z774 u80 80),Z4288,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1598 91),Z5457,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2437,(R (R Z7456 u16 16) u80 80),Z2437,Z2437⟩,Z3199⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3437,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1041,Z4656,Z1041,Z1041⟩,⟨(R u101 Z1895 101),Z5820,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2646 u123 123),Z7661,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R u72 Z331 72),Z3691,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u120 Z1245 120),Z5090,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u121 Z2109 121),(R (R Z6944 u16 16) u80 80),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u120 Z2833 120)⟩,⟨⟨(R u74 Z605 74),(R Z4084 u36 36),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1509,Z5251,Z1509,Z1509⟩,⟨(R Z2354 u38 38),Z7387,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u121 Z2979 121)⟩,⟨⟨Z906,Z4364,Z906,Z906⟩,⟨(R Z1655 u80 80),Z5527,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7481 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3539,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1136,(R Z4911 u36 36),Z1136,Z1136⟩,⟨(R u101 Z1939 101),(R (R (R (R Z6780 u16 16) u21 21) u80 80) u85 85),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2684 120),Z7803,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3763,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R u91 Z1380 91),Z5124,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2170,(R (R Z7070 u16 16) u80 80),Z2170,Z2170⟩,(R u120 Z2892 120)⟩,⟨⟨Z679,Z4156,Z679,Z679⟩,⟨Z1534,Z5341,Z1534,Z1534⟩,⟨Z2382,(R (R (R (R Z7415 u16 16) u21 21) u80 80) u85 85),Z2382,Z2382⟩,(R u57 Z3111 57)⟩,⟨⟨Z931,Z4464,Z931,Z931⟩,⟨(R Z1737 u38 38),Z5661,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2553,(R (R Z7499 u21 21) u85 85),Z2553,Z2553⟩,Z3276⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3575,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1169 u21 21),Z4999,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1986 101),(R (R Z6810 u21 21) u85 85),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u101 Z2740 101)⟩,⟨⟨(R u74 Z496 74),Z3823,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u27 Z1404 27),(R Z5155 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2230 44),(R (R Z7098 u21 21) u85 85),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u120 Z2908 120)⟩,⟨⟨Z724,Z4212,Z724,Z724⟩,⟨(R u27 Z1560 27),Z5383,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2418,(R (R Z7435 u16 16) u80 80),Z2418,Z2418⟩,Z3172⟩,⟨⟨(R u91 Z980 91),Z4532,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1812,(R Z5716 u36 36),Z1812,Z1812⟩,⟨Z2580,(R (R Z7577 u21 21) u85 85),Z2580,Z2580⟩,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z3308 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z995,(R Z4556 u36 36),Z995,Z995⟩,⟨Z1845,Z5751,Z1845,Z1845⟩,⟨Z2585,(R (R Z7584 u21 21) u85 85),Z2585,Z2585⟩⟩,⟨⟨Z176,Z3593,Z176,Z176⟩,⟨Z1184,(R Z5020 u36 36),Z1184,Z1184⟩,⟨(R u101 Z1997 101),Z6823,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2771⟩,⟨⟨(R u74 Z501 74),Z3854,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1426 91),Z5164,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2242 44),Z7108,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 Z2916 57)⟩,⟨⟨(R Z747 u16 16),Z4244,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1571 27),Z5401,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2426,(R (R Z7442 u16 16) u80 80),Z2426,Z2426⟩,Z3179⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3373,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1028,Z4614,Z1028,Z1028⟩,⟨(R u37 Z1879 37),(R Z5778 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2623,(R (R Z7609 u21 21) u85 85),Z2623,Z2623⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3644,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5076,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u120 Z2054 120),Z6928,(R u120 Z2054 120),(R u120 Z2054 120)⟩,Z2796⟩,⟨⟨(R u91 Z550 91),Z3883,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1498 u85 85) u89 89),(R Z5198 u36 36),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2325,(R (R Z7299 u16 16) u80 80),Z2325,Z2325⟩,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z872 65),Z4320,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1628,Z5474,Z1628,Z1628⟩,⟨(R u44 Z2447 44),(R (R Z7462 u16 16) u80 80),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3204⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3460,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1109,Z4672,Z1109,Z1109⟩,⟨(R u101 Z1901 101),Z5851,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2662,Z7678,Z2662,Z2662⟩⟩,⟨⟨(R u72 Z382 72),Z3727,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R (R Z1330 u10 10) u25 25),Z5099,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u44 Z2128 44),(R (R Z6963 u21 21) u85 85),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u120 Z2841 120)⟩,⟨⟨Z640,Z4104,Z640,Z640⟩,⟨Z1514,(R Z5270 u36 36),Z1514,Z1514⟩,⟨Z2366,(R (R Z7402 u16 16) u80 80),Z2366,Z2366⟩,Z3052⟩,⟨⟨Z913,Z4392,Z913,Z913⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5567,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2516 121),(R (R Z7486 u16 16) u80 80),(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3548,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1141,Z4929,Z1141,Z1141⟩,⟨(R u37 Z1959 37),(R (R Z6787 u16 16) u80 80),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 Z2691 120),Z7811,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3789,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5131,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2211,(R (R Z7076 u16 16) u80 80),Z2211,Z2211⟩,(R u120 Z2897 120)⟩,⟨⟨(R u74 Z702 74),Z4168,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1541,Z5360,Z1541,Z1541⟩,⟨Z2398,(R (R (R (R Z7421 u16 16) u21 21) u80 80) u85 85),Z2398,Z2398⟩,(R u121 Z3136 121)⟩,⟨⟨Z936,Z4486,Z936,Z936⟩,⟨Z1760,Z5688,Z1760,Z1760⟩,⟨Z2563,Z7540,Z2563,Z2563⟩,(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3317,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1003,(R Z4564 u36 36),Z1003,Z1003⟩,⟨Z1851,(R Z5759 u36 36),Z1851,Z1851⟩,⟨Z2589,(R (R Z7588 u21 21) u85 85),Z2589,Z2589⟩⟩,⟨⟨(R u72 Z185 72),Z3614,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1196 u85 85),Z5029,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2011,Z6835,Z2011,Z2011⟩,(R Z2778 u38 38)⟩,⟨⟨(R u74 Z508 74),Z3861,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1430 91),Z5172,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2285 37),Z7124,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2931 121)⟩,⟨⟨Z765,Z4258,Z765,Z765⟩,⟨(R u91 Z1585 91),Z5431,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2430,(R (R Z7448 u16 16) u80 80),Z2430,Z2430⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3380,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1033,Z4624,Z1033,Z1033⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5788 u36 36),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2632,(R (R Z7626 u21 21) u85 85),Z2632,Z2632⟩⟩,⟨⟨(R u72 Z287 72),Z3651,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u120 Z1234 120),Z5081,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u57 Z2067 57),(R (R Z6935 u16 16) u80 80),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2819⟩,⟨⟨(R u91 Z558 91),Z4060,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1502,Z5215,Z1502,Z1502⟩,⟨Z2341,(R (R Z7305 u16 16) u80 80),Z2341,Z2341⟩,(R u57 Z2956 57)⟩,⟨⟨Z887,Z4336,Z887,Z887⟩,⟨(R Z1632 u16 16),Z5488,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2464,(R (R Z7474 u16 16) u80 80),Z2464,Z2464⟩,Z3208⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3491,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1113,Z4704,Z1113,Z1113⟩,⟨(R u101 Z1932 101),(R (R Z6716 u16 16) u80 80),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R (R Z2673 u36 36) u56 56),Z7730,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R u72 Z389 72),Z3746,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u74 Z1350 74),(R Z5105 u36 36),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u74 Z2150 74),(R (R Z6969 u21 21) u85 85),(R u74 Z2150 74),(R u74 Z2150 74)⟩,Z2858⟩,⟨⟨Z656,Z4126,Z656,Z656⟩,⟨Z1518,Z5300,Z1518,Z1518⟩,⟨Z2374,(R (R Z7408 u16 16) u80 80),Z2374,Z2374⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z921,Z4412,Z921,Z921⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5595,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2529 121),(R (R Z7490 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1146 u85 85),Z4979,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1969 37),(R (R Z6791 u16 16) u80 80),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2700,Z7843,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z450 65),Z3799,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1397 27),Z5141,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7080 u16 16) u80 80),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u120 Z2901 120)⟩,⟨⟨Z706,Z4182,Z706,Z706⟩,⟨Z1549,Z5372,Z1549,Z1549⟩,⟨Z2406,(R (R Z7426 u16 16) u80 80),Z2406,Z2406⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z964 91),Z4508,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1765,Z5696,Z1765,Z1765⟩,⟨Z2570,(R (R Z7569 u21 21) u85 85),Z2570,Z2570⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3337,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1011,(R Z4584 u36 36),Z1011,Z1011⟩,⟨Z1860,(R Z5765 u36 36),Z1860,Z1860⟩,⟨Z2593,(R (R Z7594 u21 21) u85 85),Z2593,Z2593⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3620,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1201,Z5039,Z1201,Z1201⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6869,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,Z2784⟩,⟨⟨Z512,Z3868,Z512,Z512⟩,⟨(R Z1470 u25 25),Z5177,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u101 Z2307 101),Z7160,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z771 u80 80),(R Z4276 u36 36),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1592 91),Z5443,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2434,(R (R Z7452 u16 16) u80 80),Z2434,Z2434⟩,Z3193⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3388,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1037,Z4646,Z1037,Z1037⟩,⟨(R u101 Z1892 101),Z5799,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2642 u123 123),Z7643,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨(R Z322 u8 8),Z3670,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u72 Z1241 72),Z5086,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u121 Z2096 121),(R (R Z6941 u16 16) u80 80),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R Z2829 u56 56)⟩,⟨⟨(R u44 Z585 44),Z4074,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1506,Z5235,Z1506,Z1506⟩,⟨(R Z2350 u38 38),Z7358,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z2976 121)⟩,⟨⟨Z901,Z4348,Z901,Z901⟩,⟨Z1650,Z5496,Z1650,Z1650⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7478 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3219⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3512,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1133,Z4732,Z1133,Z1133⟩,⟨(R u101 Z1936 101),(R (R Z6764 u16 16) u80 80),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u120 Z2678 120),Z7774,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u72 Z398 72),Z3754,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u27 Z1363 27),Z5113,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u74 Z2162 74),Z7028,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u120 Z2889 120)⟩,⟨⟨Z669,(R Z4150 u36 36),Z669,Z669⟩,⟨Z1529,Z5321,Z1529,Z1529⟩,⟨Z2379,(R (R (R (R Z7412 u16 16) u21 21) u80 80) u85 85),Z2379,Z2379⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z927,Z4444,Z927,Z927⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5616 u36 36),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2544,(R (R Z7495 u21 21) u85 85),Z2544,Z2544⟩,Z3270⟩⟩,⟨⟨⟨Z141,Z3570,Z141,Z141⟩,⟨Z1158,Z4994,Z1158,Z1158⟩,⟨(R u37 Z1973 37),Z6800,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u101 Z2732 101)⟩,⟨⟨(R u74 Z491 74),Z3816,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u27 Z1401 27),(R Z5151 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2226 44),(R (R Z7095 u21 21) u85 85),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u120 Z2905 120)⟩,⟨⟨(R u74 Z716 74),Z4196,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u27 Z1554 27),(R Z5379 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2414,(R (R Z7431 u16 16) u80 80),Z2414,Z2414⟩,Z3155⟩,⟨⟨(R u91 Z973 91),Z4524,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1799,(R Z5710 u36 36),Z1799,Z1799⟩,⟨Z2577,(R (R Z7574 u21 21) u85 85),Z2577,Z2577⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1019,Z4594,Z1019,Z1019⟩,⟨(R Z1868 u108 108),(R Z5773 u36 36),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2616 u59 59),(R (R Z7603 u21 21) u85 85),(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3637,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1212,Z5066,Z1212,Z1212⟩,⟨(R u120 Z2045 120),Z6877,(R u120 Z2045 120),(R u120 Z2045 120)⟩,(R u120 Z2792 120)⟩,⟨⟨(R u91 Z541 91),Z3879,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1489,Z5184,Z1489,Z1489⟩,⟨(R u101 Z2316 101),(R (R Z7293 u16 16) u80 80),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z775 u80 80),Z4292,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1603,Z5462,Z1603,Z1603⟩,⟨(R u44 Z2440 44),(R (R Z7457 u16 16) u80 80),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3200⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3441,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,Z4664,Z1095,Z1095⟩,⟨(R u101 Z1896 101),Z5840,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2647,Z7663,Z2647,Z2647⟩⟩,⟨⟨(R u72 Z334 72),Z3692,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u120 (R u72 Z1246 72) 120),Z5091,(R u120 (R u72 Z1246 72) 120),(R u120 (R u72 Z1246 72) 120)⟩,⟨Z2112,(R (R Z6945 u16 16) u80 80),Z2112,Z2112⟩,(R u120 Z2834 120)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4088,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1510,Z5253,Z1510,Z1510⟩,⟨(R Z2355 u38 38),(R (R (R (R Z7398 u16 16) u21 21) u80 80) u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u121 Z2980 121)⟩,⟨⟨Z908,Z4368,Z908,Z908⟩,⟨(R Z1656 u80 80),Z5529,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7482 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3245⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3542,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1137,Z4913,Z1137,Z1137⟩,⟨(R u101 Z1940 101),(R (R Z6781 u16 16) u80 80),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2685 120),Z7805,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3776,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R u91 Z1381 91),Z5125,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2175 44),(R (R Z7071 u16 16) u80 80),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u120 Z2893 120)⟩,⟨⟨Z680,Z4160,Z680,Z680⟩,⟨Z1537,Z5352,Z1537,Z1537⟩,⟨Z2388,(R (R (R (R Z7417 u16 16) u21 21) u80 80) u85 85),Z2388,Z2388⟩,(R u57 Z3112 57)⟩,⟨⟨Z932,Z4468,Z932,Z932⟩,⟨Z1749,(R Z5665 u36 36),Z1749,Z1749⟩,⟨Z2554,Z7504,Z2554,Z2554⟩,Z3277⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3577,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1170 u21 21),Z5000,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1987 101),(R (R Z6812 u21 21) u85 85),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R Z2748 u85 85)⟩,⟨⟨(R u74 Z497 74),Z3824,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1421 91),(R Z5156 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2233 44),(R (R Z7099 u21 21) u85 85),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u120 Z2909 120)⟩,⟨⟨Z737,(R Z4216 u36 36),Z737,Z737⟩,⟨(R u27 Z1564 27),Z5388,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2420,(R (R Z7438 u16 16) u80 80),Z2420,Z2420⟩,Z3173⟩,⟨⟨(R u91 Z982 91),Z4536,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1813,Z5735,Z1813,Z1813⟩,⟨Z2581,(R (R Z7578 u21 21) u85 85),Z2581,Z2581⟩,(R u120 Z3304 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3309,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z999,(R Z4560 u36 36),Z999,Z999⟩,⟨Z1847,Z5752,Z1847,Z1847⟩,⟨Z2586,(R (R Z7585 u21 21) u85 85),Z2586,Z2586⟩⟩,⟨⟨(R u72 Z178 72),Z3595,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1193,Z5021,Z1193,Z1193⟩,⟨(R u101 Z1998 101),Z6824,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R (R Z2774 u38 38) u56 56)⟩,⟨⟨(R u74 Z504 74),Z3858,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1427 91),Z5165,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7114,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u57 Z2923 57)⟩,⟨⟨(R Z749 u16 16),Z4250,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u27 Z1572 27),Z5402,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2427,(R (R Z7444 u16 16) u80 80),Z2427,Z2427⟩,Z3180⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3375,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1029,Z4616,Z1029,Z1029⟩,⟨(R u37 Z1880 37),(R Z5780 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2626,(R (R Z7620 u21 21) u85 85),Z2626,Z2626⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3645,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u72 Z1230 72),Z5077,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u72 Z2055 72),(R (R Z6932 u16 16) u80 80),(R u72 Z2055 72),(R u72 Z2055 72)⟩,Z2797⟩,⟨⟨(R u91 Z554 91),Z3886,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1499 u85 85) u89 89),Z5201,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2329,(R (R Z7301 u16 16) u80 80),Z2329,Z2329⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4328,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R Z1629 u16 16),Z5479,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2449,(R (R Z7465 u16 16) u80 80),Z2449,Z2449⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1110,Z4684,Z1110,Z1110⟩,⟨(R u101 Z1902 101),Z5852,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2668 u36 36) u56 56),Z7685,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩⟩,⟨⟨(R u72 Z383 72),Z3741,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R (R Z1331 u10 10) u25 25),Z5100,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R u44 Z2131 44),(R (R Z6965 u21 21) u85 85),(R u44 Z2131 44),(R u44 Z2131 44)⟩,Z2845⟩,⟨⟨Z643,Z4112,Z643,Z643⟩,⟨Z1515,(R Z5276 u36 36),Z1515,Z1515⟩,⟨Z2367,(R (R Z7405 u16 16) u80 80),Z2367,Z2367⟩,(R u44 Z3069 44)⟩,⟨⟨Z914,Z4395,Z914,Z914⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5587,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u121 Z2519 121),(R (R Z7487 u16 16) u80 80),(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3550,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1143 u85 85),Z4940,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1960 37),(R (R Z6788 u16 16) u80 80),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 Z2692 120),Z7833,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3792,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1394,Z5133,Z1394,Z1394⟩,⟨Z2214,(R (R Z7077 u16 16) u80 80),Z2214,Z2214⟩,(R u120 Z2898 120)⟩,⟨⟨(R u74 Z703 74),Z4170,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1542,(R Z5363 u36 36),Z1542,Z1542⟩,⟨Z2401,(R (R (R (R Z7422 u16 16) u21 21) u80 80) u85 85),Z2401,Z2401⟩,(R u121 Z3137 121)⟩,⟨⟨(R u27 Z941 27),Z4488,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1761,Z5690,Z1761,Z1761⟩,⟨Z2564,Z7555,Z2564,Z2564⟩,(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3319,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1005,(R Z4568 u36 36),Z1005,Z1005⟩,⟨Z1854,(R Z5760 u36 36),Z1854,Z1854⟩,⟨Z2590,(R (R Z7589 u21 21) u85 85),Z2590,Z2590⟩⟩,⟨⟨(R u72 Z186 72),Z3615,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1197 u85 85),Z5033,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6837,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R (R Z2779 u38 38) u56 56)⟩,⟨⟨(R u74 Z509 74),Z3862,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1446,Z5173,Z1446,Z1446⟩,⟨(R u37 Z2291 37),Z7136,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2932 121)⟩,⟨⟨Z766,Z4264,Z766,Z766⟩,⟨(R u91 Z1586 91),Z5432,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2431,(R (R Z7449 u16 16) u80 80),Z2431,Z2431⟩,Z3184⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3382,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1034,Z4628,Z1034,Z1034⟩,⟨(R u101 Z1889 101),Z5789,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2636,(R (R Z7630 u21 21) u85 85),Z2636,Z2636⟩⟩,⟨⟨(R u72 Z289 72),Z3661,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u72 Z1235 72),Z5082,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u57 Z2070 57),(R (R Z6936 u16 16) u80 80),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z2821⟩,⟨⟨Z560,Z4064,Z560,Z560⟩,⟨Z1503,Z5216,Z1503,Z1503⟩,⟨Z2342,(R (R Z7320 u21 21) u85 85),Z2342,Z2342⟩,(R u121 Z2973 121)⟩,⟨⟨Z894,Z4340,Z894,Z894⟩,⟨Z1634,Z5489,Z1634,Z1634⟩,⟨Z2469,(R (R Z7475 u16 16) u80 80),Z2469,Z2469⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,Z4708,Z1114,Z1114⟩,⟨(R u101 Z1933 101),(R (R Z6733 u16 16) u80 80),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u120 Z2674 120),Z7755,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R u72 Z391 72),Z3749,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u74 Z1352 74),Z5106,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2152 74),Z6986,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u120 Z2886 120)⟩,⟨⟨Z665,Z4128,Z665,Z665⟩,⟨Z1520,Z5304,Z1520,Z1520⟩,⟨Z2376,(R (R Z7409 u16 16) u80 80),Z2376,Z2376⟩,(R Z3100 u123 123)⟩,⟨⟨Z924,Z4416,Z924,Z924⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5596,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2532 121),(R (R Z7491 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3265⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3566,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1147,Z4983,Z1147,Z1147⟩,⟨(R u37 Z1970 37),(R (R Z6792 u16 16) u80 80),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u37 Z2703 37),Z7846,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u74 Z486 74),Z3810,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u27 Z1398 27),Z5146,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7081 u16 16) u80 80),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R u120 Z2902 120)⟩,⟨⟨Z707,Z4184,Z707,Z707⟩,⟨Z1550,(R Z5375 u36 36),Z1550,Z1550⟩,⟨Z2407,(R (R Z7428 u16 16) u80 80),Z2407,Z2407⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z967 91),Z4512,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1786 u36 36),Z5699,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2571,(R (R Z7570 u21 21) u85 85),Z2571,Z2571⟩,(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1013,(R Z4586 u36 36),Z1013,Z1013⟩,⟨(R Z1865 u108 108),(R Z5767 u36 36),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2594,(R (R Z7595 u21 21) u85 85),Z2594,Z2594⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3632,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1202,(R Z5063 u36 36),Z1202,Z1202⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6870,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,Z2788⟩,⟨⟨(R u27 Z518 27),Z3873,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1473 u21 21) u25 25),Z5178,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,⟨(R u101 Z2310 101),Z7162,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z772 u80 80),Z4280,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1596 91),Z5448,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2435,(R (R Z7453 u16 16) u80 80),Z2435,Z2435⟩,Z3194⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3390,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1038,Z4648,Z1038,Z1038⟩,⟨(R u101 Z1893 101),Z5805,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2644 u123 123),Z7648,(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨(R Z323 u8 8),Z3689,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u120 Z1242 120),Z5088,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u121 Z2102 121),(R (R Z6942 u16 16) u80 80),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z2830 u56 56)⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z4076,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨Z1507,Z5240,Z1507,Z1507⟩,⟨(R Z2351 u38 38),Z7366,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 Z2977 121)⟩,⟨⟨Z904,Z4358,Z904,Z904⟩,⟨(R Z1653 u80 80),Z5509,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7479 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,(R Z3233 u59 59)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3515,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1134,Z4904,Z1134,Z1134⟩,⟨(R u101 Z1937 101),Z6767,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u120 Z2679 120),Z7784,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3756,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5115,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u74 Z2163 74),(R (R Z7068 u16 16) u80 80),(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u120 Z2890 120)⟩,⟨⟨Z670,(R Z4152 u36 36),Z670,Z670⟩,⟨Z1531,Z5328,Z1531,Z1531⟩,⟨Z2380,(R (R (R (R Z7413 u16 16) u21 21) u80 80) u85 85),Z2380,Z2380⟩,Z3105⟩,⟨⟨Z929,Z4448,Z929,Z929⟩,⟨(R (R Z1734 u36 36) u38 38),Z5636,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2547,(R (R Z7497 u21 21) u85 85),Z2547,Z2547⟩,Z3271⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3572,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1167,Z4995,Z1167,Z1167⟩,⟨(R u37 Z1974 37),(R (R Z6806 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u101 Z2734 101)⟩,⟨⟨(R u74 Z492 74),Z3817,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u27 Z1402 27),(R Z5152 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2227 44),(R (R Z7096 u21 21) u85 85),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u120 Z2906 120)⟩,⟨⟨Z717,Z4200,Z717,Z717⟩,⟨(R u27 Z1558 27),(R Z5380 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2415,(R (R Z7432 u16 16) u80 80),Z2415,Z2415⟩,Z3158⟩,⟨⟨(R u91 Z977 91),Z4527,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1801,(R Z5714 u36 36),Z1801,Z1801⟩,⟨Z2578,(R (R Z7575 u21 21) u85 85),Z2578,Z2578⟩,(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3353,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1022,Z4596,Z1022,Z1022⟩,⟨(R Z1869 u108 108),(R Z5774 u36 36),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2618 u59 59),(R (R Z7606 u21 21) u85 85),(R Z2618 u59 59),(R Z2618 u59 59)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3639,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1222 u8 8),Z5070,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u120 (R u72 Z2047 72) 120),Z6880,(R u120 (R u72 Z2047 72) 120),(R u120 (R u72 Z2047 72) 120)⟩,(R u120 Z2793 120)⟩,⟨⟨(R u91 Z544 91),Z3880,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1494 u85 85) u89 89),Z5190,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u101 Z2317 101),(R (R (R (R Z7294 u16 16) u21 21) u80 80) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z2948 57)⟩,⟨⟨Z830,Z4304,Z830,Z830⟩,⟨Z1606,(R Z5466 u36 36),Z1606,Z1606⟩,⟨(R u44 Z2441 44),(R (R Z7458 u16 16) u80 80),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3201⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3443,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1106,Z4666,Z1106,Z1106⟩,⟨(R u101 Z1897 101),Z5841,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2649,Z7674,Z2649,Z2649⟩⟩,⟨⟨(R u72 Z335 72),Z3694,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u120 (R u72 Z1247 72) 120),(R Z5092 u36 36),(R u120 (R u72 Z1247 72) 120),(R u120 (R u72 Z1247 72) 120)⟩,⟨Z2117,(R (R Z6946 u21 21) u85 85),Z2117,Z2117⟩,(R u120 Z2837 120)⟩,⟨⟨Z618,Z4092,Z618,Z618⟩,⟨Z1511,Z5255,Z1511,Z1511⟩,⟨Z2356,(R (R Z7399 u16 16) u80 80),Z2356,Z2356⟩,(R u121 Z2981 121)⟩,⟨⟨Z909,Z4380,Z909,Z909⟩,⟨(R Z1657 u80 80),(R Z5544 u36 36),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u57 Z2490 57),(R (R Z7483 u16 16) u80 80),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3251⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3545,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1138,Z4914,Z1138,Z1138⟩,⟨(R u101 Z1941 101),(R (R Z6782 u16 16) u80 80),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 Z2686 120),Z7806,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z3780,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨(R u91 Z1387 91),Z5127,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2179 44),(R (R Z7072 u16 16) u80 80),(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u120 Z2894 120)⟩,⟨⟨Z681,Z4161,Z681,Z681⟩,⟨Z1538,(R Z5353 u36 36),Z1538,Z1538⟩,⟨Z2389,(R (R (R (R Z7418 u16 16) u21 21) u80 80) u85 85),Z2389,Z2389⟩,(R u57 Z3117 57)⟩,⟨⟨Z933,Z4472,Z933,Z933⟩,⟨Z1750,(R Z5671 u36 36),Z1750,Z1750⟩,⟨Z2557,Z7506,Z2557,Z2557⟩,Z3280⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3579,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1173,(R Z5013 u36 36),Z1173,Z1173⟩,⟨(R u101 Z1988 101),(R (R Z6813 u21 21) u85 85),(R u101 Z1988 101),(R u101 Z1988 101)⟩,Z2753⟩,⟨⟨(R u74 Z498 74),Z3830,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1423 91),Z5159,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2235 44),(R (R Z7101 u21 21) u85 85),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u120 Z2910 120)⟩,⟨⟨Z739,Z4222,Z739,Z739⟩,⟨(R u27 Z1565 27),Z5390,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2421,(R (R Z7439 u16 16) u80 80),Z2421,Z2421⟩,Z3174⟩,⟨⟨Z985,Z4544,Z985,Z985⟩,⟨Z1814,Z5736,Z1814,Z1814⟩,⟨Z2582,(R (R Z7580 u21 21) u85 85),Z2582,Z2582⟩,(R u120 Z3305 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26805 ok26805)
