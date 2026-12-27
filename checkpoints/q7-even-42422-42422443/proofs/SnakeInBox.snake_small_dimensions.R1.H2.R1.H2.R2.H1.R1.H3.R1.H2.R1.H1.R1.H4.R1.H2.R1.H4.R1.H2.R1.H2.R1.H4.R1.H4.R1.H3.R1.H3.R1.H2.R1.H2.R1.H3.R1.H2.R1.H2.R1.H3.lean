import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s33232 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293463) (lf 7674674293757002055728) (lf 90117)) (node (lf 34636696870927) (lf 1135032459349426276) (lf 34636696870927) (lf 34636696870927)) (node (lf 140200551866543) (lf 9298077849736501100602) (lf 140200551866543) (lf 140200551866543)) (node (lf 761937) (lf 990893079735795768) (lf 761937) (lf 761937))) (node (node (lf 1646737) (lf 3424613) (lf 1153049062452035672) (lf 1646737)) (node (lf 1035923583015338118) (lf 918821192918990878) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028805) (lf 9298140911126400680014) (lf 7047028805) (lf 7047028805)) (node (lf 1007725) (lf 6493974566855176880140) (lf 1007725) (lf 1007725))) (node (node (lf 11879456909) (lf 1134993976442454046) (lf 11879456909) (lf 11879456909)) (node (lf 91277957943850287122169894) (lf 7896134300734210031662) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781587041621250719886) (lf 1022398488668962828) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 811091) (lf 8559982885914686996500) (lf 811091) (lf 811091))) (node (node (lf 14563877013) (lf 1035930177937129530) (lf 14563877013) (lf 14563877013)) (node (lf 93696104730989123407855654) (lf 9371909858729212428340) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 140754333909014) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675216444) (lf 1153025968546758682) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1138823) (lf 3326247) (lf 8560172056890246201400) (lf 1138823)) (node (lf 105014031999119) (lf 138547525812344) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094107681) (lf 981886981401952314) (lf 4094107681) (lf 4094107681)) (node (lf 1859779) (lf 1022431477373730878) (lf 1859779) (lf 1859779))) (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 11879653541) (lf 963857189729648670) (lf 11879653541) (lf 11879653541)) (node (lf 6107537483) (lf 981902374564741206) (lf 6107537483) (lf 6107537483)) (node (lf 1859787) (lf 8560145011103226118156) (lf 1859787) (lf 1859787))) (node (node (lf 10403111059) (lf 1035923580733145134) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715651726) (lf 981880384332185646) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 941365585509941392) (lf 140752723214348) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1859763) (lf 1153024868632461332) (lf 1859763) (lf 1859763))) (node (node (lf 14698111123) (lf 112159112495180) (lf 14698111123) (lf 14698111123)) (node (lf 101716906541208) (lf 1144013269855240244) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311374549144) (lf 1022421579755667488) (lf 119311374549144) (lf 119311374549144)) (node (lf 9445881521099734106302) (lf 1153024869437767712) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1220741) (lf 3473723) (lf 8560181066288524214332) (lf 1220741)) (node (lf 11208532131) (lf 7527082316872943042590) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 927853680941187148) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 1044959921408114758) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 25840603766799) (lf 3391869) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879669925) (lf 1134993975838375966) (lf 11879669925) (lf 11879669925)) (node (lf 44535388872717) (lf 9298185953719744233562) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941709) (lf 7674566188674247294990) (lf 1941709) (lf 1941709))) (node (node (lf 1253525) (lf 1026919677798285317) (lf 1253525) (lf 1253525)) (node (lf 12550840499) (lf 963869282075590708) (lf 12550840499) (lf 12550840499)) (node (lf 14698569875) (lf 1022438071222370318) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 7305631311597431685142) (lf 2023543) (lf 2023543))) (node (node (lf 14832328845) (lf 1135020364721520718) (lf 14832328845) (lf 14832328845)) (node (lf 9224218816401005428890) (lf 1135019264605519926) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389369933) (lf 936838889090973732) (lf 8389369933) (lf 8389369933)) (node (lf 3416479) (lf 1153040262600785952) (lf 3416479) (lf 3416479)))) (node (node (node (lf 335889) (lf 3162439) (lf 1153042464039993412) (lf 335889)) (node (lf 15369314469) (lf 1134993975837900830) (lf 15369314469) (lf 15369314469)) (node (lf 127008023060679) (lf 1026932873280389196) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642341) (lf 140754334482524) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187857) (lf 837756401035460638) (lf 1187857) (lf 1187857)) (node (lf 846773498378748044) (lf 95665028251694) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 8707800064226900869260) (lf 1135032458745413732) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040714415) (lf 8560136005003482988558) (lf 16040714415) (lf 16040714415))) (node (node (lf 1677910037) (lf 113258757996598) (lf 1677910037) (lf 1677910037)) (node (lf 103915996995749) (lf 7600977391653600460852) (lf 103915996995749) (lf 103915996995749)) (node (lf 990910679371776148) (lf 1044959918052671508) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 13872496543863466164312) (lf 1153029266813255702) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 990895282450497676) (lf 1026940570734198874) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 4228341815) (lf 1144034160575987766) (lf 4228341815) (lf 4228341815)) (node (lf 712735) (lf 140752723427366) (lf 712735) (lf 712735)) (node (lf 3162383) (lf 6789194543922755797030) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548871) (lf 3244315) (lf 1153025970023153712) (lf 548871)) (node (lf 2080563215) (lf 126452763656294) (lf 2080563215) (lf 2080563215)) (node (lf 139650796044462) (lf 8486430117691059191866) (lf 139650796044462) (lf 139650796044462)) (node (lf 663585) (lf 1130531062167699512) (lf 663585) (lf 663585))) (node (node (lf 7379454317793767374980) (lf 3424615) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3825541159) (lf 7896134291938117009438) (lf 3825541159) (lf 3825541159)) (node (lf 13490512069) (lf 1026933972792016974) (lf 13490512069) (lf 13490512069)) (node (lf 811051) (lf 1153009474932572172) (lf 811051) (lf 811051))) (node (node (lf 14027202705) (lf 810743599364210734) (lf 14027202705) (lf 14027202705)) (node (lf 97318524510351) (lf 927837188266770478) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712209) (lf 1022407284762116108) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 8560009907512451268628) (lf 2023669) (lf 2023669))) (node (node (lf 1269787) (lf 102262634921991) (lf 1269787) (lf 1269787)) (node (lf 93696104730988573316399126) (lf 981883682867068980) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076770979996205891734) (lf 1022421579353014298) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304224522429) (lf 1153049058291286042) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1204363) (lf 3391797) (lf 8117504242315940200504) (lf 1204363)) (node (lf 855771900802154638) (lf 1144052852743716988) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1441185969646010400) (lf 9298185936127558189114) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 107598678076773038304280644) (lf 140752723623998) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1155085) (lf 3424627) (lf 1155085) (lf 1155085)) (node (lf 15637815465) (lf 981871587702292510) (lf 15637815465) (lf 15637815465)) (node (lf 14698520779) (lf 1035945569556414550) (lf 14698520779) (lf 14698520779)) (node (lf 9224444023323630321834) (lf 1153035863212032012) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14161240211) (lf 95666572296238) (lf 14161240211) (lf 14161240211)) (node (lf 7583703087) (lf 1026916380069101614) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 1022405085873045518) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 7674728321559367811092) (lf 8389599349) (lf 8389599349))) (node (node (lf 120409073901723) (lf 1144026464464650316) (lf 120409073901723) (lf 120409073901723)) (node (lf 33539064422427) (lf 918836583665713206) (lf 33539064422427) (lf 33539064422427)) (node (lf 6107586587) (lf 1022435873407041568) (lf 6107586587) (lf 6107586587)) (node (lf 17249059068) (lf 8560172043696106668064) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 188423) (lf 3375425) (lf 1153040264479834172) (lf 188423)) (node (lf 8338730055520019054755) (lf 8412526032412612132894) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940559313576148996) (lf 8043744298613848326220) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108608413863) (lf 1044959922079203408) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81605370723237347941498886) (lf 3539325) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11476967565) (lf 9372080983420424912926) (lf 11476967565) (lf 11476967565)) (node (lf 100344827939109294114947084) (lf 119854821408858) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211023) (lf 1153009475066789902) (lf 7584211023) (lf 7584211023))) (node (node (lf 47832447049751) (lf 98965107114036) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550824083) (lf 1135006070465806388) (lf 12550824083) (lf 12550824083)) (node (lf 14832787653) (lf 1022405086275698708) (lf 14832787653) (lf 14832787653)) (node (lf 8121147447) (lf 8560009908611962896406) (lf 8121147447) (lf 8121147447))) (node (node (lf 14832378005) (lf 981902375571374166) (lf 14832378005) (lf 14832378005)) (node (lf 8389107771) (lf 113257751363638) (lf 8389107771) (lf 8389107771)) (node (lf 14832853197) (lf 1044959919126413348) (lf 14832853197) (lf 14832853197)) (node (lf 3178761) (lf 7674638258362913259556) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598057) (lf 3293511) (lf 1153035867104346182) (lf 598057)) (node (lf 30239724216359) (lf 7896044219945569435678) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023109831) (lf 1144026463994773580) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642313) (lf 6493893502061884063756) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5435957263) (lf 963857190736281630) (lf 5435957263) (lf 5435957263)) (node (lf 1062952877562298508) (lf 7527109347266800336942) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1695823) (lf 1135033558256975974) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510992464) (lf 1153025967741452302) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214797333) (lf 9060614198) (lf 2214797333) (lf 2214797333)) (node (lf 134702591025317) (lf 918833288083767348) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269854576788) (lf 1022401787874983958) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 13872496542763149099064) (lf 1153040261929697302) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 18144022454287) (lf 119855828041818) (lf 18144022454287) (lf 18144022454287)) (node (lf 4228309039) (lf 138546787516470) (lf 4228309039) (lf 4228309039)) (node (lf 6107619407) (lf 936845486160740400) (lf 6107619407) (lf 6107619407)) (node (lf 3293455) (lf 8117396146029278461990) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286739) (lf 3227941) (lf 1153040263674527792) (lf 286739)) (node (lf 88521357615247) (lf 1144040758250029158) (lf 88521357615247) (lf 88521357615247)) (node (lf 1144019321196232862) (lf 9371873833230728282170) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 5973352481) (lf 1022424880169648188) (lf 5973352481) (lf 5973352481))) (node (node (lf 2885787659) (lf 3359083) (lf 2885787659) (lf 2885787659)) (node (lf 7046766629) (lf 927828392173748254) (lf 7046766629) (lf 7046766629)) (node (lf 14027399365) (lf 9371981930616901648462) (lf 14027399365) (lf 14027399365)) (node (lf 1941731) (lf 1153018271025725452) (lf 1941731) (lf 1941731))) (node (node (lf 1812111379) (lf 918829990421299246) (lf 1812111379) (lf 1812111379)) (node (lf 131404458762415) (lf 8043744282121173909550) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843418185) (lf 1022420478901846028) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056439) (lf 7674638249566820237332) (lf 2056439) (lf 2056439))) (node (node (lf 10404368998033136959498) (lf 1144016568860000314) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8120639543) (lf 1026919678603984948) (lf 8120639543) (lf 8120639543)) (node (lf 8120901719) (lf 1022438072027676698) (lf 8120901719) (lf 8120901719)) (node (lf 9445872513899808129212) (lf 1153012774809681952) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1597587) (lf 3408183) (lf 1153040264211398712) (lf 1597587)) (node (lf 270367) (lf 6862972508620426952734) (lf 270367) (lf 270367)) (node (lf 1597507) (lf 9371981919621785370682) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 1022435875822960708) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1207006482650996740) (lf 3408249) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 3959808043) (lf 8486529181489698734110) (lf 3959808043) (lf 3959808043)) (node (lf 13893197963) (lf 1135024762163953750) (lf 13893197963) (lf 13893197963)) (node (lf 7584194637) (lf 7674512145478718750734) (lf 7584194637) (lf 7584194637))) (node (node (lf 1243006692703223812) (lf 1135002772669693998) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11879702697) (lf 1035923579323858990) (lf 11879702697) (lf 11879702697)) (node (lf 1761491) (lf 1022418280012775438) (lf 1761491) (lf 1761491)) (node (lf 8389566517) (lf 1153040261795479572) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805797013) (lf 981897977390645326) (lf 10805797013) (lf 10805797013)) (node (lf 94905178124558541550600218) (lf 1035930175722176566) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126020867820241050) (lf 140754333990944) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2105598) (lf 8560181050895361425440) (lf 2105598) (lf 2105598)))) (node (node (node (lf 1237127) (lf 3522881) (lf 1153035866567475262) (lf 1237127)) (node (lf 10773132748219717271556) (lf 837756396002263070) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13758963909) (lf 9371909871923351961676) (lf 13758963909) (lf 13758963909)) (node (lf 8781695141208057757862) (lf 140754334384208) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 113811198713999) (lf 3441023) (lf 113811198713999) (lf 113811198713999)) (node (lf 15906250917) (lf 8486313017503677579310) (lf 15906250917) (lf 15906250917)) (node (lf 130306155323589) (lf 1144034160576233562) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927727) (lf 7674593210272011567118) (lf 7449927727) (lf 7449927727))) (node (node (lf 84023517546408279848181766) (lf 1135006071070359604) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 33538930286613) (lf 7896044232040197341236) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443482329) (lf 1022418280415428628) (lf 16443482329) (lf 16443482329)) (node (lf 7986798679) (lf 1153018271696814102) (lf 7986798679) (lf 7986798679))) (node (node (lf 12684796045) (lf 117656670568534) (lf 12684796045) (lf 12684796045)) (node (lf 12685107381) (lf 117655261069366) (lf 12685107381) (lf 12685107381)) (node (lf 2072797) (lf 1022421580158320678) (lf 2072797) (lf 2072797)) (node (lf 3293449) (lf 1153024869706203172) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1384583) (lf 3457359) (lf 8117540284307098763344) (lf 1384583)) (node (lf 88859811084653856798556166) (lf 837756399626174494) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489772093574) (lf 8043744299713359953998) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108541542600) (lf 7231790286609372577804) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3288604689) (lf 1026907585385365534) (lf 3288604689) (lf 3288604689)) (node (lf 34637904994347) (lf 8486340039101441851438) (lf 34637904994347) (lf 34637904994347)) (node (lf 5436465167) (lf 9372081023002843512934) (lf 5436465167) (lf 5436465167)) (node (lf 13577312604388730732592) (lf 1153030365788028942) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5972959257) (lf 138547391594550) (lf 5972959257) (lf 5972959257)) (node (lf 9002857885867424759956) (lf 8412643138097551884340) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401623) (lf 1022413882503069718) (lf 5973401623) (lf 5973401623)) (node (lf 1007675) (lf 8560036932408750424090) (lf 1007675) (lf 1007675))) (node (node (lf 34636831121431) (lf 1144034161046044762) (lf 34636831121431) (lf 34636831121431)) (node (lf 8523341871) (lf 1144052852273938486) (lf 8523341871) (lf 8523341871)) (node (lf 6107553823) (lf 140752723509296) (lf 6107553823) (lf 6107553823)) (node (lf 3227925) (lf 8560136018197622521894) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 1153024871048380472) (lf 1138821)) (node (lf 105014166282383) (lf 138547525812336) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228325425) (lf 963872582892437562) (lf 4228325425) (lf 4228325425)) (node (lf 811075) (lf 140750105632828) (lf 811075) (lf 811075))) (node (node (lf 9597722763) (lf 3375473) (lf 9597722763) (lf 9597722763)) (node (lf 11342766245) (lf 8043744273325080887326) (lf 11342766245) (lf 11342766245)) (node (lf 15638077641) (lf 1135020364117508174) (lf 15638077641) (lf 15638077641)) (node (lf 1958115) (lf 7674692288364302270476) (lf 1958115) (lf 1958115))) (node (node (lf 5570224147) (lf 963865983540641799) (lf 5570224147) (lf 5570224147)) (node (lf 131404458745999) (lf 9298122879135705120814) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858317001) (lf 1022431474018287628) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056419) (lf 1153022669609173012) (lf 2056419) (lf 2056419))) (node (node (lf 10671579275) (lf 981896878013235276) (lf 10671579275) (lf 10671579275)) (node (lf 12416614568) (lf 1035926877858742324) (lf 12416614568) (lf 12416614568)) (node (lf 8120901657) (lf 1022408385615937568) (lf 8120901657) (lf 8120901657)) (node (lf 141304358953151) (lf 8560118000500578123808) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 172037) (lf 3277113) (lf 7674701321951836094524) (lf 172037)) (node (lf 10805829777) (lf 783713204097630238) (lf 10805829777) (lf 10805829777)) (node (lf 13624713411) (lf 1135009369001230394) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 140754334285892) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1187981) (lf 3539321) (lf 1187981) (lf 1187981)) (node (lf 1400971) (lf 1035914783230836766) (lf 1400971) (lf 1400971)) (node (lf 1679437) (lf 9372081014206750490710) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 1153003977508569102) (lf 15906676941) (lf 15906676941))) (node (node (lf 10268876947) (lf 918833288956182580) (lf 10268876947) (lf 10268876947)) (node (lf 3691421747) (lf 1135002771931463726) (lf 3691421747) (lf 3691421747)) (node (lf 14698602707) (lf 1022425976594284558) (lf 14698602707) (lf 14698602707)) (node (lf 16980549813) (lf 5903651740395191353366) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403094669) (lf 113258758275150) (lf 10403094669) (lf 10403094669)) (node (lf 103916399648939) (lf 927853678659469366) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810525) (lf 1022420480512458788) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 8560226086891635212320) (lf 3227907) (lf 3227907)))) (node (node (node (lf 204807) (lf 3227973) (lf 7674737355146901635140) (lf 204807)) (node (lf 11342749859) (lf 981871586225602590) (lf 11342749859) (lf 11342749859)) (node (lf 98530627489893313900199942) (lf 9298140910026889052236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243941) (lf 140754334449752) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 6420178585566483398790) (lf 810734803271188510) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12684927117) (lf 927837185984872494) (lf 12684927117) (lf 12684927117)) (node (lf 130306155323533) (lf 9371981942711529554020) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911055) (lf 7674674275065304383502) (lf 16040911055) (lf 16040911055))) (node (node (lf 963853893275631750) (lf 1144013269854748679) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93091568025198314593337364) (lf 837768494254080052) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443449493) (lf 1022425976996937748) (lf 16443449493) (lf 16443449493)) (node (lf 17114783959) (lf 1153024868766679062) (lf 17114783959) (lf 17114783959))) (node (node (lf 846764701211852940) (lf 1135024762768031830) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 16980091061) (lf 1035947767908483126) (lf 16980091061) (lf 16980091061)) (node (lf 1040475) (lf 1022431475763118118) (lf 1040475) (lf 1040475)) (node (lf 3244301) (lf 1153029267752779812) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384581) (lf 3244383) (lf 1153042464845299792) (lf 1384581)) (node (lf 783718705347707014) (lf 7600977379558972555294) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973286983) (lf 9371909873022863589454) (lf 5973286983) (lf 5973286983)) (node (lf 128108541313192) (lf 8559964867118130970636) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10805715087) (lf 86870344990750) (lf 10805715087) (lf 10805715087)) (node (lf 61026184060967) (lf 9371783754641110941742) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912858267791) (lf 1144052852273938552) (lf 114912858267791) (lf 114912858267791)) (node (lf 958515) (lf 1153049057485979662) (lf 958515) (lf 958515))) (node (node (lf 12416393367) (lf 918836587625283642) (lf 12416393367) (lf 12416393367)) (node (lf 34638441930791) (lf 9298086853637220974644) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415303) (lf 1022435872735952918) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056379) (lf 1153022670011826202) (lf 2056379) (lf 2056379))) (node (node (lf 4228128799) (lf 125353251962980) (lf 4228128799) (lf 4228128799)) (node (lf 34638576082975) (lf 8412634134196832010298) (lf 34638576082975) (lf 34638576082975)) (node (lf 8523538463) (lf 1022424879901212728) (lf 8523538463) (lf 8523538463)) (node (lf 3162391) (lf 1153035864956862502) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 90119) (lf 3326231) (lf 8560118009296671146032) (lf 90119)) (node (lf 2080595983) (lf 1144039658604183652) (lf 2080595983) (lf 2080595983)) (node (lf 140200551866527) (lf 9371864826031473524794) (lf 140200551866527) (lf 140200551866527)) (node (lf 761889) (lf 1022438074040942648) (lf 761889) (lf 761889))) (node (node (lf 1384601) (lf 3457381) (lf 1153049062720471132) (lf 1384601)) (node (lf 1384489) (lf 918821193455861790) (lf 1384489) (lf 1384489)) (node (lf 5973352521) (lf 9371927887421373104206) (lf 5973352521) (lf 5973352521)) (node (lf 893003) (lf 7674566187574735667212) (lf 893003) (lf 893003))) (node (node (lf 14026940557) (lf 1134993976576671774) (lf 14026940557) (lf 14026940557)) (node (lf 91277957943850287122169870) (lf 8043708253324154880046) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071971074416656526) (lf 1022399588180606988) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 811059) (lf 1153006176934510612) (lf 811059) (lf 811059))) (node (node (lf 12416458905) (lf 102263507779642) (lf 12416458905) (lf 12416458905)) (node (lf 93696104730989123407855638) (lf 8412697181293080428596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108004270019068102) (lf 1022405086678351898) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 14020088513050138345532) (lf 1153035864151556122) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1204359) (lf 3440943) (lf 1153029269094957112) (lf 1204359)) (node (lf 720663361889681550) (lf 139646903238776) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4094042145) (lf 9298140900131284402234) (lf 4094042145) (lf 4094042145)) (node (lf 1859747) (lf 1022435875420307518) (lf 1859747) (lf 1859747))) (node (node (lf 11476885643) (lf 3539313) (lf 11476885643) (lf 11476885643)) (node (lf 12416524453) (lf 9298122870339612098590) (lf 12416524453) (lf 12416524453)) (node (lf 6107553867) (lf 9298140915524447191126) (lf 6107553867) (lf 6107553867)) (node (lf 1859755) (lf 1153029266142167052) (lf 1859755) (lf 1859755))) (node (node (lf 12013723795) (lf 1035923578652311559) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715618958) (lf 9298140893534214635566) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912791199888) (lf 140754333827084) (lf 114912791199888) (lf 114912791199888)) (node (lf 1728691) (lf 8117423157731438084116) (lf 1728691) (lf 1728691))) (node (node (lf 12550627467) (lf 112159246712908) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 1135006070466347060) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 1022424878290599968) (lf 1794139) (lf 1794139)) (node (lf 1153061709118619838) (lf 8117423164328507850784) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1351813) (lf 3506491) (lf 1153030368875036732) (lf 1351813)) (node (lf 12013838499) (lf 7600869293167915466782) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 927853681478058060) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 140752723689542) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 43433863667727) (lf 3416479) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685025451) (lf 1144001175227334686) (lf 12685025451) (lf 12685025451)) (node (lf 51132727140365) (lf 9371972930014716657754) (lf 51132727140365) (lf 51132727140365)) (node (lf 1957999) (lf 7969714093854136991758) (lf 1957999) (lf 1957999))) (node (node (lf 12147957909) (lf 1026919680013271092) (lf 12147957909) (lf 12147957909)) (node (lf 12148170915) (lf 981883680853508148) (lf 12148170915) (lf 12148170915)) (node (lf 14832836819) (lf 1044959917650018318) (lf 14832836819) (lf 14832836819)) (node (lf 8523817079) (lf 7674566193072293806102) (lf 8523817079) (lf 8523817079))) (node (node (lf 14832607387) (lf 1135020364855738446) (lf 14832607387) (lf 14832607387)) (node (lf 9224227823600260169882) (lf 1144026463994478646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853197) (lf 1022431475628900388) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 1153042461624074272) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598033) (lf 3211591) (lf 1153049061109858372) (lf 598033)) (node (lf 15369412773) (lf 1144001175226859550) (lf 15369412773) (lf 15369412773)) (node (lf 118211393151171) (lf 9371972922318135263308) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454227529) (lf 140753059471464) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1140973581) (lf 927828393583034398) (lf 1140973581) (lf 1140973581)) (node (lf 1062952877965000868) (lf 95665565122606) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 8707854109071898132620) (lf 1144039658134372452) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856913457) (lf 1153024868229808142) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2214797335) (lf 119855827861558) (lf 2214797335) (lf 2214797335)) (node (lf 103916265447589) (lf 7896125296833490157620) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269854691476) (lf 1130531059751780372) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 13872496543863466164280) (lf 1153030366324899862) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 990895282853150860) (lf 1026940570868416602) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 4228341807) (lf 1035953265466703926) (lf 4228341807) (lf 4228341807)) (node (lf 1040463) (lf 1022418282294476848) (lf 1040463) (lf 1040463)) (node (lf 3211535) (lf 6936768496512700645414) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 155659) (lf 3277083) (lf 1153029268558086192) (lf 155659)) (node (lf 4228112407) (lf 126451891093511) (lf 4228112407) (lf 4228112407)) (node (lf 139650796044446) (lf 927843785336537146) (lf 139650796044446) (lf 139650796044446)) (node (lf 6241853521) (lf 140749837197368) (lf 6241853521) (lf 6241853521))) (node (node (lf 1138699) (lf 3457383) (lf 1138699) (lf 1138699)) (node (lf 7046766631) (lf 8043708244528061857822) (lf 7046766631) (lf 7046766631)) (node (lf 14027399367) (lf 1035941171509903438) (lf 14027399367) (lf 14027399367)) (node (lf 614443) (lf 7674584201973245181964) (lf 614443) (lf 614443))) (node (node (lf 7674638256168252850316) (lf 95666437537838) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015240155303) (lf 927837188803641390) (lf 105015240155303) (lf 105015240155303)) (node (lf 5436465229) (lf 1022408384273760268) (lf 5436465229) (lf 5436465229)) (node (lf 2007267) (lf 1153009475469443092) (lf 2007267) (lf 2007267))) (node (node (lf 50031738707987) (lf 102263642062906) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515577) (lf 9298140896832749518900) (lf 1515577) (lf 1515577)) (node (lf 1108004270018969750) (lf 1022424877887946778) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 9445872513900345131228) (lf 1153011675298037792) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335435) (lf 3424565) (lf 8560226100085774745656) (lf 1335435)) (node (lf 855771350710796430) (lf 1144052852273938439) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441185969645944864) (lf 1035930176393625658) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 107598678076773038304280612) (lf 140754334236734) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1206973497100812292) (lf 3539315) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 15637881001) (lf 981871588239163422) (lf 15637881001) (lf 15637881001)) (node (lf 13758980235) (lf 1035945570093285462) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1153040261258608652) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 1135002771930857477) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583703081) (lf 1026916380605972526) (lf 7583703081) (lf 7583703081)) (node (lf 6107619411) (lf 1022407284896333838) (lf 6107619411) (lf 6107619411)) (node (lf 8121131109) (lf 1153029266679037972) (lf 8121131109) (lf 8121131109))) (node (node (lf 120409073868947) (lf 1144026464598868044) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576050203) (lf 927843783054671926) (lf 34638576050203) (lf 34638576050203)) (node (lf 6107521051) (lf 1022438072430329888) (lf 6107521051) (lf 6107521051)) (node (lf 17249059068) (lf 1153029267484344352) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 319495) (lf 3408193) (lf 1153042463503122492) (lf 319495)) (node (lf 1351717) (lf 810734802398773278) (lf 1351717) (lf 1351717)) (node (lf 13758931139) (lf 963882477960216652) (lf 13758931139) (lf 13758931139)) (node (lf 135805189808295) (lf 140751447810128) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81605370723245044590043142) (lf 3359103) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12684976269) (lf 7600869301964008489006) (lf 12684976269) (lf 12684976269)) (node (lf 121510062301387) (lf 1135026961187209306) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584210991) (lf 7674584203072756809742) (lf 7584210991) (lf 7584210991))) (node (node (lf 84022336846697872777953286) (lf 98964972961844) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 837768498751226002) (lf 1144013269854765108) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14832787605) (lf 1022407285298987028) (lf 14832787605) (lf 14832787605)) (node (lf 8523800679) (lf 1153009475603660822) (lf 8523800679) (lf 8523800679))) (node (node (lf 12684894349) (lf 1026938371710943318) (lf 12684894349) (lf 12684894349)) (node (lf 68723570860085) (lf 1135020364117164086) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353243) (lf 140752723410980) (lf 16980353243) (lf 16980353243)) (node (lf 3211529) (lf 1153018272636338212) (lf 3211529) (lf 3211529)))) (node (node (node (lf 79791760605869320014184452) (lf 3342663) (lf 1153040265150922822) (lf 79791760605869320014184452)) (node (lf 30239724199971) (lf 8043618172535514284062) (lf 30239724199971) (lf 30239724199971)) (node (lf 7896134315035445444742) (lf 1135019264605880396) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642281) (lf 7674485122781442850828) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2214731789) (lf 981871589111578654) (lf 2214731789) (lf 2214731789)) (node (lf 1062952877964951692) (lf 7600896323561772761134) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 44535523139599) (lf 1144040757645934694) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577312605488510992432) (lf 7305793436785970806798) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3825410069) (lf 8926462006) (lf 3825410069) (lf 3825410069)) (node (lf 103915996881045) (lf 9298077846437966217268) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 1022405086409916438) (lf 1761367) (lf 1761367)) (node (lf 1024123) (lf 1153042460952985622) (lf 1024123) (lf 1024123))) (node (node (lf 34636831121435) (lf 119855693889626) (lf 34636831121435) (lf 34636831121435)) (node (lf 4228309023) (lf 139646433361974) (lf 4228309023) (lf 4228309023)) (node (lf 8523571287) (lf 1022431476434206768) (lf 8523571287) (lf 8523571287)) (node (lf 3326223) (lf 8560118003799113007142) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548883) (lf 3260709) (lf 1153042462697816112) (lf 548883)) (node (lf 105014166282395) (lf 8926462064) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228358201) (lf 8043744288718243676218) (lf 4228358201) (lf 4228358201)) (node (lf 1585317652275527712) (lf 1022425979681292348) (lf 1585317652275527712) (lf 1585317652275527712))) (node (node (lf 5033271307) (lf 3391851) (lf 5033271307) (lf 5033271307)) (node (lf 3825606697) (lf 927828392710619166) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 113257751642190) (lf 14564270277) (lf 14564270277)) (node (lf 2056429) (lf 7674674273965792755724) (lf 2056429) (lf 2056429))) (node (node (lf 3422724115) (lf 918829990555516974) (lf 3422724115) (lf 3422724115)) (node (lf 131403519221903) (lf 8486466139891008454702) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965261) (lf 1022421578413490188) (lf 7583965261) (lf 7583965261)) (node (lf 2023651) (lf 1153018271562596372) (lf 2023651) (lf 2023651))) (node (node (lf 10404369013426501148690) (lf 927853682350473292) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8120639541) (lf 1026919679140855860) (lf 8120639541) (lf 8120639541)) (node (lf 66526426882121) (lf 140752723329050) (lf 66526426882121) (lf 66526426882121)) (node (lf 9335178535360133824700) (lf 7674638256163890004000) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597603) (lf 3424567) (lf 8560280143281303289912) (lf 1597603)) (node (lf 270361) (lf 7527055295275178770462) (lf 270361) (lf 270361)) (node (lf 4765294659) (lf 102262635364410) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 1022438074846249028) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1155211) (lf 3424633) (lf 1155211) (lf 1155211)) (node (lf 1433771) (lf 1026907584512950302) (lf 1433771) (lf 1433771)) (node (lf 14698504387) (lf 1144031961552912470) (lf 14698504387) (lf 14698504387)) (node (lf 8389501029) (lf 1153002877996924942) (lf 8389501029) (lf 8389501029))) (node (node (lf 10182836929063844724740) (lf 1144009971790233646) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11879702673) (lf 1035923579860729902) (lf 11879702673) (lf 11879702673)) (node (lf 1794259) (lf 1022420479036063758) (lf 1794259) (lf 1794259)) (node (lf 7852564533) (lf 8560280123490093989908) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805797005) (lf 981897977524863054) (lf 10805797005) (lf 10805797005)) (node (lf 94905178124557991190806554) (lf 102262098051126) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1126020867820175514) (lf 1022408385884373028) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2105596) (lf 1153030366995988512) (lf 2105596) (lf 2105596)))) (node (node (node (lf 1368199) (lf 3547567) (lf 1153040264614051902) (lf 1368199)) (node (lf 10773348921001831055364) (lf 918821190502891550) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15369609413) (lf 8486484170782192386124) (lf 15369609413) (lf 15369609413)) (node (lf 9076843046387410583718) (lf 1022438076188426328) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 96217938911371) (lf 3473791) (lf 96217938911371) (lf 96217938911371)) (node (lf 12685025421) (lf 810743598491795502) (lf 12685025421) (lf 12685025421)) (node (lf 114912724033677) (lf 9372081016405773746266) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735087) (lf 1153012773601722382) (lf 8523735087) (lf 8523735087))) (node (node (lf 118208171532435) (lf 1135006071204577332) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339638464533) (lf 8043618184630142189620) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832836757) (lf 1022420479438716948) (lf 14832836757) (lf 14832836757)) (node (lf 7986798647) (lf 8560117995003019984918) (lf 7986798647) (lf 7986798647))) (node (node (lf 14832279693) (lf 117656804786262) (lf 14832279693) (lf 14832279693)) (node (lf 1548475) (lf 117655797940278) (lf 1548475) (lf 1548475)) (node (lf 16980353229) (lf 1022424878693253158) (lf 16980353229) (lf 16980353229)) (node (lf 3326217) (lf 7674701308757696561188) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1646727) (lf 3277145) (lf 8560262142076933308496) (lf 1646727)) (node (lf 88859811120682653817520134) (lf 837756400163045406) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 8412679181188222074958) (lf 1646665) (lf 1646665)) (node (lf 128108541542568) (lf 7674512144379207122956) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 5436088337) (lf 1026907583170199559) (lf 5436088337) (lf 5436088337)) (node (lf 26941189349391) (lf 837765195719196718) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302181903) (lf 138546787582064) (lf 5302181903) (lf 5302181903)) (node (lf 974965) (lf 1153035863346249742) (lf 974965) (lf 974965))) (node (node (lf 5973155865) (lf 138547525812278) (lf 5973155865) (lf 5973155865)) (node (lf 9002839869819446395028) (lf 8486430114392524308532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 1022424877619511318) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072827) (lf 1153018271965249562) (lf 2072827) (lf 2072827))) (node (node (lf 2214846487) (lf 1144034161180262490) (lf 2214846487) (lf 2214846487)) (node (lf 8523341855) (lf 7600977394952135344186) (lf 8523341855) (lf 8523341855)) (node (lf 8523571231) (lf 140754334122032) (lf 8523571231) (lf 8523571231)) (node (lf 3277077) (lf 1153024869840420902) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 8560145035292481929272) (lf 1204357)) (node (lf 87421577519247) (lf 139646903238768) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228325409) (lf 9371909862027747311674) (lf 4228325409) (lf 4228325409)) (node (lf 811043) (lf 140754334220348) (lf 811043) (lf 811043))) (node (node (lf 10403029131) (lf 3408241) (lf 10403029131) (lf 10403029131)) (node (lf 11879653543) (lf 8412679154799943008286) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 1144027563506466894) (lf 15638143177) (lf 15638143177)) (node (lf 2056431) (lf 8560136003903971360780) (lf 2056431) (lf 2056431))) (node (node (lf 5570256915) (lf 963865986829303854) (lf 5570256915) (lf 5570256915)) (node (lf 7010555477762724118670) (lf 9371909855430677545006) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858316945) (lf 1022435872064864268) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056403) (lf 7010609506107596963860) (lf 2056403) (lf 2056403))) (node (node (lf 12550660251) (lf 1026932874152804428) (lf 12550660251) (lf 12550660251)) (node (lf 12416614552) (lf 1035926878395613236) (lf 12416614552) (lf 12416614552)) (node (lf 12691900403601495359512) (lf 1022413883174158368) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141304358887615) (lf 1153022670414479392) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 303109) (lf 3359035) (lf 8560145037491505184828) (lf 303109)) (node (lf 88521290481808) (lf 9297942726354516951070) (lf 88521290481808) (lf 88521290481808)) (node (lf 14161584323) (lf 9372080998813587701818) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 1022431477910601798) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13758505101) (lf 3187075) (lf 13758505101) (lf 13758505101)) (node (lf 12550791339) (lf 1035914783767707678) (lf 12550791339) (lf 12550791339)) (node (lf 44535388921869) (lf 8486529214475047567450) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941733) (lf 5903651735997144842254) (lf 1941733) (lf 1941733))) (node (node (lf 12147925139) (lf 918833289090400308) (lf 12147925139) (lf 12147925139)) (node (lf 3959857203) (lf 9372080992216517935150) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 936826794463068174) (lf 14430134467) (lf 14430134467)) (node (lf 2007269) (lf 8559982887014198624278) (lf 2007269) (lf 2007269))) (node (node (lf 12684845205) (lf 113258624122958) (lf 12684845205) (lf 12684845205)) (node (lf 9224227824150620029098) (lf 963882476215304246) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241869901) (lf 1022421580024102948) (lf 6241869901) (lf 6241869901)) (node (lf 3260675) (lf 1153035864554209312) (lf 3260675) (lf 3260675)))) (node (node (node (lf 335879) (lf 3260741) (lf 1153030369411907652) (lf 335879)) (node (lf 12148056227) (lf 1026907583170396190) (lf 12148056227) (lf 12148056227)) (node (lf 98531217785703672605851654) (lf 9371927886321861476428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 1044959922884509788) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7600770206283894702214) (lf 810734803405406238) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 15906349221) (lf 963865983540707374) (lf 15906349221) (lf 15906349221)) (node (lf 121509793800333) (lf 125352379547748) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 8560117990604973473806) (lf 16040911023) (lf 16040911023))) (node (node (lf 963857191877664902) (lf 102263641554998) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 103916265447603) (lf 837768494790950964) (lf 103916265447603) (lf 103916265447603)) (node (lf 14832672917) (lf 1022431474555158548) (lf 14832672917) (lf 14832672917)) (node (lf 16577781975) (lf 8117423158830949711894) (lf 16577781975) (lf 16577781975))) (node (node (lf 990879889287708812) (lf 1144031961552699397) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 16980091061) (lf 119854284357686) (lf 16980091061) (lf 16980091061)) (node (lf 745503) (lf 1022435873809694758) (lf 745503) (lf 745503)) (node (lf 3260685) (lf 1153035864822644772) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1646725) (lf 3318163) (lf 1153049061915164752) (lf 1646725)) (node (lf 8486285992611741450374) (lf 7896125284738862252062) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028807) (lf 8412697195586731589710) (lf 7047028807) (lf 7047028807)) (node (lf 128108407095464) (lf 1153003977374351372) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 11879456911) (lf 86870479208478) (lf 11879456911) (lf 11879456911)) (node (lf 34637904994319) (lf 7600977388355065577518) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967695) (lf 124805308178464) (lf 131405666967695) (lf 131405666967695)) (node (lf 974947) (lf 5903633724897170210836) (lf 974947) (lf 974947))) (node (node (lf 14563877015) (lf 927843786880041018) (lf 14563877015) (lf 14563877015)) (node (lf 34638441930775) (lf 9371873829932193398836) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441649815) (lf 1022438071759241238) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 7674692296060883664922) (lf 2072701) (lf 2072701))) (node (node (lf 17044242358287) (lf 125351842578439) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216705583) (lf 8486421110491804434490) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523472927) (lf 1022425979412856888) (lf 8523472927) (lf 8523472927)) (node (lf 3211543) (lf 1153040263003439142) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 155655) (lf 3162395) (lf 1153022671488221232) (lf 155655)) (node (lf 4228112411) (lf 1144039658738401380) (lf 4228112411) (lf 4228112411)) (node (lf 140200551768223) (lf 7896134307331279798330) (lf 140200551768223) (lf 140200551768223)) (node (lf 729169) (lf 990893081346408504) (lf 729169) (lf 729169))) (node (node (lf 1646745) (lf 3359079) (lf 1646745) (lf 1646745)) (node (lf 2751782949) (lf 9298077834343338311710) (lf 2751782949) (lf 2751782949)) (node (lf 7047094345) (lf 8486529207877977800782) (lf 7047094345) (lf 7047094345)) (node (lf 892971) (lf 7969714092754625363980) (lf 892971) (lf 892971))) (node (node (lf 11879587985) (lf 1144001175697211422) (lf 11879587985) (lf 11879587985)) (node (lf 91277957943849737030778894) (lf 8412643134799017001006) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1071971074416623758) (lf 1022401787203895308) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 679987) (lf 6789122476433113088020) (lf 679987) (lf 679987))) (node (node (lf 14563942553) (lf 102263641997370) (lf 14563942553) (lf 14563942553)) (node (lf 93696104703966975552176150) (lf 8486484157588052852788) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 972895731106496662) (lf 1022407285701640218) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 114852565098911132447113276) (lf 1153040262198132762) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1335431) (lf 3457327) (lf 1153030368606601272) (lf 1335431)) (node (lf 855771900802187414) (lf 139646433427463) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 3825606689) (lf 9371927876426256826426) (lf 3825606689) (lf 3825606689)) (node (lf 1876069) (lf 1022438074443595838) (lf 1876069) (lf 1876069))) (node (node (lf 13624369291) (lf 3359091) (lf 13624369291) (lf 13624369291)) (node (lf 15637749925) (lf 9371909846634584522782) (lf 15637749925) (lf 15637749925)) (node (lf 13893214411) (lf 9371927891819419615318) (lf 13893214411) (lf 13893214411)) (node (lf 2056395) (lf 7674737324360576057356) (lf 2056395) (lf 2056395))) (node (node (lf 14161207443) (lf 95666438012974) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959233624260750) (lf 9371927869829187059758) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912791167120) (lf 1022399588314824718) (lf 114912791167120) (lf 114912791167120)) (node (lf 9224480056518695862450) (lf 8560145015501272629268) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14698111115) (lf 1135019265209892940) (lf 14698111115) (lf 14698111115)) (node (lf 34638710399019) (lf 1144013269855305780) (lf 34638710399019) (lf 34638710399019)) (node (lf 6241869851) (lf 1022425977802244128) (lf 6241869851) (lf 6241869851)) (node (lf 1153061709118554302) (lf 1153025968949411872) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1613957) (lf 3522875) (lf 8560226102284798001212) (lf 1613957)) (node (lf 12013854883) (lf 7896017198347805163550) (lf 12013854883) (lf 12013854883)) (node (lf 11953832472922519257092) (lf 9298086866831360507980) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798886) (lf 1022435876628267088) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81604190059559036492267526) (lf 3441021) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11879669901) (lf 1134993975838441502) (lf 11879669901) (lf 11879669901)) (node (lf 51132458639373) (lf 1035947768579670106) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211047) (lf 8117288046444081840142) (lf 7584211047) (lf 7584211047))) (node (node (lf 1482901) (lf 1026919677798285319) (lf 1482901) (lf 1482901)) (node (lf 12148170899) (lf 1035926877187260468) (lf 12148170899) (lf 12148170899)) (node (lf 14564352197) (lf 140752723230734) (lf 14564352197) (lf 14564352197)) (node (lf 8121147495) (lf 7969714098252183502870) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805747853) (lf 1144027564110495822) (lf 10805747853) (lf 10805747853)) (node (lf 1548349) (lf 981897974504865846) (lf 1548349) (lf 1548349)) (node (lf 16980353243) (lf 936838890701586468) (lf 16980353243) (lf 16980353243)) (node (lf 3547567) (lf 1153049058693939232) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335897) (lf 3227975) (lf 7969930297422576746566) (lf 335897)) (node (lf 8412526037914533249156) (lf 7527109338470707314718) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007486173379) (lf 1035940071998275660) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454227497) (lf 140754334580840) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2214731791) (lf 927828393717252126) (lf 2214731791) (lf 2214731791)) (node (lf 1062946280492531852) (lf 1135002771930923054) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8707854107422429315212) (lf 9372081021903331885156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722499121) (lf 8117423154432903200782) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3825410071) (lf 125353251864630) (lf 3825410071) (lf 3825410071)) (node (lf 103916265447573) (lf 8043699249423435006004) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098997070428668052) (lf 140752723279892) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 13872496543863466033208) (lf 1153035863883120662) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1302559) (lf 1035947770123173978) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 125351842578486) (lf 4228341791) (lf 4228341791)) (node (lf 647199) (lf 1022420481317765168) (lf 647199) (lf 647199)) (node (lf 3244303) (lf 8560081975002093977638) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286731) (lf 3178789) (lf 1153030368069730352) (lf 286731)) (node (lf 4228112399) (lf 1135033558861054054) (lf 4228112399) (lf 4228112399)) (node (lf 1144019321196232862) (lf 927843785873408058) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6241853473) (lf 140752723574840) (lf 6241853473) (lf 6241853473))) (node (node (lf 1006739467) (lf 3260777) (lf 1006739467) (lf 1006739467)) (node (lf 3288670245) (lf 8412643126002923978782) (lf 3288670245) (lf 3288670245)) (node (lf 14564270279) (lf 1035941172046774350) (lf 14564270279) (lf 14564270279)) (node (lf 109412288176133264657432618) (lf 8560036924712169029644) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1204243) (lf 95666571755566) (lf 1204243) (lf 1204243)) (node (lf 97318524477583) (lf 9298086850338686091310) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434573) (lf 1022413881831981068) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007251) (lf 8560036929110215540756) (lf 2007251) (lf 2007251))) (node (node (lf 50031738707979) (lf 1135009369605242938) (lf 50031738707979) (lf 50031738707979)) (node (lf 3825655861) (lf 9371927873127721943092) (lf 3825655861) (lf 3825655861)) (node (lf 1108003719927611542) (lf 1022425977399590938) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445872513900345131196) (lf 7010510433512864399392) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597579) (lf 3522869) (lf 1153035866164822072) (lf 1597579)) (node (lf 1318945) (lf 1144052852877934716) (lf 1318945) (lf 1318945)) (node (lf 1441185969377509408) (lf 1035930176930496570) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 107598678076771388835266596) (lf 1022425980218163268) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9887797105876965343236) (lf 3252619) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8560118009301034123428) (lf 9298140884738121613342) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893198019) (lf 9298194958719975735382) (lf 13893198019) (lf 13893198019)) (node (lf 7584194661) (lf 1153042460281896972) (lf 7584194661) (lf 7584194661))) (node (node (lf 1220629) (lf 1135002772535476270) (lf 1220629) (lf 1220629)) (node (lf 7583703057) (lf 9298185929530488422446) (lf 7583703057) (lf 7583703057)) (node (lf 5839151171) (lf 1022408384407977998) (lf 5839151171) (lf 5839151171)) (node (lf 8121131061) (lf 1153030366190682132) (lf 8121131061) (lf 8121131061))) (node (node (lf 120409073868939) (lf 963883578881130574) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178124558541550665770) (lf 963872580610506806) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584816600607743361050) (lf 1044959918857977888) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17249059068) (lf 7674737335355692335136) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 581639) (lf 3440961) (lf 1153049060572987452) (lf 581639)) (node (lf 55528894275619) (lf 9297969747952281223198) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840311491) (lf 963882478497087564) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394310) (lf 140752723771472) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81605370723245044522893318) (lf 3383707) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12685025445) (lf 8043591159733843034158) (lf 12685025445) (lf 12685025445)) (node (lf 114912724082829) (lf 1144034160576168026) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 1153011674090078222) (lf 8523735143) (lf 8523735143))) (node (node (lf 84023517438318590189256710) (lf 98964099989511) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 7527109350565335220276) (lf 1482805) (lf 1482805)) (node (lf 14161584277) (lf 1022408384810631188) (lf 14161584277) (lf 14161584277)) (node (lf 8523800663) (lf 6789194535126662774806) (lf 8523800663) (lf 8523800663))) (node (node (lf 14832377997) (lf 1026938371845161046) (lf 14832377997) (lf 14832377997)) (node (lf 8389107765) (lf 1144027563506122806) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 1022418281623388198) (lf 16980353229) (lf 16980353229)) (node (lf 3227913) (lf 8560118002699601379364) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1187975) (lf 3391821) (lf 1153042464174211142) (lf 1187975)) (node (lf 56628540203047) (lf 8412553054010376405022) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486430125394151096454) (lf 1144026463994839116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751456828358694338600) (lf 1152999579327774732) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3288473613) (lf 981871589245796382) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 7896044228741662457902) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 1135033558257041510) (lf 5436465223) (lf 5436465223)) (node (lf 13577312605488510795824) (lf 7674728318260832927758) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5972893717) (lf 8053506055) (lf 5972893717) (lf 5972893717)) (node (lf 6936804533563976614036) (lf 9371864822732938641460) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106587159) (lf 1022407285433204758) (lf 48934106587159) (lf 48934106587159)) (node (lf 1040507) (lf 1153049058022850582) (lf 1040507) (lf 1040507))) (node (node (lf 2214846491) (lf 1135026961791287386) (lf 2214846491) (lf 2214846491)) (node (lf 8523341879) (lf 138546787582006) (lf 8523341879) (lf 8523341879)) (node (lf 6107619359) (lf 1022435874480783408) (lf 6107619359) (lf 6107619359)) (node (lf 3178773) (lf 1153022670817132582) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548899) (lf 3309861) (lf 1153049059767681072) (lf 548899)) (node (lf 88521357582479) (lf 9060679792) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228358193) (lf 8486466146488078221370) (lf 4228358193) (lf 4228358193)) (node (lf 827491) (lf 1022431477239513148) (lf 827491) (lf 827491))) (node (node (lf 1812062219) (lf 3457387) (lf 1812062219) (lf 1812062219)) (node (lf 7046832169) (lf 9298086841542593069086) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 1135020364117442638) (lf 15638012101) (lf 15638012101)) (node (lf 1941707) (lf 8560117989505461846028) (lf 1941707) (lf 1941707))) (node (node (lf 5570207763) (lf 927837189676056622) (lf 5570207763) (lf 5570207763)) (node (lf 105015105904783) (lf 963865985285799982) (lf 105015105904783) (lf 105015105904783)) (node (lf 7583965257) (lf 1022424876948422668) (lf 7583965257) (lf 7583965257)) (node (lf 2023635) (lf 7674674278363839266836) (lf 2023635) (lf 2023635))) (node (node (lf 10404369013426501148682) (lf 927853682484691020) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 94300641405253634983526424) (lf 9298185932829023305780) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526426882073) (lf 140754333941786) (lf 66526426882073) (lf 66526426882073)) (node (lf 2089087) (lf 1153018272367902752) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3473719) (lf 1153042463234687032) (lf 7158066364012550996100)) (node (lf 270353) (lf 7895990176750040891422) (lf 270353) (lf 270353)) (node (lf 5570601027) (lf 1135009369001164858) (lf 5570601027) (lf 5570601027)) (node (lf 9003074085041039229092) (lf 1044959921273897028) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 13758472331) (lf 3449251) (lf 13758472331) (lf 13758472331)) (node (lf 1400995) (lf 9298185920734395400222) (lf 1400995) (lf 1400995)) (node (lf 14698504331) (lf 1135024762164019286) (lf 14698504331) (lf 14698504331)) (node (lf 8389501005) (lf 5903633721598635327502) (lf 8389501005) (lf 8389501005))) (node (node (lf 1243022085866012676) (lf 98964972421172) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 97318457376912) (lf 95665565597742) (lf 97318457376912) (lf 97318457376912)) (node (lf 1728707) (lf 1022421578547707918) (lf 1728707) (lf 1728707)) (node (lf 16980549861) (lf 1153042460818767892) (lf 16980549861) (lf 16980549861))) (node (node (lf 12684894363) (lf 1035941173053407310) (lf 12684894363) (lf 12684894363)) (node (lf 105016045559987) (lf 1135009369000722486) (lf 105016045559987) (lf 105016045559987)) (node (lf 9224362949183415074970) (lf 1022413883442593828) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162371) (lf 7969930276531855818784) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1630343) (lf 3178821) (lf 1153042463637340222) (lf 1630343)) (node (lf 88255274414891845003001860) (lf 927828389891850270) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 981896876469731404) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870067985174806694) (lf 1044959922616074328) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 113810124955787) (lf 3539327) (lf 113810124955787) (lf 113810124955787)) (node (lf 15906349233) (lf 9371756733043346669614) (lf 15906349233) (lf 15906349233)) (node (lf 130306960662733) (lf 1035953266674679908) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449731119) (lf 6936768483318561112078) (lf 7449731119) (lf 7449731119))) (node (node (lf 711652314142883974) (lf 1144013269854748677) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 33538661720085) (lf 8412553066105004310580) (lf 33538661720085) (lf 33538661720085)) (node (lf 16443449541) (lf 882786897469407252) (lf 16443449541) (lf 16443449541)) (node (lf 7986667575) (lf 1153022669743390742) (lf 7986667575) (lf 7986667575))) (node (node (lf 14832607381) (lf 117656670634070) (lf 14832607381) (lf 14832607381)) (node (lf 16980091067) (lf 1135024762163740726) (lf 16980091067) (lf 16980091067)) (node (lf 745559) (lf 1022425978204897318) (lf 745559) (lf 745559)) (node (lf 3178765) (lf 1153025969217847332) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1187973) (lf 3359067) (lf 1153040265822011472) (lf 1187973)) (node (lf 88859811120685952419553286) (lf 9297996769550045495326) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4899528773) (lf 8486466157483194499150) (lf 4899528773) (lf 4899528773)) (node (lf 1049465172316979368) (lf 8559955859918876213260) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5436219409) (lf 1035914784640122910) (lf 5436219409) (lf 5436219409)) (node (lf 34637904994343) (lf 837765196256067630) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364581849158054887438) (lf 139646433427568) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 958563) (lf 1153040261392826382) (lf 958563) (lf 958563))) (node (node (lf 10268893333) (lf 139646903238710) (lf 10268893333) (lf 10268893333)) (node (lf 9002857884217955877012) (lf 927840486801653812) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839052823) (lf 1022425977131155478) (lf 5839052823) (lf 5839052823)) (node (lf 2089211) (lf 7674674281662374150170) (lf 2089211) (lf 2089211))) (node (node (lf 34636831121423) (lf 1035953267547095140) (lf 34636831121423) (lf 34636831121423)) (node (lf 34638576148527) (lf 7896125300132025040954) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523538511) (lf 1022420481854636088) (lf 8523538511) (lf 8523538511)) (node (lf 3293461) (lf 8560145025396877279270) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 1153025970560024632) (lf 1335429)) (node (lf 105014032031895) (lf 139647037456496) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228259873) (lf 8486484160886587736122) (lf 4228259873) (lf 4228259873)) (node (lf 1876195) (lf 1022424880303865918) (lf 1876195) (lf 1876195))) (node (node (lf 10403045515) (lf 3441009) (lf 10403045515) (lf 10403045515)) (node (lf 12416524455) (lf 8486466131094915432478) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 9372081009808703979598) (lf 1663051) (lf 1663051)) (node (lf 1958091) (lf 1153024868095590412) (lf 1958091) (lf 1958091))) (node (node (lf 10134659219) (lf 981880385338818606) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 8486484154289517969454) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912791199944) (lf 1022438071088152588) (lf 114912791199944) (lf 114912791199944)) (node (lf 2056371) (lf 7674692292762348781588) (lf 2056371) (lf 2056371))) (node (node (lf 14698143899) (lf 112159112429644) (lf 14698143899) (lf 14698143899)) (node (lf 101716906541208) (lf 98964100481076) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564384969) (lf 1022418281220735008) (lf 14564384969) (lf 14564384969)) (node (lf 140204310388927) (lf 7674692299359418548256) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 565253) (lf 3391803) (lf 1153025970828460092) (lf 565253)) (node (lf 2617548835) (lf 810734797969588254) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 8412643151291691417676) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 1022435875957178438) (lf 1892455) (lf 1892455))) (node (node (lf 1679501) (lf 3219847) (lf 1679501) (lf 1679501)) (node (lf 12550758563) (lf 9298194927933650157598) (lf 12550758563) (lf 12550758563)) (node (lf 42336231399437) (lf 1026940569324912730) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484301) (lf 1153006176531857422) (lf 16980484301) (lf 16980484301))) (node (node (lf 1220755) (lf 981883683739484212) (lf 1220755) (lf 1220755)) (node (lf 3959873587) (lf 918833285130797108) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 1022431474152505358) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 1153006177068728342) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832328853) (lf 113257751363591) (lf 14832328853) (lf 14832328853)) (node (lf 9224227824150620029082) (lf 981896874993221686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369947) (lf 1022424878559035428) (lf 8389369947) (lf 8389369947)) (node (lf 3293443) (lf 8117540257918819696672) (lf 3293443) (lf 3293443)))) (node (node (node (lf 598023) (lf 3293509) (lf 1153035866970128452) (lf 598023)) (node (lf 15369281699) (lf 86868935229470) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821732469624815622) (lf 8486529206778466173004) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 140752253116508) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7600842263877932630150) (lf 86870344515614) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 15906152589) (lf 981880382318624814) (lf 15906152589) (lf 15906152589)) (node (lf 8707854109071898132676) (lf 1135032458745348196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718415) (lf 1153022669206519822) (lf 17114718415) (lf 17114718415))) (node (node (lf 963857191810515078) (lf 112159112134710) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101716973740197) (lf 9297996781644673400884) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443285653) (lf 972858890016981012) (lf 16443285653) (lf 16443285653)) (node (lf 139654554501334) (lf 8560145016600784257046) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 990895282853200020) (lf 1144031961552699399) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 2072765) (lf 119854821228598) (lf 2072765) (lf 2072765)) (node (lf 712783) (lf 1022438072832983078) (lf 712783) (lf 712783)) (node (lf 3293453) (lf 1153040262869221412) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1253521) (lf 3408225) (lf 8560280160873489334360) (lf 1253521)) (node (lf 1035920284480454790) (lf 8043699237328807100446) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436416069) (lf 981897975981359182) (lf 5436416069) (lf 5436416069)) (node (lf 909421) (lf 6493947545257412608012) (lf 909421) (lf 909421))) (node (node (lf 14026940559) (lf 86870345056286) (lf 14026940559) (lf 14026940559)) (node (lf 34637770743823) (lf 7896125293534955274286) (lf 34637770743823) (lf 34637770743823)) (node (lf 1071971074416656582) (lf 124807724097604) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 974931) (lf 6789077440436839301140) (lf 974931) (lf 974931))) (node (node (lf 10805780629) (lf 981886982408585274) (lf 10805780629) (lf 10805780629)) (node (lf 31339772698647) (lf 8043744285419708792884) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415255) (lf 1044959918186889238) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020088513050675347548) (lf 1153024869035114522) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 34636696870935) (lf 125353252028516) (lf 34636696870935) (lf 34636696870935)) (node (lf 69823216672815) (lf 918836586081779770) (lf 69823216672815) (lf 69823216672815)) (node (lf 12913288354633530064926) (lf 1022431476971077688) (lf 12913288354633530064926) (lf 12913288354633530064926)) (node (lf 3227927) (lf 1153042462026727462) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 286727) (lf 3195163) (lf 1153024870511509552) (lf 286727)) (node (lf 34636696838159) (lf 126451354222599) (lf 34636696838159) (lf 34636696838159)) (node (lf 105015844126878) (lf 8043708259921224646714) (lf 105015844126878) (lf 105015844126878)) (node (lf 729121) (lf 1044959920468590648) (lf 729121) (lf 729121))) (node (node (lf 1646761) (lf 3408231) (lf 1646761) (lf 1646761)) (node (lf 3288670247) (lf 9371864810638310735902) (lf 3288670247) (lf 3288670247)) (node (lf 7047159881) (lf 1026933972255146062) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 8560009903114404757516) (lf 909355) (lf 909355))) (node (node (lf 14027071633) (lf 1144001175831429150) (lf 14027071633) (lf 14027071633)) (node (lf 105015240155307) (lf 8486430111093989425198) (lf 105015240155307) (lf 105015240155307)) (node (lf 1071970524325265550) (lf 1022405085738827788) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 111830139851395718072385586) (lf 7674566191972782178324) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14564139161) (lf 102263507845178) (lf 14564139161) (lf 14564139161)) (node (lf 93696104730989123407757334) (lf 981883682330198068) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108004270019068054) (lf 1022408385213284378) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141304224653533) (lf 1153042461221421082) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1597575) (lf 3309873) (lf 7969930289725995352120) (lf 1597575)) (node (lf 855771900802187406) (lf 1144052852273938437) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1441185969646010416) (lf 8486529196882861523002) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 57731139018789) (lf 1044959920871243838) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7453250302387237781643) (lf 3391859) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416589993) (lf 8412697169198452523038) (lf 12416589993) (lf 12416589993)) (node (lf 13758980291) (lf 9371972927815693402198) (lf 13758980291) (lf 13758980291)) (node (lf 1663147) (lf 1153030365653811212) (lf 1663147) (lf 1663147))) (node (node (lf 12013756563) (lf 95666438078510) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 8486529190285791756334) (lf 1450033) (lf 1450033)) (node (lf 114912656949392) (lf 1022401787338113038) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007157) (lf 1153025968144105492) (lf 2007157) (lf 2007157))) (node (node (lf 14698373275) (lf 1135019265344110668) (lf 14698373275) (lf 14698373275)) (node (lf 34638710399003) (lf 9372080995515052818484) (lf 34638710399003) (lf 34638710399003)) (node (lf 51133398278171) (lf 1022431475360464928) (lf 51133398278171) (lf 51133398278171)) (node (lf 1148555360443678910) (lf 7674728328156437577760) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 122887) (lf 3350935) (lf 1153035866433257532) (lf 122887)) (node (lf 12013887651) (lf 8043591150937750011934) (lf 12013887651) (lf 12013887651)) (node (lf 97926681079912863791333380) (lf 9371873843126332932172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563297027211302) (lf 1022438075651555408) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 81605370651179753903570950) (lf 3473789) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12684976293) (lf 1144001175227400222) (lf 12684976293) (lf 12684976293)) (node (lf 100344827939109294114947140) (lf 9298194960918998990938) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523751535) (lf 8560009904213916385294) (lf 8523751535) (lf 8523751535))) (node (node (lf 1237015) (lf 98964972896308) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 98964100005940) (lf 12550824099) (lf 12550824099)) (node (lf 14564352149) (lf 140754333843470) (lf 14564352149) (lf 14564352149)) (node (lf 8121147479) (lf 8117288050842128351254) (lf 8121147479) (lf 8121147479))) (node (node (lf 12684894357) (lf 981902375437156438) (lf 12684894357) (lf 12684894357)) (node (lf 4094124085) (lf 113257214492726) (lf 4094124085) (lf 4094124085)) (node (lf 1810651) (lf 1022438072698765348) (lf 1810651) (lf 1810651)) (node (lf 3383707) (lf 7674593222366639472676) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598041) (lf 3260743) (lf 8117504250012521594950) (lf 598041)) (node (lf 1368103) (lf 7600896314765679738910) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 1035940072535146572) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500738633) (lf 5903597691702104670220) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473615) (lf 963857190602063902) (lf 3288473615) (lf 3288473615)) (node (lf 1062952877965000844) (lf 1144009971319881774) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 8707854109071898083468) (lf 126451891175526) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129454063665) (lf 8560145012202737745934) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972893719) (lf 8926396470) (lf 5972893719) (lf 5972893719)) (node (lf 101716973625493) (lf 918833287546896436) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269451923604) (lf 140754333892628) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 13872496543862660726840) (lf 8560262110191096102934) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 18144022454295) (lf 119855693824090) (lf 18144022454295) (lf 18144022454295)) (node (lf 8523341883) (lf 8053981238) (lf 8523341883) (lf 8523341883)) (node (lf 1040415) (lf 1022424879364341808) (lf 1040415) (lf 1040415)) (node (lf 3260687) (lf 1153018272770555942) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548875) (lf 3195173) (lf 1153035865627951152) (lf 548875)) (node (lf 88521357615255) (lf 1135033558995271782) (lf 88521357615255) (lf 88521357615255)) (node (lf 139650795946142) (lf 9298086856935755857978) (lf 139650795946142) (lf 139650795946142)) (node (lf 6241787937) (lf 140754334187576) (lf 6241787937) (lf 6241787937))) (node (node (lf 1812045835) (lf 3309929) (lf 1812045835) (lf 1812045835)) (node (lf 3825541157) (lf 8486430102297896402974) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 9298194954321929224270) (lf 15638012103) (lf 15638012103)) (node (lf 1958125) (lf 7674638245168773726220) (lf 1958125) (lf 1958125))) (node (node (lf 1543675923) (lf 837765197262700590) (lf 1543675923) (lf 1543675923)) (node (lf 105015240155279) (lf 9371873826633658515502) (lf 105015240155279) (lf 105015240155279)) (node (lf 7583965263) (lf 1022418279878557708) (lf 7583965263) (lf 7583965263)) (node (lf 2007219) (lf 1153012774004375572) (lf 2007219) (lf 2007219))) (node (node (lf 10404224882845061103626) (lf 1135009369739460666) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 66524279136309) (lf 8486529193584326639668) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777753) (lf 1022431474957811738) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345000124) (lf 8560036935707285307424) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1335443) (lf 3359031) (lf 8117540271112959230008) (lf 1335443)) (node (lf 2214846481) (lf 783713200205316126) (lf 2214846481) (lf 2214846481)) (node (lf 1441184869865881632) (lf 9298194943326812946490) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 130307766132933) (lf 1022431477776384068) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1207006482449645572) (lf 3375481) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1400875) (lf 9371927861033094037534) (lf 1400875) (lf 1400875)) (node (lf 14698537163) (lf 117655798153302) (lf 14698537163) (lf 14698537163)) (node (lf 8389533805) (lf 1153049057351761932) (lf 8389533805) (lf 8389533805))) (node (node (lf 10182836929063844724740) (lf 1135002771930857479) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11216124826914795094032) (lf 9371972905825460846638) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5839151123) (lf 1022413881966198798) (lf 5839151123) (lf 5839151123)) (node (lf 8389566565) (lf 1153035863748902932) (lf 8389566565) (lf 8389566565))) (node (node (lf 8043618172539877081226) (lf 963883579015348302) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 94905178124558541550665754) (lf 981886979388424246) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126020867820241098) (lf 140752723378208) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17249059068) (lf 8117459193125526880288) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1171591) (lf 3473729) (lf 8117459209618201296958) (lf 1171591)) (node (lf 55528894308389) (lf 9371756724247253647390) (lf 55528894308389) (lf 55528894308389)) (node (lf 15369543875) (lf 9298122895628379537484) (lf 15369543875) (lf 15369543875)) (node (lf 9076870068535266394278) (lf 140751448006736) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 113810124972175) (lf 3408255) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879620749) (lf 8412526041208705155118) (lf 11879620749) (lf 11879620749)) (node (lf 121510062301381) (lf 1135026961187274842) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927759) (lf 6936723447322287325198) (lf 7449927759) (lf 7449927759))) (node (node (lf 84023517546404981246148614) (lf 98965107179572) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33538930286629) (lf 7600896326860307644468) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832836805) (lf 1022413882368851988) (lf 14832836805) (lf 14832836805)) (node (lf 8523800631) (lf 7969786155846221561878) (lf 8523800631) (lf 8523800631))) (node (node (lf 14832607393) (lf 1035945571099918422) (lf 14832607393) (lf 14832607393)) (node (lf 12685107381) (lf 981902372551442486) (lf 12685107381) (lf 12685107381)) (node (lf 1810637) (lf 1022420480646676518) (lf 1810637) (lf 1810637)) (node (lf 3260681) (lf 8117414159328276348964) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1253511) (lf 3457357) (lf 1153049061244076102) (lf 1253511)) (node (lf 88858040197222780681601030) (lf 8486340030305348829214) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466154191170060422) (lf 9372081008709192351820) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608659625) (lf 5903624713299868942348) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5435957261) (lf 1026907583170199557) (lf 5435957261) (lf 5435957261)) (node (lf 26941189349415) (lf 8043618181331607306286) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523106831) (lf 1144040757646000230) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488242360368) (lf 1153029266276384782) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3825475609) (lf 9060679734) (lf 3825475609) (lf 3825475609)) (node (lf 9002857885867424759972) (lf 8043708256622689763380) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401671) (lf 1022408384944848918) (lf 5973401671) (lf 5973401671)) (node (lf 1007707) (lf 1153009475872096282) (lf 1007707) (lf 1007707))) (node (node (lf 18144022421519) (lf 1135026961925505114) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228243487) (lf 139646433427510) (lf 4228243487) (lf 4228243487)) (node (lf 8523571279) (lf 1022438073504071728) (lf 8523571279) (lf 8523571279)) (node (lf 3195157) (lf 8117414160427787976742) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 8560136028093227171896) (lf 77978150488493595035746308)) (node (lf 105014166282391) (lf 138547391594608) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228358177) (lf 963872582355566650) (lf 4228358177) (lf 4228358177)) (node (lf 843875) (lf 1044959920737026108) (lf 843875) (lf 843875))) (node (node (lf 2885902347) (lf 3285391) (lf 2885902347) (lf 2885902347)) (node (lf 7046897705) (lf 9371873817837565493278) (lf 7046897705) (lf 7046897705)) (node (lf 14564335817) (lf 1144027563506401358) (lf 14564335817) (lf 14564335817)) (node (lf 1941675) (lf 1153022669072302092) (lf 1941675) (lf 1941675))) (node (node (lf 1812127763) (lf 927837189810274350) (lf 1812127763) (lf 1812127763)) (node (lf 105015105872015) (lf 963865985822670894) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965201) (lf 1022425976460066828) (lf 7583965201) (lf 7583965201)) (node (lf 2023603) (lf 8560117993903508357140) (lf 2023603) (lf 2023603))) (node (node (lf 10671579283) (lf 981896877879017548) (lf 10671579283) (lf 10671579283)) (node (lf 101716906541208) (lf 9371972909123995729972) (lf 101716906541208) (lf 101716906541208)) (node (lf 8120901705) (lf 1022407286104293408) (lf 8120901705) (lf 8120901705)) (node (lf 14093884496544902529086) (lf 7010591498306157215776) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 106501) (lf 3178809) (lf 1153049060304551992) (lf 106501)) (node (lf 10805829785) (lf 8412499010814847860766) (lf 10805829785) (lf 10805829785)) (node (lf 13356277955) (lf 1144016568390123578) (lf 13356277955) (lf 13356277955)) (node (lf 8707908163813707907236) (lf 140752723673156) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13758472331) (lf 3473785) (lf 13758472331) (lf 13758472331)) (node (lf 1532075) (lf 9371972897029367824414) (lf 1532075) (lf 1532075)) (node (lf 8043708269824413548682) (lf 1144031961552978006) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16980484325) (lf 8117243010447808053262) (lf 16980484325) (lf 16980484325))) (node (node (lf 1243022086067363844) (lf 98965106638900) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1466419) (lf 1135002771931398190) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 1022424877082640398) (lf 1728659) (lf 1728659)) (node (lf 2072821) (lf 1153049057888632852) (lf 2072821) (lf 2072821))) (node (node (lf 14832378011) (lf 113258624057422) (lf 14832378011) (lf 14832378011)) (node (lf 105016045559963) (lf 1144016568389681206) (lf 105016045559963) (lf 105016045559963)) (node (lf 1126020317460381850) (lf 1022418281489170468) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195139) (lf 8117504229121800667168) (lf 3195139) (lf 3195139)))) (node (node (node (lf 139271) (lf 3195205) (lf 1153049060707205182) (lf 139271)) (node (lf 10773348927599102173188) (lf 963857187447685150) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1630279) (lf 981896877006602316) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 140752723837016) (lf 1908841) (lf 1908841))) (node (node (lf 113811198828687) (lf 783713205506916382) (lf 113811198828687) (lf 113811198828687)) (node (lf 15906250893) (lf 837765192095285294) (lf 15906250893) (lf 15906250893)) (node (lf 121510062301325) (lf 9298194966416557129828) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718439) (lf 1153018271159943182) (lf 17114718439) (lf 17114718439))) (node (node (lf 7895918115861830975622) (lf 1144013270325116980) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93091568025198314593337380) (lf 8486340042399976734772) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564237461) (lf 1022424877485293588) (lf 14564237461) (lf 14564237461)) (node (lf 17114783975) (lf 8560136009401529499670) (lf 17114783975) (lf 17114783975))) (node (node (lf 14832607373) (lf 117656804851798) (lf 14832607373) (lf 14832607373)) (node (lf 1548469) (lf 1144031961552699446) (lf 1548469) (lf 1548469)) (node (lf 745551) (lf 936839988602601510) (lf 745551) (lf 745551)) (node (lf 3195149) (lf 7674728330355460833316) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1253509) (lf 3490139) (lf 8560280156475442823248) (lf 1253509)) (node (lf 127005338427555) (lf 9371783745845017919518) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416071) (lf 963883577471844430) (lf 5436416071) (lf 5436416071)) (node (lf 1049465172316979368) (lf 1153002877862707212) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9731956877) (lf 1035914784774340638) (lf 9731956877) (lf 9731956877)) (node (lf 26941189316623) (lf 9297996778346138517550) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300559) (lf 1144052852273938544) (lf 114912858300559) (lf 114912858300559)) (node (lf 958547) (lf 1153042460416114702) (lf 958547) (lf 958547))) (node (node (lf 10805780631) (lf 918836587491065914) (lf 10805780631) (lf 10805780631)) (node (lf 9002857885867424645268) (lf 927840487338524724) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 1022431474689376278) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056411) (lf 8560117997202043240474) (lf 2056411) (lf 2056411))) (node (node (lf 2214846479) (lf 1035953267681312868) (lf 2214846479) (lf 2214846479)) (node (lf 69823216705591) (lf 8043699252721969889338) (lf 69823216705591) (lf 69823216705591)) (node (lf 5839118367) (lf 1022421581366280248) (lf 5839118367) (lf 5839118367)) (node (lf 3326229) (lf 1153025969352065062) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 7674728341350577111096) (lf 1597573)) (node (lf 105014032031887) (lf 138547391594616) (lf 105014032031887) (lf 105014032031887)) (node (lf 4094107697) (lf 981886980865081402) (lf 4094107697) (lf 4094107697)) (node (lf 1892579) (lf 1022425979815510078) (lf 1892579) (lf 1892579))) (node (node (lf 11476787339) (lf 3457393) (lf 11476787339) (lf 11476787339)) (node (lf 15637749927) (lf 963857189192777758) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 981902374027870294) (lf 5302231115) (lf 5302231115)) (node (lf 1958059) (lf 8117423153333391573004) (lf 1958059) (lf 1958059))) (node (node (lf 10403094675) (lf 1026916381478387758) (lf 10403094675) (lf 10403094675)) (node (lf 8781442908838841073806) (lf 981880383795314734) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 941365585509941392) (lf 1044959917515800588) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1859795) (lf 8560136008302017871892) (lf 1859795) (lf 1859795))) (node (node (lf 12550627475) (lf 112159246647372) (lf 12550627475) (lf 12550627475)) (node (lf 12416516248) (lf 1135006070466281524) (lf 12416516248) (lf 12416516248)) (node (lf 14564384921) (lf 1022420480244023328) (lf 14564384921) (lf 14564384921)) (node (lf 1153061709118619886) (lf 8560136014899087638560) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 1155205) (lf 3440955) (lf 1153029269363392572) (lf 1155205)) (node (lf 2886000675) (lf 6862999530218191224862) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 8486430127586663841868) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 1022438074980466758) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 12550758539) (lf 86869472575518) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140421) (lf 1026940569861783642) (lf 51132727140421) (lf 51132727140421)) (node (lf 2072813) (lf 6493974567954688507918) (lf 2072813) (lf 2072813))) (node (node (lf 12147925139) (lf 981883683873701940) (lf 12147925139) (lf 12147925139)) (node (lf 3691405347) (lf 927840484519755828) (lf 3691405347) (lf 3691405347)) (node (lf 14698569923) (lf 1022435872199081998) (lf 14698569923) (lf 14698569923)) (node (lf 2007221) (lf 6789122477532624715798) (lf 2007221) (lf 2007221))) (node (node (lf 12684845197) (lf 113258758340686) (lf 12684845197) (lf 12684845197)) (node (lf 9224227824150619963546) (lf 112157702848566) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605901) (lf 1022425978070679588) (lf 68725718605901) (lf 68725718605901)) (node (lf 3326211) (lf 8560262115688654241824) (lf 3326211) (lf 3326211)))) (node (node (node (lf 204817) (lf 3342661) (lf 1153040265016705092) (lf 204817)) (node (lf 12148088997) (lf 86869472100382) (lf 12148088997) (lf 12148088997)) (node (lf 98531217821735768226848774) (lf 1026932872743518284) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243881) (lf 140752723869788) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7600842271574581174406) (lf 86870478733342) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 15906349197) (lf 1035923578652377134) (lf 15906349197) (lf 15906349197)) (node (lf 8117504253868195217548) (lf 1144039658134306916) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718383) (lf 7674692289463813898254) (lf 17114718383) (lf 17114718383))) (node (node (lf 1253401) (lf 112159246352438) (lf 1253401) (lf 1253401)) (node (lf 101716973740181) (lf 9371783757939645825076) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269854691524) (lf 1022438071625023508) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 66527500640313) (lf 1153025968278323222) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 990895282853200012) (lf 1144031962157006934) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1564735) (lf 1135026961187029046) (lf 1564735) (lf 1564735)) (node (lf 1040471) (lf 1044959919260631078) (lf 1040471) (lf 1040471)) (node (lf 3326221) (lf 1153049058962374692) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1384593) (lf 3391845) (lf 1153042465382170712) (lf 1384593)) (node (lf 1035923583082487942) (lf 8486421095098641645598) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5973286981) (lf 981897976518230094) (lf 5973286981) (lf 5973286981)) (node (lf 893027) (lf 1153006176397639692) (lf 893027) (lf 893027))) (node (node (lf 10805715085) (lf 1134993975837704197) (lf 10805715085) (lf 10805715085)) (node (lf 34637770711055) (lf 8043699246124900122670) (lf 34637770711055) (lf 34637770711055)) (node (lf 936862535504150670) (lf 1022395190134030348) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 974899) (lf 8559964871516177481748) (lf 974899) (lf 974899))) (node (node (lf 12416393365) (lf 1035930177802911802) (lf 12416393365) (lf 12416393365)) (node (lf 34638307581975) (lf 963869284357554228) (lf 34638307581975) (lf 34638307581975)) (node (lf 118211661586583) (lf 140752723296278) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050675347516) (lf 8560145018799807512602) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2080595991) (lf 125352379449351) (lf 2080595991) (lf 2080595991)) (node (lf 105015911243935) (lf 918836586618650682) (lf 105015911243935) (lf 105015911243935)) (node (lf 761945) (lf 1022435875017654328) (lf 761945) (lf 761945)) (node (lf 3277079) (lf 1153049059096592422) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p33232 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22f43eb5167830a45960828088a2c7041c04451618fae22f43fd515f93c627840444c738bd617bc639515d901e1f2a3e7c7cf0262225c3f9515b8fca20464568810940b280c5028088a2b303f4044515783ae0b92847d08f084d15a60c380888ac315843868568a2a71ddc36e84af0f4e1c542d75151820e08ec0428524a297066c84cc3d3213144c61a48347094d444e3ba86df226144363ba87570dae1e82881c7770b8a440a852c7730e6e42925b4c10504751e5e3cb81ab16b51e5e3cb91528ce714cc33948cba0ba189c7ed48458212022241dc85310891e5e3608b690ee220ec5d29151229622fc46688cb173a1b1c88691130f2d45462df91570a662e228a4c4970b0920ee1e4883a968f20d4445c8a1111520ee3608b6922921a4c347879f0e2a455c5a3833d220e2dfc3a087a507be1aec5c9872f0ee21aac34a8785218622fc29588cd171220ec8a885b6a2af1a5434985b90b7e16bc5c45155919620ec3b687970dfe0eb28a9c6bf174545460c483aea29f148c45f514d864e0c72884c77107c244228a5c7710d561df439786bb1725452635f87b290fb230c43e514781f6036a89fc6a10e3e16d289dc44b006944de32c86eaa2670a9c1d0512b892a0222894c4a90a66170c2da50f38ef222541e09089068e0d24896480591762012843d0f300d522563bc86a7057a0afc843468d912a1a32883c7590f3d44163bc8723068e0d2489485b6a1fb1de42d8872307851f063e088c0a1771434376509788a6137243ac6c110e9253e15b83d310eb02f417347c7919a21d23c3c8c11186212a323c12102b9162e29a8537006906b63bc84030f4d06ae15b877922762e940d58b7f035a162c5c4912b095e0d1c5bb85f71496100c882458b8b1606ac5bf913b174a1de432341ad8b1606ac5bf913b174a1de40d68b890c8f17b452584030f4e1c5c87e41ad8ef206b42c581ab16fe44ec5d287790e2a1e9c20185e11495162e0d58b7f22762e943bc869d0dba2ddc2f485f71712292c0d4840321760f0a0d5c77922922e2429c81ab0d3a06b60d385b6835745245c4858b22762e943ac87790f4e1e7c2008ad3035644cc5bb41ab968e0f7c29c8779129e252c25790970b5e06b40d585b9224a44dc354913f0d561e1c5cd8ba30c2e1b443a9876b228e22fc3e3882f110a441c22b8646a293162c2ed8a4aa28f1df439791191725162e89d8ba50eb21de420187a70d3a1b745bb858b0bae2e222c5c7790352224a2c2c58b0e2a16128a1c6d30eda1d3c1fe8796a277450c89d5145896212b401a51438336179c5255141a22a44f289fc4690eb6195428384fd062e03f406c513d8eda1d2c3668796a26f099c1369137173544ee3bc85e30bbe17645bb8b89212e2dfa89cc61f0db244de234875b0ca944d6252911ea25712bc5bb84b3096a1a9c3bc894f129644ac01a8349078644ce2f185e5174a100c525513188021e82897c61f0c4609ea448c7c711221a3243bc68d117e233444847c38f8621da896c4b5225144ae05281ab225312cc01a44a78956129c01a51278cb21912892c6210c4600d2437c8a110dd448e46088c3113544868468898a23f1b04873511d8d8e446e3b68796a233187435d90e6a22f02f41725115a1f2232a889c3ed168d208e4118889916a2222888c2b106010e6e1cd868ca21f040419a510d8e9e2d1a885c0bd05d1442619e83ac87670ac419e83b2a20f2d1c4a785830b1a05ec0a38155071206a419e8b5aa20b06a41e151038e6e1e2a880c187074143fe1588329060143f60cd83c2a1f721d487cc8cd117d20964508824a1ef09e436d827ca1eb014c13c86db219943ce44b87cea1e310dc236437780860a64120826486db0db43878376a1df014c14d830b04f1065629c85b0832706540058192a1db0d041dd50eb8e2e1c8c2c150e9808205fc0444fa98e7e0dc27d3cfa71f5211f47dc4fa7890a12047d350e78ef20adc35450dd85664372000c00f000211127c7c287052a3e3a86fc05321bd4396029829d0111438e20386df0815438615986c109521aa286fc27d006611ba86ec6db063d436e02a848f011143667e290d78dce3eea86ac39f010a19e2869c4990cf1203e45e880ea19b0a6486650d1801a000412850cf830608ea866c053048209f2865c053053609fa864c00f00060004863c06b08b21f24430c8bb10c1431624c8088a18719fc3c290c1917e1f1c41d88a5075a1a24383467f8cfe1a1438383ad115222d441f50bf8dc2141a291c8cd1075147628e80810a4542f6285849f099142ee39185b6a10b42142db509f871a10a2645d09f1572322c67550b986820dd285bc7370d7e428e3b983dd214542d6112830f044518ce30e8632998b1ff445687e4991717642f185df198a322c65488518eee067484b47c58f8a2142859c7830d0a0eb2858c7770a7212bc2d750af8eee425a856c26321571874229863aa13b0ebc37c909ca153233c41ec8c31079429e19d83aca14b17443c550a38ba21e4a850c7730f621afc39b878ca13f179c675509d87621a143bf509b892a19e284cc2b7077d425e25788938a7216da1cdc8c311250e661cd80830731425639486b50efd424e2c8874721231cb41c98764a11f2124846c8cd1195422e39b8792a11316d439183c0a10f16d4842c53f0a8200d2339c5c50b5d19c633880870ce5) (ReplayFast.packedGroup 6 0xa7c33d52138a62157a908c1e71ebd483e7dd8fb309de3b228e5d1cb14b94836222884700d5482e35b87350f1548263958628a40f22144575205813a0362901c11d02a948063e088b0a3ff04848fec17902a947ee0c385a0a3f30aac33a51f78e56196c3b151f5856e0f028f9c2ab0cf147c62e89078a3df0f441e051ed8f96207c13751eb85760eea8f4c33b075d42ce35c90b2a3cf205c22251e5895e14cc2e385aea3c714cc2e184530abd47863fc87bea3bf1afc85251dd8e7618ca84bc6b9212d476e04e80daa3b31adc85251d78b86475629985aea3a71b7c88351d185661aa28e7c5c1239b1ad43be50c38d72430a8c0c6bd0e6e46028e5c5e70bc217945f58bd123262f1a8e4c0fd01bd464e36e9106a3231af48c0c5d30f1545f676481f11d7145de1548674a21704840aa50c38e7642ce2298632a14f1acc3c2509d855219e2844c6dd0f3d421607d80de89ff1a7427f48cd9ff6190483548c3886e11ba45ec037232122ee3b590c2916b1dac859409f809e027a340c777210919fe340867e91671dac84e48ad854e4352455c779211122963bc919291431dc4853489f809245da44bc0532301223e153917c911b1b0488543b387ea0eca1d8c771076118a630a86288c87185c32142538076094a12ac03b04a9094601d8250888f00f42234445807a1112224c03d089102be01b80ae815700dc05540ad806e02b2058c0370161053e024814e829b01240a64151809205420a5c049029504ce01c8132818b011c06240c9808e0322063c047018d033602380cc8197011c0654271809609c2139c04b04e509be025826e826f00e409b42578076095a13ac04b04e904d601c8134826300e4098445b809a116a22ec04d08b91166026845888bf013422f46458c2e1912436c8c310d921fe461887e8fa323343e84885919a2212417c8cd105d1eee44b87ba90b7225c42d481d912e2072409c89710251f6e44b87da90cf225c44647e7912e1f9a432c89710cd1ee645687b890b322b442c481b915a206a3fec8ad0ff91fc645687f090a722b4432482d90a620b2346c8a10d192206450889e90f722d4459482b916a20aa42fc8b51101211e423885e90d7211c435485790f6223a413c87b104d207e43d881e902b21ec40a47b7917a1eda40bc8bd10ad201e45e88068f6b22ec3da47d39176205a383c8ab0e0d1f46452870680d71f4c03547cb8fa201aa3e4c7cb00d51efe3e4806a802f1efc00b47bb8f76005a3dec7bd002d1ee63dc80168f6f1edc00b51278d8a185c89343ad8ee20eb21d7c771075d1df63b5877c8f0b1dac3c247838ed61e0a84ac76b212916b63b785ac8c571854315462d8c2a18b28b7c05122dd451e0279146929f1b044a750998ef242628a5c7792295441e3ba9106a1eb0a6487a50f780a643da845c773211543c602a90f08c8f014432348938eee224a0cac777032943b63bc90eca1a70aac869427980a609e213dc05304f509f6029827c8503014c140446f80aa11ba236c05508d911ae02a846a88e3015423847a38eea1e8a3d0c7750f411e963ba87a48f3f1dd43cf47a78eea1e9a13fc05304fd16ce3bb85b28b631ddc2d843c38ef20f0a2dbc7770b6d16be3bb85ae8b6b1ddc2da46738eee19ca3c7c7730f1d092631182488883188422040dd809e037232ac61f0ca9055e028815682b301440ac415d80a205720adc05102b5037e02780de81b3013c06c40db809e036a0aac05102a918d630e86348c73187431c46538c3e194a328c61f0ca1193e30f864e8c9b187c32642658086099222ac04508a90eee3bc83ba877b1de41de43bf8ef20efa1e0c779078118de30e86368c77187431d47938ee61e4a3c8c7730f211e363b9878c8f171dcc3c551b5809e46d28d8c76b236144a63bb91289183010c460513f8eee44fa897c053225d471e33c9014a38b16443b047b58f6a005a8e1c4251f89027e06c809f01421aa2097c06b025e1fbc3e551c19ffe1b9c7fc51bf8cba0e4481b51bda02a40443af9004887f11bc310843f0e4914f6392812b237514ee29d853d006946ee35186a1014e44928dccfa12032109480351b7806200a425b51b581fa13dc05080daa367179c2ec8aaca3631dbc3b68cd2a35f01542c251ad8bc6176464051ab8c06412a8d4c4b101aa029a8d3c4a50a052306038802504c921f630b86d10ea6469a309c61310fa23028d3c26d0c8943e63b590f8a34b1cbc359877f8ed61dfa8d1cfd11e420d4c80c51a1900a063a8cfc3ed2281467615891088f031dac3c050a78562429a8aac2c30d5143e63bf90f922a921c64508870a33723243e28426a2831dac8a0877ea333073c272519786720e341c05195850a377a8bcd17900d5464e184830f0785464603591790161463e2918848a31b14cc2e38566a3170f4c17448839142220a71cce511c72130469147e1808e22ec3f080c6a3131dd43bc830f08191f3645687cd00d54576035915d04a1461e44088b51189461620d8e2aa30705e40445181861609ea8bfc57b04511fe645d87f8a2fb060c8b248a79186229c38347cf8f9e01aa3f7c8bd0fdd45ee03580ab22f31f5c3e55177821e05328bac5d50bae176463c5173a2e232942ee8c82a2e3177c2f18c70a2df05ec0aa516d870645ae4688833916a20ca454c8b511521c1a414c8c3105145a645d87e08faf)) (q (ReplayFast.packedGroup 6 0x45a406285e525c92c2e24c848b092e3f142c18fc10b0a14e495e8f9b0ebe2c842eb8b0aa38f021c03f8524924700cc2128423046608c48c9851d065a0cac19491d31246149424584970b0a4af473fc6072061248e91481031246471c04680951d3a39fc30181c31d59248e08180fd010212e4736860301623bdc3ec84cf10b23bbc33c8ef9090222f40048923088f196422351c78206020425c8047018a1f943f187d70162180c75684cf1d4600f43e684810cf23aba019c7590f46474c8c9856b24524c9428e932109724c8c80884970a4a01fc070810701fa040c7ca8ed71d2208c4119808d015a1f643ea87fd22d2031c06284f3201a11b42bd80331ea209ec8e38150a64b1d643d191d3232615ac9149325265a4ccc070805f0a2e0cd47dd8083047607941098219042e3e0c7798f65012a038c9718ea90b4a073483c53338ad6464c8e987590f4648a4992932d266a0f7c88386c32666144c3588fbb0dda041445183350f8a020c14182a1053610b4215823b1fb63fe41a781e50426086411e82511f063bcc40680950fc14cd628785e51f76175c082833501060a9c11d902d0426086410b8f831de63d9404a816525c54cce8e9932d2452464c99291070d3a1a7c3479333266e489c99a53379f7618047e15335a32648a461f91d315f6041419a829b177209b47fe86011ff14cce9998105039e073419a82a105d14cce7dd86050a2a3f04999833505060a9c15482a105363e6c7e28f8b1f2208f4025933502d63c2c0ea81d305d14cd601d87c9117a203c7448253017a196461f5333820203ec7448ec9016202343ea9169018e079410182091ede3d2c998c12122dd4cbe12982510cb20e34139532da452464c8e99325220e1a7c347900f1f2a180480981cd20264cae0e782e6a64b4c94993c609201d4c9611a823304624c9c19a808705060a9c15482a105361824816907b1fb63fe4210803b0096411c16993251d520374016808b08da02ac83487d9265311ec3e65327820203ec992c56b0c12180c3038ea91de641e483a808d01561f643ea87fd22d2031c2eb84f320d215ec7b2889f25c63cbc0de8f82a38f0ca428e84b926423f9c02582692646404424b852500fe038408380fd02063e5476b8e910466180c0468037015a404c3ec84cf0f9a402c24091c6a647163c3038f9522a2041c10b852509161612990c1090a4a4c7e0438334a63b427c3c3931b8d5e1cc41e6877e8e7305249578f6889b31ce43c944cd899a1364354531985564a2298bc16d021e15cc0a745458a8a155439253158d821392093c1270e494c4e0878130a623090c132530f8af61682986c6310cf51f76033806300d2094440a87f50fba4c2e099800b01554bfe0338063001a004497f5309a5de0942983c57b02b14c163f993038fb602c2980c7d901554bfe055929d02614bf611e8252a5f7044409852f98fae206297bc89f25eb1fec979c7ef02614bc63e9880ca5df20543fa52ed811a4b82975c7d70fc54ba609992a902994b9e1a28034a5cb023406452e1818e4b843f152e3822e06440a687fd10114b863eb80aca5bf023c05592dd832220143ea52db813203dc06d52d9a23642a685483aca5af12bc2db52d585420992969c339071a0d5a968c105219d4b3e0f781632586045c966c7e50ffa0532895c04522554b2e43d8762a5931cfc2c58564a58f1f4445752c5867a22ea961c095018d4b060bf8374a57f01fc03e83a0a57b05e41cf52bb85620c0a95cc085073d230e24488c28e971d2c89e91f7256f21ec46852b5847a0942959c5cf0ac54ac6193831ea55f05dc0ad52ad81f23b7a955c13325531fbc3fd52a790560d62952c6471e9543b615d90eca5470a4484352a18e521e0294fc0ab253b1f6c3f9529b86760f1c1d7529980fa0cd294bc6b50f054a560908156a5270ce41c15291856e0f4c1dd528f9816142c5fe528d8e7e1c92945c6d90eb611a43265289893619ea943c3cb11411e3639c878ca50b1d14454528385660b9a940c2b3064149fe07580b0a4fb1b7c20087a6a4f7098c1ba50ed87a243b25bacb670a162dd21dec3d1077949e60a28fa8a13f0f3484f527787221d9293ac75b0e4949ce3a9874919cd49c6131836ca4c30cf4930526f84c618d2936c75304da21f45a3cb4707010ef61a083bca4d71cfc0a28564a15b1cec85652698e621e02933c7d1117d49963e687e4a4c71ca48e7526186722d6292fc6a705cd492e19e83ae905b05ec0ad4707905a1c1a8e5c29d04fd297652e91cb0bb62f6c2e5924aa4bb0f6c92dc6bf21154966040823aa4af1cfc0a28562a4ab1cec22a52538a62158a928c183073d493e03e8526a49b0d041b851f587a647d216dc2db0d51492e2f085e517a242c45e352498fde1f22923c263248b1aec31d5243834e43ca920c4a9244d48fe85b8be8a47b21ec41f523b856e0eea91cc4a90b9216d291bc3410e4948d63bd87b2a40705049015233919e1f043be52318d661cbc3be51cb8f66472a917c2a50c7548b615b90eca4570afc2c551d78952475a914c7570dae1e7a913c6c1017a138a912d0250ae63d52911c58f0ec1445688a877ea4431b6c32651e38b8614cc8f190b308a6126c2d081810acd487e2e0850b0b8e41e289dc145068644ec2b3521d8efe486e8a783aea43307bc77b52178dae1d5c32a864d242b) (ReplayFast.packedGroup 6 0x2bc01989191246132c7448b211d913e160419298987f052c008826e9643023497081e5040608249528f6e8997248c01982310c12181c30184cb08422c847c292ed1d5230fc7554f859de63bd461fc49723f52c8676e92ed1d2d132e3ba8b2125da35147798ef51dee132c7714b218eea34847548eab1d5a3a74265c109092e149c29284cb09aa1b748aa4923815e1dd407d8b01066a0a9c4918e971d12348421086091d3a3aa416a82c326422c4e27b86dd0d51248e07d8b01066a0a9c14d82a105520a0c05780b10fb2248c7e28f8b1f223e6c56dc811103608f4997492381f62c0419a8087006648a411986090c0e248c56d4b018dbe0c3c3d24adba13a1494238907520f641a42d0804d08f6061c81682971179248e01b80fb24521b743d2830f21960cd4043808305060aa415080b10b423f743ec8ffb210208f4408804b04a6198c3e64919815e00cc7488f95046208cc30486070c06403c8089013092e4bb476b80fd0a4a149c27c84cf0b424034805855302f610cc23a8f131ea21114087919902611e462eb92e2887b0a9c19a40af815e00cc9148b211626248c21e86df145e1e7c3848717039e07240db87910476433c042808302ee0dc433c891915b6144c3028f851ed24124798903103fe0d445204adba0ea3e0c8168f650ebe15c40ff8aa08f23020403f81050cf249448e8443d962602bc0199229087a020403f80e1020a03fc07c86790f222464194832b0dce41d47548ef3006e02343f0925120591f8602384870ebe05cc58b87bf0bc217743f0443d96262c840578033245246fc21e922515b62c0419a909d054e0a6c48c92410a1e144c30288cd187d490683a9069205a3fe491cc56f0ebe19046555225924608ec86781cf010619e419a91d192321e443739047083e40b221ed22908e211bc36e802d087a1e94281821901b146fe0578b13124600cc9148085010e08ec19a81c91602422456d87090e2a230c2b24b01815e2c4c3c88329124600cc2e38b00962702bc01981852292020404384730926123411d8a2f066a2c4c1948adb160246f629985c722cb06742d84adb8dba2b6c2824b139626403c806900b039a06dc28b851308663a447b98445011e21643ec80ac964302bc0198b209247248c302860120fd447e2e4924098eb1c2438a856296431b042e780bd244e139c42a86a7008a114c228879f22921c2438a92b324ae05f40e3888d05ce0a8446091649627403c300901295b708643d24a2f8dbe10143d24923a0ea17fc83c4919a0f6181484048558d1e1a742714791a022181480740af806648a408387910dba42243d287090e2a1c4c0578405047602140c2817d2566149a28cc6c123a110c60ff85a525bd02be083843106520cac196851910aa126433c85272292020c0574855820e21542939149094a02bc041818302ee09fc3fb90311ed23fec2f085d506fa2b7451782130b6d02be25c84e90476079410982191f0a3bd404a92c3017a1f8c75587d7015d21560838085010e122c24b823b073e41ac10b87f70aea3da228cc1070b1e14642938085010e1264245849104760e7c10b87f7244a1644571838d24d62b4a28cc1070a32129442a86790ce2020c15286b9047618ec10c88c30a0d215628c84b9020e2154041823b04264b5c4918b13162e24642cb85990cba02f445e8eae924716442ea8b2090ab163c08392510fee16444948927011205f42b284cf0ac51fde56d8b13237e2c5a218c1070fee10c429347f7810a021c24c848b092e0e7c13f8335202a403480891bd1fce19042b78caa886313a408384b90a3212948a48923066a432c84e911f0d8202f414182a7080e07941098219042e141c461846f09ca10c40e487f71ff642047b48ef51d5640c482f804b0902038c0b288bc8fef1fdc777902320c63a8c02380e302e6121c45e47f788fe111442a8859108e45a43ec87f718ea3acc7818e7701c64b0a63ac16d0262002c08780af1cf5248e8a484b9202217fc80984cf2016248c23f844518ea466642387f6a29306142d04c758bfe404c0e481b71e263dcc581c16d25f52bfe80981c91e25248e218843308de40323c8c1070a3a149424889230f4a1b7c3c84923820e149424b848b093245448e3851d006648a4202821304324c8413f8aff0652248c3cf871524722c0658085d50bba2c0a580cb110bae2c0257fd015201a404476b8fe70c8215bc2798c7492471474083852509221e46990869d0d3e1a3c05e919905cd00ce8c987590f46248c0199151020e085c292848b229100ce4918033065a0ca419391070d3a1a7c34791d323264cac99985e50bae1e441738ea9036a071c7c18f2f02224b7a3c8c1cb017a07340d990790f2216cc59185c115fd4cce99982e7017a073457d90790f221704586533387ba073c5869079244e170457d532b924600cc1948327220e1a7434f868f23a6464c287851315f602f49959226a65b148c8abc8490851248e0198327220e1a7c34791d32326248c996933308462c2c15186090c06411c8ab9078a6670ca41938fbb21b2143c28982a5222e2bea996c923006648a49968fbb21b218147e0849b0cf14cb64918033161618243039075264b061c1cf5323873e2c2e21286092059248e019832d06521d648e991930a3a12e48e389231616149407e81031d923a2404680ad0faa))) (q (q (ReplayFast.packedGroup 6 0x1d8422b858f0b054d76234928b26aa163432a916f053e00bc13c535b82f2056a9acc885117d4d5e46388810dd144162db84b522094d56234875b0b054d4e3e0877ea6a31aec173534f8cc21d82845c5cd21154b9e15a82b925cd42ae39d90aaa69b06a496b534b87da446a952d2a50ec1481e3b092070c854d2688d868707594d1e3b1934590f622729a1c75b0c994d0633086eaa56f4adc88d4707a5a60ce4383533f86721f4299ec443098d4cee8c78426a673144c3745337848209e299ac2ab073d48ae3918adb24560f02856c6c1215948be91788d286d7114c35c863b06d6159a999c2630d760b8a997c87f11354cae96588d0a647198431592a50ec542ce2e78453216615842b3849b25c314c42d052b98cc218a2952c87f11614a660c2926f820e08ea920c34502760dc291cc5330b8e495a917c8810dd5489639883cb0efd47ee0d39128a3331904841512188a6159a863c6bb24dd417e89086e89ff7147429380fd0a0d3f760fd92ec9cff0bfc1374b2186a60942589c12502461c9228cc4a50dc21462585c4590fd721ac3f54b018a0a1efa571c10f0265139e347869d09c1137e273869509bd2b6e1a382bd0781248e23a84330262466422249198c8209c2413c6bb0c6920860bc87f7853a0e723f0c64104e2117c43588208a0b1fe43e9814b04de079417680d889ff03ac01b8049021e1f3a265c6970d4e138a032c8170fde01a40328131026e004c127844888e31cf431d436590d6200a197c4ff0a090c1e3e582ad904e0cba119c3f107c60fa45db40af888a211c3ef4033815e00cc9148307099608cc1568fbb21b218147e08fdd0cf10ab601980af046636bc26592290eea0ab436f8a2f08e23f041b2807f00fa03f456d867902b63b245908fc488e336bc2d0807d06cb149429384a50a310ab60198307065208cc26580af24521dd423886dd21121e943848715055a1684041818702f609fc33c8f9b1e963e447e2837d15c6197456f42ad865211c4195832d0fc2149c25284b909d236bc7e085ff1f86135c26a84cf1d121aa47d5803708fe0ab413f87f71f22057c02590e70f7e1f2420391690fae079406580ad1d92023c10f8f6e855b0ab49178670855b0c9c15a8281055a3e6c1cc82a305d60d942b242ad864e0e2c20f82ad058e3e823fbcfc10cf20e7c7e289230ebe24a449380888fc301fc03e80fd02062b6c33c85a11d923a247e28fc1011a00dc3f0447188e214948e3807d0cf216841cf89190fed08ce01980af060e132c30486071616180c2128233065a0cac914877515b614942938b010dba422425287130a312c2e58591fb20e92c0656d85271626020c2d08923239647cc5804b1384fe19e458085a1030e173c81a4b01897242047fd907f0096135c2678eab20be120445e4adb80fe01f42d0839f1245132e18380af010a021c26593231f764364302849b1f81132e2398087010a0c1c196832b015e125c245849109960e7c49184251f823ecc7d5891902e60134219803d218d248e73f8f9a92333f042b78fb2919b021c95c44cb8932021c0428307065200cc91484e90bba17942eb851d09960e7c3fb44cb8eea1b7c517879f15321c4c8704307815e00cc91483070bba143c2f284cb010a021c48c8a2f14ae2a841cf8a9d072219748168499206d132e18384e9006648a423884cb0a4a042407e900d09e63b5a265c3070a1e13a405780331f76403c83482350c0e180c2798ef301f62c0406e83351626022c14182a905420a6c1538ea9015641ec7ed8ff9205a2b6c3ec4307815e00cc18384b90a26233448c84cb1f76403c30390751f0a1682265c4cd099524660408087066a3e548078607092e4042466c3070a2602bc0198a2f12320214043839f02b6248c24b84990916233480891d18c0e3e52466c6df0f4a28bc9148b01061623343038ec91f8a3e6c590cf4b0ebe08242b88aa0919b3f048408f6920d608c44668b2092473eec1188607244a41d248cc2ed060e144c25c80af0066132c58084cd1f763bcc1188233046a181c30180cb20ea41e43f285a10aa61fc40bd8f2f0262043c7b244cd8212149a265cf95201e181c293901100fa1682183c0af00661dd4265891904621824303860316261b7c3cf87a50e26133491c85a100fa061c8e8807d060e0b4c491902d0842411a91cd01120ea04041838922899b1b7c3cf87130f4a28bc9148775244a404483a830b060e133424c848b14fe23348405225945e02140ad86df092e123480790691eca2c042ba850515112c4e58992250102021c24b8335201d48962d0808300fa0cd48e8d013201e46fe26b85269627404483a8e571625294e081852492333e5408089191f7618147e08a53066a432e0438fdd81061682529cdaf24521dd436f8a2f16021e94764830b060e3e447ee85a1030e05ec7cd8f4b05ae08241be86a914a6129452a4fdd810a126c246815b1f8a3ecc7a5864104122c862ba8a9c923304046d792290eea24647648b130dbe28bc3d2830b060e3e442668527010a1264245849702b63f147d98fc11e9619042b7820915392c4e0808775066a4c8416280870dba248e266852692331dd4580932105ae0b1458944cb815e00cc91484cb01c208d428b8f951d123eec0718ec916020cd4990808701060aa414d82a709f216847e28f911f363ecc91c8fc08997) (ReplayFast.packedGroup 6 0x4f5aa15c47708b150a61558088a84f171c2d95425830a03e411d5423830a08ea9d7c16125ea4ebaa10c6950a0d4a561079294a83f0614a02541d811a038c063541b830a041ca0cc1e50475505e0bd85a0a82b12342355413897e1112a08c433281f15d422c540d823a08840ab540b854a436a483c5330b6124164838905011150262ba93c4a80f0aac1d05405892e1682994c04d2651500e121834a86d30da41ae8724a6171f5c9855401898a02b29ffc43908a94ff6026843324194fee1598f8480d301a497f82531022204c3ec87f30156002c09853f983e64dfa9fbc437118611ac36c864ea7eb05a497d53f385fe03129f8c4ef018d4fbe0fd82f701894fb60fd92c28f9f00e43e753eb807205b424187cea7d310cc320845aa7cf087c90253e5898202b29f1c17b25294f86298858ca7bf00fc07f808889ef13dc9eec4fb0d514f6e24b8526a7b311d42198459088a205c43153d78dba1e9a9eac3c707c622829e9c40504f14f46394877ea11f1d3c1f6838d211e446a184c30906261aa29e7c11112454f362b9814ca79704441a98132a61b125498653c9847a205412852a38076059c0248487254549660c2925922914f1e142823d04a94f160b0810f03fe4bda862c109218937d604a80c49bcb4f146f284251be94f1621084231bc54f0e3038e54a783027489253bf81ca4b3a9ddc6a3277536de027806d064a0cd26a8c051024244940cc81549a97352c6db8df506aa35429dec0e51a794eee174938705cd4ee63738da6a1471afc38590a2a76f130407780b0a76b07040e68d82a7670d440b58132a76305849d7c10f0295319e32c8c66971f187430f8b8f172619745c853a3825644929cfd39f1c6a11f47245195a74646546e453ad86aa4ad29d5c0f7013203629d4c043007e0ba29d3c0eb274b023c05553878c3a188c96a4d5381ea039c69e4b9ba70e2e6a6a5d3a51aa60d3c6a553a586a20d4c6dc52c187324b041cf53a385220a2c6d953a1807a00ec6de539f890a1204717539d847a45729cbd3970f914e6e07580f31a314e663e687c90fb24c2e3f7930aa72f1fbc09b5395807200f46ab539381f60c3c19a436786ce25b29c8c09901b945ae373916aa71f18243038e44a71b1ffc0a6538b810a021c1d053898b4a35ea9c3c65917394e1623b87c892db1874311896ca70713e4236537f82c605329bec04d009235d2983c7130e3e161a729d3070c22183c72953079c8e183472251bf8c3a188c1528264a2d70bdc18350ef899e124422a48218082208286fc4910206134c29350c78c3a187c03980710ce935166d58e03084a37ba512c103237d27fe081851e92db0a8c13244ff82d20a2c27f494d8e66189c1ab48739b3a365c1a98d4890cf36bc70684251be1208608f809b2249192e30e861f010a020c33a4649821214922cdc3dd0b031cd43c941a1834a068401a457f8d8e1d0c88d455d8e7a431a2a6c5df1825016e024805b1d71017634786970641016e6a28d4700963b4c0268ef10afe192c2ae8b1300b6262477a405b8a9a18942c0804b1da6208476e8d451a8e0134778857f0c96157458986491df218f402e805b0ebe19b443388730b364e140ac454d8b02012c76988211dba35146a3804d1de215fc325855d1626192477c83771d9a27fc77a896d0ebe25341a9834f1d663b8c2a683d30e4a282e122834a93ff012c7698d451a8e0134778857f0c96157458989888abb0134778804b1da615fc3248ef90c9616046a38d450e1e1cec41083771dba3b342ae8ef50a8a1564777937f1d6526f635d863292db3be47778ecd0c7227fa2bfc04b1da601347788d471a8a25b413e802f048a26f42bf90df02b126f60268ef100963b4c4b6827d005e262477a90cd1d9a160439d88211dba157477c848f0ced157639d89ff0ebe3bbc4a6855d06a63aca4c4c17b260d25b60268ef1010e020c4b68ef50af611bc018815892db012c769829d1dba0a7c77c85810ebe25341c6896c8b03012c769804d1de2051c6a38d450e7e4df42bd857f1dea0cdc12283410b0209f4140829f053a474c77c8edd0ebe25b44c48a2514161d3c1fb838922d644f22c0c04d1de24df40258ed30af63bd4324846924523be42c0829d1dba1d7c4de85e3144916060268ef100963b4c3248ef926fa48a49c18d451a8e1cfc2bf857b1dea43bc1cf8ec91dba16043af8ee912da0fb451253839a8a351c0268ef10e7e4df42bf817721de3b229bed38527061cfc0258ed3009a3bc46a38d4526f94e160bb817b1d92181c77a459b809a3bc402c805d0ad615ec2cd8ef4a70705140268ef1091a1224042873f0aca4e06298853702b127fe3af862713fd4dfe1a9862712894df60ac80311626192c237458182ee085c0ad8155024615fe2bf85810e4943be0258ed326fa091487792bd1db943be212841b1dae43bc774537d85360a749bdced7084a3b7286fc0850106437a9bcc29d04f93f8e17f8fe2a6ef0a6c154865287770d1c15e83baa6eb18ec152863295f7144c2878afa889b1ae4226863aa6e71b0417452b98e564ae29b8c101021213829b7c0ff09c54db60d385c921e54dae07c9204a6d30144027822aa20b06a434081a9057e0f0a340c72322090afe35382bd057e1a029b3c74f22354d962b284db0ac54d8e3f3880aa51b14c494653618efa48043b0535f8c86)) (q (ReplayFast.packedGroup 6 0x52aa87c11102655436613855d16ad542e32e87450ec518de35c8636aa13121493255078d921baa3a8c6170ea154160c4822d03b9540e1f182b1076154061eb80bd099621d2925c3e1249553fe30b86cf0d191a2e2d6868b07613e7e20f84251f3d53f635686610dd153ee99786e8a29b0abc88447518ea222a2411c267229a109a322c30110461912a64c343299153e636b87570c9d532615a94c8a9ef1a5435382e8a65b4cb492554f5808600fc1705341894a138a93dc6ad2681049e09381ae8e7b1cf493d41b983720ba2a79c439096d3d1e560832914753b1676282091e8d53c61339196a45b0f3c91650bb8d9242ea03ec07f00fa0e7aa6ec65d0dd52fb6a6e8ba3071a2fb2a6ec39129b90afe15f8681078133b63308ceca9df0f0c34f86a70f4e53b638a85b6a9d72af4530826d14754c8e3569322a9d30a9c1cf54e78f8a22e2a72c4950cf54cf636586ea8c674cf431954e38cae092c31a4befa9c62e941c68bee88cf015423380349c0b1a742db4885910a2262700ce051c021f4266cc65d19b1538e1c9839116955386028804f045143f687e86a70b654dd69ba86790c65537ea6f83e907d628eaa6fca6107de2b92a6ec3931691536e1cf8372a9b30afc34083c2a6cf0fb49b354d785760ffc1e154d58e56533491e924a82af05e40ab522f865248ba067c0cf065d534e08e8156a9a31cbca689345299953463309460a99f1d3c846852322361a1c88446ffa34a22fc291908d0e5e1acc90e83b10dfe1a1c88d54cd8cc2174a896c723068a44b42db54618d9651822a0c53f034216c42d98541096a00d229fc53f096616baa65c4a9017a4c522e9c7490ba5532612d8248a98f066ca62c34123e9530e9178743083e1984995d32b0afd5306155867aa45f1b1c356857f0cc248baa5fc3c9056246948a79108968f09b45a394bd8cb621f2a5dc3c90efe22fc29183e70e9e44243439114889b22fc343844ca26f0ca489b53738da21964a3047338e661984a5b52d58d824dcc96a82e6a68f4d1c3755115a22a446a943d225229e4a1aa5cc65910f952de1c787490ec51ce60f28738a95f1a94a5752338d5e48caa55c6af29554f2614793c8a7fb11d49fe4db780e236da3f0c47b0fc142ce39d90b2887f015421f533b878e4cea09dc3d70275521e2439486a8ff038ca3f54618d5e51829f7c09527dd15362ec854c9fbb038c7ee436b8e7a0daa8f1c73b23c54d9e3639366a93b05eca4e549982ce5262a40c16b2901458e0289162a79705ac9e5544181d251029f8c0e927e14fa624093e8a7ef12249fb53cd82ce4f329d6c285275952d60b48130a5db038c976491985162462590c28f164147de3a291f68b371ae42cd54a182f65282a44c2a529114b2609f92c8a81b05d4a06530d854a4c32a59c4af0b5d52c63ac927ca56b0a1495a52b98d5a4ae29ddc69127754b9607192e4913f058444f48978536225a1d9c7710765525e07b9496a66f0a6499b405b808e016a9c8c0f72721491e39e9246a1171af484550f5848243d2878c48921e152be09380a5035d52b61e383292675466e1e6832923364c6a919d23326cd51c61a29470a263129c898819f078152ae88a93668ba70e443b1459b8ba6166a99dc3e326764f52a54c83b11921e023c6c239046e0222226c523075904ee39e8263111a113415c82b5006a0d1409d837487b30f643c654a78cfa1a1496c54a597d230d41fa8b368ad30a9c2b446518db61942a51c2a90cf552862be8158a93f229c4188380a93b15dc0ac549b8e7618e2a4cc573022e053aa4bc09925b61b8406c54958eb6194aa49c04902ce1f3297ec28b0c4e4bf2a48c08701021b8419a548f801e0322a46c4f10412032aa45c6e10a0152263188264a90f0a5ca42c1730f99216601e88590f9a0024222520581f64812a41c69f0d4e141a97fd2ff0fb952061a98136a8ff1314976547d85ee37d290bd2170ce151ee0f48df480d3019c0318068a8f3009c22a54778fe24bea862c2a9218951d605280a30d5151ce0838526a8e30d0c01a546f8d6a12842df84c6a2c705dc8b152378ef248daa36c6df080a1e82a35c3cd0726469490091f6a8d30d0c1a29144a1cf47d487381a3033e4492a33c0fb013d519624f84c6a8c7448c376546186521baaa2fc6210c3e1c7c389858318f3122c23645f78bee2a9454b85e9155d17de2fb8c790be232922fbc5f70bda320a191d1690ff2031c005814a86370c8c34f831a86071b2c18145818d6e1602a2ec8c7110618b28edc0f923b5516e29c85aea8b31abc91254578572029aa2ac191100a1fb29d7c10f275d503e23e843309da503a989c1612625514e3eb942ea8a31c242b2544f810601fc11d544da5e61162a25c81304a14bce97988628253036c06c84e905da1f82093c129024d51262619447811a511a855c6b92155511e07180ac85930b2435452cf847a09ba3c8c09501ca058c0f38791259d5116011801b0302125c0445443891a0222a20c09527e150fe3e493dd8fae4e9a8bcd2db236a4f72175c08f01de45e49f240af898202bc9f242e185c21a5c175530f82f64c3a964c0290046006c01792c8a87b0d9422e53df830a4f7aa03c187280d50ee247846ea873126c2d05437937a0992a1ac34d026550ce08781610ad64bda9f2c0ef27c950c61078154a85f023c056542d8eb2) (q (ReplayFast.packedGroup 6 0x573606b90bea8cb142ca32534f8d2a1e4a9a2c6ad0cc24d3c9a295c6ab93453c8ce55c78d92143c37454bd8d8a1ba29acd23126b252f2ae2c7750eb21c942c690eba1d6570e0bd95b796260552ad3cabd0cba2b024acc749009601244ac838f070956763be91cd0d5e31a2a7ec7ad1592102cae152e9821e4ba2a25d24719854cce15883aca1771ac485d52b18d92143ca7e521b8792486c3c050a18eb65672134c26925621e5485052718b9655da714c2672b49241e205831c84d309a41fb857f1c52241c2e39164a47320ccab149079c520fdc134857f120e45962ec8cca920f4794483819d2b8909a613492b122ca1e542e8878ea2cb1cdc1344e2b878e0d5a134c2691c530f24ad34cc7828a49c23b3c2b504f10da621b845484d71cec4de42698bb2234443d83f70f2a1d241d187ad22ca1024adc826904d6328c1c885910ecd09ae1fb87950f5a0e8c20495b90b8e14cc0a2873f2472159c24985a1030e56da134c3f70f2a1eb41d19165081256e41a68e2b1c5223444198749067a571c591839107060e0480e826904da09ac2988145198e3c9c3ad931306d21fcca258fd4a2cb1e543d688d110f64ac43a4933322ca328c1c885912b921d9e3b287670e56195c2ae8cc0ab9718347cd51658a66171c1fb8795074645942e387ad081656e482a923924b2180c7d2533391a221ec999872b2b8e533466553338f2a1eb446a87c511a221ec469888125620fdc3a495c719820e44ae493330aba0c9c32b842d19961d9c30886c70ddd57261cc8b8b078e4062ae3c5c72b5e42c4ae2c5e30bce2a52ae1c231203a3e9403e90ceab83143c37655bf8a261ac437650e18eee187c36d90e0a997114ca6552238e76430c22986572446157a228c5c7120d0e2602580490711050e39f855f0ac611440a1551d8d6a5472adec4550acd56ee34e84e48c671ac425085130c661ba2a5bc72d296d56d695c934f0886163c2af534f8e564d3aad9c87b2ac530f62878513187956c62898b608d7f124c2b34143828602221ecc6bf07b14ac61fb83c507ba569cad98391299e2124a9d92b107ae2932958d5b12b6a176495855a58dc25692adcc3992b6f0e4480e55b1ab6a12bcad855b5ab660f741e295a707ae178c5bc55b3878a0fdc19e87492ac621ec419882b25b20e3c39694b706b20d5c1c183810516567c3fa9312ab3f08f4acf55b18a6655caad7c5c72aed56b624387cca5630f141fb833d0e92558c41995a725b20f745918391299e1b8406b82b30702212413392b1084d56ae1c88382ab53161c3ad90f0aa6754cc98955a78e921ca4a5d55a581ae0c7aad1c5c5120d568629994b2ab3f207c40a827123ee094aacec4690b1952ee19e83f72975566e3ad86db0c9d186e16082d10d510cfe30d833f0fa14d4615b9350ab3305d40ac52a588864a92949c38f2525565ea539114ab2b0ac4aca52758c3e49d29a1c6db268553b625794ed211156561d6914f0f0952ae36394aaab231a3cac855938d5e1df2ac8c85509ca124429252678c2a499c918558f808a00fc27252a7a54e231293ac53924e95636136883f10660e02ac5cb1302b948ce3639232ab0f0674ac3558985622242999c2b326654a9633092a52571561e3ad846926aa4cc42c65585833a224a321c65d0c85546e30f86711cc54b661fd86d305624b6226cc3db09b1224636a849f1121128e251951aab071a7c1735349a11a148c9a441a5834a12d42db55818952516aa54c3cb295155fe0d391f4a8fb039ca3e557d84861c92abbc19d0329438e8719107033a55daabdc4211f5555e6824904d0ebe4062abbc69d112555d63ac8724a1c7557c871910686c30d84392552184765482ab9c5af038616daab8c7b30f4555be0d390aea25b44b4449556d8dbe55ae3ac87a6a9a705d4a69556787e2559a3c7c7b10f1d08a60da8228aad30f2482554bba94e52eaab3c6d32235559636386af2229558e41f88d1269152a6a5488a0aac33f0c81a84252025557e3ac87a2a63f020498f555d8eea1b7c8704895834e2252aadcee304123d62a77c403035253baaacc7590359555e0ce9128aaab0d041e891eaaaa70acc43a50e787ae0d0415b90e7111a096c8985551a40249daaa7c39107c249dc45c87c50851544608781612a21539e20293d6a47b492c91e9276885f539c217554d831204b411681daa67f4cfc93b554ba9ee139299fd33f115d47ae20091eaa67f1d2499f52c78ee20cf43a492c724ed552636b864ca67b0ca499e55478eb254daaa1c3292a85551643d9276a95b0e4ca5655438d961bb231dc045008618eaaa0c403077954fe11681d8aa7b1d642c1553b84620fac21455398806452a319c6570c6554de36f84050f4d49de3a49276aa6b02e40f152858c2e4a12a99c7bb0fe54b161e483e1258954c60cd840eaa5f05e489943bd83360ef2a96c3c90ed60f8419e87550cfe43043bf46898a461a22896d12d2a571a84392512d868644b2a94d4710e491a2634487030759549e25785b2aa4b4b4c213952384960c9c1725521807e01040ed4b2597c20fa459251ef868247baa8fc2bb077f0ffc1df551d893e1a32a8dc6d50d195426961816f2a11546602980550ca9545e35382e4903b09bc40e87fea5770ca43659503257607a421554dd8d8a5372962c7492589545625084c8aa27230c27e5511a556) (ReplayFast.packedGroup 6 0x144c3768c2d113a228c3a4839110be21ec3e28427078a14c439b85d10b0256d4613484d8d6230b4a6883290e921ca41c893472336195ca8644c7871a466a1b5d54718560f7c01984c717f61ecc6158af106522ec4616836b0722212c35ed58d084d0dae1c887490d7a21fc2988737211617341e28427109a21ecada8c2706d61f2c5ab44c79856551c578832917620f7c5d086b10a261bb444d88a310da1f043e288b91126065424e85b9098e110c61f85c5185d22e661585130d62307425085bb1172131c0548443187e30bc6168391085a109c11683c50ba2077a61fd2312636309c9238b56974330ac36386cb1862551c5784a2b8bb23072513c285273925663fe881b187d225604680c4905f124c022804f01f615a2414c3d3077d1f2e396882b10f64b4ca7194b68f57107480e412f82da0444097470f8b7a40d2383c70f0b9622521dfc2bb03360efa334c6c1056e0f4c44680bd08a6097489884e48c671cfc1ba4595a52254c48fa443d87a2051439f924c87132204420438387ae051492392230e7a113c9734097887a1ca43bd83a3012e102419e874907c20e441e4824d247a20c442588b107120e0c1c08429084e174c0b180f1050e121c2c986330b2a0e62319c7ad203916561e483e107ae051478d4593821e1f3a21ec269012e0e8c20483e1072242dc59d87ab19ee4074194807d087a4022297c657296d09361e491d8827742dc5d3411b8b22551204bc13b012e09343bd83a30f5609a41c883c90732382c394833d0ee21d241f0923d203a102c0f2852f0d5e1dfc90e88c5119220cc43d88a90f8a25641c185d3023610a4213856d02ce19a4335937f065a276c8f0452f84d21644659424d812e1dec3d5813b079248f41c883e10e5209a419e87710e920acc1eb8e19049a14bc357877f118a20cc43d88a907061d8c2b686570aba329a297ccdf14362874911424d879248f41c883e10e5209a419e87710e924694462883310f622a41c194cd0ada32ca04bc26917420e441cc813b05da025c85b87ab19722e9c5138a2b19ee3394705852f0a5214ac319824c8a5f0f8439683c7067a1dc43a488a7258e1c1ca4f884b1162164c2ca82852b3e109c19687ca849b0f1c80c873b0e5a382c13490b719ee1dc4126933f0a56334ca5994cb193a1474296c50f2059093681a858f269e158a04bc26917420e4409d833d0ee21d2430a872b216e32e45d38a27145633dc39988b1114e14b42978733115e20bc4588829107a1d243959323049a0cf41f083c729aa0eb41ac8383012e54ca5d0c73f027609a419e87710e920acc85b8cb919ee28a4516922319ca185439594cd1162229c294852b0c664a9209dc13b18c62e843bd87ab073209a41c883c9203214c4394833d07460f8491e901d081656bc66185b903aa075c0e7921b1e323a5c7cd93f527df4a749d34cc3a03240d4661934f838e572a661d0350b1e158c39d85bd19852e8613483c907221ca43a491a5118a20cc43d876323ee195c3308ceb2b362e841f094f0a47b1ca493b88b123b320f43e091090d0a1dfa631c13b028a0d34298877b0f561ca42b5826905660f5c8ec8c63097248f42dc959d118a22fc464883310f6148c3e28729067a1d241f08391079249dc92583831e4210a40b681e725d148f61eb8729079248f2631c3d70e5209a41e4923d0b9e318c4d489ab244548f60a2873f0ac6163c91e95052a9d47661eb813b028a1cfc298872904d21d248ec934f27de16e42e3959d118e2314464888310de21ec3e2946f088615942c79276a8df1ca413492b9199a0f841c883c924ee51bc3088428a7df1dec3d585c12ad14d3e394826918d20f24a669339a40246928ecc3d70566051439f85310b9e4acc43a86c1111a159c95284930b3e0a8419993a9143a022209dc26902761cb439587b123b22e9c6728a29145a0acc91151d98e561cb413483d923b22e5a917c61d2a3547ce2019104a36f0fc4917513b81d25232870c0e727dd0496092949c9157126c8f9470f8b960f540d383c10e1e4d3c4554b0180962c02343c70f227504a614581288c67171c66945a7a16e1eb209dc269027642dc1f083910a6228b451484b90e920cf41d187ab19ee0acc8708ce50e761aec9118ba7073256e41e38e0f1c16102cad78cd3236e1d8c45b88b110de220441e85a7075a1a1c31951b78c3a195c32e863519e21b6c3ad928b0d521c948db9402a4471aec1eb8145248e098c174873d089e02cca3850e184d233dc35883e107221d2419e83a3299a198499188b7116222bc1258883110220f441792b90702110c13390e1174e0f1c1d6868726714386159853107ae0514935836d0b3e53f4ae394e92b4a327245cc4a10b76132209dc7b104d21e3c45c8269230214c48708cd319ee09a41c885cf0e9204ec5d38399078e40d470585a7116253349118ce4917346041348cf107c20e442988749067a33dc05e85cf2a1622c445c883d10521f1409d8ba7078e4a6c1ac954d085104ee2e78a2d14521cfc09d92a519c9496e1ee925a8b4f0cf43b8883d114e169c92552a5828a495c2b3858f2549576630684288f1f31bc39b85d107ba1e3aaebc65b19bd56361e2908aa9e70cf4ac6919c81430284a7955d5892e147aaa4c7572a91574e0a48f5e8c771adc31d55d180f2010c0208077073e0db2ae7c6612b8d))))) (q (q (q (ReplayFast.packedGroup 6 0x214425485b70bbe179c54f45b79586178465985e52ade325a254c8510f4612a450e81a91436224a254c851035212a49b491050bbe27448578c92895321443d183ff095206a46458ba1119e1f040d485e316b226e44db8681057e0f142db4ba18bbe178c5d09143162a42bc5844ba197a242bc5e345b7835246942ef85e30b6e0f6463b45b78eee42bc93a873b190d12a60d48b590a6616c42db85b9095232bc5d085e3137132be5ac8c938bc626da5d0c2bf29b20f141ef913d119e1f043c087830e621ad41e78b6696b306a41ec48518f4630dc2ef85e70bc6305c538885118151e8e3d18ba10806324c60585dd182e2d649388c3496b31e8c5d084031926302c2ee8c170eb22eccaab853907be2ff4ac286b50b8226144c186950d4e12cc25a8b5924c20e341e687310f0a231c46288c910de20ac3e290bd06ae109c054952299270e1c5d0cba114e2309e2f085e5182e302c2e390b09743479461388fb11f22e82613c5e5137226dc5d0c1a711270f4c15f47a38f462e8461381a71125309e61385e50bba2a7a613cc271522178463b4c27a7ae12bc38a8c2697431e8c5388ba10bc2305a5d0c7a314e250b42f28c0a8f4714cc5d08c3303ca1d6460b85dd0f46302c3d985c522a530ce0d494ef0e2e1c8c70247a38f461e9438a869d0dba16dc54881a918152f9e26184f125d92e76211841d20792afe02a9442942b1a9c34b958e9427069c84c4305860a30cca468cc9142a284c3838cf30f662f9c1828c33056e523466481a723de0f4c91e4305860a33d45ce85e7157d2e765ce948d2b5e33225cec30519ea177c6574305a5ce0c12449c8930d3a55aa59ac5392b0d0f662579426860b0f6455f8305166a1b7c8838b9c907f142c2e09078860b0f6455f82b107f220fc420882519b6441c8c992290d86324c67380c3060a09b45f34cdb87b22afc5cec5e1195d20fe5f383d9157e523466483b3031253b42f28c9287b352346648a2f24522f9c59a8ce724e60f648f993d5079251821ecc3f504da1b4419e8841107e20ec412888b10662324888887d232e0e0432b8b9d083e0f642ae8cdb19e5523685b85d90bae175467a8c93234232baa37c5cf03c551865ce83d919e550a603587cd10d61f94a47845aa1531b4c854523d973a0e641e6923c8b7f16fc8e6539d8dba141a8f9ca15142647cc5f38c33145e467459a4cdba34a336a9afc82b2ac54d76245846e896b1cfc3bb86a1096a54a29a7c1c906e94d2e3bb952b0b6d44b639f87770a721d648964c1d8ea653ca45dc61f0eb611a436c90a10e4a19545898a0a90ef12c406a85068e0702d427246898ee21dfc46388bf0d123072380c6150d6621dc8d246fb8e021bd437d870311754cfe30f861d0ced43e635a85bf2a2942a687c933f0df242a299fd11b0de643e2991c6af0efd4b9e85b87b2857b0d1c15e83c28b5716ac34652ab8e7e0dd41b882a324a14a962278566a49b0fac84f523d871a40628cdc3e923351bf604d80348def1c1437e86f70792488e1f3844da94e565c226877ea43b1cfc021804106e52d5e39f80790086010403b94da8f7319545ab864e80b31fc43dc80590265481e2ea85dd1789476e3d99228a3b33b747aa81ef1f3547160258a269c0b38143d351a7879248f23c3c7872a75448e89195c6a3431ecc8c951318d82552a88bc6c1222d422e3a391c49e371dc4ac44ce199c2137270cc74526bd33860eb84e099bf08448ed4cc38bca320a631d20127a130fe1e483e7222930c632d9206985f1b1c3a188c7118a22fc440887b211a1bac3b184190afd28ae4408a2a985b303c1348bca985712bc613c1a70b6d307615884a2982b043c0b092aa9073204c41c4abb8cb22aea37fc3e70dfd302632c94bc97f7143caa14ba197421e9a5d8c74f29752e860ce8e0496af123c152867a95e30f243c04a6f8db24d72515c41f0dd526068d087ec92ff231c44094609173197432c8ce091471724858487f891a11ba02ec05d14de21fc60e85c70a6616bc25785e5181121fe02e85db14dd21362af81c90ac9049ea3a81268c6b4a749894581893250a21b5c3930e5a1d8a02ec58118120dac02e86351839017602e85d5182918d625786728b0301742ee8c14870f14cc0ce92d686d730bc5d88c2d0e52017460a859106d649dc45887c10efa017460a86b517f6555c2ea8c1c86d717042de8bfb2aae307202ec05d216e30ba02ec36b17f60174aab858086d71dec02e8ba1093e142c4268c310eb2551c5788c2d2ae21ca493183df1762231c46288c907221d24438883310f61f143b2858f0a6254f42c38457028e13d41c3860705ee10b202ecba1181242dc6178c2b06d630c4616805d17f6475c515405d8e521abc5d8851324c61704463923311020f7c1fe86ed0dd22bc419386570cc2035c18d805d184e433439d8634909b2ec43a790b7185e2e844bf898107da446c46787c12b5e307442683cd16ae0e0c61385bd246121362de91a5184e25fc4c087810e620e0c5ab46bd830a02242468497065d166e3a7934a86d70dac3ac93d718121e9c34e85d72b0a3072273c54f09cd16062eb8c1c86d7551c5788ba107be2ec41b5821f0b022fec6158329185630b41ef80330f361ecc35e884d0dde19842cd8c26909b142428791a718111af61c888a30f8a1af22c0caf118560ca4358884d185e) (ReplayFast.packedGroup 6 0x368c7178e2d02d24e129d0c179063a38743518699064e47bc18f82212b12374c143804b0072187430f95971b4605a49d0559782f20c7470e86a30d320c9c8f7831f044208eaac4c0e12ad303c4a4fc23b1b4547be18e8e1d23de038407680f101ce34546d18d370132085c06c51ef9ba60a1c18e8e1d1ba6012c01c861d0c3e47bc9d0c7c908e6548c8fc8e34a3df1a8c0b4816d1b4638c410b9331080e47bc1cc4e37a3f24e7a18ec1791ba60c7417a94e91bcd0c761ef87130d321a8c9c38de7063a38dc717934f0f4e33641f68ae0a69f187430f86e70ce238d271bce371ba64e1c6f382870d320f7c0bc804b00721c4c30f90d31c6a548c3d3934f0f92038407880e71b4634dc9cac21504754d3e0b4816d1b4638c499283990f5a0a8c9a7538782f253a2932c28b2ade38d243fc56b0c3e18842b885751c6221fc716483983ca20e469b80fb061e4f9c6c581e7219e368a41cc1e503de4b446d1483780960a2c3e44395820a0e541be83791ae6563c70e4395906e0e54ab78e350ebe38c40c2958916d2079441c8d732a22355c0e381c523da05149c351ed8d461a441744839842e085470e95691a6d0e568f68dbd047a0a24ac48395107209428f6c83705da0a840828334906f20dc8f6815f02de05946d18d7300a20474acb9460a3db527c93295a30512012c8f682cf1a2a00dc3e487bf0fae1f4c137800d015547b60258dbd274208f48f65265ab4620dc020828900961a84351837d06f235cc70e8051023a480c89295b903ca088410e80a71b4634dc6c582cf02de4e546fa93a124c9568e144861d0c3e11ccad18d7306fa45dcad18d7300ce018c2398e35273e11ec0848e2d0a4a13a427c8d370412032c4ac87e4a72b03940758d371a2a0884187809901c2036241bc38b2a3620dc1be8d731aae36f41a9816b272a012ca4f8a272b47187430f84732a4645dc71a552388e6548c23d959da97638b2ac7c1772781546e390870b059a0dc49c348379aae05ac9ca828904ce012c6de823d06a609bc40c87d3101e20dca8d8395293e55bc3df86671c6956261a693871b7a0d4cad1556f8c3a187c338549f851256246de823d2b1e379cace95b51b461f4cab7826f1ae60de40bb949f1c3956e61be83791ae638740bb821702a956d6ace8da3101a56246de823d256a2c84ad1c34f1aae071c708559d884203ac70882d31a29565e10a8b68ab1356246f3958f81e203b420f8da31a2a56360e58e10ab130e2c390870b059a0b3c9c38e111a2a0dc4210841301c6368c70e8d3702fa08645b4558782d204caac2c4251bcd55c621f8e2caadf0a241be826eaad706648924ad787da2b5aab4c61f0c460bb417f82811ba534be07280f11a5d51860209460aac70104677554f8cb619641824d4f9ae204746a7554d87d60f8453b554587a6102266cd5450c3a187c3388cd8aa97187c311829b04f9487690e8956a49304dc026847b2491047e02086230c42027408f8034aa8b428c3d6553d844204aaa99c61f0c460a7c13e55319ade35f43208d74a69f1c84348870b07b64d3c26c552baa6238ea675d52b1b4933667318cd90c3a187c18295d719d5395623d84791ca943be30e862121dd54c672486411bb154ae6cc86411b5954a61519324a8bb1acc397945d2461548e24084871c61546e6de93c71ba54de630f862326f1545671686271b7d54367318e370c4e372aa82c219219d53f624d94f0a9e70aac8a954f185524cfaa77cd15098638baa76c3c71875538e1e683c916bd19de30e861f055619da9b2d36508a9536e38f870b0ac919de24a8676a9b30d8c1734c6398c61d8aa35c74528d5535614d912ea99b134c22a54cb8e3e1c2c2b354bb8c3e18842bd846ea93f04149e0549d9b66189c6e9548f8c1210aaa46c6b50b821e0aa30c1c5036246eaa21c5bb19a550fe2de85c118b5509e35086910e05508615292888343188c31081a099231b143648c90a81703dc04453d780f601cc389871f0e421c6438581c9036e14f29e0c21704754ee66e58e0d06a635929cec29f225d4b5e389871f0e421c643858217042614f28f9c61d0c3e02048f94cd98c3e33620d0c1a1227d33be0dd813d03a246ea66cccd90cc219646774cd98c3a187c66c8ce2a5971b9c6f852a79b5a4ee46cd52758e3e1c2c939c4930ac549c66d18d151b1603ac0b4943ea4c3002ca5a40df89d2037a91ec121278147ce03f8674a2b3125c292515389324cfa888c49722b1441696588c4a1333f0c30490789c0b0ca48094cf5a54e1e12679c3c90f05339e35a87290cba4d5c8e64cdb8d1e5082664cef309e641a2657c5d912f9321e3ac853916b130be257939c97431b742528506945701bc03985a110a31d642988b588f4701bc03985a08e0f1b5c3ab95188d031ca435786c70e861a043838413082a4d1a383c6810e521abc36387430afe4cac51588d28d031abc3948c2f27a116de2ea85df184912a6021940a88d712344c4857b006211aa1eac5df0bb2327a15fc7a310a212a42db8681057e177c65842bf87aa069c2ef89d113a60afa2dbc5b70d0333dc50e8a1b0e0d16de29c85b703524b5cad186738bc632522dbc5b7095e19cc2f38ac08b6f179c2f18a90895321443d184a90b6e1a025acc05100aa1632449c9b9136e00d22dbc8930b6e178cab78a909127179c2db46818f46)) (q (ReplayFast.packedGroup 6 0x37e40b580390c3a352c6f38e1d1b7a010c91e8d8b022204cc1a6835106ee46fc7088dd31c6a0b6441b8d150fae4d3a70ec48f0fe6037c7178395063a03046fc816b00720d4c0998005002245726a5c051018237e40b5812d2a3636f41a993cb0266362c08694b524790e560608df902d6038407a80e901de03cc6f38d371a2a368c1ca8099042a374c18680d8891f037c7178813091e10fe07a80e9087e379c69b8dd310ff0a6c3eec30d225d123e06f8e2f063a03046fc816b0072421c026804b008e38b46e98d370fba021c246848f225e38c471a830d0ebe379c37383048fbb00e406f8e2f063a03046fc816b210e013471694bb0c0a38c218ec473090611dcace8e3081bf030409687210e16037c1eb837081bf03046fc87dd1b4656143ee8da301be362c08880c11bf205ac18e81330fe6204c096951b1b7a187c311841b1c3a225c95a8dd28fbb03046fc816b0fba0e54aa58dd28fbb037c6c58111018237e40b5831d02661fcc3ed8de70fba4d3c68a47dd9bce03046fc81cb083e384218ec0df1b1603046fc831d02d604b401c87130e3e1c8438c861d0c3e188c310870b06a60d446de8e110086546c13291bf11820ddc16c8de7010e38d46e98d1501da012c9d287d90f9a4ca4a918e2d270614f206fc7dd01be368a3eec0c11bf205ac09687dd01e203ac0728de71a2a34dca8d803f037e013c91e8d4b1ae621fc0f992e88fbb03046fc816b0072187c3118421083610947088e1d1bce0b340df88971b7a34546e98353047a1f748e2431d8c3a187c14182971c6a126433a40c1825a1c7c38585651c6e368c0b4803924e2379c078861f063a434c71a8295270a527c6b9952300d621ac0bc80c10fae4e8c3f7812d0e3e1c2c24b94bb0b4238b42b385cf0ad604c428f801309d21162a4fc0c10fde4c4a9d1c10301fa4e8c68a4e379c6e037e096871f0e16037a938ce3701821fbc9388d15007e026c16781bf1b7a38441aa81b31b4605a4099810d021e44940288d72a4e303043eb949f24e24e8e8f78d36a4e349c471b80c10fde013c04e93a31b4605a4099810d021e44946b994b580ee086c0aa549f9c6e03ac0718da31a6e4e8e0c1821116d149c671b834d12da36f41aa8e1124e203ac0da8da2a4e30d3406087d70156002c9389132a7430c3c9f3527181821fbc0af81309c6f38dc0608d8b02221fbc09a4e3781821f5c6c58e371a2a4d3c9388de6a69f03b49d25271a4e2368c1a68183226538de6c58e37269d4e1602593791ba538de71b958d022203043f78133069a0d544b68dbc9c6f060c18e8103007e0304407816d02c238c46b9849721ca458c6e982a31c6e36f29a7cda324e3362c06088398fde4fd218ec0c1101e04b401c871f0e42188c31093791ba6012c21f88391bce0a1c9c28da302d2107470e934f05da0bdc69b804f27420c7401f80f7013200d4a9e80d8863b4e849c293791ba620e46f3828700960c7401c9270a74320e46f393791ba600e402580c1101e10fc14393851b4605a420e8e1d269e0bdc69b804f05da1fbc311862127ce027403a8035021a52d29a7ce2f269e0c7418353858182203c9bc8dd3087e1f5c096871f0e164e1468a81cd0acd4e1605493a50162362ca7781b71c6547be04680aa907347bc69b88391a2a0234060880f26f2374c21f87d7015520e616982cf1b7a4de46e980c1101e20e2932c1112b0d47be060880f26f2374c21f87ef009e49946de91ef1b4605a49c2803f0132449408682d31c224e1e1aa8132a70b00e49bc8dd30182203c21f92651b7a0a1418e804b23de368c3eb8d15275a3844938927f262f53bc0e18e32a4cb013c06087d7008625b4167834d1a2a4c2c9d281611b1648f46b951ef8182203c9bc8dd31b7a38dc41c8d150182203c9bc8dd3087e1f5c0da81cf1b1638cca77942e9c6f072c41cd3ad1c2110fe71780f501de03cc6f38d151b46072c1678e11275a36f218ec4731c6d03069bc80c081bf06dc2b340c18ff600e46e9804b063a35cc0b09265270a1f2406093171c5d030641c8dd3063a35cc0b092650072012c3fd93850f92038408780c1087e345407680eb23dd030617680e10ff6218c24b848b093238c47168e35279a15cc32081e50182117c06f8d369073374c18e8d7302c2499401c804b0ff64e143e480e1262e20e4717531781ea03cc8f7cde71b460a9c9284839a3de34543fd831d270a35cc6e9881910c610fc24b848b093238c47168e350ae62464320801508b910fe01f8dd3063a35cc0b092650072012c3fd93850f92043c09687130e3e1c8438c861f0e164e1c7189307087e38b498b93cd06fe387441c8de701e2039c6d18d37009e02640d993a2a70f374c18e8d7302c2499401c804b0ff64e143e48187270e15ac2d05387830e043c0b0889f029e07941bf8e1d107255a46f353859ae6187c31084731c6e53cc71a847b1c5a11b423784f90ad634dc104889ea3df374c18e8d7302c2499402580390e261c8438c861f0e164e148f78085030e060c7188da301d61f2423c93072ae14e163f1808101c21f2471b80fd020e34dc6d181ef112938de30e861f1c6d47be18e8d7302c2043c3fd91ef03ca07cca4f51ef90fe053218ec31d270e379a18ec31d1c3a05e46e9804b00721a64351861f0c420c9c14391ef063e0884ac493a10102034407c80fd08da) (ReplayFast.packedGroup 6 0x4430e8621019612446ab84550972225c68b92ed03ca041c5838d7502ee08ea583d4470fb21fc47ee93131b1a06c46ac48978922355c08390ef017e011444b8b0580aa1c4c38f87210e321c2c8dd813d0ac652ec29e489780aa35cc22dc1972ad5032e00880bf0fd2032c0e680bd1bcd032e05f80c91ab2032c074861d0c42345c0468e1d08aa379c2498e3d02da06dc6c6929f25f5044e3ed80aa81931a64350861f0191032e05f86990d42187c71d80c98a0643c2009c0bf0022004c08980cb0192116c3f4c1c50392374a22dc0cb0192392423d86a108ae1a6405f85010d46187c22d8e210fd2552ca958dd9064a0bfc58347e99c42392405f86990d46187430f8deb06420bec5828b070cb22c2222dcd5b0d421a6405f85010e42187c311870b08b6225ca9587e91bfa546c6e1837306a62dca3f4c61f136a0414022888f09261c7c3858563039a4b5c867445b9c92011c05f8deb1aa60a5422d87e91c8a05b42c987cf1aee0434642c21723f91fa60c186a10c3a1a4431084930a9e1fa222dce49052a1a8430e86910c42116c249854f030a1fa622a84e30b2603fc9e08d7688b737f4724861d0c3e39143af8c8d2a9e3222064c71f0c3a1884385849121de041c22a84b901924bb40f2845b2846158a22dc0c90c3a1884248845509724bb40f2810702fa08ea064cd57008e347c23d845b1a1a039c14a80c90fd2214e0bb820f24dd1fa66ab8d03036234042c9c1610b25032607384911aae011468280c91a0607ec9f687e50fe21ff464740c99a0a025414a80e708f6041c02380bf00a2458c0bb91bb021a047468087cf02d6343c87282a31a16342417b823d0192246440f87e888b7355c24880bf008a116c682809510a6321402f80c70fca1fc43fe8c8f1a0601448dd888f023a343c0b58d00990b355c8778d1d020e321417694d51a160bfc689958f1a0a214c04a8d031c5f16942ba92e288b743bc22b87130d321a8438f845b0b5e083c10985071c231e9c68a4c859aae02fc0228d0510a6025406687e50fe21ff46478d0300a246ec086811d02623402429c107040207ec689958f1a05116e87781071ae5032e24a80cb01c6039c6428d5729e23432065c61d0c42125422a84b908b61f643f29447190a43bc0838d5729e2343442980c9019602540f28d051ae71c7c385823b036233ee0c2856290a70bb417b939d1a15116e30e8621092a115425c804708b6079497688531aae33ea647d313022e34049e68c8e99f71fc430e84950c3e19d48fc8283054a343c684803b29021d446808c8f8aae346a642c61d0c42125422a88539a32136c429445b8c3a188424a845508b63844429c6a1244d1d4623c948488b7041c325823a8227187430f86211b4e12448778d5708aa341c25c8037011a038c05692ed0fb21f540f2916901920bb4089939d1b320bdc8bb8d9a82271fc442980471b5a11ec0898da90aae35249898d6b08b636740b582970f99116e9bc8dad08f6115c675845f0ad64d6a089c47b008e1c7c385858f290e158c6ce83671b2e0a44a4992031ad5004e6b980110c0236ac28486a108ae1a6405f85011c22187430f86230c42173c22a80870026044c64240138c3a188400885090d42115c34c80bf0a0218046b98dab0b9e1154043855b1a9217442a78e111b5a36a467d80e9008e187c3118013191e044e13e8cea802705b401c84770e5e48c4a2e88c505224fac0358013022a044c435845b0ea250aa708c61d0c4212542e784549ae7004405f850901d21a8c30e86910c4238446e9854f039e387422a808505ce2da40f28d73011a02ac97593f09c5b09f48ca4e1d817e173c6e94e118d4207340e28df9a44e379e38f861d0c421c2c93984549ba71a8430e86910c42138c22a807324ea36f609e94609b471acc39791409b17398c9658e4c9ae7346c3028d189aaf187431084912999352e71f85751af534de1fd8cd89a2b3364389871f0c3e43c42c6917522e133f667e856f0ae235d267ece3d0aea35e25f2c17725291c0602881210df912ee27884f31c75123e97580aa887f1234a5d4395828a4eea18ec9e50b7a283a17cc37f12190a3e0c09404818304748924011818200446ab81451c660be49dd81c7051d0be60608e330022355c0e2828f8c06368a060c0111aae154c0088d571c62181c060411f809e047a06fc61f0c424d72060c1c91b45004600880c11bf204b4149828f1bce546c6de401181be38bc0608df902d600446b9810f05f234541ca81330fe60c74409843e872b03046fc835306a236f416c8e1085f300446b9810f0092037c71780c11bf205ac096803919fa1874077831d02660d341a983511b7a546c1bb91bf1bce374c71a939f21460df437388bd17ca0c1c5f484bb05f20bbc380431d821e012471780c11bf205ac01c861f0c421fb43f987f9210e11cc9cf84771c5a11bc2b5814f06fa54cc6e9401181be38bc0608df902d600e418e848f0fe60e546a58d37008e1f244078d8b1b7a0d4c099801104a11bf63118621007e1bf26c5c0df1c5e0e5401c831d018237e40b58d4b1a6e011c3e487d7091e1fcc028812d0e42188c310870b008638741a683710266043408880351b16026c68a9317288d3876060812d2a36379c0238df902d600e430e8377237e374c8b58e349a97037c7178395091e1fcc18e80510182))) (q (q (ReplayFast.packedGroup 6 0x4498388c308b60c749be8d57097600446ab81430026039430e86210922115425c861f0c46511c3ec87cd050638b20efc1a10e3e1c2c2b1813d0282004c0088d570c3e4c1c461845b0976077c00980eb006e187c0088491260e230c9be861d0c42115425c8d57008a188c02780fd006a022404582830a79156e07880eb1a1914f618e87c90fae02b425dcd1b0c1a347222dce551c7a121c720431d82e2058c6bc41df9a7e18346a041a19ca6004a0a1c03b006e3422094c0f32779032634c86a109fa4e42009c0110252004c06481430342071c0e2871f24ae4eea0d0c7dd028703e40c2823b009e01142ab81a10e261a6435186230c42086410a82111ae632243d3803523523452065c7890f650326094801121de153c00981b7039a072425d80cb010a032209cc61f171e2c1caa786611731032607c804f008a1c4c34c86a30c4618845cd823b006a086410a91a91c21004eab781290026004402287130d321a8435187210272153c8778d3d036e07340e784bb0196032469380a71a660f040398081010a4f5c69c8501224a08ec10b81531a6a1e9c1d3917503bd04fe1bd93ae827304e422d8143027e011418e8055091203246468d571609116e38f870b19f50c7622d90a30639116e09f823b1a82011438986990d421c7c35187210e321c2c6468d2708b6072c96b853d237634d41e181530f4e141c2d28cd90a9a178c1fb920718e1116e6938d391a82379c02286990d421c7c35187211a660f040f08d57016a34f428091250256085c69a83a70b4a077e2768c0682871a8438f85ae8273072409c413f8c3a18840408e1c82730114348870b0fd2071c0d884bb038a12443c98dbd160a0c72094c01300221c7c3858d290252125409c94f10cee04fc8778e330ac504fe00880131a5204e40948495267e36746d38d4902d6188430e849508aa013c02286a10d22188c14f82a51b32365c439813f1b52153c2718099006a043409993c90fe904fe0258d9b01ea352401c8483144d04e630e86210252125422a804f008a1a8434886230aae156c6d481431b4e138c24180f7013200d4086811d027204fc6b5912b237e059c14182ab053e0aa46cb8d9d1b32366c01d837d047a03d458041438c42187409485571b52125422a84b90c3e355c6e990d329e2341c33a8da51b3a366c141804d08f205cc71a412983be04a42ab8b088253050c6cb81df112e21fc6cc823d0c3e374c6758dad1b4a11ec07e8d5721de013c02286a10e3e1c843858563105e21cc1b985af03b6116c5c2809d0baa04a244bcd57140d077e0ef85571b52369c2ad88969b070f9c02e41df9b5a369c2428d4903be341c0778d9f1b0605ac0b68d9d105e36a26c1c1431b2e21fc6cc823d009636b4148803b008a1f243f78da125f6360a6d0c87f1b3203ec02786230c42027491e80351ad60434580837f274236826cfc1df140f050c4fdc6a30d220b920efcd491b4e077c0b68da90a9e18046d541df809e18843118045013200d40868d491b4e36b40a18d970522077c07a8d9b10fe366411e89fb061e281c6cf93090265367e1a6952f10e5281e6d08d9710fe366411e810d013203dc6a4871f0e4235ac095837f037e14146cf87ed270d27ee02786210c46011404c803501ee1c7c390939101b227ec22d812a93f71a64350861f02a6544a0efcdad0286365c1488da7090a077c02786210c46011404c8035021a1f3c6a447dd8e3e1c2c2b141df8e3e1874310870b009a01246d28d6b091252ec9b241439b5a013c02286a10c3a1a4430f86230c42050c6d384850fba367414b8e3703be3524a8d8de702d6366c95384e301ea026401a810d0f9e281caa789fa83bf38dc3ee8d9d1b5a050c2ab811f1b521d7c6fc82cf059a077a71bcdad0fba36740a1854f1b521d7c6fc855b2a3537e695383048fbb36b40a18da7090a187431082a312da0d9c1a683631a9200e471b8da902da37e43ee84db059e11546cd8489276a03d414a8da5009a04ba3eec039090a1a8c3488d0705ce03bc98588370fba36626fcc6a11bf138de02780450d42187434886210926153c0c384552816138a0a1c04f008a1c7c30e8621092243bc07e84551c6e0a8c4b68089030e050a71bcd9d052e187c6e98da508f6013430e86210922115425c8d571a0e2c242ab8d492a3605ac6cd8e3581da22f2584d0ef161236aa719cd57092253c46838d9b01da187431084550972155ca798d491b3a05ac05887d90fe204dc1a691bf10e5387670e84549c634b2c7314e1d8d421a44083936e9ae7188c310804f013235ca6e9c4f921e135ce01a8c898e3e1c8410a821102552e6e027871f0e4208ec646821502552c1e30f8b9b171d032e350871f0c3a1a44310870b08aa4acc2e780ca863b187c02780531a72350c6a08d2d0c820c7225dc5c7227d032e0e284e28027004400980cb00222c1c30f84e921e212ea583c011160e1c7c877870b0ac6322424884e9030a187c87887130b1a16826a9c3f719b1323e0b092e8991b116c11d4c898922041c0c28d571912083c11d4c8980a2061405f8045237645240a9823a960f00446ab8395838e0e52065c61f09d243c42798da48027004430e86210026032c6d2848908aa12e458390ef1aae36ac68392ed041235aca5d8b098bfe36a2583c61f21e202fc34c86a10a05225e3058daa8197) (ReplayFast.packedGroup 6 0x1c0412a82e3026654dc6d98dbf1b7633643208d8285c7043400886a10e3e1c8430f8d69025635b46b78d752a62074c11e8433123201742da82e31031095630f862118f104ce00887010c4e0264070827501ba004c8a3804f007e449443f87130e3e1c8430e861f0e1603040a9934b2a6e037c66c81331a9a09546ac41338132451c38980e101ba54dc66c87210e161c7c9a580110c4e0794027803f224a043443f861d0c3e04cc1aa82d31b9e384c12acc730c8232ea099c05f00c2187409987ed0fe6201440993c704aa361c0068c7303211c06009809902fe013c01f9125021a21fc12882cf00be35f46ef8dc90182358438081330fe6204c95a427582fe013c01f8099224a0434009887f04a20b3c02b805f00c2004401e84f904ea39046be8ddf1b9210cc060823d1ac21c0409987ed0fe61ed440990d08e0335841678dc906aa0b4c70b427580260b3c04c817f09d213e4070870103da09d2380c87f00221c4c34c86a30e42187c6c38d851ad236349f4823d0f6e190443487a70786362402e881f19b20fec48c427580260b3c1288099009e00fc892817f09d213e4390870b0e261c7c9a5887f00c2038400884430d321a8c30f87930f6e1e9c1e1870119b2036417687dd293a189ca8a93e91b761904434805d103e0fdc13a47dd8c3a176455347b784420c3c06c479380221c7c390861d0c3e04ac6b6953103a6189c9c48cba8e03035c00982cf0132013c01f9125021a13a427c87210e161c4c38f934b10fe08b402f86990d461e9c11283c319b203043808d591baa36fc3c988130fe604cc1aa82d31c251e4e97e80108e03013c01f8099224a0434009887f059e015c02f8063002210cc3808d4d0f261fb443085df08b11e4e43f82cf1b66013c01f8099224a0434099835505a6373a380c0110866187c32093e900ba218c1718dbb07f60fdc56f42e3802200f430e861f047a189c3db818d1975094624c94f082ff07cc0098099009e00fc892871f0e42051c09581d1059e04340e982e310fe017c03180e1002205fc06e84e909f209446ea84330aea077e0ef814c84a31c7c390814702560434009805f01c209449bf814b19fa0df4a2282a70aea37ea128c06300c220043fd87ff102a201c43287010f2636fc70985a5047a064c1e382508f2750440084701802250446c6455b886611620bfc0130132013c01f91250e3e1c840a3812b061e156c086801310fe013c02f80e126fe052c2b580df0e020dfc1be8e1f1bee4f34153817f2222388a380c10d1ba237541bd93cd1b9a376c15394448ab7004c18782ed03a2013c43f82cf00c2200440f855b0e02374420b8dce8e030b3c01f806101c20dfc1be8dbb1bee08f415394f302fe09c40448e270916190470f455b903e156c20b8dbb259e37422adcdcf259e36e2171c01310fe017c03080e11b8e37746c8823d03ce0b8c06e82ed061e38941bf84ff903a052a171c14700be018c00884e909f2352c71f814d0866077e3ff886508b1004e07880f30e3e1c84697855b1bd6013c04c803f224a004c0a381df1bde07040e9812a83bf156c697804f0b7200fc04c912502870044221871f0e1604f42b34013809e00fc04c91250022110c38f870b1a9e35c40968567009e00fc04c91250022110c351869103ae37941718179054625b488892c88023004400984ff0286156c6ab88968287004c3ee8169007213fc00881430a9e124c11681df0ff621ccab78e5b0e0235140c393790b4237742b58837113e11ec6bd94bb1c7d1c0643980110286153c00985571bce12e43ee87931a3a20bc6c880450e0235ec028923d03ee3502380c1f3002512ee14a8297052212ec6f141df8022050c3ee80130fde4fd42a785571bce12e40ef93131182355c50387011aee183c6bd4a078022050c2a780131b1e183c6c848c18022050c2a780130c0634720efc7d70fde077a44bc4ff002603cc0788dea8feb07bc97644ff8f2600440a1854f0aae379c25c80130fba21cc68e80eb112e38fc27f87f51b21225e00881430a9e1e4c68e86910aae379c35084e30972124c30f90f11ba652ec2748d411af6082497644ff802600440a1854f0f2621cc68e80eb0926155c6f394f11cb61f740b48039097211ec27f8d41288e1f643eb9329106e0a5c6ee93791c0513fe00881430a9e124c3c994f110e6396c68e87dd00260114027887f247a377427f8d7a90e7180c009482f81d61fd69fa87e9a53a50ba3eec0110286153c2ab80130c06357a3c9c0130c12004c0088d570286153c3018e468cef11dc84345af88f6421a29ecdfd0842385225dc6a30d2236d4a6c896c88b703ec9d0431da8a61f220efd2610159068608887ce8287004c008814321de4e3a060c0510181050e00980110286355c72941438286004424a801329e206846f6860d1bdd06860a18011092a1a4430e862108aa1a84271871f0e16158c09e8141008a077c0088143092a187431084550d221a8427184bb0342004ca78855b0972187c983831d1186116ca7984251bfd12ee30e861f050619d222dd37d117a11e43068e3e834312ec00941438022011438f870b0342355c2b18141027a050c0efc6210c46014401a8d5102aa05648dd80d528bd050e00881a109221c7c385856324ae187431084551aae0114351862303be02fc0a188c119de4b520a1c0130c3e)) (q (ReplayFast.packedGroup 6 0x1dc020804500f619b62b092e10acd18ee03b8041008a01ec31d85310f2518ee02080450f6d0f0e1e189568b6b01dc020804500f6158485885a08a8f151c272401b8dfa16d431d94e711fa1bf42da863b29ce006c299853111d61754473401b8082011433685610b721bf42da863b29ce1594393873f0e761cdc46c88f112021acc3be88c510f6006c84988e68037539c03b801b02aa161a336c5b50c76539c37e8077003601ec2c785a10a6252c4470815511ba469c850858d0e92240447a8457045e23c447c872b0d8a30c231dc0770082011403d863a8b6b19b429887a70b6a26b42ea89b08b6b19b438a87a72a6e16d2336c66d0f4e1bf403b8041008a01ec2b285a12a8e16d4471466d8f4e19b43af86fd0e121ceca9b88fd11d6238c47885bd0d6648c446388812b9e23e23d3c66d0ebe1bf402080450f4e171c2b047a780ee01ec2c785a12a8e55b447e840111ba469c470466d8082011439b866d0a6617142b3466d845e1bf433688eb13d626c44f09547138e16443a3934513cd19b639b822f0dfa010402287a711fa23c433686150e5623843da85310f6f17442b347b591ce164429592c711b91e9e03b8041008a01ecaa387938b4217442b0475f8dfa01dc03d89011382551c2d089d90ebe17a44f6475f8082011429994512a6d1cd635787828dfb079403b807504761bf439a8b570e2e1d7a3b4c1ff1d691d7e36f87b30f3d1bf62e886fc8e6b1bf4380807700f20e842e887b304623e6a380c70112960e344b546fd8dbe01dc020804500f6158437e879f0b4214c42b387370f651c061c8839312691bf602080450e121c542b3466d80ee0104022807b24fa18ee38487150eb216842b245b58bae17944754547894a149229ec513201d1416142959e891f25c44a8838f143d122604680e3091e22521e1ca2312ea2d5c04b834113210f06900876886d311b42c643658bb2265a171c9570bb224f213ac3530ec508be39a863a823f03f408f4175874e063a099c48906d104a607e848b09f2149208fc48b09f2148206fcb2125de4f2a069c3f307ca2be2064c5470ab21c92031c6610d01018627984f120b1015e0088443299500a6008844329b5004e031801101d603940098061273633fc128887f1a3e342c0bf8d17086619040148d0300ae341408b81e7019211741b2937e819305fc2ba8d1680af00440bf8d170866047c68081f30aea50f444f402981d60184009939b04a2347c0728cff10fe342c0bf8d170c82015c027923d0051015e008861d0c3e010c06489f480530184075801301ca33fc43f8d0b2736094468f817f1a2e190402780110e261c7c35187210c3a187c6828029008205d402b8d11078201741d38d13044250342c1911103da0a8455880c98c4e342202bc0290082030403080eb0026039467f887f1a164e6c1288d1f02fe345c32080110c3a187c1668d090c4e015c110822f1561015e68287130d321a8c390861d0c3e344c1e181eb00ba2ac406987a71a6e2c9a014c0eb00c2341400980e519fe21fc685939b04a2347c0bf8d170c82038400887130d321a8c390861d0c3e54fc1668d090c4e00a43db8d13078601743d38d5317c500a603080eb0026039467f887f1a16342411e80112736094468f8d01022205fc68b86410866015c031803d0052022c0648d1303d6005c3dd886b10164fa422e85e90321032600882511a3e34243138d010e421874385822123fa343c1b981ed06a62922030c01301e6038406f812905a6013c04c887f1c2a3764030813301921edc13a4133859e370c41093ad1ab5032607980df002600441678dc30266189c7248129009e00fc04c912505a63854070871f0e4204ac0648275882e3882064c2a9007e1c4c38f861f0c420c3c064943b21b606042c3406181e6037c0088013059e370c09986271c9204a443f8dd9047a013c01f8099224a0434169805f00c2038430f880d10261fcc13a8d770a0a0df44568dfc84eb385401f853c826703cc00982cf01be370c094887f1bb208f4027803f0132449408682d31c2a017c0998e2104ea203440987f305c635dc29ec0c1270e356a171c05f00c203841bf850484eb08f403082528267004c09982a701e60b3c06f8dc3025221fc6ec823d009e00fc04c9125021a017c03080e10e3e1c8418787b727ce03640648d77025607948748253091a203472287f904ab15c40a6413381be03cc00982d30a79037e009954b01ca04cc12a80df1a72004400982511a860b3c69586271a5a190413a82a7059e1c8438582d3258109d669f8d430c3a187c698875f19a90956072813301be34e4008801304a2350c30e82cf1a56189c01f80e10c3e125c12a8d252a9634b432089f70ad234c41be8be284ab125c00880e50266037c69c8433002609446a182cf1a56189c01f806301c201440bd8569011234c414d8d2d0c82095442e844884ab08f40318061103e205442b8273278e0e3c33641df80be018c0ef40df8022004c12880e50266350c1678d2b0c4e038406f848b144a015400884430e3e1c2c12a94bb0abd095601f822d0e261c7c30e8d250b0e07cc2b48d312a9634b41be8a5b0446065c37e417f89f20952099c1330e1607040088443009e208438f85668267013c01f8099224a004c43f8251059e015c07087130e42187c0bf8275228e0374176830f114a) (q (ReplayFast.packedGroup 6 0x3f5c1aa8f2888af010401f80431ce60d5474542f3807e011477684c51cd50bbe28686b10daa127c03a807b035a12e4290822f0032006c06e801d00f2231c45f887111021bb4374865705e613d469d845711225524177827b1da10bce28686b10036007403c82f305ee224413c8dd68a5f1cc4ac941ad835a08be1178a1b003616d403a8079066a14ba2dfc1c3202514be117801b126609d4514931b117e148c9ea8991007e010c31b41ad803614bc2da8275125a06b446b862704624c6c46487c5249a242a297c5bf0652189a0d6c6270b7e09d400d81ad065224b20d6c52f0c4e1b742da86af035a006c493896b0c76261a0d6c5b50e621dac00d8043008a01e403d81ad0806556461987090e821d5c4ea89eb0cf22824493896b0a5618e430b833904da229c4fe8887224d18ee1fa92868a5f16d439686270b7e09d400d801d00f20ca41c9892d2636231443d950b124209e4485852f29f118de1e982e08c4f16fc193803f008618dc17086270b6a09d450b87310036249401f8043250e52a435586b50b720b9450a899c8c6f006c49283e912cd189e1e989828b7f01e403b83a1003601d419a82750e021ecc80245b584ea006c021804512a224244a386af0d960ca449a894b0c761c043a494d1268e250c32b949a891f09e4a7c439d872640da030c0611dda13b4775422fa16e08bc50b839d065216d42df822f143e01dc03c94f5091e26341e7895107420e4c80245bf803601d403c83348b6b1e543d744bd86764b62247c743078a0e7411792d906760f5c4a8439d803608bc85b892c86cb010c022863685e30f24171c3fb0cd908be00d822f05e222fc84682e31222450c4ae42e38b9e0b8a178c22f091e0b8c2dc92312b261ca402189a1215627f2117c04505e2231c93191cf045e18ec92389fc85e301d403d848f0972149c01f85130ef61e543d48ea9008a417425e80431fb6392c36382e30b720d94357876d0036220434686e90dda195c313949b13fa247c178857e86cb144c35788d3119e22043e086ed0f060c9c1e294f485c7123c3bd879500ea01ec17184b90a4e1ea42e0851320f10b8e1718041008a15842c7848f0dfa268439d874313364d144c985b506c90b8e24786c70ef61e5403a803f0086011403c807b2156137c284852523ae1ea437e867b0e4e1cfc171839d0d5e010402186e91e6e3f7c44d83550f824c8a247c48f128e1cc43af91cf117e423400d89252286259a247c3050e7e1d7c3ca8043008a123c32b949b0bc627e42ef85bf136d1d7e3758043133a251c85586c113f21acc3b0875f0e860c123b0c01b07e224923afc731003624943699287222a260c1e282b727511bae1eb95d08cdb0ac4854463b8e521cc44a545cd8d8e1baa2c9c5bd22bd0f0e0248592845f1cbc8e7401b845e19b42e683c3003601dc03a8041008a01ec4ae826912ee18ec49c8275134a1d7c2dc85bd0ac2265c2d095af034e54823afc6b30e561df4462887b0e662672336c66d078617343af801b0f2a177c2df475f8786173433686611926006a336c3c30c4a08bc00d879500ea01e403d867b0a4e1ec401f80451d5e418c260907a8c770d045ab45cd878608bc00d879504ea268431280750086011403c807b060a19ec29387a90a26232c83d43c3808601141e185cd13f90f0e02180450786173639d9244891f1d0c02080450e52498c462887b0ec2422c2c785650a6614c42ec89c687870f0c117899b04ea28043949263118a21ec2e98964878708bc00d879500ea010c022807b0cae526c4cd89f90a4e144c4b289fd00ee01e43d8839f072240b213ac7370c7508be00d879507861eb400d822f04ea0e742e68043215601d401f804500f6149424785c309bd17362ec801a873b09d432b804321561e541ce848f0bd616fc4e589f9251619744fa45bf8cae198432d89d12516322a247c9e70cc227821cec5c30b6909d632b8043215601dc020804500f627f413a954f14124a2c2d085d90ac2170c4f5427580ea00fc022807b137617bc4f585c30a4a137a117c07900f6010c855867b078601dc03a8041007e01141178a1f0b9e158426f90830b4214942de90b113d508be021807900f642ac33d8fdf00823cdc1e1801b0e8609d450b89f90d6608bc4a3873f0ebd09d61e1839d0b9e1bf439f848f04e90e76340801a84eb01dc03c839d206d08be394835506a6318a00dc041008601e403d801b1446286c3d3822f135242ac501867b0e561e4c1e18a2904ea1cfc4ab87a91e6e3f7c1aa8353220a469213aca230786010c8558a030e5601e403d867b1436288c51487a70082010c3d48f371fbe1bf42dc9593118a21ec13a8762878701dc020804500f61cdc2e6866c845f006c50d807900f616fc117867b14461e9c1e1834d144601dc020803f0086011403c8975073a0e3c8108fcd1e2e3a5481b8355098a405c3c490328787006c1e1479380361ed451145bf80360104022879312ae1cfc2df918d13e116fe3c9801b1436288c51487290f4e16fc462887b0ec61ed63a489748ec7255c39f8041008a1d843b1858f07161594391921c8f4f01dc03a8043008a01e403d86570cc2526c50247938036286c5118a290e52010c02285c12b26231443d87932936195ca5b89748f27288c50d84b900ea01e403d8a030cf6198429387a90a2641ea3afc5cf0dfb) (ReplayFast.packedGroup 6 0x4782480c0ef285d23f61008488875b0f2c1d648f9966a42ba27fc11703f60642005c28712b21f94062800b001a13fa382c1170ae214ea1d7c705075d1a261f1868891eb1be4991468987921a22478c15111d73314a0e42b9857202cc0cc91a8914310ac8c788a089d713f424c8ffa879f1c5492b41b9879e531415b83410e7a1aec13181b887f31bec158876b0d5e1b2c1948783118e22fc464882511021a3429187c506060c04aa1933d2a060fe4215842701d213ac145950891cf02f4a7b9226916b22d47d7860b1f5922d6306861120cd21661e483e72236233c41e87c10f021be445a462d8d6618b442c48e3806e00ec01e8fd9059e3a8a318c6311f1518b68c3803b007a1cbc31648e1879a0f245a648dd822e07f40c748d986fa5442060d3ad06aa204c3f987e08033006406048d780324442465c019225912d600c84b48f1b00643c648c180322afa456c01924851af600c86bc8cd30064334438380320e0a453c01921cd119e00c84668a8300642a048a58032458a44bc01928d1225600c94708ad300642b4489180324db2447c0192189221e00c922a8d0f0064343487f803246ea43bc01922cd21ce00c888e90e30064879486980324512253c019094d162e00c858a90bb006489244b78032439201ac0190069022600c8088814b029425b48598e5e429a42bc7752ae9211638f87150e361c34ac548438032125c4224207a2fa081c0fa8f4a903b05940a540598072016222cc04d08b1010619d80408ea301343a848198e9256aa3c9c72f0f251e163568784902b0fb4aa6480d81f254121fac3f518391f860b08ae28fbb04449d9455b88ea156a021c48d00850a1614292ce8f870394a3d47b781c622523dac73f246d1eae39f924086df1cfc1b747a784224daa1fcc3f925751e4e3b592668f131a74ac847858d8a44da3b6c753168d1ce62b587388ec71d6c5374761867638aa3afc7312951128e3b784a28e831ca496247278e56530a381c74326551c061f694ce8dfb1a84a5746eb807a4ff236ac0531b6d19de14587e0803b006424d82a922cd003e26088590fb202b4001800f003911660798676841b08240b0810f0aea11649c641f983f23e941068ec883f307e40fb8ee8875b1f0441e833b244a1a141d646b7803253141e7873f028a068c85c825b0b151aae00c84530a6e162c25387028d4f1d3491146838376159a280c68f0d2a1402336c98f0cb3288413489728c7725e44af82691345136635b84d88c4f01bc036823a81bf08f406f43738e7e0dca2fdc09501ca07b43f69169100a4b0c2dac5d7032116362f185d7155d160600c8580863b00dc18e453b83ce053222cc7e710ca031c00784588a4310cc23a844889eb10cca09448f806e038c3df446f81d603cc7544457810201fc33c437580321b843ad84690caa573443b8277228a14ec0a9858c86e317d42fd8a9886cb125c26642fd81d650ba179c039006e39ba177d0b716750ba6149816b034109ee13a8fa508323e6a13ac4250f5502de36082b9016e0b92117c21d23fd06b639f834506e901ee0bb8079824250c203bc167029901d6421883b0f8623242d686830f05011600c80512305010e2bd8989006211ba01fc0190b9e051439f837124821c8c343401d807a130423e920c80371a3c34f82e880331bac13a801b003a01e411780190086195c01f8a17134a0d945008659091e283201fc019007e06b44c9899d0036244435785b52636231c4408bfa80870064021803f1339010e03b80190b6a09d406189a5007f006c03a8079066a06b401f8043008a01ec36082e50d4e149427040c392fe4c6a03bc01b035a16d413a892d124a245435791232635018677c905705fe3ffa020c7310796565200cc1ad0036006448a89b70d9609d44e086b50b6a4c6c19488c71102144c376401f9fb63cbc1a9902c8033006c06189250a1a01d403d81ad097214842da80770082010c022807900323f5c7948353072e407a00cc22f0032006c06189250a1a1b2413a892d0d6a01d403d81ad097214842da801d00f2007c46388810dd2195c247401f8d6a1cc43bf877d098a115a00cc01b0186249428686c900ea01ec0d684b90a42006406e801d003e011403c827b08da248403082ef09e6006c06189250a1a1b2413a892d0d6a16d4398807500f606b425c85210032037402080431d963ac41798ed106aa1e14320935685df09d400d892d007e3a942628ce7124d030e28582ef0b6a01d403d81ad0972148400c801b01ba01dc020807909ea030c7588353072e3b62061c2ef04ea285c35a85b50e621dac03a807b035a12e429080c311f2189c17d82fd0c76224445f91ce8c77006c03a8079066a37a2313c275142e1ad411785b5250e54e44c144f584ea285c35a85b50e621dac36a807500f606b425c8521045e006400d80dd007e010c0228dc11fae3b2c74580c3098a23e48e688c7117e547478d82fd1306100c7e942ef80ea01ec0d684b90a4208bc00c801b01ba09d400e804300f2143417784f51b82371476580c31202189c7e993d31f8e0cd417b8fc88c4f1ac417d82fd2176224444c44f589ea006c03a804100f20cd41948f1089eb16d400d807500f20d4c27a83350652400227ac07700f20e82177c50d0d6201d403d81ad097214842da8041008601143b5873105de1dfc3be8457098a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ecc75743459cea3c0479980ed022e10c2051c28b001a014c0a292790f560db438b8723068643d414c90cd266e193420a80a3062e0d1498987f30fb60cb420f8e9b23de3b821a2c41f1e3d028e19381450146111498987f30fb610641a24415828a1cfc0e686bf0829111620c8f248147051439f81b70146159c21b8034868b3a849a78f7e8517003421e8327028a1cfc1a6828b068a05ac09b87f30fb611141ed81cb036a11844d68e79269e3cea230c40b042e1ebc7b64445828a07f420f8f56882b4f7c92b43459ac2358c4d28efe851700341a6828b02d604dc3f6916906520cb420c841f1eba389c81d905702ee26dc0da84451dce3dfc0f28df48517051477f83d703fb05dc02987ab06da05540ac8299219a4cdc11c934308c20222006c43d064e05141a6828b068a07f478b8feb26261fb43f991690fb6003480d8415080e0bb44d481cb036a3a549a78f769353051478b93130fda45a493c8723206e26a408380f9205644ec76d49a98476061492b89598ba21eca20ac21304323ddc8708eda83fb0d141a6816503fa4c4c08787ed0ff20cb420f841506fa23642f0814e882b3fc40e581b51d1a3dc4047863483fb0d140b2832705160514786837d06520cb420f8f1f039606d473a8f01011e02ac3ec81ff12b1003698987ed0fa60dfc17a951104de07f40068f7703663a540768634868b05141a28d611e2e3bfc0bb84191e4a3cdc10b8444868b10f41a68345082a26a21a2c32d069a10640b5841f026e1fb43f991690fb626ac1a28f57039606d473c93a51e750d1619389b1068926de0bb80f927290d160bb87751fea389c1a281e5042a083c773947d1efd0d160ad81550eb20d1494649b1842e05dc4d6815507b61eaa4d6c7750e7e05dc10b815b02aa1d648d091510f662c4c718907a935710f44d5840b042e1ec47b649ab8f62415a4d4c73f1c0e382480d8f53134b05dc10b840b02b605543ac8b12882b10541969017039606d474a8f77274a04444d1c7d90fe204d2222c73f02aa056c1a2853710ae1ec20d0cf0907863d22004c16927ea06843f9800910b611124d0d4330b41267644f92a92625266e246930e87fb176c66143fb8bb20fec5d783fd15dd0fee1fb83fb15b90bae23e82ea815f023c21980ae932f0474acc49938d221a84270499189de51043f5855a931b03bc3df87cd22d21f64a0e850b0159261e10b92028517261c1458295050e3faa145c9871fc20a2c801498785120a5c1498fe49307011c2778477285125fe0bd88c092f30c14289850f18850f0639483cd07260f049e8400b85ee002a3b4c97904061da24bccebb04123ce2106c47709da083231ac63501552576279895c92eb25d44bc8ead097e3a8a4bcc4c1098641824bbc07f072d25d682e8ea9098a41e24b8ced709de40324b6c4f109da3bc2443d00f1d523bcc82888871f0525ae225803492cf124429349658cba38622c0c183020e16021b0c73f06c1257e298859d0ac9235e02788d692bb038c106432189221332051c09d01460c8213ec17b053a230413e90f7294219324abc0392731254625c882e8fbf21ac3ef41578242055a4a5c10f27f11a9e19d83c70e621a9a4a3c87b06d522861f183c71141250e122827c927b3e0c3048f6e8b8b0cec19e8b4a8b67171488186950b6524e659e833d169924d607d808892673e6c8188611205924b6029829f0111249e94789258a26143c5f949219ee63e0c3738f88923f247c2f385e10bb6329248fc91f155e1754552491f8bbe176454c49158c12181c83a48a98a2630da443c2fb11f9211e3a783808f8f179c2f185df15111eee8ba91728f27178c2ec85e715151d565db833916bd0c5618a91b50d510f2e39883cb1761094e12992ef26251cbe0c484508d0f1a1c31944b58e522bc21d8c2b107f60ec2259c4b309691c062e0847e8abf1c942af8443002118664d58513143916b61c787490ec9152e35885130de111fe1f6874f07920cf438094a7117e33ca224c085249d06367b284c11cf5062e1eb9278802f06340c580170eaa24542e385d10a9214a42dc8cd3184a11245c68be1067a1e4ca2544498a521cc4a968be08573096c15c858a867f1ac428994bc8317005c48a85d10b8e062c2ea8cd2831724542e785c70b72063462d8be10d6a062c3c188c90f8a27cc39186b723ea2e340cd838d2a762aba0c5c9f3079a062a0c6c5d5002d062e35b8b8c802f24542988bd70b8e24542988ca50b9e314425089df13b627742e88cb90eaa46c42a185490a9614a42dc891f1702248446288bf0f8e16b40c4888718361cbc19f833d0316063445486150c321eec00b87f3108e04d46aa8d5d08fe1122397c72f248e329a490c6b50a62277c67986b71835247e29885290e1a0ce465b92630f262314653887b296e195c4de4919844e08ac11b81588eab245429885c7123232943aa8be09233245429885d5196e1d245eb4915922a14c42e385d90bbe3282443c3d1110d24562e385d1122a14c42ef85d9194524563a185c70a621c8c2e785d90bbe312493188bf211a24546098269179d245648a85e7153124560cd94d72ace2c423b3c7670d7e162c0cc80b303c11afe35f85628ecf1e34a9a808880b30acc3b34007854e0a8c17040058012001c002800300b24c02488c0e32749242e01b80ed210d2426024949908f2) (ReplayFast.packedGroup 6 0x3cbc0b48ea9052a03c41a681e30a9e4174343c0050902255a230d0d9069a11841b186869353003497381bf08c1268e83d860f21051a1e0788eaf1e6e05a4195800512ae4bfc7ef446188c243620d0c943219a18ca089c2a30c65026e07683c28007044c2e8809b001a0c9c0a2834d0f66436407881a11242000c145ceaf05163cda0d0c00d0136044c2e887b321b203c40a2834d0342000e37382951e5e3aa483a81690005068608981c30ba21ecc2324113801a044c04d8145068a078a04dc00d013643640d081d708c3119422cc6e70846411a0d0c00d0136044e86c84610dce41d430690788137256404d8145068a077204dc145038206fc04d92570a6a14dc12081a1052a1b9c92b8531028a31d42b093f7001a00241a6811308b21a1c23d88b51e860cb41e148b580720a54078816924911a1e45a90648343003434392570a62051463a856127ee00241a6811303411186230860f0c2241f2230d0770c1a41ca22ccf0708463c720d0c1a1134600e423081690fe60cac211904508b241024d1c4231e3d090602982408d0f03c407a8fb8801b0f5c0064653826e1f840b68f6888c304dc3f0816d1ecd111633189568573039c0768e66829f043c0a7411382f21182006c1450e7e00342e7851d0226041c04585270e4601cc31980090572433a089c00d0b9e17440048145069a1a1c0ec8113092e153c29380e101fa1ecc4d184451352270414a8f4b0ca63eaa4d4c03902d2119409b82950fe6016c84384811d463d844dd8eee934708bc5ce81f91f4a3b2474482fb0911044e343800d0b9e14740a2834d135626a44e3926b12ce038407e811305e63c2c4d189b0938f1c548448016822703c4089803902d204dc3f98465052a016c84384871d563da44dd8ef4935326ac0a2868703b200342e784490a3a00241a6822f1352005c935896701c203f45ce8f0b1f8a0a5402d8fc11d1205b4243895693833d247638e8701ce26ea4decf6d03de3be24d1c29513463b0c75a84870785268e14a80471346121c7428f451377023431a49b19f7e3d2476385710412323a120c895006a090431949ab92b200324d4c22f285a11824d1c9a3026e1fcc843890b01ce399a4d1c16d02c23d120d0cf8f1f7e3ec423c81a08d0f003439f81450146005c512848b2a921c8c3198073219a1346a6480b30b1500360048327028a00340c1810709a6078426884970a4e433c0cc8197283e14c41cf807105461a1a2d7cf3713423db2268c14509a6041c0c1925718ea158439185310922259c31984b70a4a134415193f70112013ca4182e689a7041c2d7814524ae158429a849109a6157422a400d828a078c081800d0b5f125c05e852688cb3f14211904c888b3c2c089c4231e4100360a281e324ae158439185350922134c39e84548013051439f834d001a1b9c22280090b9e044c0db81cd039e49e4391808b1e2a3dd474984318222268c9a7411380121744222800d0dce044c3d9902c822700242e88445028a0d344d2811303861ecc7cd8f191d2e3de4145d3ef24c9044e22281131f36108c80c411392b200260048445001a1b9c973902c815701342d74009888a05141a68009020e02ac78c9035007e072c0da8e971ef203b4088808f026a1fcc3ed80ad280212e44b39022815726ac004c445001a0a540a2834d051610c47cd8f19206a03c40b481370fe61f6c3069031092e002474b927f015612e4046852701fa3b72004d0df020606fc81185271ef2120425c80088007121c09b89570fe6000c0894445801a1b9c0a2873f069a11140b581370fe61f6c23289a90b9e06dc0e681cf24f21c8c045841f1d324d3c7bd49ad8dce0c9c4d849a988ca11140b5834d026e1fcc3ed87ed22d200343738327028a26b44d4818506520cb420c841f137626f41ed81b50f6624849d28ea8937b078481c8e99042602ac11d808d255926ee0e581b301fe40e47bd823b043207946fa8ede935326b4232844502d60d3409b87f30fb60034373832724ae26a43919279039606d44d8cea9269e24824d6c46507ae00fa4d5c345007d1196212800d08ca17444d587b321ad26ae23285d1088a05ac1a681370fe61f6c21289a51356070c3d98e89269e3dba4d5c4650ba210943d9841f1f4126960a2873f03ae028c391927888cb109400689a50dce435c1a284649353495c39187b307b649e24d2c3d70515194e24083c28c9b03f44b34465883e3e72230c12102b11116212800d0dce051439f84450ba2173c23281cf24f21c8c230808b820e022a232c7b31e1511161eb8445001a1b9c0a2803f08c3107c78e403fa4f21c8c92b81850e7e051435f85670e2e041c86f823b0a4e07840cc803f16b21682222c145084a003478586e71e0e10c6145834587b61eca145d2790e460a2a045c52712ce022a14cc64d21ea194a145c1450e7e078c86f8566801b0f5c00641fd8206149a006c00d03fa3e64211901683fb00347cf40a3944a437c045c4970ac900360a2834d001a028c78b808b039606d40e78e951eee40cc0768111011e04d43f987db285e500425c84c3204240ac08389668117051478b805324f20db438b872321ea0a6486681fd082a19347a98e9501da18d4045808d011e225476d8f7708ca337a051c28b028a028c1ed81cb036a073c1a293130fe61f6c218934f0f663e22218c1cb07b6)) (q (ReplayFast.packedGroup 6 0xf5c05c808109a600fc0039250810302e4004855d07ae05140f192570ac209043918535022618cc93c818304b60f5c0a2873f03c2540422a807301021d9c11d41e184b605141eb81e10e7e2da416082130ece1b54039885508a9078e05c818500064b9c0f1853713463a444e0839f017208ec07c83d70f5605544ea49c180064b9c29b89a31d2205141eb81e11e2602e4108820f13a1268e0a2800300124b9c29b8f1303c602e40c2855d07ae1cfc1a681b301fe248411d89a30222096c09a87670fda013c8b489ca8a6f078c97380b9030a00242ae83d7028a1cfc082833516d22304159853703c20844109819d065e28bc4d1825b0ece01cc01386d510aa11542b389750a6245d44cc49a387ae051447389f08a6f0f5c0a280bd059e27c20f1d2e701720614004855d07ae1cfc0a28003069a021c03f825f0226278411d88e705c20db43918fcb1e2607940d984b70ace268c7b98fe7026626dc95a915b138102e6004855d07ae05140f180bd017209049ed89f4848302cc05e83d7028a495c2b085350a6e090422a807309a127d61eb814503c602e405e80090aba000c97389f513e20b3c22749f79f2a401c210900493e31cfc319836d0e46061c2b386bf13e127d64f0844e93e351e4044460b8c1640424f6c9ed20f611ec83449ed890a11dc83749dd83fe38ba4e8c9d10fb21fc49898f5093ab05140018f13069a27544ee49eba62604dc0b68f4e93cf3b5c9768e9093c30a84153836c93bb4c4c09b816b1e99276e3f687f322d21f6ca0e89d98a1a511a4eac7f30fb6274676b900f2892404a4c1c6411305272e0c288c1047607944e0d00f1dae510480649ad935a03ac0798e8e935b3a040778f92935721a485f46638cc63afc0718e80935326a44d689aa9363144c2878a78935b03bc0748e6693573a0c0718ec0935303ac07980e51cd5268e041808713423d424bfc58b0ace04ac4b547e19ede3b240fd8f4a808b125c7ca8f131dae3a447a887e103de1fcc4d087db008a112245acf951027180c80947c39de607bc7b246f182de058c77e46ef8c1e404a343c9790cc230f2089c145022649e233ac6df0f3d198e07580e51cd118d67898f511d2218d40468ed6808b12e4a23400987ae011421880088a8f183480844f58de219f437744d9a00a3e5420d900888fb40347898f7328123d42227cf95088b404c097c60f201d00260a2873f24f20db43918008801b3a2478586351e95000e227847d000604bc15590d5088a0034914801688fb000c1eb804488cb0aac928444580061114001812f055649ac24a8461a9820e7c037838288b30f5c319444f800611160978431830e4cd2211c06f073d10562a3852685171a4c35284e2825f0f5c09740b1851619d203cc0790ce202c484d40798db601e21a2cf191eaa3a5c4dd8edc835b0c9c0d6432d88164a02145c6db2a3104be001812f028a0db4152849b198e19ea13ecf831f76079c7b241ada372108c20f8f9a825f04bc0c5c723031504be001814524d64c341eb836c824b40b42128fba816301c4227889480f31c5c24a9519112a10dc22792150ca900361a2800c80d351d42c5400d800600344ac8045263213643d94045828a495c2b08723261a18ca006c3450006051493c836d0e4625640a2873f00134c342b34003864e05141a6800d00d24b9c490800300121b9c7978111026a1fcc3ed89ac80130d3475784311e6d000e0068069064e4b9c49080090006060c0a2834d039a072c07f80450dce0a547978039022204d43f9881300f23d940b08125025e0a8c46080b120d104be8238f2f0e7e18cc22c8fda824b0114373814525ce003479780791eca012401c829500d20c9c490834d20ea121c196812e80f30d3402286e7028a4b9c0068f2f00d20c9c4908111026a1fcc40980030396073407f800900a201e40d682a3024a10520d6d0471e5e18cc0d6827d1fb5011600180ff039607340068069064e4b9c4908009030605141a68f37022204d43f9881310b60a2c022907b01ea420c7b6846105462304837847709ea0f0c831828709261112230d04d1e6e1cfc3198fdf08b31c8c9d686bf088b12dc8e0404585160d340a2800d25ce3cdc03483271242044409a87f310b6204c00180ff03960734004818300a21114841804508b20a8c9ef897f092641bc27a906288b3413479b8633035a3f7c13ec343275a09f48e0404588e611dc23e8045096e41bc83182a30af64fdc0d694a0888b0034973907a851700349738003039a41ec841860b210102c619680aa80f3060c9c0925680d300240018183001a05140db81b325ce02c437382951e5e3aa407680791eca0f0c31a847308f6198c046906900d23bcc02a8fdb01f20a8c04440b1869a3abc79b80ed20f6420c26180b10fb21fc43f081351eda0434a1842578a2a0f0a001c00d064e05141a6800325ce436407884451242095c0ed854f05161b9c14a8f2f1d5241740b4868684af00349738327088a248486c80f1000600240a2834d08c21b9c14a8f2f116a499483487ed0fe645a4409845906c63f6c2328f650786198c12b44658af60ca420e87c320a23bcc110935a88b3003497390d908b2118686c846503ae268a222c00d25ce43640788003001205141a689a908c21b9c14a8f2f1d5205a409b87f3102626ac1b18fdb04ae001422249ab828a) (ReplayFast.packedGroup 6 0x2844668a24822702e400485cf0142147427480050002000c0a2834d134a02be7ca8f131dae3d44748865303de1fb4052d169283902860018005000202e404ed0111f2a184480740798ae21e42034c2071dd23e940f78f5e800b02bc15392510009006e69184891a8d001605782a7000200242e785c7028a02e400d804f01f60cd41eb8383061a532403481d9013a162c9358321054e03ec19a8313061a5394099865108860044a64804f013a162c187873f069a01e41ae80050e22186c21c80a510d2035c09087a50b0a247a002c7251b62348c6b38e6513da11bc0028169031501e6a64804f013a162c31994f70e2e4af43d0858909fa1eea034c30d009e173c2e38145026a0b5c26880a124d5006e00080090b9e051439f807900360c8428e84cd0aca0f5c03994910e361c8c319806903b1006e05782a7028a006c0ab8113263e0f5c39e867a8227055c00d8079017202bc00080090b8e051439f834d05da057c08985650e2a1c7c00b911303420d8c168812703b1057e6d88d231ace05a46a381e11ca1055e03c89a9017202bc15380010012171c0a2873f03c60d8c0ec815f0aca1c6c38a871f0a62005c120833504b601b42c5819902ae24540064241a22651b436f86fd0c35062e32f80b082bf057c7c294e9015d057e05782a7257a0bb422180110012152403c8145015e078c00d80b90002173c2e3873f069a062c392834d05da062c02d844300220d8c0ec89a9054e0e7c131808502be04cc22a93ff13da00b4018861b06221b7c36d90ed0eba06bc2b581e5048239dc2448eb2848302c4647865f1ed9078e00d81a1828a11620c5cd671a46351c72881830ca5006e03c80b9015e000400485cf0b8e1c7438b87210e460d6c1ae926b0036044e24a82a708c1006e153839f003653dc2ae817927f63e1435481330b12140433a87ba80f302bc15380010012173c2e381450e7e443c09a80b30e4649ac05180790e461c5c153910f0aba044c1cf8133010a05e42c493ff29161eea034c71f05a2096c034413583ae0b3c31941138e421dd4887855d01660b1416b86df0d5210e49ff8073112902be39f8145015e00242e781cf24f21c8c045800124d61c5c1b689e1020a07342e385d1069a0cd466382d105da04cc3d9930d244227b40d081e30142044c09a8e771e623cbc7598f191e5a3cdc787803702e6260a050c7210e3a013c1848897014104d609a805b022602c209ac16b02da40c2089c1130a2e3aa2089c0ef01c63bca058c039272d02be00080090b9e051439f80af0642062c2b240af828a00240588001069a02e41eb89e124f20db40ec872324d602bc120813502263c62120c7210e3a013c07d809d066a0b4444a8439061104d61a681450012000405880b9015e05a409b87f30fb611bc29e80b90012000402d834d028a02c41eb92790e2e1c8c935836d261a02bc0b481370fe61f6c01c846f13c2173c09a9087198e04cc14c81e38342197c7ff8289206d02be7dd8fc11e163a24057816d026e1fcc2899302831b40b420d9050826b120c2888ef5288e3aaa058c1d7059e0db2057c0ef01e63a22022c2ff0911003e0b5816902c23cfa000c0090b9e000424b84490a4e01fc1cf80010012173c24b852701fa0384036807f099a147439f81450a86022c22480a30a9e000c1a68959001e47cc02286792872266c6f9875b0db24a3444b84ea801f40547ca900520163c4c02d829702d200f424093968003003c0578465016200242e887b3001e06dc0e6854f000605141a68f131d22248408881350fe61f6c42d8001201d02c600480af001e073c0a289e124a102be004800f036e07340e7854f0006051405780b9200e403c802900b1e263a447b987dd01de13043f440af8012003c0e792790e2e153c0a2810513c20cd492380af093602c400e40af8012153c2e8800f039e051493c871713c21ecc0828335030a2da4a3688e311821eac21e81b7039a173c2e3834d244227b44a181e3015e40b4797907b1d5241a40b58297009a255a057c185020a23044f6818d1e0639dc79580af1e5906360c28105118227b40f2818d0b3a056412080d70f75090602d834502d604dc3f987db210e0a5c29b418d830a21dc4d080510c323d840c6863a83c7002417681e5036e07340a2834d00be145c8168f2f1f06417475490691ff20444244892311b23bcc4db818c801f051400180090a9e491c00793190ba21ecc0f18f13069a3e540b481370fde00e4332866b202a403c1208fe68cd7061c14e839e8ccb3e54079900e8cbf19ac332865f19a914f675491ef1de514de75793b720c5078e0a283d713c24c94007c0090a9e491c1eb814506da097c944800e82271084790400d9d923a24046800c801f0f5c001800f017227da007c3d7028a0db4004854f0ba20d3416787b311c6003c82e902d1f7641ec7978ea902de11bc14b8481000a4e62007c00f08de078c78c8e771e6e044c79541e382d204dc3f987db03c64edc811957b207d003e7448f0b01de003a29ac04f1269000680a900b090a130400093e489a714f441742c180a60222120c485106d078e74e84211d2d07860c18136824f51b436f8126801f3e9c7e28f9b1d123eac7dd829702d6003a0c1c7ed0fe645a43ed89d925c9044e0b782970902003a05cc959001102061bf93ae807f08c43b440098012))) (q (q (ReplayFast.packedGroup 6 0x27e619985ae93cf06fc4f346838a6204cc34149e7837606d49738619043a09ec45a48eb9d5a3cd477b8f6b11d6227a4b8d00f12e2279a4fbd37b084a122474b49f5a0123d441bd900493e3087426cc27b09b127b607e915893d71b041ae84e480173e5476480e7001513fe04a84fe93b7180c7ca4837906e162209fd0051e26402409f8f508b133b249768e88825f04bc7ca42e98b123ecc7858f9b1f763dbc23b82e88fd340d4809841920a91f8636a89210de21f8497d84c301de1fa2031cc7b1906018c64046fd8dfa3bda4eccf2f20a240b409f8f6493ab53ec31549ad8e764482058c0b1135927462ab90df03b50ee62a2869b0ca90986130843886671b0426f84cb261a0b92198c33306620222122c6e1290626ac122831e86df10241134343889615141a383490772029c01a4281a66e0a041a1836e939712c4a2b49c788f6027246cc8d91ede07fc7a549c18306420c757906328fe3be246cc1ed11b126f60e881ac935b319c63049a989364dd433841f183e219aa4d3c10722b1269660783c716f1268e7c88f9b01be3e2a4c9c49b2139260e0fb81f31d7125b64b68cc891732de45b88b77167e534456540f583f61cf2074c0e901ea3b5a39ec8b90e790a5e14c86af052e25ae398866292bb3d2c1048ec892b340dc8e1901492af070c0d6494381da03bc807447d8cd61bc423e892312da130c37386e5188a2d841e08c42926b4b9c019461985721862491c9ed1eca3aa4797906912ba3bca260d06309823aba331c6af28c64c8a15cc2b90cc5247e240847b20b5238e0b4816f1e31080e1018ef291b307cc79e48b99eca3fe41be902c914326f47e248978936485a434d1dd0305216e7e286871f7520de7448fc309863eea413c0e501d639b2040d0091ea23f9c0408f1280173e5476488271e96002c7c847c38f863eea413cf9b1e960df47c847e182c205ac7aa47a1894a522a270c7a120290ae607882b888cb1b04232854f09c11e267578f371f8a20bc7c444e789ce1e223d5cf6d1ea21b9c7b247a19fce19048064791817a076a3b4d4030ecf1b0415a82e48ebb1a3cadd473da01e3fe48168f651de6039c0b2800a8e3b0dfc1be901c8e37060c0f187e08c270e3499d42d185320b442de86128dfb4bb4756434b934e16ec4f7424794160d2c123831e83f73bcc7c181fb1ec906b60d689f684fb150c49081e704fa044c3738f6c8de33a4475786e71d5107c62a1860f0c7507ae0f58f8103e23cf20f5c1eb24211b6e0f18f6c8dab3c4c79b86e71e5d1afe4d881248ceb26c47c18f651d52045c96f466ba0f2404c37390828ca31f843288ebd03de3cf2332d2ed1dad0c0e19483028cbf1f8421291d88ca741e47028afa8ca307a40f38eb882af055c54285bd14f918ee092900e8c6b3c2c2128f188227044c7b946198c3218d230dd29d25f5186600684250689150e86c8f948907120c2a885430a9e264c392448380ae120a255c6c500b9029e25580a6821724b418b810a8c27197462944eb8d7e13aa26ec6910d421372308c6910d421392184c4a712d60c222c5c30b0669162602680491e8106860d084de8a7f0b548aa436186c2022a29ec2990d5e184c3c145378d764dd228bc2a90a691446252931489d714cc29f91d72b79138e16282d70d51134634886a305cd125634a925e85b71a3cac140b18cc2197462e400f8162003a02cc6bb00b20b92163c2c705b5120e2a284de88df0e345e444658d82138a230c81514a20f9c53144598d8e3242220c73b254910e639d882688372dac2de8b6486db129c91342dd8a1e2f2a164c2dd05910d7634a9516864307d44938afb06522282184c0350b161102168c5bd0b82315a14bc29705a2231c45f88810a46540c02e937316a90b468d293d117250a6645c8ced19ad0a5e567866115a5057e3989322805700ac0af4241807200f401b8e70811750dc988808a840f00041cc41e38462060a0f0c1e303c1003e0078efb02ca3c120fac50f2b61078e07889ac83c326b407a80ed1d05077e1948afa8343125c20a418b8d5e0f020c1c1831566197455841838cc22aea0afc02f035d055e2dd85c1155904d62ba811703bd02e654a8a8f1526290ca358a8c816305a437840a18652122204ec08d006e45ea045c6230e49005e247916925c900163208b448007014c14d808880031cfc0a28003001200040028017011602e405889b70139022e1a68003000a0004004873f028a005c05c80b1014206dc0e68f13201e3a447b989eb01de1fcc3ed808a8163173c28e80fd12ce271c2b2408b8a2650ba00bc0090b9e051439f80170172022c09a80b90012005c0db81cd000a00040018145069a40448078f1300b63b5c7b98e91090605b40778137030602c44ed82ed050607941009009257a10f420341358172005c00485cf028a1cfc09a808b8116271c28e41358172002400b81b7000a000c09a8ed71ee607ec7a841358172002400b81cd000a00040018145069a403c7898ed71d22276c4f540afa83a4b0c73e4017815e02e400485cf0142147427480050002000c0a2873f069a00cc00b926b014640447ca8f131dae259c748816d026e01fc3f69169283a4b940f281f505da402420692bd0879049e7ca8ed703de3d42089cf9503ce3d42057c0b90012173c050851d09d200140008003028a0d3405781130012) (ReplayFast.packedGroup 6 0xb2ca4b892d07a6241a02cc99b25b6113c35f83c103f22c4c39d867b0ce2225c14f90dd081d00be005817b0012442c005817b0136266c2bb92e700120164a129423038e01fc22b928924521cec2b381550afa00bc0918b1307721de434d832d04f1026e005817b0012442c973800d001619ac0158577001216c4490831f284a026c0ab86010405026e005800902f615f43b987372b6d00ae005800d001202f40bd857d09be0a2c2aa95b6801b002c4cd817b0afa0024050851d27b603f406a800d0cde1cecadb400d8016266c050851d27b603f407092e72326125c0fe800d0192002494c805100024afc04d81bb024202d40fc83b7081a00ac4d540b580b6055c45a8fc31d5a420c77b906d11c60a544e340a1817a002c0bd80092216026e94c8059a406076a006d1810e6e147432993da80174b9c004800d001602d40e59425030a508c0e381b50b3a14c4000807f01c24afc050809b08ae4a2439d8567261a02ec0fd80db00b244e206dc97901ea0d1205dc0bb02ae04ba05dc5a3216219d2050c009016a0004a1192bf00fe16740da81c7030a50940e5800d25ce482c05040b5801600349738009017602d424d859f0002501c06d81bf03a22364093812f9ed6268479a412782ae04bc85886be81b70004a03865725ce002406d81bb2ac24b9ca0381e1048a183c7a58f951f363c2c149825681eb0e4c0fa40db8002163c0ed855712ea23645418a850316290205ac00d016902ee005800d25ce00241ed920b016a126c33d8671280e19a414f875b214a1cdc34786550d06236416e40b5a5ce0d72005c00d25ce002400581cb284a0614a1181c7036a1674000807f257e42cc050d289013719ac17287e103f5002e00692e70012026c24d859f0002501c19981bf03a202ec05a90b3001e24b433480db0ca203d4ab0860f0015026e00692e70f5616742cf809b037e074413e89a10da9026e25c81e109be1bc42ab86d5260a4c4a006d2e70012125c94c800d0a3a07f49ed807f01fa000488080a121620f740ab81270cbe06ec30c400d892e00340e885310aae04f42ac813f013619bc35c90ab034213949ba806d094e1d6cabe409b801a07442ab8511092e003486185590aae051429881bb03a24b9c0048525238e27b495f89590e3604fc3ad836113d50036006866f0a6226b2006c791037e4b9c00485310b3e26b439e849725161d5400688d709f21b6c1418fb31e963f147448f951e1611ec04d400d857222840f1800c8eab060c2d7473d80021e440df849725ce14944f692bf0c311b6e0f986da8e0b4efc76b4669a51219a433846ff935224b489c46e5a77e3be2337c6712512471c334c29f2271194e3c580fd19b507b62a181ed124118ee3ac87752b8516362c68793152d18d62e786688503472c140458b8536162a211c071084517162e287548c5f05c4382453b82c614ea247c047091d0dc62f7837089530f2437f414f82c2053a241cc8711950c76075831c88fb1cc467a44418d8a339a1fec6c1114d081680482051ee50f066d881ed1b290dbe25c86fc83ef07cc0fb8eb6808b011480440619df23abc030848881433f0c7b5921901410d76335831f8c06150a16ec9b10c75034e3c983fc80c70fbc069400980c600241cc40a19d5a404c0508ef6819342c4ac0851c80c7018c0e880c883bf15f411140c980c6072c973956125ce03242ce859f03be04bc13dc1e504f618d411089a11e9607c62128f5483bf279c97380c900c6163c503831f025e07c4092865700121b9405e83d303be07d449289792a8e0f0404b82dc863f4b9c031873705be1e2a064c0630b3a02f40fe406380c6071c0648259a5ce091e84c8601048b180c7dd40c980c6279c24b80c928e64f6c28e806d01fa089c111857d023a15dc2bd887f0ab2035439292e7076a09148c9840881ab1a6c35285068193018c2ab80c90a2227b2064c9e700c603542ab875d0f66071c09f91070c22089c12c8009027a15f406483b5048e0dba12cc06313ce071c111413f8d261a9427240d5a5ce4602031c9fd25ce16740f280d528e6018c10c821513b218043f4406393ce167c2ce92e713fa035411c925b28e606540f2813f00a2563c2bd8089140625b4329831f04b20c6c49689210b4a31fcaaf826100c50c7e4b8900f09863a4212cc1df110d04fe4f3859f0b3a4b9c4fe80d50472496c00494730a6207942b58259027e13a485088eb0ce20b9209fc59f0b3a194c09f82e484b3079439d84410ace0964274832f11d60b94254862f140109662c7865304b211b4460866f05cb1b543f089a11ec9096623e813f925a180439e40d593fa4b9c2ce859f03ca03541728219042a276412c813e85cb03544f3800909be0a2c2658057014e0b949b4822b0afa15ec0a9848306861da418442e581aa132c9738531135a002442a91072a8a0c7c1bb835d08c9096637389f881ab4b9c4fe805713ce269c2528259009e035427d84f9042a4f8438487110e2e0b1c3b3897e84b314c44d689a70012282c8c981070b3a167c1e989cb0d8210249b4822b011215ec0a99483061209641724a0b8d820acc17283772b4928267ca8e911e2620bc7b94a07865e15ec11146539dee3ab432982ed091128168b082fc94070cbc2bd822a94030b941ae869f0a0527f60ed89e78376279c10d821125ce087c0f2827b027d)) (q (ReplayFast.packedGroup 6 0x2de43098c0e817713043c4409d9dee41b483c84ef11d5026e25c896d013620da007c3dd001d00be39b87b12321003e00484970c9213340659299005e003c25280bb285a1ebc25284e9001201a4089859f0b9e264c861809c822711a4085c6d90a0d032e00484970c9200bc00784cd094a032c05dc4f909f602ea065c229045503267b68fc50dca3e2205dd3e10e2214fa017c00f0012125c32484e9099a12e4973802f010606147c2939305a614646c08db11a461fd46a340b583ee3b12017c009092e192426681090b1644e400784e9005e4a642e78993218602d4187918909f60b54a3340b5801602763aa81d10aae2702035c6af28c61cd2017c009092e19248c981090b1644e41ef84cd0a120c9c1e281e500d608b40e781c70a6226b401785af05321abc215884f109622043e086ed27a246943638ce280d7002424b8649021213a426684b90b9e018422d82d505a6274420a406183ca088c0df80b4801f0f7404e80612532002424b84cd0c92003ca1687af00a2042427484b905aa02f4161806b09ee07e405ac09b0b11027600484970b9e1332030c5770012125c2668649094a55cc007942d0f5e05ec0288843054215f42bd93770212000c44784e90972142419383c503ca573405e83d707a602740e782150dfa141c03086c321560a6414b86630b4a1cc43948b88813b002424b84cd0c920b0c05e82d503ca003ca1687af00a2042427484b900d613dc11385890386026e30186fc80d715a46d891851c1d003e2bd8009092e133432484a5001e1dd48c9879b0a7d003e03583d3001e1032035c30f217d00ae198840c801f5734aa240098012032c004800f0056362c24b8a25039e01ac0e1856b1b2634846d780bb1afd01ae007802b1b1600240e78497144a004401e854f0d321a842b5843f03aa3fec25c8df11cc636bc6b28e4301e212ec48f816900d500ae00481c30012003c30f864b093647cc496861d284222ac0ea8e0d1bc2372c6c980df1ac9003e00481cf0012070c097800903ae02742188009013a00ac2a9856b027e026c33888d9001d026e09f8009013a026c01585530b9e167c29885510ad61d6c09391930cd211a489c81e10936003c08982e903d603240858724801f003c05a41278ad62364093413f8012027404d802b0936173c2a78551133604fc29b8670827f15442cf8531093604fc89c8763065e0344496413f8afa0b741e090eb0e49049e4d8818a8057027424d802b027e147429384570a624282090c46727c100ae04e859f0012154404d857d133600ac0d0851d01aa56da015c5510c7619bc2a7859f0b861ae4091851b005502d60c58513024e02d40f8804903c2062c28a832b084a22f474b409b8012075c0f2809d093600242a981db0b3e026c78589a11e95026e00481db013a10c42cf849b0aa6026c090856b03ca02d413d8618816b3d447b98e911e2602d480741db813a00242a9857d1336153c0f381db1f2a3dbc7d98f0b1f363a247d58111009a05ac14980ed08ea1f3a0edc09d0afa00242a781e703c6076c110827483b702742be80090a9e079c0f181e503b5078e2a981e31ee63a44789811127ea134c2fd81a126f5079e98c940706c60d6c23886932519078e25c8a08834303f49ed40dba2d21eda04dc4b903ca15ac0d080db1f2a3a24076809a81b7036c0f884251d2e02ec7bc41a183ca15ac0d041db865227da0d0c1e10316182404d418b9d523d947dd80bb1f05042e1da810b0821026e7858e891ede026c7a541238246163206dcf5101b63a42093c00f05e63eec7ca8f0b1f363a247b78f4b12020a4c02487d905d61fc47d593cb0c6103266ca81e71b01027600481cf019204fc28e928b09d24f6c07e80e103420794004854f0aa204bc24b8553144a14242dc83c50b1e15ac0e185d10242062c4cd809d0a7a049a0d0c0c9027e1474945812f09d24f6c07e80e10012153c2cf8551092e154c512856b0386062c0d0899b0246060c09341a1892e23643aa418b8a3a4a2c24b8536827f173c00441238afa0f04adb40c98012153c2a9813f0192266c97381cf03ae150c0f2856b03c2048c10d896d0139048e0f086f10daa150c0b480391242134c3048122827f00240eb92e70de2032400485530daa15f42a7859f0aa2070c0e789210a8620bc71c95b68247048c83d40c98012075c09780090de2070c0e780c8825f032c0044125ab4e2b12035c04d0f9201ac40b886b02490276093809d1d224034805812f1dad049e757906f20c604bc77c409d8482247c14a809d024e05a473b8f2b1d6604be2ad808d0fd6031a093c05b0f9a43243df87e510c2031c2ad8eee813b016c7968ea71de205a404e41258866111c22e4123852a1b9c83493290fb2107409293a720a208bc4904121a7b603f411140db9ee6045c29d87fb0fae0bf425c93db0a3a03f427487048177045c05d853a8193150c2b581ed12421eac0b18117029a02ee9ee87fa816b227c2898a0481431f5c17e409b913e4584a174059822e14ea004d2e70012187c30e80590ce2362a02cc0090022110c973849700b2072c308947280b3397c3018dae805f126c2989473135a19ba015c49b0b3e1cec37f400d8b1a002e4c1895c80130024005817b02aa026c005817b001a0024973899b005600bc0e5857d0002501c0df859d00b2464c19793ab01ee) (q (ReplayFast.packedGroup 6 0x3caa1aec28b06b7175c05d4139a45e4ee409c43458a62122c24885830e12257a1a1c5e30bb231fa199d00f201a3b5c80589911ee50cb666885d719350c86179925284c32cec1308af685bf0bd419042cb85960b7c35442f38e121c342c340bb85e602ec23741218eb60482195c3ed0e9e45b42cd432185f63b3a122c3e704890c7e32e8661164d0c4e245852486173f8c76a430396820e445bf41f583ea2dd2179c0bb16ed0bae17586010bfe409a175d02f0c0a40a2174c48b28e50b963d98a2e85bb0e341c98bd285ab1d0c1c9833b07ce4d248ab42d18312492a161c3e1071a4cb215cc5d505150a6639685ac852f1ab44ea428b85162d0c1c88b88852b0fc41f68adc85270e6480e828b87262e241c68bdc84fb0e445d4427b8712550a13cc58b055253e213ac2b107c60c0a115c3e1045509161f88ad684571ca412240758dee0f9c03a88b321f608aa130cae504d22ce212ccc2d1931095e420801e848b0cf412291a684a331341348bba84931b043554245aa5a09342b688311031090644e933c84570ebc3454229871a466a113c3e307f1089682485711eb107de38981f684470cf491c88468407185439592c680830f8c0204017808e005a0f4c1e925d907f641380e31d9107ee1c9838d14bd07e60a08145072d036e9d7931307d2036c3f641f78e161c8438f855e83e34e2c22489770a4d06360c683c9079a28fa0f5c1f1122a07aa0f8c9151f8107b604780951cd907ae3028fba83cf0444a2a950e83c72e7480384172011078607184ff26c64fb20efc37b1039024e83f8f6b0ae641b2048c09301221a320dacc0118d609a45e0412382462b120ccc199036906a60d4887083b70f945db418d94ea0f1c526412f831a04ba0dac1b50c0e182483841b59f7a18147db41998bfe180c3008fb4831b17fc3018fc083170fb45d7412f9f86181c83f412b81fa5752091ca7504d2298205bc0b70611044e5f08097184904161828c37012e2faa07dc011098a12fc68c40f58e860f9c19d95b32121037e07e852481bb061c89940d98b7a3152065c4fb10a903261f283ad1096493205dc39107262cfa04dccf91876025c5f8400d8bce0032035c04f00aa0cba031d06d23323ff2030c0610bb6179463e40619552175c548402d983e2c7c8ce8bda803f0f8c999400d8bb22aa2004c00d0d22002497390a4801300343508691001200442218ce10c3a007c3d9922f23261a1c726401f8c3a187c3d78e4d01ea48ba004c009001a0b341e292e7003d00ae9ec8da4803f125c32484cd1146094428480110886187430f870b064e464c8c88cd90d8e398ca8682990cc601ac39485bd197d00361ee800c801f511c97587b6801b0034015942d0f5e002400f8127001e16742cf80c9009e00b41989204805b0024093942d0f5e0324027859f0b3a0cc4004859f0b3a049ca1687af019214d41508517251603ec001800122664eac06c83d30872026c016845500c207541234061824e01840318f271fee40747ea80df1f01018603080bb019503262cf859d09d200242b5832f03f215ec234899300c216bc0dd80c880c3264c0c1873b048e0b342a786388057002400f8127001a13a4007856b0b3a167c3d99193025e1b84187830b065e140c89c80550af615e434a86a5132600ac030800b076a03242a2886881371294232401f801e007c0e181b50315007e0068009003e035c07d8335053644e416982d505520a9c98f82cd1f0a0794007809b0f66098406e81cf038e08549a085af13b203d628980b081bb091c0ea80cb127a18244d18f0a819706347dd409b801a007c06b87b32326551200fc00f003e070c0da8258803f0034007832f08d215ec246805503ca13a4004856b215e281c0828185039e072c0e386bd003a1ecc2d788eb05aa098414c93410b820b42006c7b30b3e1674004801f013600cc006409b809e0cc4842400d8012007c09387b3001e026c0064061876e00aa006c009024e003c123859f0b8e1544091800c803f1ecc01987b3001e018400f809d836a026e0e18246803f07942cf8009000244cc3d98327078a163c04e822d038e007c10a821913b2044c0fa897901ea1d0c2179090803f002404e81c7039607943d9859f0b3a007c2bc857d0eb6264c49185af059a10e4343401f8b3a167c004853116b2007c04d822a803f00242ce809d0a622d6443b82a1003a167c0e3822d000244cc3d9857b12da0f4c13083310642007c45c409d8f66002404e82470012167c2ce85350542145c00091330a9e526c00480cb044a42d4aa240cb8442216c0c681f50d0e0e744bc409d8b3e14c42ce822703be2d6404dc3312a8901862cf859d001202740df81b50332018402780fb06620372030c5cf09721ecc007809b0af215f44b680608137173c00781e50f66167c298859d00122d6404d83312a8a45fa04ec5cf03ca167c298859d001e00240c581050396071c00184e709be132c859844b294602740278535042a0a840658717025609241b640cb8c9e0da204ec59d0012167c85994a30b9e1ecc007856b019615e42be89230c020272065c00f0b9e167400494a309be112c14584b900021ecc2cf8531064e0f145ac864f06861164236896d06621bf445c80cb0c0225aa0c5c7b3048d04fe1899084825f0f4c2064127830a2da2089c5130a1e311a065cb0d1796) (ReplayFast.packedGroup 6 0x403c189900c819b025496180cd00be0bfca878fe7069a1fda0bac9b71dae40240bb910b02aa08ec9378f73021a038407f900f1d22080404a84f117ce4b0c80987e3039e201c0ba9006815f3dcc04a811103ca08e40e581cf1d22404c0718be70b4a403c0c8880910161fc43f387db160602bca23901109d212e4aea42dd930e402416e9005038e104c80342dda4060474642900903623dcc10a8ed705ba557c0f281c9038a071cabb90131d22401c2d280e3074e064c40587e71bea0bb414ac29516490b7608e817702b106667b990071d220b743f8950f0fba0d341aa9005031a3f2c1518adb03310b763ec93a48553073c803426583623c4a121c1b31d2107de0ff81b11ee502b626192dd0159059e7a8857102cd06661a682648283442c7b9413982c605a47a892031e25049e7a881ff1ee5042615482a51f960aac802816f031202fc0848ed71ee6025478983530b76079a084c2a9045a042474884c52016155c2a3410985520aac4de40d3a16e0f4c20e83bb01a6042420087ae82130f4c448841d07762b6c0cd810905ba034c4a782b7111a02f412185cf085a137c093819925a20d741754127a16e1de40fb87990f5d034e05e83d31122253c20e83bb15b6066c08482dd0b9e034c216812681a7066c20080d30b19049e1238b690b9e0504a378127064231d43cf8138885b042416e9321129d042634e83d3083a0eec08485cf244d109618883348213253c18883d3056e2234150810906690d2674486071d55067e1a4819f23e9107615b83d3017a18d496a441780020c1220ac3a711b9104608b837f029500f604680370079103e368826d0c891036769837d1d7110162c8830487f307f48b743dd80a246ba1dcc5070c9a13f212bc3c905621a2437a86f90946095a1dbc7290e865592128c38d079a1cc484784270cfa4d4c42540c9876e42dc627825118a203241dc953914f50ee65b1823117760fac98e8c4a81932d8c6278bf507ba0ee453d823101922eea1dcc6df080a2eec1dc8c4c84a30fe41288bf487f32d8c85b8c4f07f2179c53d43f99052452c57e83df1776131c62543dd87ba313a1f2c83d0f8223d400f43dd97ea2bf45dd8c4d07b70f2415891090a46212441d88c907c6469c25a83912bb10ee61f083c90e520e443a4833d049a20c442582b310460e021dbc00118950dce29592c6846708cc1b9432182fa05dc190431f863e553c598866116650c7e595831f16510dce122837282cf059c08792f6872b1ca49b043718d6a1acc62f41398bee04e42fb83710bd617cc544437395ce0f8457c418b87ce062a13ac3f307da2962023c029008e09d21b3d367175d0d963a4929286332a6c54e9359146904e61b881388597472418c83148023004416543638022138a1a2c0110a7d0b2600882c8858f0044163431580220c52181c01110ad0b9e00895c485bb004489a42d580225572161c0110a310a3e00887b484f3004427b4227802245e20fec011162507de0088544813f004404f417f80221aa20a1c0110e49040e08183048227044c668413998e217e45454103999a2f6c1348c1e81f70ca421640dd8e8a037207ac96500b90376362864281670b7418140b1878e0b52051c07f04f102661e382c280eb0f2403a408b892e0d1202bc0a903f901261e380f480331b2c00c403d808e2632015c167121100a61e4822680330f8c87f40118052004402b81c5072900460458010802715ac3d14011805200442218013284e050c42e40138052015c0a2803d27760044009803d0092341c26280a30052015c00c828f0ad60d8cab184e902fe00aa024c603002500660098019007a03ec058403d8c46188401480b300ad0066009956f0c0636b2009c0a30052004401e84431b56004c02b818101ba396c2408139097213743088497051e040c410856b0112364414180191af601240b191e100b100662b58029002210fc00c8e3f01324f642798d40827300a405180570c46188409c836503ee02ce09e80b3006907de014805713f60d9c6a2413980520eda06ec0290c3a187ca7e849b23f23512058c61f0c3a02c462f954f18c9028e38c81f7005300a4051871f0e2603740398b59229103761dc80a38052022e863805500a60144389871f0c3a187c5ac87a319fa275c4e689cf0cb64f0c67540298ba200a40e485530f660dca014c08b0052028c0e783db119a21ca045c08b0d461a4417380a3839a00a2045c1cf0053028c06e808b07b600a404540dd81160b3406e83dd0271037604583d701b90dce6d786071cad028e385871f2146028c3d983e481170f7438f870b07ca022c05184d081170dcc0eb808b10cd0dce1f2837322a50f9672686091b5d0f7685187b287b7546c8f64029854e4c9401440dd81ba00a21e0c109092e15a21b9c2a503ae27ea09cc72106e604e2045c08b13f50d2e1a585bd0b8226621dcc71f0e160044221884c86c7125c292812b00da558a045c01108861c4c38f87190c3a1c2c151836301150ede72386091b550ebe039806d0a4d0eb624394928247048c56442db860a164454f426585b60b8424a911904c907ee0fd8a3d0722292a1cec39d0e921d3c563439d94be1d0c53143899fee1c747af437b89ae27fa0dac1b518dd0db6477862d11fd0c2e1828a5d158609a453842df85be0c2a1b4c743256e1d921b0c039007a))))) (q (q (q (ReplayFast.packedGroup 6 0x12e80480cd1ea208140c4808f009610540ba4045800e079404a81091d2203347a880452026072478982a9012a05943ee83510fda323c0f3916905b9011603f808717ce1694807804503c104260668f5102ca07940e681cb038a404c8038f1306a216940f3403d83ca403409a8f73007a3e5400380cd1ea2045c02181091d22073480987fb100e16940a082192012072c0c983a7200d0426003900d007a3e5409a8f73019a3d440b281510212404a0a8c08f13b9042609a8f73011e00dc003900d007a3e540668f51022e010c3ff87fb100e059403380e31dae086480484150551019e0268283045e421a021c0cd1ea205940f28575029900f60f2808700fe0a0c003900d008604d47b982431d22042401e8ed701d601340339015054a3f2c11780eb006e05bc116838b210e06b43f993cb0471019e003822d07160a0c23d81ad09b207541108066807b03ac01b816f007a0544807403d88ee00f20a8c04d0a3e13a496187e50f9a1d440e9410984863a440758037026a001c0b78f7300864034141807f010e079480981511dae1bbc807851f09d207a496187e52652042480a415184863a4409a8f73011e001c0b7900d02a227747a84151800e08b41c581508487090c4094163845a058a121c22d000e058e1c581d7035904d609a8007071640340608f5102ca22d47a881e5036608441098e911dae27d4279857511e104d6060900d03823a440b18f95026a08be23c81d388ea40442a7900a82c73a447a881e50aea058c10f8ed709e650743f287fd129606f47894163845a001c1c584d88183001c1c580cd13e1010e02180c1019a22d20a8c22109b10306021901313b6001c7a88165201a0e2c0f280c11dae058c7b9821313ea15d427981510ffe1f9ca0e824282c703040219013201a050676b8095000e3d440b289dc8183001c7a881650086404c25c900d0716079410c821113ea3dcc2ba811702a21fec4038601201e012c74890df20164f3c0e28f1280973dcc0478140808740340268007050607940258e91006e03047ca80cd1ea20594021900f128611dc84387bf026a1ffc8b48f732882045c76b81df04324022021c00701823e540668f5102ca012c74884b9201a0794267900b08ea10cc09a8f73022e010c0718ed7043240240ef91e70ff504d600380cd1ea205941c5828303ca08441098ed713ea038c24784f3064503060258e9109724034003828302de03ac304900f099e1bac805404b8972403400384d709b6403c80580c100963e52060d00d0866001c0f280cd1ea20594060804301d2084409a8f72818313b4806404b82de03cc021c2830dd5001e80280071f2a010c0b1900f055603041518fcb00fe021c04184b71fce1114141804b02d2074c789404b81e600ec02587c9101e074c0eb8f13275a401a0b1d0050086021c0038f95144a204a060d015090a1204040d00f21be402a022c4e90a3d010e80280071f2a0aac80a86072022010c240900b000e3e542a7881280870a0c80282ab00fe021c04184b71fce012c1518fcb0076001c7ca8e9101d6010c02287c90fae180c80980af1ee608740de80679ea20f0c78940459f2a019c0b1817102d23d448088f13045e088408e8f73132e262476b856b201a138405784f30fbe117a021c0071f2a3a441518fcb007601fc0438083096e3f9c11e82ab202a0a0c0f29009008a3b5c02180811ea2086c7b98607202209bc06081691e26155c80580af0fb2204497e426f890a120423d900f2016403427c84370af65052060c0451dae03ac7f3804b0f7e0c743e984b90c120fa4139900f023e1382040c1e500fe021c04184b705560a8c7e58fe7000e3e54748900901d640540b1837f0102404495187ff0ae20542040c163028e3a4407582ab202a01fc0438083096e3f9c151828301023f2c01d804b0aae402c24087c9101e4bf2021d009000e3e5474880eb05463f2c01d807f010e020c25b8fe7047a012c1559015050607940218f5102c60dfc13787d3103e1efc400848709024ec4808900b0aae3c4a021c1e5050601fc0438083096e0aac1518fcb1fce08f401d80071f2a3a4480480451dae086c7b9804302e205a48088f13023a02bc3ec881b04e2262427040afa74e3a42021c1e5050601fc0438083096e0aac1518fcb1fce08f401d80071f2a40240228ed704363dcc075901500861f6417e86070c1212e480893db201d010e025881b0f9a4ca41388487201a18f40219010808b03ac7f3804b202a023417f93f30fca206c73f827106fe18f42708f51008640440b895ac800f01fc0438083096e3f9c0f28007042206cc1098ed7008a3a42003c205019a3d4403f8087010612dc7f381e51ee6001c0e381cb039e3c4c748901302c2023c05785a51dae064410c880920121ff42084007819a3d441518fcb00fe021c04184b71fce401c00380c11e25001e0e2800685bb17a4a0e423983aa3c4a102c0cd1ea2045c08782651ee508067898473092e12442459011201640340b6843309e615bca2641419ee6081407fc5a5032103360bb80cd042e05044db80cd2b1e3b5c07f8e9104021f64488420185ba3c4c0668217289e4af4802816b28ed05d680381cf202503364db8ed705ba3c4c0bb900902ea07941078f730222025411c80af200e0e9c0c7880910161fc43f387dd200a033427484f109e6) (ReplayFast.packedGroup 6 0x4a5c5b3838318bd05ce0b383c901b605cc5ed91d72b420f645df85b903124a5c8a7950282e7036c3d991930baa2f420b3c0db23ca2c7c36e85d5162a05963d9910682c71ae422990ab05921392051c0a306690546396872b00022e520a7c73f112a050a0a0c6c1056a05fa09cc0bd0a2104d6027805500d62e841d741278ea60ca443e840f11121a141204109a97222143c240f9857e175460f40e9a1964c92070c27b27a9036e3d98032819b02bc8de818d23ca17944d240c1878e2e7a05fc5e5181d02be1e683c923ca2d3c2f291bd031902aea7194ec8143538c5d340819f4606cc74f4067817a173c229851080b7016c02c8ba30f2e429202cc0671712016403391bd1711019e2ec8ba503562d6c02d8067149617545bf91932a8e2ddc1828ad30d5e095a033c5d9174a016c2f885ed16ee464c5bf405ba46a42dc5d140599496171cad085e516ed015e2e5925a8097161417985312b52484a021caab14d6025c52c403787f215f4416402b83ca189a009c01308463b72009c05300a23ae42068013005600dc0218eb2806f0514015805300a2103449b402b80963b3401582d9059e3b8c20f800680570d34012804b1d9a004c0298051081a3b4c1448eb902ca0154778805b1cda00dc0158eb3029e0d443ff8ee3059a001c076890b015611d477c94891ddd00ae736803700a601442068ed3051201547788eb900b2154c0e481bd1dea015c0158ebc80b339b40288eb902ca01547788ef700b23b240d881511d79016602c84211dc501660258ecd07160b349bd404b8026014475c816506a60d3c7598ee3038e07440dd81d51d9239b475e86511dee07b402c92e30ff616ec050401380a23ae402a8ef10ae6004c77a4045866a001a021cc15029d00461618334800f00447ca80cd000e049c0088f95019a3d4400382091dae07dc789810f0416402440690050f4e0c5c7f3837d02ca04c43f687f90bc2053a003c0071e26011480880111f2a03340b3400780223e54003817d008600447ca81c92026182c022c0111f2a0614003926f008a404c0088f95039a3a440db8f7303923c4c0e79007009640143ee87f30fb6250c9d2404b80223e540229013039a073c0db80cd1ea2001c0e48f1302c2433c07085d1033101160088f95030a001c9378601201d010e937900e80234c9c303901100863d440088f73000e4cc2021c607202208b402181ad0462125c0088f73102606f478981871341010e0088f730386204a008c1890c0e4044003822d1be6010c07980eb01ca403c7488ed7092e46d4a4b8045144a00440ee40439026181c80885530085011630390110aa6204a021c6072022001c09c82311e2600e408893f50fda1fcc4028603202617ec3048ed7201e013c07e849701be13e48068a251d22023c0c885d500ce2674044817b1ea100f658592c2800f00f47ca804b007a3e54993803d00863b5c00388d70302061c80284d91e26010c76b803d1f2a087c7b986032026020408f84b909ae3a4417e80450fb102060578f51007a3e540f2900d0aea227c64787fb06a20d4c3eb900701023f2a057c0431dae00f47ca8221000e1364303860902f2404446b900e808700f47ca80431ee602bc10e8f5101ca02fc0de81c11e2626ec74840bf807a22d2057c03d1f2a010c7b986030b7e078a021c043007a3e54409803d1f2a154c0254043807a3e5478981110bf6010a040c2d9015d01fe3f287f127e9012e3039010808b1fc4021c03d02c63e5201ec0cd1ea2001c0f2803d202206140218ed7009e03e446b88c10112403c80684930aea402ca07886b1006180444f8afe808700f480880cd1ea2001c0218575201a0154246878c808702fc022803d202207940218497092612341994043800e1e3402280cd1ea23dcc08b800703ca015480684f300961ffc44f80431e2607e4802404b8fce2194a0e94410ab60204748404584ca084476b8045201e13c40748213201200f48088185019a3d4400381e502c2043c106900d00aa123446093df1d2250743f287f10ffa077c8029435257d0116109900904223b5c01e9011030a03347a88007020e125c16080891fce0c6c17f82f8807b01147b981b1046e00f2022c0cd1ea215c40f2811700ee1fec3eb87ef100e0424748804b0432244476b403d842640241088ed7019a3d442b8858f000e3c4c0878605201e041c100808905820f747f3831b05fe246a003c03d1ee6001c0228e91036606fc1c581ac808b00f47b98007071601fc7a88045036e255a03fc03d01823dca022c03d1ee6079445a8211042606c476b900901b63c4a01ec03d00fe021c0f28045097204d40b98f95019a3d440a081c503923a442ab84df0a4a04a4274866482e701142e788128283020c04389a11e2504d680881351ea203348e84135800e404402284b9071604d47ca81410fae1fbc17e8e91160626f47894141800e011425c81351f2a1fec3174135822e05cc0f281350ff6095209ac7d70fde201c0848e91288e3b5c10c804a821307145818f12808b00f4003838b00fe021c0f280451f2a04d474881090281058e9fa8f1282833e5476b8609201e147c274941d0fc6180c0d6901303aa20e47894135800e01147ca81631025042608f9326808b001c0f280cd040a3d440228ed7043240240ef87fb0fde201c0258e910396071480387dd1e25)) (q (ReplayFast.packedGroup 6 0x2c01087950f5a0094008803f005e236c46f8731079a0fb4a5588fa807f0f9c1e4803f008b0f2c099403f926e25bc398833b0e861132017c00b005e0f7c9b4402f80160044017803f0b7200843ca87ad004e01b403985bd008a549c894851e808b013c009807100de0e84029897d12c60a2c14982511fda0ffc17b891c807f16f42e0893f225224ea017c011004200bc02d89370e5248cc4a4402f8042013c3ca87ad002601c403780110742002c0288731079a1e0446288bf119221ec84687c5005e262c4b7802b22860ffc494402f8e860e4c8488f791eaa01e4214402580de013c02881e524de1942008c025005e0044010802700da014c027807307be091419286e10a490046017803f004e0ebc1eb88750d3601b40388073002100fe017802500421e54029804f007e0c943d7840b03ca013c00982ed004e01b403984890a4e149405e8d23058500fe012800b00421e54204803f0056256a01fc03f0e9e0cf402289310bb21c0448e91291225011696c83c90cd900fe4b9890d05e21abc4b4402f804a00843ca83d705660914204866d005e256c1e487af207900be010802505661e542048245005701bc029805100e21eb41cf8388804b5314005c02700160ebc0108795005d002e01087950f5e009c03680730a4a149c005807100561b8419a894f004a001a015c4a500aa013c283400b80160624010802700da0154027807307ce00ac0228063253620ec46a913d007e149c29284a50215018e01089530bce16f446d819d127d00fe0108a0f0bce16f401f4045801616e492d403f93ca067447b402b807e002c0108189095216e492e806f00da01c4039802b069642b42c9403f801616e492e8001143100ae013806d00e6475c8f2851e801700fc0158051009e002c05a80210f2a17443d6402b805600fe037806d007e08b40d881b7008a018c109823a80c70154027805101023c8c7ad904f1dca0234071810f02c215d427992cd018d0116010806303360fb41f3895a807f008401f804500c70fb446f4045807e00843ca806311da069c034840b008901a601385c9075d011602a804f00a23d6c8278ee50aea13cc47490b111c900fe010819d033632bc0ce8189007e1744010804513de11fc4b1403fa9c20f7c01f883b11aa00842ec913d13ca014c2f185df136644e44e4403fa9c20f7c031803e8023149c008852480c71764010404580ea196201fc02100a64a6c49f925d07ae27bc1e484a908fe0ec47f789e302f2098c7e74021807e169c010403f804e01b403981350a4900964c28329121d008e7f9837d203100860108045004e01b403980230a4e460449a8a188047015402880230eb24f82011c023004e01b403985250e0e273c02a804f00e201cc61789c90cf205d42de90828047009c037856b004a501401140258ad6009c037940500aa01440128f630ade3da2012c57500aa17fc835402380aa01440494021807e27cc8ef8a2d0b7a011403489df00c6008c010802500a201c403981210cf101a601f85d513e5018e02a8053292a018c5084045804e01b403985cf0a4d00fe8f2802700da01cc28f95572252069c037807100da01cc482804f00a208ec2058068804f0154027803f0326009c035896d1389009e02a804f0302064401387a1030e05fa013c03f0326009c022818700d605ec4ca4191830200fc0c98027008a176448e4181807e064c01381910302011402a804f223e244c4ca84af2915064601f8193004e01140c3806b02f71ac4363805500a6245c2898ff920d205ec19386ed113242349b3896082f71b1c029804f21ba0c6c4da83df227a190482f40278332286402a804f0322066450c802300420094013889302f606ac4f487372322267c28585bb23e106ae0ce85b2833328740118021004a009c035889302f617bc4f4921f2aae267a0bdc06f00da05ec47d4193807e061c019806b1371064628090a4831b1c5c9484187807e060602a804f12d905fe2ec89b282f708ec0278055241e004c02887c303de13bc7b14179a78e4bc4142417593a619744eb403f8b4e013c02a832f00a205d40bc88e50c4e00fc0bd897b034e176c4d9417b80a2013c02a832f11ca00fc0118021074606bc64385e1135d05e60278055065e05d485b89c30b4e21444d7817b12f605e429585bd12c21d044df417b8046013c201819b123105e68de89b282eb169c02a80510bae05d42ee8a2b0b0a46f44e441758bca23b464385dd11d104ce134805a808b01b403882ed0652011206ac1a708a1034636495c08097475425791d70a66012c9018c7524a615842c1873b0265033e5548aab0cc22a9a044d28b093644e414f875b0db2546429890a102f6022406a832f019e03443b140d58a6242840bd928b0eb61b64a8c849b22720a7c044851b11ae4a247fd80d50e7612b4258814303fa053c01a8347117505ce57685d515dd059e394859102cd046e08d88c482cf55448e7416391860ee207cd0b70181036e1cc8591057240c206cd5c90f01030617280db2a72036461a8be9067a529459b83050f660e449148ce90eda0fd49368cdd0182195c2ae40d981b254e406d91a101f2305a06cc0db0dba1dd41e48167026a05cca5f919d107623248de80d9094a058c950830482c716e42de8163197903660ba85c101b105d61e4919d10762324a5f83e30ebe) (ReplayFast.packedGroup 6 0x204497e903f017e3d642ab83ad209102fe08e8c85207a0bd40aa88fd042a3b8a058c1c92095014e1508052813b0a6c029403d89e600f202bc51d216e20a405f87af00ae02740588c37181630d42f7883f0b8e307a058d0b7016219cc67b40b183ca02c464b8701178d02c606888c710de1ad42e082ed0a1620fc85e80a901620c3c18690511ff20f241f09047059a073c0e18fdb1f763e0c14292f9274d034635a80f4813b31a42f18c4080af20a485b832700ae027446388c911021f140698bf318021abc06840d381de1abc0688c4707921b1c1f3948f0dd9027602b8829216e0c9c04e80d301df31bc2f18c4481a71abca2c800111c22d845b6877f01a20f9c37986f92692226204ecc01263600045a64057905242dc077889b0f8202740698c0f2636015a069c8290bae178c2ee8c252b5e306a04ed0b7105203bc44d87c101fa144c7258e4f0d62034c828810b093e0e6c1d283ab208e02747c1410b8d620f9c07a8c9c81fb1ac436386c90182304407ac5c119e503be2898829064e42ecadf86c71822034c5e683e120a1034e2898e51216e07941768327061e0c4477980b109120b4c1b19047093a034c44d95bf07920302069c5131c961ac43b8886d099216e42e080c107360ea47c181b3048d030636386c9193902fe85b82e48173175462a40b7816e31f42ea8c76816f175c2ee8c9e81633aa42448ef2815b023c07780ac81571cb41f383930e05028605580a0810b0f841c69524809742dc3d9804a801714e40d2800a80af00045a7404b945e02140258057216e02c45da83910ad6513c92c859124a240c2058ca75176a052404fc56b0b2208c47e0882d1e950216025806da16e30e2025c77b0096015c042806d184202162ea805680db308c0b38bae80af01b485b805680db01b48e98c1880db474c5d69263072223243e28a2f14d254ec1e68b510002305a02cc7310e52105c02c4031a9a620b40ae815b108a158c2b08031010a495202bc04b1846015c06085db14e9015e0258c230bae303a025c04b00ae47948de80bf14e9012e8de91e5009629cc2f28c0c80971dec8f285330b8e46f493188c90f8a027c0258c0514ce1d64a2d8bab00da02bc05d953a809746f48f2809f0b8e02c42c7804b0bca29a2058d263118a21ec39485e524ee294204fc5dd0bc2299a044c09f237a28c404485e115d9027e0b98089811242dc57b408995e61abc57a87290ef614c40448aef0b7a1df446388c5111621ec2ec8af90bae2bac060809f0ec612aa04fc75901821d8c07a408981122bd4579877b0b82144c220805d11f22bac2f191db15f102268eb8ae880ab0f5466685d5196501260bb926e805f1ca4017403f8e561d0c1f383c706760e4c0588049097a4d2401f8171109222bc127842706d603c4333830680531abc1e483e300520ca402a884b113610ac307954280ab0f241f2404f879a4ce4849403f86760f9c1e3935f0ec100be1c8824d0792212ca9d402b88d20222012c69f0d2e03f404f4017802e16e40128156802f005c1c7802b118a20cc43d82990b2200fc35a802e807f013c00b4025802e00941c786b50b82498c462883310f60a642c8802e804b0f6c02a40178e5a005c01285b902ae02dc45894b72126195c01f8a7a816f093402aca6507a601aa01fc017004a055c2dc8a33007e566c13b8054807f005c5198a7f007e2a1c36f8164804b005c1e68a330056231443d94b72126195c53d802514fe19745404025871e566c13380248017002c0a740b58016034a049c00b078102460058580811b002c0d44081801602da03cc00b066101d6005830880e7002c124407180161ada037c00b06e90076005801c80db002c259406b801622b2034c00b07f9018e005838280ab002c2a04053801621da028c00b10e500d600584a6804f002c01a4017a4c6231443d94b70cae0a642c8882b117e17041a6839906721d241c7872d004e0f341ab824b00a22a6c00b949b0a5215247004051a4c6231443d94b7053216443308a9e804f498c462887b296e195c1c7853100a2009c945818300a647dc55c4053a4c6231443d94b70cae4a2c1e686b50e5a2ac40298759233e2ada029d263118a21eca5b865725162ac41e682990b1e0e3c45f908d10661704012863f0b362adca16858707be051c1b240278b820ce41c786b500a20f3423e9263118a20ac396835706da21eca5b88c710de1dac1a680530172127c85e9465129a23cc5588617250a1b3ca7f8027022a10d4048823f0a0a1ef2029d263118a21eca5b8657071e170401382672b3628e43998a3680a314c400bc73b24c6231443d94b70cae0a642cc85970b1e20ac463886f0b821ad41a6839906720e3c39683cd08fa0d5c09682910aca158c3d984432af251940e781d712663a5c32680171db9013e1148a80805f0ce41e683e908fa26741b2402b879a4a82013c3cd004b1cb419c856b0e921e04462882b10660d644ce83848043173c3ac83cf21964c9421e40138cae157418f40118d5a3022005d0b7002200bc4a9802100161e54013806f00aa013c0288071072e25cc1c683ed0f5a28840158013004a3de47aa90250e5a09a44818117012a263c0c783ff101224c43fe86d3279a0da201fc3ed04a20e3419c874f079a1cc4366913d1b460cac468882b10664b4c1ac9197051a08f4129402f804e))) (q (q (ReplayFast.packedGroup 6 0x2e39f800b08c60b9a028d0b700a22a82058c1a323e902be4548c02815b33340008b8c815704444c08130800b001416540a78a121ab407040a5880648ea04ec81508c20fcc0ed4091a0a6181c7d2407b828a01ec0e48195038e01d404885d903150246001839900f606541ef955f2a3e0a54209809080eb01d404e839880eb0f7caaf807b032a08540a9809d17de40d40488295022617fc85b82bb057a547c8188049039615ec0538074813b0f7caaf83bd00020412049c3ef01f500fe01f8661015502467bc85a52069023e221850925724cbc27a404380b21ca43578043155e023c3be88c701224794543888110de2a5cae392b128ca195c55b844304d5024602c809114c5023e5318059011e024604b91fb14ed023e2e08a868087023c363839d00b21ca4357877b0d0230fc32b8661012211840218a6d222a1574066409180b21a0436387290d5e024413a80cf222a0f340dc8a46812316e403583c5076e0f7c509408f80b21ca4357877d117e42342bf83df08c2284c13a4059a16e2b1449a8ac701221abc02c808f0ef902462de85c11556475c541408f917e42349b38a5e810f19c43ab87b881070f2439487710cfe43049e84031a9a64abc3238791006101fe025808880d32f3c1c88ca080cb0f440d8805f86824aaa02bc3430659014e3d8800280a3295c18c8aa2809b3ea4a94863280770f3401d4049a87e510c637403d8baa2c6a01dc7a9000500e686184530d72425c272849914a5002e3bb800a806f0fa409340158e9e0052015c77b015d00963578370804701a405a401d80564d5200ac3f70445001627d8315004a09e2001c01d002a000c7ac80051e420894aad899c803b00548248605208e00742398479006e037a00ec01520921814823801d236a17fc82586071f42000c112802309d213e427d90430b0a00e422f855b0c7a40fc26781628073000c7ac80051e42043c0b092f28047001479080031eb2337c9e28f7c803b00548248003044a3d640028f21021e05840f292f500ed00560018f59003a3df40ff8015208e001479086091f4206144ce856b0aea410c24685a0803b005482386090c02034c7d04015800a3c8424b80151efa00e4011801d045a07641bd84d709d2020c77180e500fe4b0a00ec01d1f4100e600a800503ba007600e92988047000c0ff8f58803b061424b80031eb2001479081e51341005600e80150ad6000c7ac80051e42506c4ce401d802a15ac0114015802a070474e80031eb20014790810f02c206dc7d081f3003a410c01185cf0262047c3f685dd014a3b8a011cfa100063d640f98005133a3c8200ecfa100063d640f98005010e3c8200ad41f2096180c7d04005800a00740028039208e041c0be941900063d6408b80150076008c81f403b80063d642ab9049044a01da011c005038a3a7404781c9209600540018f59022e008c3ea880501fd008e0018f592802017c076814b029a401c1128039208e00140018f59092e024c04e8022802b001405887fb100e001400a80031eb2045c04780fe807300140e4904b00063d6401c8f7d022e00140ff85a5038a02b474e40398362001200ec1b11ef9000e0018fa10c0e41243049047092e505c0018fa100ae000c7d0803b0072007201dc5770afa000c7d08e1b02de05a480c8f210ab2050c1af8398803b00ec2bd9043009a15dc2be856b003a000c7d08e1b0c06412c2a9854f0aa23c8481f83610286156c43188610fde205c3df81370a420a0c032834d0c4a4c447e8403b8af6410c0018fa108ea40fc2a791aa807303ac0288e9c803b00e401d801d09d2000c7d086090c06181c823904b2092125c1bd93e303b100ee0018fa100ae13a42bd904309da13cc82389ed1dc500e600e8f2109d2000c7d086090c06181c823904b2092125c1bd80ef1d3a3b8c10d812b12a23df200ec003000b3e8430186072096154c8244003800600148248605208d0016002904b000617fc82440058392214c7be800320923c840b68111003a04c43f881cd1d3a0014024403789f2410a002c1e5042a0014771401da09217fc8254015838a3a72002c0950fca20242da941c8007034401b800302a64a62001c037092e2294083807b1efa03442be857b0ad605dc0aa8215042e3b8c81e80ef000a3c840e4904b032a169401d903d2086406405f801d00064ddc8268ff306f219045ec40059dc602540f28107092e410c0968005000e0bec07380c5002a1f9423d87f1209a0244152901927963f42002d043054e00744f0800300a64ddc80c904d1fe6468c1bc8004802b00e4771809505060134063803d0fca00543e6816b20320aac153829d209a0b7c33b8ff2806f01ec7be80d10af6410c2b59047006e079410a8ee3132240fc30080e2806f386c01b90470c02154482540e38a9e412a069c1b7209503460bb8159105a2f947be80d31d3a047479081e5042a3b8c07180ef25861f9406880e9203103be27484f308d6410a069c177039a412c3009405208d03463f8810d02d604c205fc419000d00ee151803a810f15d44ce408381ee259c07b80831f4207140e693db0ac1020e0d080578c0e4122028ce1b01e603c40729047200e3b8c02882c505ae089c13c805727210146079904709ae46aa01dcfd1053a3fcc155904d010e0144003803b0506020c0d881c51efa3a74076934f0fb2) (ReplayFast.packedGroup 6 0x4b9c0bf8399205a02f436080051d2e003c76e40338baa0b540a5401394aa004c0b080270a622a4c019804b14861cfc1a083d10606014a025c16100660d3405a801680272a24019804b002601342ea8a8a809b2a4c0b08027151200cc299828f0099012e3e38a968067012c019404d9486424c02788b1151a1f048f1909514f1012e533804b07c22952025c04b14ce0584013876b009a2a2c2de86fb00ca290c398833b24d2486c45f85a90fa229543a48a9280cb058452a800100b22a4a026c56b152e058401385a323ae17f45498a7910f21ca493187f1118a22fc464882b0a461f140268a4309060b4452a404d86760e4c8f4842927ea0d62025c16114ce176454591d714f21c0452a402b8a7242bca5981890b72486a013c3cd0096009c038804d00562d942ec8b6c805700ac025802700e20134a638001001a31a2026c3c5005601c403f8027087a169ca628065119a01f42938341028a01340f5407f80e2169c013804b079a020c1e6805b0e52473445f908d009600ac1e2807f012a1d0cab38acd077e179c523407f80fe0f342ec85db149d01fe1e6805b0e52473445f802b0ed6066c8fa8399066e17645f78b4b1c163de43a485a90fa101c603883cd0732012c01392e700fe1b740fa851d06ba40b203fc02b25ce004c3cf40718056004c038828e804f00ac1e280a506820adc91686c1033e008c44680b110ea1a7412f825b004e01fc0098425051e10ec9b840a5816a00aa041c5c1031d01fe1a0922d01561652025c02b078a01aa015c02b0e7e0514031804b0a66171c275404b879200ac0258001183d012e2ec83c9009600ac0008c368097012c04183c914e2176c6138c1e8097020c01583c9078a03e405280310096249c28e807f25ce061402e8281176609b47fc40a581f2302caab85d7183d020e000802b814a538c1e483cd0056020c5a780f90bb628fa052c3c9079a17640154093880e50b2041c3c9079a175c0154077800202d202cc39104560162034d35106ed017e973800280b3469c3a4872907920f8419e824d010620c44258819070210a4213811900ee08d4306828710020364156405181e6195c2ae80de80672a4c0b08a55151208ac5334025a5ce1e92010c5c721f9004e3ac80212a720094074843d00261c5c028957f0bc20f342ea8a46804b54e401080130eae1d6438b929100a255fc3ce87990046178401983cd00be06e402c80251571017e06d805a80b3164402c82da8043063420180130e2a17842ee85d502c230ac0a540138eae1d64010805f2a82004c0b3405faa720e643ac802102de05541c88757023a1c5c0b3823107d601a4a278051078a47ac0b2827f252209b43cc8fec80431d64010809300be54e4522409380421d64056805080d33e6c3cc8f9680bf0f34028c71707a6017c91d40218e2e0f448f580a503721d5c3ac8717002655fc010815700a1017e3cc800280270d04009957f0bb62f3a009d55507a20a0411883eb002604740b2826d0172051402f401380260084064401387a217040099297000623243cc87c5142654ec2ed8068802717041f5955507a20a0411881e5019a1ca49318391118a232443d87c50ba6004c04980b900be513c0e492511fd1004eaaa80128127024c1368ca8817302e47c640cd878a0d048f58281046217845e98cab162e5314916826d00ca02e63cc8f90815b0f341e483c5015a176c01540ad80d6176c2f08b7c80d7171c035402b80562d4a018cba917fe02e45fc827d015a300c1f6874b00ba03342d385d917ee23e41c385c70192299420580312ba502e65ff80b901ca02b4601855d0cae1a045fe40b98d762d340568c0301ca1ca439d80b90f962314468877f0cfa166a066cbf3015a178c60140b991c20392056c0b917ee02b42ed8a64817302b453291e50bca2fca056c0ad237a2fda056c0f90bae2fca04ac095015902ae0118311129d025608983d3007603ea03dc06b0199009601280b9060a1d1c2e083952a9e175465e40759ed641fc097820f042e08547c390551dee025403d8f3502da079405583e700e9012e0258bfc807742dc01d40c1a16e030200bd0b7002d054685b8150814342dc05040cda16e03320cad0b704b1064e85b81b4813742dc04d4191a16e0982092d0b70249012685b8048831f42dc20d4157a16e055a0c3d0b72341061685b91da830742dc8b24181a16e3d1a0bfd0b717d905f685b94de82f742dc8d94179a16e46b20bbd0b7125505d685b8ce482e742dc4974171a16e2f7a0b7d0b717a905ae85b8b2282cf42dc5514165a16e2c620b1d0b7181d058685b8a9482bb42dc5bc415ba16e28ea0acd0b714c1055685b8cb482a742dc562414fa16e2d720a6d0b7199d052e85b8aac828742dc6114137a16e2e7a09ad0b7159104ce85b8bca826342dc5f8412da16e29d2095d0b71579049e85b8b38824742dc67c4121a16e2b0208fd0b71619047685b8cac822f42dc65c4115a16e30ea088d0b719e1043e85b8cb0821b42dc66e410ba16e3252083d0b7193903fe85b8cf681fb42dc61a40fba16e334a07bd0b7199503d685b8b4881e742dc52640f1a16e2e2a077d0b7188903b685b8a8481d742dc62c40e7a16e2daa072d0b71801038e85b8cc081bf42dc55a40d3a16e2cb2068d0b71729033e85b8c28818f13540f840c5a16e048a05fd0b729d5)) (q (ReplayFast.packedGroup 6 0x9c46388830e62173c01a8139005203e42218629165d011639882290112453400640298b9e1b0405e84b90b7a1cd446386af0ede13a402f8029094a4d040f289350f621bf472e8e61019604a413c834502820b1c04082af000e065c37185ab1f0d00ee009851300ea41e40a3858505d204ba018c935013500ae1cc902c8027004c01580370f1d004e01d8013006100ee01b802b18da025c5e1402b804a00aa017c3f1001d00ae0178031009e0114017803b00622cf402786a701920f9c39885e30bb22ee40158bbc805f013c3ca83d7005d013e3ca80250325012611984090121010e5d58bfb011100ee018833b127100e62eb8094804b009400840298bb60012008c00b07a624d4008803b002224d405a83d301aa00a401c804901f61e3c25085d50d62144c08b8043009e044409894b7116e21bc44084c90dd2152c05480c1064e18dc0349138809f0cfc3a289471139010e49a80fb0baa045c32b865d02224a2c2eb8106807302d406a80390bb203aa01cc0d50072452c0bd40398d8e0354014874307be446c46988812b7e00e41948042807320a42f38004805324d409185d9029900461e9806b0022004e1e9804e802303c449a85d90275000e01a85cf016a000c5aa80d100b601845cb92e7128a25040148acf05aa01541cc870f1705000e01a805b0026173c05a86610d5a018c01c8011049618ac42f889d00ca016c973800300a202841fd872680cb02d405e86c125064b9c19380030b9a0282031c6ad00b6198401a80130b9e02f41e28065241218ac221824b09be27ac284832709ea227444d887b0f82018a032c3c50d5a198442f8883118a22dc031c77f0ba603d2008c6ad00b6198401a80130b9e02f4360803904960ddc315885f113a0044284922709be4d0424a930d064e53e4a6e950716e5004602d86610d5a092c315885f113a0ddc14b801109ea1b0c3658327010e554ca7c8ad08073198405e82e12262239c193808e802f36c43038e58800b002c0028025126a00e45278731004e4c6c462882b14c64b4c125887b158e1ccc55b90ab002d00e600289350071018601383e7076d0096000800a800b001401280d502f50166078838d02e10156025805503f646f414580f906b5015602a91e50bb60a2a02ac5e50175012e02581fb0bce2fba028c3c50b8e01ea025cbef00960e1cad780bb0bea02ca026c22d213d008e2f7816a801f0f4c0cd8023006e169c00791f50e46010c9a685e3023d010e2ec816a804700dc01182ee8073179c2ec8042806f24d4005402d804e4502010c083006d004e3948150801b0f1c042400b8026176c010800d0072551c005804d2a722b840168088809b003401c80f9002654e402685d7178d0136006803900a203e40268c0b0bae004a026c3c50562442441d88c9001652fc1f480130b7a1d7c94b83d700990146005804fa5ce003a01cc04f00720412027c5d9002500e6011800a805f169c007400d8042004c2d1800d030e0182016c059060900860108a9f0baa004a010c0130b46008407c80b68043004c2d18054802700b48f28021002617842f28c76802700bc0108012805f46f4016c021193e0c140058729009e00e408d806280430c140278021005a2aa400580270e520e443c38050805b00840178ccd005a013c005802700ca2c7c8a188cf0f8201448d28731197a06e45c34065905200b2017d539005b002c013802100ca307c027800b00c622fc291802d2a8e2aa4017830480cb040c010c0d500424b9c8714021ab5e008408285e7061500862d3800b004e000c0d38021076a55fa027c04f17b5014600591a50efe32f435a805080c7002c8d2948d197a014601a8c54809f46f452e404d96ce00d45c84013953e17740094039804e002a01ac0350b9e42ac12e8073135900d609e90ab04ba00d42e780670071002e00580f7009a175c085404d801601340c180fe809b002c07b80f90bb60482005c2bf009e0484026853900a203fc3ac8a5d0bca08c408590af03120264005813680a3013c2f38120809f56bc026d23f021e01342ea80f6809b013c026812107a6171c046404f809a0484087804f026e0e3407e8305080a4b9c1cc872d237a382c1b980f6809f03f40268121021e0c1420291bd01ee14ac1018063021901360f2810f080a0c140908a5d02924b9c04f92590e71001600280c480971764145403781ce16ec07840338a26143c077400d801a33342ed8ac2804b001409a40238b4e009c1e98002803b186c9a7400f804e000a002c0050302003c440812102b61b2c0a9801d24f6037a00ec00503024b9c003800f104a04840ad86cb0d76007432b812529f24434051826707be040400c8301025a0abc99b918a803b00140a9800f1102056c090933d0d6203b400e800f110200140c0812109ea4b9c003931f02a6222c36e86d7027e004c095909d01ba13bc77c401d800a056c0908023215a04b4a5680f2801f20d4007801d01aa052a00ec00502fa0564090815b0baa175c0b38013004a00740958753021200dc8cb8050803b14c400e402584ce44e405f400f90820014007814b0baa175c0b380930025003e096800502b6056439783b2800b003c00280ed0242004c28681590a3a054c9738391040e40b2007c18702ce17548f2814a800b00cc0b384b90dbe0bb40908775030e004c01280010a1e) (q (ReplayFast.packedGroup 5 0x5c400a908e802f002441485d9006100462ec8142801b003449a800100121ec400880330a3a05fc0154011aaae1eea006c009126a0034008810710520652008d5af126a00240bc8038801b002449a800d05de047c2ee81652b5e008a006c935001a0ca4176800100121ec40038f852642004400b814f072601b200bc7b1002244cc2968162801b0034ad780010012005ca568056802f04ec0ae85ef01e1003649a800d07d20bb400092e700960e6480e801108110036004816f026624d42fa8130801300242f18009126a46f401c4009926a46f40138009012a1b1c029800d0de61cc400083d300062d4c0108858801b007c49a802700a646f400480950d5e4c8c46388bf104a42349b3800d002e447401683d30e9a0074014913904ce2b7400c8366805315341788b10801b46f449a8009012a007c0068935237a002404a8829031500360139323117e42349b3911d0e9a00340378bce803f46f449a8009012a009c00f9323117e42349b38bc4803f1cc40008b6e803b2c74171805c802f00bc1fd4015864e38a400a400d804e1abca55802d17b1002601386af001a16f43c188c71102002400d86cb065256fc01440099052176449a87b1004e014c17686af0b7a1e0c463886f001a46f40f28c1101ae005c00980af0b6e43e460d848900123bd401d86071d91006e0078088802f0bb400d400d800200741d18935004e1abc2de85d90f0622fc29185c5003e005c01e80270d5e16f43c188bf0a4624d42ec83a30b8a007c3d881e501ae0acc0068013003702f400d82c2801b009c35785bd0f0622fc29185d90746171400f88c90f8a231441588c710de1ec428985d521f22e045eb80a909121cc41c6800d1dee3bcc0638edc802f009c3578783117e148c49a83a30b8a007c3d8805303ca002401a80d7007607ac097801703ae07541618349089207c4244808b1d9201e49bd403b83ca072c0e7836f007500d601386af0f0622fc29183a30b8a007c46487c515ce00d4119804d009100a60148012806b009c3578783118e20944aa804715a900760008935003a17645bd401d926a009c0af833b117e148c00f801d0bb22c3a00ec02702be22fc291833b126a0acc01a929b003a0e342ec8bcc803b009c0af88c90f8a231441588c710de1cc41ac8357084e10a4125832702d2445c009801d0a2643e201ac3e707c22f32014c0250002000c05e86c10b7a14bc462882b117e148c46487c5004e011446388810d5e00d404480c30052010a01ac0250002000c05e86c10b7a14bc462882b117e148c46487c5004e01143578041006a175c56c40358bb6001435785bd0002000c02085d90a5e) (ReplayFast.packedGroup 3 0x16000400285e7006e009401880250f62000404e840b0006001c00985c70b824152003d1d70007000400285db012900060068935000200243d88011000604ec1778329000e4c7c7c2800f00261334289913302620e34816400f894a173c0338077244e05d405381148007002400883870002003c25285cf00ce000c03b9227002a006c0b9817701a600fc0934015802a1ab42ec80e2802b1424070806d236e033a007c013070e004449a8009001e17640b8400f8a261ac49b388d31102550c007819080230e1c000800910520acc01886c70022005c07883c700b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33232 : (runProg 6 (evenMask 217) (s33232,get4 s33232 0) p33232).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h47 h48 h64 h78 h86 h91 h96 h106 h112 h120 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33232 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3428,Z7637,(R u1 Z4 1)⟩,⟨Z719,Z4686,Z719,Z719⟩,⟨Z1594,Z5530,Z1594,Z1594⟩,⟨(R u48 (R u47 Z2456 47) 48),Z6517,(R u48 (R u47 Z2456 47) 48),(R u48 (R u47 Z2456 47) 48)⟩⟩,⟨⟨(R u68 Z170 68),Z3778,(R Z7848 u64 64),(R u68 Z170 68)⟩,⟨(R Z969 u91 91),(R Z4998 u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1834 4),Z5730,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2723 53),Z6781,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4114,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1151,Z5259,Z1151,Z1151⟩,⟨Z2026,Z5958,Z2026,Z2026⟩,⟨(R u57 Z2926 57),Z7066,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4404,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1363,Z5389,Z1363,Z1363⟩,⟨Z2235,(R Z6232 u64 64),Z2235,Z2235⟩,⟨(R Z3181 u64 64),(R Z7369 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3506,Z7710,(R u65 Z24 65)⟩,⟨Z748,(R Z4724 u124 124),Z748,Z748⟩,⟨(R u32 Z1618 32),(R Z5563 u124 124),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6578,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z3830,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u68 Z1008 68),(R Z5026 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1879 53),(R Z5793 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2747 117),Z6854,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4234,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1179,(R Z5289 u124 124),Z1179,Z1179⟩,⟨(R Z2079 u120 120),(R Z6026 u64 64),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2943 121),(R Z7136 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4502 u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5414 u120 120),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6314,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3259,(R Z7452 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3594,Z7752,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u65 Z840 65),Z4940,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,(R Z5659 u120 120),Z1706,Z1706⟩,⟨Z2623,Z6646,Z2623,Z2623⟩⟩,⟨⟨Z289,Z3874,Z289,Z289⟩,⟨(R u86 Z1103 86),(R Z5052 u120 120),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1937,Z5826,Z1937,Z1937⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6940,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4289,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u121 Z1268 121),(R Z5318 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2128 121),Z6086,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2999,Z7195,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z687 78),Z4546,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1498,(R Z5452 u91 91),Z1498,Z1498⟩,⟨(R u48 Z2362 48),Z6377,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3331,(R Z7482 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3642,(R Z7814 u64 64),(R u4 Z153 4)⟩,⟨(R u86 Z903 86),(R Z4964 u91 91),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1799,(R Z5695 u124 124),Z1799,Z1799⟩,⟨Z2677,(R Z6700 u64 64),Z2677,Z2677⟩⟩,⟨⟨Z334,Z4066,Z334,Z334⟩,⟨(R u86 Z1123 86),(R (R Z5218 u91 91) u120 120),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1973,(R Z5860 u124 124),Z1973,Z1973⟩,⟨(R u117 Z2848 117),Z6999,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4328 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1319,Z5352,Z1319,Z1319⟩,⟨(R u106 Z2184 106),Z6162,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R Z3073 u64 64),(R Z7271 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z703 78),Z4626,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u32 Z1554 32),(R Z5487 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u48 (R u47 Z2408 47) 48),(R Z6446 u64 64),(R u48 (R u47 Z2408 47) 48),(R u48 (R u47 Z2408 47) 48)⟩,⟨Z3382,Z7567,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3445,(R Z7659 u64 64),(R u1 Z11 1)⟩,⟨(R u47 Z723 47),(R Z4698 u124 124),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5537,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u48 (R u47 Z2463 47) 48),Z6528,(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩⟩,⟨⟨(R u68 Z174 68),Z3787,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u4 Z978 4),Z5003,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),(R Z5740 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2732 53),(R Z6792 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4190,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1158,(R Z5264 u120 120),Z1158,Z1158⟩,⟨Z2030,Z5974,Z2030,Z2030⟩,⟨(R u121 Z2930 121),Z7080,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z599,(R Z4411 u124 124),Z599,Z599⟩,⟨Z1367,(R Z5394 u124 124),Z1367,Z1367⟩,⟨Z2239,Z6258,Z2239,Z2239⟩,⟨Z3200,(R Z7397 u64 64),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3564,Z7719,(R u65 Z28 65)⟩,⟨(R Z756 u111 111),Z4730,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5575,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2581,(R Z6598 u64 64),Z2581,Z2581⟩⟩,⟨⟨Z228,Z3837,Z228,Z228⟩,⟨(R u68 Z1015 68),(R Z5032 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1905 117),(R Z5807 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2752 117),(R Z6873 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4244 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1191 32),(R Z5299 u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2083,Z6042,Z2083,Z2083⟩,⟨(R u57 Z2947 57),Z7146,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z641,Z4510,Z641,Z641⟩,⟨Z1455,(R Z5419 u91 91),Z1455,Z1455⟩,⟨(R u47 Z2308 47),Z6330,(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),Z7466,(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3614,(R Z7762 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z859,Z4946,Z859,Z859⟩,⟨(R Z1736 u42 42),Z5672,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2649,Z6666,Z2649,Z2649⟩⟩,⟨⟨Z304,Z3879,Z304,Z304⟩,⟨(R u86 Z1108 86),Z5056,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1948,(R (R Z5832 u120 120) u124 124),Z1948,Z1948⟩,⟨(R u53 Z2809 53),(R Z6945 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z512,(R Z4300 u120 120),Z512,Z512⟩,⟨(R u121 Z1280 121),(R Z5325 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2167 106),Z6110,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z3003 57),Z7200,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z691 78),Z4592,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 Z1504 32),(R (R Z5461 u91 91) u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u78 Z2383 78),Z6394,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3351,Z7506,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3649,(R Z7822 u64 64),(R u4 Z157 4)⟩,⟨Z922,Z4970,Z922,Z922⟩,⟨Z1808,(R Z5704 u120 120),Z1808,Z1808⟩,⟨Z2683,Z6719,Z2683,Z2683⟩⟩,⟨⟨(R u4 Z341 4),Z4088,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u86 Z1127 86),Z5223,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1977,(R Z5864 u120 120),Z1977,Z1977⟩,⟨(R Z2880 u64 64),(R Z7008 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4356 u91 91) u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1329,(R Z5360 u124 124),Z1329,Z1329⟩,⟨(R u106 Z2188 106),Z6170,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R Z3078 u64 64),(R Z7286 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z707,(R Z4636 u120 120),Z707,Z707⟩,⟨(R u32 Z1558 32),(R (R Z5504 u91 91) u120 120),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u47 Z2412 47),Z6469,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3388,Z7584,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3491,(R Z7681 u64 64),(R u1 Z15 1)⟩,⟨Z733,Z4708,Z733,Z733⟩,⟨(R Z1605 u91 91),Z5541,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u48 Z2472 48),Z6538,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u1 Z181 1),Z3801,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u4 Z986 4),(R Z5008 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1857 68),Z5746,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2738 117),(R Z6828 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4206,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1164,Z5277,Z1164,Z1164⟩,⟨Z2042,Z5990,Z2042,Z2042⟩,⟨(R u121 Z2935 121),Z7112,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4418,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u32 Z1401 32),(R Z5404 u120 120),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u48 Z2248 48),Z6278,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3208,(R Z7422 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3574,(R Z7726 u64 64),(R u65 Z32 65)⟩,⟨(R u48 (R u32 Z768 32) 48),Z4923,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨Z1659,Z5580,Z1659,Z1659⟩,⟨Z2602,Z6610,Z2602,Z2602⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3859,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u53 Z1038 53),Z5042,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1913 117),(R Z5812 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2756 53),Z6895,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4248,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u86 Z1209 86),(R Z5303 u120 120),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6058,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2953 57),(R Z7166 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4522,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1471,(R Z5426 u91 91),Z1471,Z1471⟩,⟨(R Z2344 u111 111),(R Z6348 u64 64),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),Z7472,(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3619,(R Z7786 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z885 u22 22),(R Z4952 u91 91),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u106 Z1749 106),Z5679,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2662,(R Z6672 u64 64),Z2662,Z2662⟩⟩,⟨⟨Z317,Z3883,Z317,Z317⟩,⟨(R u86 Z1115 86),Z5203,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1962,(R Z5836 u124 124),Z1962,Z1962⟩,⟨(R u53 Z2819 53),Z6965,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z518,Z4306,Z518,Z518⟩,⟨Z1300,Z5331,Z1300,Z1300⟩,⟨(R u106 Z2174 106),Z6126,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z3013 57),(R Z7237 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4606 u120 120),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1532 78),(R (R Z5477 u91 91) u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6414,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3357,(R Z7530 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3684,Z7833,(R u68 Z162 68)⟩,⟨Z940,(R Z4975 u120 120),Z940,Z940⟩,⟨Z1816,Z5717,Z1816,Z1816⟩,⟨(R (R Z2713 u120 120) u124 124),Z6740,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z351 4),Z4098,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1131,Z5230,Z1131,Z1131⟩,⟨(R u47 Z1986 47),Z5868,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R Z2885 u64 64),(R Z7021 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4362 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1337,Z5367,Z1337,Z1337⟩,⟨(R u47 Z2196 47),Z6186,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7330,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z711,Z4646,Z711,Z711⟩,⟨(R u32 Z1562 32),(R Z5508 u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u47 Z2416 47),(R Z6490 u64 64),(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3415,Z7595,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R Z7696 u64 64),(R u65 Z20 65)⟩,⟨Z739,(R Z4716 u120 120),Z739,Z739⟩,⟨(R u32 Z1611 32),(R Z5556 u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6565 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z202 65),Z3826,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z999 68),Z5021,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1863 68),(R Z5750 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2742 117),Z6842,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z402 1),Z4219,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1175,Z5283,Z1175,Z1175⟩,⟨Z2057,Z6006,Z2057,Z2057⟩,⟨(R u121 Z2939 121),(R Z7127 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z627 78),Z4484,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5408 u120 120),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u48 Z2261 48),Z6298,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3244,Z7442,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3585,Z7735,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u78 Z786 78),(R Z4933 u120 120),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u65 Z1692 65),(R Z5584 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,(R Z6628 u64 64),Z2610,Z2610⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3864,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5047 u120 120),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1924,Z5816,Z1924,Z1924⟩,⟨(R u117 Z2785 117),(R Z6916 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u106 Z470 106),Z4266,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u57 Z1239 57),(R Z5310 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2121 121),Z6074,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2979 121),Z7173,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4540 u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1478,(R Z5443 u91 91),Z1478,Z1478⟩,⟨Z2348,Z6362,Z2348,Z2348⟩,⟨Z3321,Z7477,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3635,Z7797,(R u4 Z145 4)⟩,⟨(R u86 Z891 86),(R Z4958 u91 91),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1787,Z5685,Z1787,Z1787⟩,⟨Z2667,(R Z6688 u64 64),Z2667,Z2667⟩⟩,⟨⟨Z328,Z4058,Z328,Z328⟩,⟨(R u86 Z1119 86),(R Z5211 u91 91),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1966,Z5856,Z1966,Z1966⟩,⟨(R u117 Z2844 117),Z6986,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z543 u91 91),Z4311,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1311,(R Z5336 u120 120),Z1311,Z1311⟩,⟨(R u106 Z2178 106),Z6142,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z3037 121),(R Z7256 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4614,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u86 Z1544 86),(R Z5483 u91 91),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u48 (R u47 Z2404 47) 48),Z6426,(R u48 (R u47 Z2404 47) 48),(R u48 (R u47 Z2404 47) 48)⟩,⟨Z3375,(R Z7545 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3753,(R Z7839 u64 64),(R u68 Z166 68)⟩,⟨(R Z964 u91 91),Z4991,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1827 4),Z5724,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2717 u120 120) u124 124),Z6762,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4106 u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1136,Z5234,Z1136,Z1136⟩,⟨Z2010,(R Z5872 u124 124),Z2010,Z2010⟩,⟨(R u57 Z2918 57),(R Z7036 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4376,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1346,Z5371,Z1346,Z1346⟩,⟨Z2223,Z6214,Z2223,Z2223⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7352 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u47 Z715 47),(R Z4678 u120 120),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1567,Z5526,Z1567,Z1567⟩,⟨(R u47 Z2420 47),Z6502,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3422,(R Z7622 u64 64),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3430,Z7641,(R u1 Z8 1)⟩,⟨(R u47 Z720 47),Z4690,(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1595,Z5531,Z1595,Z1595⟩,⟨(R u48 (R u47 Z2458 47) 48),Z6518,(R u48 (R u47 Z2458 47) 48),(R u48 (R u47 Z2458 47) 48)⟩⟩,⟨⟨(R u68 Z171 68),Z3780,(R Z7851 u64 64),(R u68 Z171 68)⟩,⟨Z970,(R Z4999 u124 124),Z970,Z970⟩,⟨(R u4 Z1836 4),Z5731,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2724 53),Z6787,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4116,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1153,Z5260,Z1153,Z1153⟩,⟨(R Z2027 u111 111),Z5962,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2927 57),(R Z7067 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4406 u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1364,Z5391,Z1364,Z1364⟩,⟨(R Z2236 u111 111),Z6234,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3182 u64 64),(R Z7387 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3539,(R Z7711 u64 64),(R u65 Z25 65)⟩,⟨(R Z753 u111 111),(R Z4726 u124 124),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u32 Z1620 32),Z5564,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6582,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z218 65),Z3832,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u68 Z1010 68),Z5027,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1885 53),Z5794,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2748 117),(R Z6862 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4235,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1180,Z5290,Z1180,Z1180⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z6028 u64 64),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u121 Z2944 121),Z7141,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4504 u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1447,(R Z5415 u124 124),Z1447,Z1447⟩,⟨Z2295,Z6318,Z2295,Z2295⟩,⟨(R Z3260 u111 111),Z7457,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3595,(R Z7753 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u65 Z845 65),Z4941,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R Z5660 u124 124),Z1712,Z1712⟩,⟨Z2634,(R Z6650 u64 64),Z2634,Z2634⟩⟩,⟨⟨Z301,Z3875,Z301,Z301⟩,⟨(R u86 Z1104 86),(R Z5053 u120 120),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1939,Z5827,Z1939,Z1939⟩,⟨Z2806,Z6941,Z2806,Z2806⟩⟩,⟨⟨(R u106 Z482 106),Z4290,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u121 Z1270 121),(R Z5319 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2163 106),Z6094,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z3000 57),Z7196,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z688 78),Z4548,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1499,(R Z5453 u91 91),Z1499,Z1499⟩,⟨(R u106 Z2379 106),Z6378,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3337,(R Z7485 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3644,(R Z7817 u64 64),(R u4 Z154 4)⟩,⟨(R u86 Z908 86),(R Z4965 u91 91),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1802,Z5697,Z1802,Z1802⟩,⟨Z2678,(R Z6710 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R u4 Z335 4),Z4078,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u86 Z1124 86),(R (R Z5219 u91 91) u124 124),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1974,(R Z5861 u124 124),Z1974,Z1974⟩,⟨Z2866,(R Z7000 u64 64),Z2866,Z2866⟩⟩,⟨⟨(R u4 Z551 4),(R Z4340 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1325,Z5354,Z1325,Z1325⟩,⟨(R u106 Z2185 106),Z6164,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z3074 u64 64),(R Z7277 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z704 78),Z4628,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u32 Z1555 32),(R Z5494 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u48 (R u47 Z2409 47) 48),Z6450,(R u48 (R u47 Z2409 47) 48),(R u48 (R u47 Z2409 47) 48)⟩,⟨Z3384,Z7568,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3446,(R Z7666 u64 64),(R u1 Z12 1)⟩,⟨(R u47 Z724 47),(R Z4699 u124 124),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5538 u120 120),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u48 Z2465 48),(R Z6529 u64 64),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z175,Z3789,Z175,Z175⟩,⟨(R u4 Z980 4),Z5004,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1851 68),(R Z5743 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2735 53),Z6800,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z384,(R Z4194 u91 91),Z384,Z384⟩,⟨Z1160,(R Z5265 u124 124),Z1160,Z1160⟩,⟨(R u48 Z2032 48),Z5978,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z2932 121),(R Z7081 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z618,(R Z4412 u124 124),Z618,Z618⟩,⟨Z1394,Z5395,Z1394,Z1394⟩,⟨(R Z2240 u111 111),Z6262,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3205,(R Z7410 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3566,Z7721,(R u65 Z29 65)⟩,⟨(R Z757 u111 111),Z4731,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5577 u120 120),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2582,(R Z6600 u64 64),Z2582,Z2582⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3841,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u68 Z1016 68),(R Z5033 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1907 117),(R Z5808 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2753,(R Z6877 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z436,Z4245,Z436,Z436⟩,⟨(R u32 Z1200 32),(R Z5300 u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2095 57),Z6046,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2948 57),(R Z7151 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z644,Z4512,Z644,Z644⟩,⟨Z1461,(R Z5420 u91 91),Z1461,Z1461⟩,⟨(R u47 Z2310 47),Z6334,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7467 u64 64),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3615,(R Z7765 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z864,(R Z4949 u124 124),Z864,Z864⟩,⟨(R u106 Z1743 106),(R Z5676 u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2659,(R Z6669 u64 64),Z2659,Z2659⟩⟩,⟨⟨Z306,Z3880,Z306,Z306⟩,⟨(R u86 Z1110 86),Z5197,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1952,(R Z5833 u120 120),Z1952,Z1952⟩,⟨(R u53 Z2810 53),Z6953,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z514,(R Z4302 u124 124),Z514,Z514⟩,⟨(R Z1282 u91 91),(R Z5326 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2169 106),Z6114,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z3010 57),(R Z7201 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4598,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1507,(R Z5462 u91 91),Z1507,Z1507⟩,⟨(R u78 Z2384 78),(R Z6398 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3352,(R Z7511 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3651,(R Z7826 u64 64),(R u4 Z158 4)⟩,⟨Z928,Z4971,Z928,Z928⟩,⟨Z1813,(R Z5705 u124 124),Z1813,Z1813⟩,⟨Z2684,Z6725,Z2684,Z2684⟩⟩,⟨⟨(R u4 Z345 4),Z4090,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u86 Z1128 86),Z5224,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1981,(R Z5865 u120 120),Z1981,Z1981⟩,⟨(R Z2881 u64 64),Z7009,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4358 u91 91) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1331,Z5361,Z1331,Z1331⟩,⟨Z2189,Z6174,Z2189,Z2189⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7289 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z708,(R Z4638 u124 124),Z708,Z708⟩,⟨(R u32 Z1559 32),(R (R Z5505 u91 91) u120 120),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u47 Z2413 47),Z6470,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3390,Z7586,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3493,(R Z7684 u64 64),(R u1 Z16 1)⟩,⟨Z734,(R (R Z4710 u120 120) u124 124),Z734,Z734⟩,⟨(R u32 Z1607 32),Z5551,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R (R u48 Z2480 48) u64 64),Z6542,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩⟩,⟨⟨(R u1 Z182 1),Z3803,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u4 Z987 4),(R Z5009 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),(R (R Z5747 u120 120) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2739 117),Z6833,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z395 1),Z4208,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1165,Z5280,Z1165,Z1165⟩,⟨(R u48 Z2044 48),Z5994,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2936 121),(R Z7117 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z622 u14 14),Z4470,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R u32 Z1407 32),(R Z5405 u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2250,(R Z6290 u64 64),Z2250,Z2250⟩,⟨Z3209,Z7428,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3575,Z7728,(R u65 Z33 65)⟩,⟨(R u48 (R u32 Z777 32) 48),Z4925,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u1 Z1663 1),(R (R Z5581 u120 120) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,Z6614,Z2607,Z2607⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3860,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5044 u124 124),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u117 Z1914 117),(R Z5813 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2758 53),(R Z6900 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z464 u42 42),Z4250,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u86 Z1211 86),(R Z5304 u124 124),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6062,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2955 57),Z7168,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4524,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1473,(R (R Z5427 u91 91) u120 120),Z1473,Z1473⟩,⟨(R Z2345 u111 111),Z6350,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R Z7473 u64 64),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3620,(R Z7790 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z887 u22 22),(R Z4954 u91 91),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u106 Z1755 106),Z5682,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2663,Z6674,Z2663,Z2663⟩⟩,⟨⟨Z321,Z3884,Z321,Z321⟩,⟨(R u86 Z1116 86),(R Z5205 u124 124),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1963,Z5837,Z1963,Z1963⟩,⟨(R u53 Z2821 53),(R Z6970 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z532,Z4308,Z532,Z532⟩,⟨Z1302,Z5332,Z1302,Z1302⟩,⟨(R u106 Z2175 106),Z6130,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z3014 57),Z7246,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4608 u120 120),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R (R Z5478 u91 91) u124 124),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u78 Z2394 78),Z6418,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3359,Z7533,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3729,Z7835,(R u68 Z163 68)⟩,⟨Z941,(R Z4976 u124 124),Z941,Z941⟩,⟨Z1818,Z5719,Z1818,Z1818⟩,⟨(R (R Z2714 u120 120) u124 124),Z6742,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z352 4),Z4099,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1132,(R Z5231 u120 120),Z1132,Z1132⟩,⟨(R u47 Z1995 47),(R (R Z5869 u120 120) u124 124),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2914 57),(R Z7026 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4364 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1338,Z5368,Z1338,Z1338⟩,⟨Z2198,Z6202,Z2198,Z2198⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7342 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u47 Z712 47),Z4648,(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u32 Z1563 32),Z5521,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u47 Z2417 47),(R Z6492 u64 64),(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3417,(R Z7596 u64 64),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,Z7703,(R u65 Z21 65)⟩,⟨Z742,(R Z4718 u120 120),Z742,Z742⟩,⟨(R u32 Z1612 32),Z5558,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6568 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z206 65),Z3827,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u68 Z1002 68),Z5023,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),(R Z5751 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2743 117),Z6846,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z405 1),Z4220,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1176,Z5284,Z1176,Z1176⟩,⟨Z2060,Z6010,Z2060,Z2060⟩,⟨(R u121 Z2940 121),Z7128,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z628 78),Z4490,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5409 u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R Z2266 u42 42),Z6302,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3246,(R Z7443 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3589,Z7739,(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z809 u96 96) u112 112),Z4935,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u65 Z1694 65),Z5586,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,Z6630,Z2611,Z2611⟩⟩,⟨⟨(R u78 Z269 78),Z3866,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u117 Z1064 117),(R Z5048 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1928,Z5823,Z1928,Z1928⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6917,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4268,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u57 Z1242 57),Z5312,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),Z6077,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7186,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4542 u124 124),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1495,(R Z5445 u91 91),Z1495,Z1495⟩,⟨(R u48 Z2350 48),Z6366,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3323,(R Z7478 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3637,(R Z7802 u64 64),(R u4 Z146 4)⟩,⟨(R u86 Z895 86),(R Z4960 u91 91),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1788,Z5686,Z1788,Z1788⟩,⟨Z2668,Z6694,Z2668,Z2668⟩⟩,⟨⟨Z329,Z4060,Z329,Z329⟩,⟨(R u86 Z1120 86),(R Z5213 u91 91),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1968,(R (R Z5857 u120 120) u124 124),Z1968,Z1968⟩,⟨(R u117 Z2845 117),Z6990,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4316 u91 91),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1315,(R Z5337 u124 124),Z1315,Z1315⟩,⟨(R u106 Z2180 106),Z6146,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z3039 121),Z7261,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4617,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u78 Z1545 78),(R (R Z5484 u91 91) u120 120),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u48 (R u47 Z2405 47) 48),Z6430,(R u48 (R u47 Z2405 47) 48),(R u48 (R u47 Z2405 47) 48)⟩,⟨Z3376,(R Z7556 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3756,(R Z7842 u64 64),(R u68 Z167 68)⟩,⟨Z966,Z4993,Z966,Z966⟩,⟨(R u4 Z1828 4),Z5726,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z6763 u64 64),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4108 u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1137,Z5247,Z1137,Z1137⟩,⟨Z2013,Z5895,Z2013,Z2013⟩,⟨(R u57 Z2920 57),Z7038,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4380,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1347,Z5372,Z1347,Z1347⟩,⟨Z2224,Z6218,Z2224,Z2224⟩,⟨Z3158,Z7356,Z3158,Z3158⟩⟩,⟨⟨Z716,(R Z4679 u120 120),Z716,Z716⟩,⟨Z1568,Z5527,Z1568,Z1568⟩,⟨(R u47 Z2421 47),Z6506,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3424,(R Z7626 u64 64),Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3441,(R Z7642 u64 64),(R u1 Z9 1)⟩,⟨(R u47 Z721 47),Z4692,(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1599,Z5533,Z1599,Z1599⟩,⟨(R u48 (R u47 Z2459 47) 48),Z6519,(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩⟩,⟨⟨(R u68 Z172 68),Z3784,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u4 Z973 4),Z5000,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),Z5738,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2725 53),Z6788,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4118,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1155,Z5262,Z1155,Z1155⟩,⟨(R Z2028 u111 111),Z5966,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2928 57),Z7071,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4408 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1365,Z5392,Z1365,Z1365⟩,⟨(R Z2237 u111 111),Z6238,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3183,(R Z7391 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3540,(R Z7717 u64 64),(R u65 Z26 65)⟩,⟨(R Z754 u111 111),(R Z4727 u124 124),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u32 Z1623 32),Z5565,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2560,Z6586,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z219 65),Z3833,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u68 Z1012 68),Z5028,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1900 117),Z5795,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2749 117),Z6863,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4238 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1181,Z5291,Z1181,Z1181⟩,⟨(R (R Z2081 u112 112) u120 120),Z6034,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u121 Z2945 121),Z7143,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4506,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1449,(R Z5416 u124 124),Z1449,Z1449⟩,⟨(R u47 Z2299 47),Z6322,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R Z3261 u111 111),(R Z7460 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3596,Z7757,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u65 Z851 65),Z4943,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1734 u42 42),Z5661,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2635,Z6654,Z2635,Z2635⟩⟩,⟨⟨Z302,Z3876,Z302,Z302⟩,⟨(R u86 Z1105 86),(R Z5054 u124 124),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1942,(R Z5828 u120 120),Z1942,Z1942⟩,⟨(R u53 Z2807 53),Z6942,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4291,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u121 Z1271 121),(R Z5322 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2164 106),(R Z6098 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3001 57),Z7197,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4552,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1500,(R Z5456 u91 91),Z1500,Z1500⟩,⟨(R u106 Z2380 106),Z6379,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3339,(R Z7488 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3645,Z7818,(R u4 Z155 4)⟩,⟨Z914,Z4967,Z914,Z914⟩,⟨Z1803,(R Z5698 u120 120),Z1803,Z1803⟩,⟨Z2679,(R Z6712 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R u4 Z339 4),Z4080,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u86 Z1125 86),(R Z5220 u91 91),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1975,Z5862,Z1975,Z1975⟩,⟨Z2875,Z7005,Z2875,Z2875⟩⟩,⟨⟨(R u4 Z554 4),(R Z4346 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1326,Z5355,Z1326,Z1326⟩,⟨(R u106 Z2186 106),(R Z6166 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z3075 u64 64),(R Z7282 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z705,Z4632,Z705,Z705⟩,⟨(R u32 Z1556 32),(R (R Z5495 u91 91) u120 120),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u48 (R u47 Z2410 47) 48),Z6454,(R u48 (R u47 Z2410 47) 48),(R u48 (R u47 Z2410 47) 48)⟩,⟨Z3385,Z7576,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3488,(R Z7672 u64 64),(R u1 Z13 1)⟩,⟨(R u47 Z725 47),Z4702,(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R Z1603 u96 96),(R Z5539 u124 124),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u48 Z2467 48),(R Z6530 u64 64),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u1 Z176 1),Z3797,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u4 Z982 4),Z5006,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),(R Z5744 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2736 53),Z6816,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z387,(R Z4196 u91 91),Z387,Z387⟩,⟨Z1161,Z5266,Z1161,Z1161⟩,⟨Z2033,Z5982,Z2033,Z2033⟩,⟨(R u121 Z2933 121),Z7105,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z619,Z4414,Z619,Z619⟩,⟨(R u32 Z1395 32),Z5396,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2241 u111 111),Z6266,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3206,Z7414,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3570,(R Z7722 u64 64),(R u65 Z30 65)⟩,⟨Z758,Z4732,Z758,Z758⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5578 u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2585,Z6602,Z2585,Z2585⟩⟩,⟨⟨(R Z250 u14 14),Z3854,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1018,Z5034,Z1018,Z1018⟩,⟨(R u117 Z1909 117),Z5809,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2754 53),(R Z6880 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z440,Z4246,Z440,Z440⟩,⟨(R u32 Z1202 32),Z5301,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u57 Z2097 57),Z6050,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2950 57),(R Z7157 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z645,Z4518,Z645,Z645⟩,⟨Z1469,(R Z5422 u91 91),Z1469,Z1469⟩,⟨Z2320,Z6342,Z2320,Z2320⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7468,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3616,(R Z7768 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z873,Z4950,Z873,Z873⟩,⟨Z1744,(R Z5677 u124 124),Z1744,Z1744⟩,⟨Z2660,(R Z6670 u64 64),Z2660,Z2660⟩⟩,⟨⟨Z307,Z3881,Z307,Z307⟩,⟨(R u86 Z1113 86),Z5200,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1954,(R Z5834 u120 120),Z1954,Z1954⟩,⟨(R u53 Z2817 53),(R Z6958 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z515,(R Z4303 u124 124),Z515,Z515⟩,⟨Z1288,Z5328,Z1288,Z1288⟩,⟨(R u106 Z2171 106),Z6118,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z3011 57),Z7227,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4600,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1513 32),(R Z5463 u91 91),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u106 Z2391 106),Z6406,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3353,Z7520,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3672,(R Z7829 u64 64),(R u68 Z160 68)⟩,⟨Z935,Z4973,Z935,Z935⟩,⟨Z1814,(R Z5706 u124 124),Z1814,Z1814⟩,⟨Z2690,(R Z6730 u64 64),Z2690,Z2690⟩⟩,⟨⟨(R u4 Z346 4),Z4092,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1129,Z5226,Z1129,Z1129⟩,⟨(R u47 Z1982 47),(R Z5866 u124 124),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R Z2883 u64 64),Z7010,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4359 u91 91) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1335,Z5362,Z1335,Z1335⟩,⟨Z2193,Z6178,Z2193,Z2193⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7292 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u47 Z709 47),Z4642,(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R u32 Z1560 32),(R (R Z5506 u91 91) u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u47 Z2414 47),Z6474,(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3412,(R Z7587 u64 64),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3495,(R Z7687 u64 64),(R u1 Z17 1)⟩,⟨Z736,(R (R Z4712 u120 120) u124 124),Z736,Z736⟩,⟨(R u32 Z1608 32),Z5554,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6546,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z186 1),Z3806,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u4 Z989 4),Z5010,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),(R Z5748 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2740 117),Z6837,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z396 1),Z4210,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1169,(R Z5281 u120 120),Z1169,Z1169⟩,⟨(R u48 Z2047 48),Z5998,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z2937 121),Z7122,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z623 u14 14),Z4472,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1418,Z5406,Z1418,Z1418⟩,⟨Z2252,(R Z6292 u64 64),Z2252,Z2252⟩,⟨Z3211,(R Z7433 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3577,(R Z7729 u64 64),(R u65 Z34 65)⟩,⟨(R u48 (R u32 Z778 32) 48),Z4928,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u1 Z1668 1),(R Z5582 u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2608,Z6622,Z2608,Z2608⟩⟩,⟨⟨(R u78 Z263 78),Z3861,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5045,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u117 Z1917 117),(R Z5814 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2761 53),Z6902,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4254 u91 91),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5307 u120 120) u124 124),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6066,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2977 121),(R Z7169 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4536,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1474,(R Z5429 u91 91),Z1474,Z1474⟩,⟨Z2346,Z6354,Z2346,Z2346⟩,⟨Z3317,Z7474,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3632,(R Z7793 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z888,(R Z4955 u91 91),Z888,Z888⟩,⟨Z1761,(R Z5683 u120 120),Z1761,Z1761⟩,⟨Z2665,Z6682,Z2665,Z2665⟩⟩,⟨⟨Z322,Z3886,Z322,Z322⟩,⟨(R u86 Z1117 86),Z5207,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1964,(R Z5854 u124 124),Z1964,Z1964⟩,⟨(R u53 Z2822 53),Z6972,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z540 u91 91),Z4309,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1305,Z5334,Z1305,Z1305⟩,⟨(R u106 Z2176 106),Z6137,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3015 57),(R Z7247 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4610 u124 124),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u78 Z1536 78),(R Z5479 u91 91),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u48 (R u47 Z2402 47) 48),Z6422,(R u48 (R u47 Z2402 47) 48),(R u48 (R u47 Z2402 47) 48)⟩,⟨Z3372,(R Z7538 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3733,(R Z7836 u64 64),(R u68 Z164 68)⟩,⟨Z942,Z4977,Z942,Z942⟩,⟨(R u4 Z1822 4),Z5720,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2715 u120 120),Z6746,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u4 Z353 4),Z4102,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1134,(R Z5232 u124 124),Z1134,Z1134⟩,⟨Z2000,(R (R Z5870 u120 120) u124 124),Z2000,Z2000⟩,⟨(R u57 Z2916 57),(R Z7030 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4366 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1339,(R Z5369 u120 120),Z1339,Z1339⟩,⟨(R u47 Z2207 47),Z6206,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7347,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z713,Z4674,Z713,Z713⟩,⟨Z1564,Z5523,Z1564,Z1564⟩,⟨(R u47 Z2418 47),Z6494,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3418,Z7603,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,(R Z7704 u64 64),(R u65 Z22 65)⟩,⟨Z743,(R Z4720 u120 120),Z743,Z743⟩,⟨(R u32 Z1614 32),Z5561,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6570,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z212 65),Z3828,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u68 Z1004 68),Z5024,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,Z5752,Z1871,Z1871⟩,⟨(R u117 Z2744 117),(R Z6847 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4224,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1177,Z5287,Z1177,Z1177⟩,⟨(R (R Z2077 u112 112) u120 120),Z6014,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u121 Z2941 121),Z7131,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4498 u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5412 u120 120) u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u106 Z2270 106),Z6306,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3255,Z7447,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3591,(R Z7740 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u1 Z814 1),(R Z4937 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),Z5657,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z6634,Z2613,Z2613⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3868,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u117 Z1067 117),Z5049,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1931,(R Z5824 u120 120),Z1931,Z1931⟩,⟨(R u117 Z2787 117),(R Z6931 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4282,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u57 Z1248 57),(R Z5315 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),Z6078,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2981 121),(R Z7187 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4543 u124 124),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1496,(R Z5446 u91 91),Z1496,Z1496⟩,⟨(R u48 Z2351 48),Z6370,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3325,Z7479,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3639,(R Z7807 u64 64),(R u4 Z147 4)⟩,⟨(R u86 Z897 86),(R (R Z4962 u91 91) u120 120),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1789,Z5693,Z1789,Z1789⟩,⟨Z2671,(R Z6697 u64 64),Z2671,Z2671⟩⟩,⟨⟨Z330,(R Z4062 u91 91),Z330,Z330⟩,⟨(R u86 Z1121 86),(R Z5214 u91 91),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1971,(R Z5858 u120 120),Z1971,Z1971⟩,⟨(R u117 Z2846 117),(R Z6991 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4322 u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1316,Z5338,Z1316,Z1316⟩,⟨(R u106 Z2182 106),Z6149,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z3050 u91 91) u124 124),Z7263,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u78 Z701 78),Z4619,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R (R Z5485 u91 91) u124 124),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u48 (R u47 Z2406 47) 48),Z6434,(R u48 (R u47 Z2406 47) 48),(R u48 (R u47 Z2406 47) 48)⟩,⟨Z3378,(R Z7560 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3759,Z7844,(R u68 Z168 68)⟩,⟨(R Z967 u91 91),Z4994,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1831 4),(R Z5728 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2721 53),Z6767,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4110 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1143,Z5249,Z1143,Z1143⟩,⟨(R Z2024 u111 111),Z5923,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2921 57),Z7042,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4392,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1349,Z5382,Z1349,Z1349⟩,⟨Z2225,Z6226,Z2225,Z2225⟩,⟨(R Z3179 u64 64),(R Z7361 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z717,(R Z4682 u124 124),Z717,Z717⟩,⟨Z1571,(R Z5528 u120 120),Z1571,Z1571⟩,⟨(R u47 Z2427 47),Z6510,(R u47 Z2427 47),(R u47 Z2427 47)⟩,⟨Z3425,(R Z7629 u64 64),Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3443,(R Z7651 u64 64),(R u1 Z10 1)⟩,⟨Z722,(R Z4695 u120 120),Z722,Z722⟩,⟨(R (R Z1600 u91 91) u96 96),Z5534,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u48 (R u47 Z2461 47) 48),Z6526,(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩⟩,⟨⟨(R u68 Z173 68),Z3786,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u4 Z976 4),Z5001,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1838 4),(R Z5739 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),Z6791,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4120,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1157,Z5263,Z1157,Z1157⟩,⟨(R Z2029 u111 111),Z5970,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2929 57),Z7076,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4410 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1366,(R Z5393 u120 120),Z1366,Z1366⟩,⟨(R Z2238 u111 111),Z6242,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3198,(R Z7394 u64 64),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3550,Z7718,(R u65 Z27 65)⟩,⟨(R Z755 u111 111),Z4729,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5572,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2576,Z6594,Z2576,Z2576⟩⟩,⟨⟨Z225,Z3835,Z225,Z225⟩,⟨(R u68 Z1013 68),Z5030,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),Z5806,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2751 117),(R Z6868 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4242 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,Z5298,Z1182,Z1182⟩,⟨(R (R Z2082 u112 112) u120 120),Z6038,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z2946,(R Z7144 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z635 78),Z4508,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1450,Z5417,Z1450,Z1450⟩,⟨Z2302,Z6326,Z2302,Z2302⟩,⟨(R Z3263 u111 111),Z7462,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3613,(R Z7758 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u65 Z854 65),Z4944,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1735,Z5662,Z1735,Z1735⟩,⟨Z2639,Z6658,Z2639,Z2639⟩⟩,⟨⟨Z303,Z3877,Z303,Z303⟩,⟨(R u86 Z1107 86),(R Z5055 u124 124),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1945,Z5830,Z1945,Z1945⟩,⟨(R u53 Z2808 53),Z6944,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z493,(R Z4298 u120 120),Z493,Z493⟩,⟨(R u121 Z1279 121),(R (R Z5324 u91 91) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2166 106),(R Z6100 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3002 57),Z7198,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4590,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1501 32),(R (R Z5460 u91 91) u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6386,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3341,Z7495,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3647,Z7819,(R u4 Z156 4)⟩,⟨Z917,Z4968,Z917,Z917⟩,⟨Z1805,(R Z5699 u124 124),Z1805,Z1805⟩,⟨Z2680,Z6716,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z340 4),Z4086,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u86 Z1126 86),(R Z5221 u91 91),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1976,(R (R Z5863 u120 120) u124 124),Z1976,Z1976⟩,⟨Z2878,Z7007,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4354 u91 91) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1328,(R Z5359 u120 120),Z1328,Z1328⟩,⟨(R u106 Z2187 106),(R Z6168 u64 64),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3077 u64 64),Z7285,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z706,(R Z4634 u120 120),Z706,Z706⟩,⟨(R u32 Z1557 32),(R (R (R Z5503 u91 91) u120 120) u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u48 (R u47 Z2411 47) 48),Z6462,(R u48 (R u47 Z2411 47) 48),(R u48 (R u47 Z2411 47) 48)⟩,⟨Z3386,(R Z7577 u64 64),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3489,(R Z7677 u64 64),(R u1 Z14 1)⟩,⟨Z732,Z4704,Z732,Z732⟩,⟨(R (R Z1604 u91 91) u96 96),Z5540,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u48 Z2469 48),(R Z6532 u64 64),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u1 Z180 1),Z3799,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u4 Z984 4),Z5007,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),Z5745,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2737 117),Z6823,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4200,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1163,Z5267,Z1163,Z1163⟩,⟨(R u48 Z2038 48),Z5986,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 Z2934 121),(R Z7106 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4416,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1398,Z5403,Z1398,Z1398⟩,⟨Z2242,Z6270,Z2242,Z2242⟩,⟨Z3207,Z7421,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,Z7723,(R u65 Z31 65)⟩,⟨(R u32 Z766 32),(R Z4922 u91 91),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5579,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2598,Z6606,Z2598,Z2598⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3858,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨Z1023,Z5035,Z1023,Z1023⟩,⟨(R u117 Z1911 117),(R (R Z5811 u120 120) u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2755 53),(R Z6883 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z461 u14 14),Z4247,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1205 u22 22),Z5302,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u57 Z2099 57),Z6054,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2951 57),(R Z7162 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z651,Z4520,Z651,Z651⟩,⟨Z1470,(R Z5423 u91 91),Z1470,Z1470⟩,⟨(R Z2342 u111 111),(R Z6346 u64 64),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7470,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3617,Z7778,(R u68 (R u65 Z115 65) 68)⟩,⟨Z879,Z4951,Z879,Z879⟩,⟨(R u106 Z1746 106),Z5678,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2661,(R Z6671 u64 64),Z2661,Z2661⟩⟩,⟨⟨Z316,Z3882,Z316,Z316⟩,⟨(R u86 Z1114 86),Z5202,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1961,(R Z5835 u124 124),Z1961,Z1961⟩,⟨(R u53 Z2818 53),Z6961,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z517,(R Z4304 u124 124),Z517,Z517⟩,⟨Z1299,Z5329,Z1299,Z1299⟩,⟨(R u106 Z2173 106),Z6122,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z3012 57),Z7233,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z694 78),Z4604,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u86 Z1531 86),(R Z5473 u91 91),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6410,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3355,Z7527,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3675,(R Z7832 u64 64),(R u68 Z161 68)⟩,⟨Z938,Z4974,Z938,Z938⟩,⟨Z1815,Z5707,Z1815,Z1815⟩,⟨Z2696,Z6733,Z2696,Z2696⟩⟩,⟨⟨(R u4 Z347 4),Z4097,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1130,Z5227,Z1130,Z1130⟩,⟨Z1984,(R Z5867 u124 124),Z1984,Z1984⟩,⟨(R Z2884 u64 64),(R Z7015 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4360 u91 91) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1336,Z5365,Z1336,Z1336⟩,⟨(R u47 Z2194 47),Z6182,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7306 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z710,Z4644,Z710,Z710⟩,⟨(R u32 Z1561 32),(R (R Z5507 u91 91) u124 124),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u47 Z2415 47),Z6478,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3413,Z7593,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,Z7695,(R u1 Z18 1)⟩,⟨Z737,(R Z4714 u120 120),Z737,Z737⟩,⟨(R u32 Z1609 32),(R Z5555 u120 120),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6562,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z192 1),Z3823,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u4 Z990 4),Z5011,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1862 68),(R Z5749 u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2741 117),(R Z6838 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4212,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1172,(R Z5282 u124 124),Z1172,Z1172⟩,⟨(R u48 Z2050 48),Z6002,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z2938 121),Z7126,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z626 78),Z4482,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5407,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u48 Z2259 48),Z6294,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3233 u64 64),Z7435,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3581,(R Z7732 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u78 Z785 78),Z4931,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u65 Z1689 65),(R Z5583 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2609,(R Z6626 u64 64),Z2609,Z2609⟩⟩,⟨⟨(R u86 Z264 86),Z3862,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5046,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1919,(R Z5815 u124 124),Z1919,Z1919⟩,⟨(R u117 Z2784 117),Z6913,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4256 u91 91),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1235,(R Z5308 u120 120),Z1235,Z1235⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6070,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7172 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4538 u120 120),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1476,(R Z5430 u91 91),Z1476,Z1476⟩,⟨(R Z2347 u111 111),Z6358,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3319,Z7475,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3633,(R Z7796 u64 64),(R u4 Z144 4)⟩,⟨(R Z890 u22 22),(R Z4957 u91 91),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1765,(R Z5684 u124 124),Z1765,Z1765⟩,⟨Z2666,(R Z6686 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z327,Z4054,Z327,Z327⟩,⟨(R u86 Z1118 86),(R Z5208 u91 91),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1965,Z5855,Z1965,Z1965⟩,⟨(R u117 Z2843 117),(R Z6981 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z541,Z4310,Z541,Z541⟩,⟨Z1310,Z5335,Z1310,Z1310⟩,⟨(R u106 Z2177 106),Z6138,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z3036 121),Z7255,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4612 u124 124),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z5480 u91 91),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u48 (R u47 Z2403 47) 48),Z6425,(R u48 (R u47 Z2403 47) 48),(R u48 (R u47 Z2403 47) 48)⟩,⟨Z3373,Z7540,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3739,Z7838,(R u68 Z165 68)⟩,⟨Z956,Z4978,Z956,Z956⟩,⟨(R u4 Z1825 4),(R Z5721 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2716 u124 124),(R Z6747 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z361 68),Z4104,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1135,Z5233,Z1135,Z1135⟩,⟨Z2007,(R Z5871 u120 120),Z2007,Z2007⟩,⟨(R u57 Z2917 57),(R Z7033 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4374,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1340,(R Z5370 u124 124),Z1340,Z1340⟩,⟨Z2219,Z6210,Z2219,Z2219⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7351,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u47 Z714 47),Z4676,(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1566,Z5524,Z1566,Z1566⟩,⟨(R u47 Z2419 47),Z6498,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3420,(R Z7604 u64 64),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,Z7706,(R u65 Z23 65)⟩,⟨Z745,(R Z4722 u124 124),Z745,Z745⟩,⟨(R u32 Z1617 32),(R Z5562 u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6574,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3829,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u68 Z1006 68),(R Z5025 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),(R Z5792 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2745 117),Z6852,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4230,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1178,(R Z5288 u120 120),Z1178,Z1178⟩,⟨(R Z2078 u112 112),Z6022,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2942 121),Z7135,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4500 u120 120),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5413 u120 120),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u106 Z2272 106),Z6310,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3258 u111 111),Z7451,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3593,(R Z7747 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u1 Z823 1),Z4938,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),Z5658,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,Z6638,Z2620,Z2620⟩⟩,⟨⟨Z281,Z3873,Z281,Z281⟩,⟨(R u117 Z1069 117),(R (R Z5051 u120 120) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1935,(R Z5825 u124 124),Z1935,Z1935⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6934,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u106 Z476 106),Z4284,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u57 Z1250 57),(R Z5316 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2126 121),Z6082,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7191,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4544 u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1497,(R (R Z5450 u91 91) u120 120),Z1497,Z1497⟩,⟨Z2356,Z6374,Z2356,Z2356⟩,⟨Z3327,Z7481,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3641,(R Z7811 u64 64),(R u4 Z152 4)⟩,⟨(R u86 Z901 86),(R (R Z4963 u91 91) u124 124),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1790,(R Z5694 u120 120),Z1790,Z1790⟩,⟨Z2673,(R Z6698 u64 64),Z2673,Z2673⟩⟩,⟨⟨Z332,(R Z4064 u91 91),Z332,Z332⟩,⟨(R u86 Z1122 86),(R Z5217 u91 91),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1972,(R Z5859 u120 120),Z1972,Z1972⟩,⟨(R u117 Z2847 117),Z6995,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z546,(R Z4324 u91 91),Z546,Z546⟩,⟨Z1317,Z5339,Z1317,Z1317⟩,⟨(R u106 Z2183 106),Z6154,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3072,(R Z7264 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u78 Z702 78),Z4620,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1553,(R Z5486 u91 91),Z1553,Z1553⟩,⟨(R u48 (R u47 Z2407 47) 48),Z6442,(R u48 (R u47 Z2407 47) 48),(R u48 (R u47 Z2407 47) 48)⟩,⟨Z3380,(R Z7566 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3776,(R Z7845 u64 64),(R u68 Z169 68)⟩,⟨(R Z968 u91 91),Z4997,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1833 4),(R Z5729 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2722 53),(R Z6778 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4113,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1146,Z5250,Z1146,Z1146⟩,⟨(R Z2025 u111 111),Z5954,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2922 57),Z7051,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4402,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1358,(R Z5387 u124 124),Z1358,Z1358⟩,⟨Z2230,(R Z6230 u64 64),Z2230,Z2230⟩,⟨(R Z3180 u64 64),Z7368,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u47 Z718 47),(R Z4683 u124 124),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1593,(R Z5529 u124 124),Z1593,Z1593⟩,⟨(R u48 (R u47 Z2455 47) 48),Z6514,(R u48 (R u47 Z2455 47) 48),(R u48 (R u47 Z2455 47) 48)⟩,⟨Z3427,(R Z7632 u64 64),Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33232 ok33232)
