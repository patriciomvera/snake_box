import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s35613 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 2056411) (lf 792710506539778060) (lf 286725)) (node (lf 125905692598437) (lf 1008905281503756340) (lf 125905692598437) (lf 125905692598437)) (node (lf 8389107757) (lf 8855355985369596788782) (lf 8389107757) (lf 8389107757)) (node (lf 1126020867820241050) (lf 8486511200076538052698) (lf 1126020867820241050) (lf 1126020867820241050))) (node (node (lf 1812062219) (lf 3260687) (lf 792714904586289172) (lf 1812062219)) (node (lf 11745452171) (lf 1144037459715145824) (lf 11745452171) (lf 11745452171)) (node (lf 13624729795) (lf 9298167918430513791028) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 1022435872064864268) (lf 1876069) (lf 1876069))) (node (node (lf 10403111059) (lf 3473729) (lf 7969741125347505913888) (lf 10403111059)) (node (lf 3288702993) (lf 1008918473160097820) (lf 3288702993) (lf 3288702993)) (node (lf 51132458639373) (lf 8855355991966666555450) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958115) (lf 1022407286104293408) (lf 1958115) (lf 1958115))) (node (node (lf 18143888236557) (lf 3252619) (lf 8117414165925346115632) (lf 18143888236557)) (node (lf 135802505339063) (lf 7896044227642150830124) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564352149) (lf 8855473095452583051340) (lf 14564352149) (lf 14564352149)) (node (lf 811091) (lf 1022438074443595838) (lf 811091) (lf 811091)))) (node (node (node (lf 1335435) (lf 140204310388927) (lf 8117459182130410602508) (lf 1335435)) (node (lf 96218610196643) (lf 102263507845178) (lf 96218610196643) (lf 96218610196643)) (node (lf 1564735) (lf 9298140893534214635566) (lf 1564735) (lf 1564735)) (node (lf 12839492374438441746460) (lf 8486529217773582450784) (lf 12839492374438441746460) (lf 12839492374438441746460))) (node (node (lf 81000833945388945089052676) (lf 3277083) (lf 8560280123490093989908) (lf 81000833945388945089052676)) (node (lf 103915460059301) (lf 131950321795184) (lf 103915460059301) (lf 103915460059301)) (node (lf 47834057990211) (lf 8264979114614571089974) (lf 47834057990211) (lf 47834057990211)) (node (lf 135805324288199) (lf 124804099981326) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10256632912558071889926) (lf 3539277) (lf 7969822190140798730272) (lf 10256632912558071889926)) (node (lf 1466419) (lf 1080981565829988380) (lf 1466419) (lf 1466419)) (node (lf 52232104534031) (lf 8265123232001670463546) (lf 52232104534031) (lf 52232104534031)) (node (lf 8389500973) (lf 1022420480512458788) (lf 8389500973) (lf 8389500973))) (node (node (lf 51129237020685) (lf 3473791) (lf 7305766440476973973564) (lf 51129237020685)) (node (lf 3825655833) (lf 8486466138791496826924) (lf 3825655833) (lf 3825655833)) (node (lf 1098999269854576788) (lf 9298122896727891165262) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1859795) (lf 1044959922616074328) (lf 1859795) (lf 1859795)))) (node (node (node (lf 122887) (lf 8389599345) (lf 6936768483318561112078) (lf 122887)) (node (lf 7046766631) (lf 113258758340686) (lf 7046766631) (lf 7046766631)) (node (lf 17114325179) (lf 1144009971320422446) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701911) (lf 9371981942711529554020) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 9961593105863866925062) (lf 3260711) (lf 6125039693076896153626) (lf 9961593105863866925062)) (node (lf 8707709976289488486540) (lf 1008900880973791260) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1646665) (lf 9371873831031705026614) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 124804502634516) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 2214797333) (lf 3473755) (lf 8117540257918819696672) (lf 2214797333)) (node (lf 29140480991253) (lf 1035953265466703900) (lf 29140480991253) (lf 29140480991253)) (node (lf 13893214353) (lf 1035930176930496570) (lf 13893214353) (lf 13893214353)) (node (lf 8523735143) (lf 124805710594086) (lf 8523735143) (lf 8523735143))) (node (node (lf 855771900466610318) (lf 126450682527751) (lf 990900775981645894) (lf 855771900466610318)) (node (lf 94905178124558541550600218) (lf 1026915281094344748) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 972895731106496662) (lf 1035941172046774350) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2007221) (lf 8117234002149041668108) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1384583) (lf 3547567) (lf 693635712783958036) (lf 1384583)) (node (lf 15637881001) (lf 1144031962157006934) (lf 15637881001) (lf 15637881001)) (node (lf 4094107697) (lf 8265060178308352278580) (lf 4094107697) (lf 4094107697)) (node (lf 6510321753) (lf 1144052852273938552) (lf 6510321753) (lf 6510321753))) (node (node (lf 11879456911) (lf 3522869) (lf 7010591495007622332442) (lf 11879456911)) (node (lf 131404458762415) (lf 98964099989532) (lf 131404458762415) (lf 131404458762415)) (node (lf 15638143177) (lf 9298167919530025418806) (lf 15638143177) (lf 15638143177)) (node (lf 893027) (lf 1022405086678351898) (lf 893027) (lf 893027))) (node (node (lf 7969822190145161576596) (lf 3506535) (lf 8560081975002093977638) (lf 7969822190145161576596)) (node (lf 9002857885867424759956) (lf 6862972516317008347180) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1080987069563076752) (lf 9298122895628379537484) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 1974385) (lf 1022438074040942648) (lf 1974385) (lf 1974385))) (node (node (lf 11476967587) (lf 94566926450732) (lf 11476967587) (lf 11476967587)) (node (lf 9224227823600260169882) (lf 9371756733043346669614) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564384921) (lf 8855446079352376918102) (lf 14564384921) (lf 14564384921)) (node (lf 16577781943) (lf 6789122472035066576908) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 548875) (lf 8389369917) (lf 7969822179145682452492) (lf 548875)) (node (lf 8412490009117514285188) (lf 1135006071070359604) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723570810909) (lf 8043708253324154880046) (lf 68723570810909) (lf 68723570810909)) (node (lf 1810525) (lf 9371954915616207143002) (lf 1810525) (lf 1810525))) (node (node (lf 13624254603) (lf 3195157) (lf 7969822183543728963604) (lf 13624254603)) (node (lf 1417261) (lf 125352379449349) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 1026919679140855860) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 1044959917515800588) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14161240211) (lf 3227973) (lf 6936768493214165762080) (lf 14161240211)) (node (lf 97318524526737) (lf 112158239719452) (lf 97318524526737) (lf 97318524526737)) (node (lf 14832738507) (lf 8043708259921224646714) (lf 14832738507) (lf 14832738507)) (node (lf 1859755) (lf 1022420480244023328) (lf 1859755) (lf 1859755))) (node (node (lf 33537051025429) (lf 3187075) (lf 972874282844225584) (lf 33537051025429)) (node (lf 135802505322663) (lf 837764096744439852) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832836757) (lf 1080976068808933452) (lf 14832836757) (lf 14832836757)) (node (lf 2023669) (lf 1044959920871243838) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1597603) (lf 140204511707326) (lf 8560280119092047478796) (lf 1597603)) (node (lf 127005338427555) (lf 1035940073541779532) (lf 127005338427555) (lf 127005338427555)) (node (lf 4228309039) (lf 1008901982096457774) (lf 4228309039) (lf 4228309039)) (node (lf 14832853197) (lf 8855473106447699329120) (lf 14832853197) (lf 14832853197))) (node (node (lf 112711552835723) (lf 3178785) (lf 7969714098252183502870) (lf 112711552835723)) (node (lf 97318390243469) (lf 1144046255673950320) (lf 97318390243469) (lf 97318390243469)) (node (lf 98531217821732469624815622) (lf 9371783759039157452854) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394278) (lf 1022405086275698708) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14429659287) (lf 3490127) (lf 7010609512704666730528) (lf 14429659287)) (node (lf 3959873587) (lf 1008926169741606940) (lf 3959873587) (lf 3959873587)) (node (lf 100949364644899552838074382) (lf 9371927876426256826426) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177933) (lf 1022435873675477028) (lf 16175177933) (lf 16175177933))) (node (node (lf 85837127663781805736280076) (lf 94567060045852) (lf 8560181066288524214332) (lf 85837127663781805736280076)) (node (lf 101717107974313) (lf 8265123224305089069100) (lf 101717107974313) (lf 101717107974313)) (node (lf 48934106488855) (lf 8855419053356566134862) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 127558583386206) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1171591) (lf 1024113) (lf 8117414147233648443406) (lf 1171591)) (node (lf 3825606697) (lf 981902375437156438) (lf 3825606697) (lf 3825606697)) (node (lf 17114325167) (lf 8264961099116549947444) (lf 17114325167) (lf 17114325167)) (node (lf 69825364451407) (lf 1135032458745413732) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 13892706443) (lf 3457325) (lf 7010483408616565243930) (lf 13892706443)) (node (lf 34637904994343) (lf 1135001672419213340) (lf 34637904994343) (lf 34637904994343)) (node (lf 5973286981) (lf 8855401025763917086774) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404901) (lf 1022407285433204758) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5972959257) (lf 3244383) (lf 6789149506826970382372) (lf 5972959257)) (node (lf 33538661720085) (lf 1144039658134208540) (lf 33538661720085) (lf 33538661720085)) (node (lf 16174932113) (lf 9372026955618059157562) (lf 16174932113) (lf 16174932113)) (node (lf 8523735087) (lf 1022424879364341808) (lf 8523735087) (lf 8523735087))) (node (node (lf 104464343285902) (lf 131950455947292) (lf 104464343285902) (lf 104464343285902)) (node (lf 105016045559979) (lf 1035922480349102124) (lf 105016045559979) (lf 105016045559979)) (node (lf 1108003719927611542) (lf 9372026966613175435342) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121147479) (lf 8117243009348296425484) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1384581) (lf 3227913) (lf 6936696429023057936404) (lf 1384581)) (node (lf 3020251171) (lf 119855828107354) (lf 3020251171) (lf 3020251171)) (node (lf 499761) (lf 8265105214304626065460) (lf 499761) (lf 499761)) (node (lf 15101305049) (lf 1022401787203895308) (lf 15101305049) (lf 15101305049))) (node (node (lf 1187981) (lf 3522871) (lf 8117414153830718210074) (lf 1187981)) (node (lf 131403384938639) (lf 1008906378532012060) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107553867) (lf 9298185933928534933558) (lf 6107553867) (lf 6107553867)) (node (lf 909411) (lf 1022413882771505178) (lf 909411) (lf 909411))) (node (node (lf 10404368996933625331722) (lf 3391851) (lf 8560118003799113007142) (lf 10404368996933625331722)) (node (lf 1499191) (lf 8855220876281263800364) (lf 1499191) (lf 1499191)) (node (lf 6107586579) (lf 8855419052257054507084) (lf 6107586579) (lf 6107586579)) (node (lf 16175194289) (lf 1044959920468590648) (lf 16175194289) (lf 16175194289))) (node (node (lf 1351717) (lf 918829990421299246) (lf 1351717) (lf 1351717)) (node (lf 4094124061) (lf 819750797746552878) (lf 4094124061) (lf 4094124061)) (node (lf 15101272217) (lf 1026938370838528086) (lf 15101272217) (lf 15101272217)) (node (lf 8121131097) (lf 8117288045344570212364) (lf 8121131097) (lf 8121131097))))) (node (node (node (node (lf 1204357) (lf 1139548161054703836) (lf 7969840193544191967244) (lf 1204357)) (node (lf 1368103) (lf 1008906381015384118) (lf 1368103) (lf 1368103)) (node (lf 139100906021037) (lf 9371873826633658515502) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718605901) (lf 1035947769116541018) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 11476885643) (lf 3211543) (lf 8117414150532183326740) (lf 11476885643)) (node (lf 90671650296583557193433100) (lf 1144039658134208519) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 11953940561512800755716) (lf 9371981916323250487348) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9003074085041039229092) (lf 1022407284896333838) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 83417800140907063963435012) (lf 3162439) (lf 7969786161343779700768) (lf 83417800140907063963435012)) (node (lf 132503030833321) (lf 981897974504865820) (lf 132503030833321) (lf 132503030833321)) (node (lf 14832738501) (lf 9298086856935755857978) (lf 14832738501) (lf 14832738501)) (node (lf 1941613) (lf 1022435873407041568) (lf 1941613) (lf 1941613))) (node (node (lf 51131384569883) (lf 3416479) (lf 8117414170323392626744) (lf 51131384569883)) (node (lf 9076653869361651925142) (lf 8855355984270085161004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832672917) (lf 1144026463994839116) (lf 14832672917) (lf 14832672917)) (node (lf 2007219) (lf 124807723860036) (lf 2007219) (lf 2007219)))) (node (node (node (lf 172037) (lf 8523849825) (lf 8117261024846317568014) (lf 172037)) (node (lf 8486285992611741450374) (lf 1135019265344110668) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823216705591) (lf 9298185929530488422446) (lf 69823216705591) (lf 69823216705591)) (node (lf 16980386013) (lf 1080987063925211232) (lf 16980386013) (lf 16980386013))) (node (node (lf 7527046280383705464964) (lf 3178789) (lf 8117396137233185439766) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 139646903238776) (lf 130304007577741) (lf 130304007577741)) (node (lf 127007486173379) (lf 918834387595395126) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454243941) (lf 1022418280415428628) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 118209782145171) (lf 3211609) (lf 8117423164328507850784) (lf 118209782145171)) (node (lf 12148170899) (lf 1135026961187029020) (lf 12148170899) (lf 12148170899)) (node (lf 13893165199) (lf 1008908579166224442) (lf 13893165199) (lf 13893165199)) (node (lf 15906676909) (lf 1022413883576811558) (lf 15906676909) (lf 15906676909))) (node (node (lf 12819112091) (lf 98965106622492) (lf 8117459209618201296958) (lf 12819112091)) (node (lf 101717040857240) (lf 9371927868729675431980) (lf 101717040857240) (lf 101717040857240)) (node (lf 119311441748167) (lf 8486511193479468286030) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566565) (lf 8117206980551277395980) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 139271) (lf 991329) (lf 8117243013746342936596) (lf 139271)) (node (lf 11879653543) (lf 1026938371845161046) (lf 11879653543) (lf 11879653543)) (node (lf 4228358177) (lf 9371765743541136310324) (lf 4228358177) (lf 4228358177)) (node (lf 12913288357932668993614) (lf 9298240003512342544486) (lf 12913288357932668993614) (lf 12913288357932668993614))) (node (node (lf 1140973581) (lf 3440943) (lf 8560009910810986151962) (lf 1140973581)) (node (lf 91277957943850287122169894) (lf 1035923578652311580) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1646791) (lf 8265123229802647207990) (lf 1646791) (lf 1646791)) (node (lf 132506789388457) (lf 1022420479572934678) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12416393367) (lf 3514795) (lf 8117360116132747804708) (lf 12416393367)) (node (lf 101716973740181) (lf 1144040757645852700) (lf 101716973740181) (lf 101716973740181)) (node (lf 16174915729) (lf 8043708269816829296716) (lf 16174915729) (lf 16174915729)) (node (lf 16175194319) (lf 124806381682736) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214830097) (lf 138547525812252) (lf 2214830097) (lf 2214830097)) (node (lf 103916399583387) (lf 9298239971626505338924) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426882073) (lf 8265123247394833252438) (lf 66526426882073) (lf 66526426882073)) (node (lf 8523800631) (lf 6789095450437302304780) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1646737) (lf 3178765) (lf 720657310548230164) (lf 1646737)) (node (lf 3959808043) (lf 1026943867054456839) (lf 3959808043) (lf 3959808043)) (node (lf 466977) (lf 8265123228703135580212) (lf 466977) (lf 466977)) (node (lf 123709823844512) (lf 1022407284762116108) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 1204243) (lf 3359035) (lf 8117540254620284813338) (lf 1204243)) (node (lf 8781442908838841073806) (lf 1144014369366392860) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758980235) (lf 1080963974181027894) (lf 13758980235) (lf 13758980235)) (node (lf 811051) (lf 1022421579353014298) (lf 811051) (lf 811051))) (node (node (lf 14698111123) (lf 3285391) (lf 972868785286086694) (lf 14698111123)) (node (lf 34638307581975) (lf 6862999537914772619308) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728659) (lf 8412724216084984234060) (lf 1728659) (lf 1728659)) (node (lf 1085498367919587504) (lf 1022435875286089788) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 88255274378863047984037892) (lf 95666438078510) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570860085) (lf 7896044228741662457902) (lf 68723570860085) (lf 68723570860085)) (node (lf 104576584825608357357961290) (lf 9298194958719975735382) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66527500640313) (lf 8117306059743079727116) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 1204359) (lf 9335178535360133824700) (lf 8117423153333391573004) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 1135007170716205110) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 138551150198964) (lf 9298122879135705120814) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332555702301) (lf 9372026973210245202010) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 24740957921293) (lf 3326231) (lf 855765299369590804) (lf 24740957921293)) (node (lf 90673421238059478307602444) (lf 1135033558861054054) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758963909) (lf 1135006070466347060) (lf 13758963909) (lf 13758963909)) (node (lf 57731273252903) (lf 1022424877082640398) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12147925139) (lf 3342663) (lf 6936804522011184791584) (lf 12147925139)) (node (lf 8855234388183685070992) (lf 1135020364117164060) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 130306960629901) (lf 8855401027962940342330) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389501029) (lf 1044959918857977888) (lf 8389501029) (lf 8389501029))) (node (node (lf 33537319477261) (lf 3539325) (lf 8117459206319666413624) (lf 33537319477261)) (node (lf 1515577) (lf 9298086849239174463532) (lf 1515577) (lf 1515577)) (node (lf 990910679371776148) (lf 8412679181188222074958) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2023603) (lf 124807858077766) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1220741) (lf 1040505) (lf 720654012013346830) (lf 1220741)) (node (lf 1384489) (lf 981897977390645326) (lf 1384489) (lf 1384489)) (node (lf 12819325111) (lf 1080959576134516782) (lf 12819325111) (lf 12819325111)) (node (lf 53332690034775) (lf 1144037459111116896) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 9961448974183116652550) (lf 3309861) (lf 8117459187627968741398) (lf 9961448974183116652550)) (node (lf 130304812884109) (lf 1144052852273938439) (lf 130304812884109) (lf 130304812884109)) (node (lf 8486430125394151096454) (lf 8265069186607118663734) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642343) (lf 1022425976996937748) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1677910037) (lf 3342681) (lf 8117450185926272122912) (lf 1677910037)) (node (lf 12550824099) (lf 1080987063388209180) (lf 12550824099) (lf 12550824099)) (node (lf 1071970524325265550) (lf 1026922977675739194) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1957999) (lf 1022424878693253158) (lf 1957999) (lf 1957999))) (node (node (lf 10403111055) (lf 117656804573212) (lf 990896377935134782) (lf 10403111055)) (node (lf 1531963) (lf 1008900882584829996) (lf 1531963) (lf 1531963)) (node (lf 135804250415255) (lf 9371954909019137376334) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072821) (lf 6493920523659648335884) (lf 2072821) (lf 2072821)))) (node (node (node (lf 598041) (lf 3326211) (lf 6789095454835348815892) (lf 598041)) (node (lf 12416524453) (lf 117656804851798) (lf 12416524453) (lf 12416524453)) (node (lf 516153) (lf 8855274923874838855732) (lf 516153) (lf 516153)) (node (lf 53332690051105) (lf 9372081023002843512934) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 3288473613) (lf 3244337) (lf 7010555466210603302938) (lf 3288473613)) (node (lf 97318524510351) (lf 1144009971319816220) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564270277) (lf 9371927874227233570870) (lf 14564270277) (lf 14564270277)) (node (lf 1049465172316979368) (lf 1022438071759241238) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14563877013) (lf 3359079) (lf 8117423166527531106340) (lf 14563877013)) (node (lf 101716973625493) (lf 138546787581980) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008919579920498832) (lf 9371873843126332932172) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 16040911023) (lf 1022421581366280248) (lf 16040911023) (lf 16040911023))) (node (node (lf 15100813457) (lf 783720902222528556) (lf 15100813457) (lf 15100813457)) (node (lf 9224227824150620029098) (lf 9372080991117006307372) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103972048137830297584074776) (lf 9298140915524447191126) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114783975) (lf 693631314737446924) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 7379454317793767374980) (lf 3326221) (lf 6789194534027151147028) (lf 7379454317793767374980)) (node (lf 12550774955) (lf 123154362990688) (lf 12550774955) (lf 12550774955)) (node (lf 4765294659) (lf 8412724202890844700724) (lf 4765294659) (lf 4765294659)) (node (lf 1876195) (lf 1022420478901846028) (lf 1876195) (lf 1876195))) (node (node (lf 10134659219) (lf 3506491) (lf 6789140497428692369440) (lf 10134659219)) (node (lf 1450033) (lf 102262634922012) (lf 1450033) (lf 1450033)) (node (lf 14698504387) (lf 1144014369366933558) (lf 14698504387) (lf 14698504387)) (node (lf 1941731) (lf 1022438072027676698) (lf 1941731) (lf 1941731))) (node (node (lf 120409073868947) (lf 3359091) (lf 8117396151526836600880) (lf 120409073868947)) (node (lf 93696104730988573316399126) (lf 7896026213243641315372) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14698569923) (lf 9298167931624653324364) (lf 14698569923) (lf 14698569923)) (node (lf 958547) (lf 1044959920737026108) (lf 958547) (lf 958547))) (node (node (lf 99517413499043) (lf 1144009971790233646) (lf 99517413499043) (lf 99517413499043)) (node (lf 4094074925) (lf 837765196256067630) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825607806998102042) (lf 1135024762164019286) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1007707) (lf 6936768482219049484300) (lf 1007707) (lf 1007707)))))) (node (node (node (node (node (lf 90119) (lf 2056379) (lf 8560081960708442816524) (lf 90119)) (node (lf 125906229469349) (lf 1080962875541815348) (lf 125906229469349) (lf 125906229469349)) (node (lf 8389107741) (lf 918829989548884014) (lf 8389107741) (lf 8389107741)) (node (lf 1126020867820175514) (lf 8855446081551400173658) (lf 1126020867820175514) (lf 1126020867820175514))) (node (node (lf 9597722763) (lf 3293455) (lf 8560081965106489327636) (lf 9597722763)) (node (lf 12550758563) (lf 1035953267547095140) (lf 12550758563) (lf 12550758563)) (node (lf 14161600707) (lf 9371954894725486215220) (lf 14161600707) (lf 14161600707)) (node (lf 59930430971941) (lf 1022438071088152588) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 12013723795) (lf 3547567) (lf 8117315077937450762272) (lf 12013723795)) (node (lf 7583703085) (lf 1026932871938015260) (lf 7583703085) (lf 7583703085)) (node (lf 12249124504285601153092) (lf 918836586618650682) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1958091) (lf 1022408385615937568) (lf 1958091) (lf 1958091))) (node (node (lf 33537319477275) (lf 3424633) (lf 8117423173124600873008) (lf 33537319477275)) (node (lf 101717107859607) (lf 8043618180232095678508) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832787653) (lf 1035940072535146572) (lf 14832787653) (lf 14832787653)) (node (lf 811059) (lf 1130524465500487742) (lf 811059) (lf 811059)))) (node (node (node (lf 1597579) (lf 140204511772910) (lf 8117540246923703418892) (lf 1597579)) (node (lf 100617059377319) (lf 1135009369605242938) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228341815) (lf 9371927869829187059758) (lf 4228341815) (lf 4228341815)) (node (lf 15101305051) (lf 8855464099248444571744) (lf 15101305051) (lf 15101305051))) (node (node (lf 81000834017446539126980612) (lf 3375389) (lf 8117261029244364079126) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 131950456012912) (lf 95119232770189) (lf 95119232770189)) (node (lf 56630687948871) (lf 8855274924974350483510) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805324288167) (lf 1044959917650018318) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10256777027746147745798) (lf 3408207) (lf 8117396142730743578656) (lf 10256777027746147745798)) (node (lf 3691421747) (lf 117655797940252) (lf 3691421747) (lf 3691421747)) (node (lf 52232104501263) (lf 8855419042361449857082) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315497005) (lf 1022421580024102948) (lf 7315497005) (lf 7315497005))) (node (node (lf 51131384569877) (lf 3506559) (lf 8117423179721670639676) (lf 51131384569877)) (node (lf 8120639543) (lf 963864886311043116) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 9371909873022863589454) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 124809334472796) (lf 1859763) (lf 1859763)))) (node (node (node (lf 188423) (lf 8389599329) (lf 7969786151448175050766) (lf 188423)) (node (lf 3288670245) (lf 1135020364721520718) (lf 3288670245) (lf 3288670245)) (node (lf 12819292335) (lf 9372080992216517935150) (lf 12819292335) (lf 12819292335)) (node (lf 69825498701903) (lf 1080989262948466788) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 11745239183) (lf 3309863) (lf 6493974574551758274586) (lf 11745239183)) (node (lf 8707709974640019669132) (lf 1035922479140667420) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 4899528773) (lf 8043744286519220420662) (lf 4899528773) (lf 4899528773)) (node (lf 108807751456828358694338600) (lf 1044959918052671508) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3825410069) (lf 3490139) (lf 972865486751203360) (lf 3825410069)) (node (lf 33538930286629) (lf 1080989262411497500) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101190345) (lf 9298194943326812946490) (lf 15101190345) (lf 15101190345)) (node (lf 7449927759) (lf 1044959919260631078) (lf 7449927759) (lf 7449927759))) (node (node (lf 87971266216078) (lf 126452897726492) (lf 990910671586295896) (lf 87971266216078)) (node (lf 94905178115550791936065562) (lf 9298185928430976794668) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1108004270019068054) (lf 9298194954321929224270) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2023543) (lf 666609716973174796) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1646727) (lf 3383707) (lf 6125039689778361270292) (lf 1646727)) (node (lf 8560118009301034123428) (lf 1008926172224684122) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 4094107681) (lf 918833288083767348) (lf 4094107681) (lf 4094107681)) (node (lf 53332555800609) (lf 1022395190134030348) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 1187983) (lf 3408183) (lf 8117396139432208695322) (lf 1187983)) (node (lf 131403519221903) (lf 1135006070465789980) (lf 131403519221903) (lf 131403519221903)) (node (lf 1663051) (lf 9371954895824997842998) (lf 1663051) (lf 1663051)) (node (lf 1007725) (lf 1130491477735243802) (lf 1007725) (lf 1007725))) (node (node (lf 1269787) (lf 3539303) (lf 7010591501604692099110) (lf 1269787)) (node (lf 9002839869819446395028) (lf 7895990184446622285868) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728595) (lf 9371909871923351961676) (lf 1728595) (lf 1728595)) (node (lf 7584161841) (lf 1130524465097834552) (lf 7584161841) (lf 7584161841))) (node (node (lf 11476983971) (lf 1135001673023848492) (lf 11476983971) (lf 11476983971)) (node (lf 1548349) (lf 6863008546213539004462) (lf 1548349) (lf 1548349)) (node (lf 123709622509769) (lf 1008923972329013334) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577650871) (lf 6936696424625011425292) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 286739) (lf 114852565098911132447113276) (lf 8117396131735627300876) (lf 286739)) (node (lf 8412526037914533249156) (lf 1144013270325116980) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 68723570745373) (lf 8265069182209072152622) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332555817037) (lf 8486529214475047567450) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 10403045515) (lf 3227925) (lf 8117396136133673811988) (lf 10403045515)) (node (lf 33538393350181) (lf 125353252028516) (lf 33538393350181) (lf 33538393350181)) (node (lf 11953832472922519257092) (lf 9371972909123995729972) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 134705812644005) (lf 1022398488803180558) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7748434236364146507923) (lf 3260741) (lf 7010555469509138186272) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 1135019264605519900) (lf 132503030849709) (lf 132503030849709)) (node (lf 13758980237) (lf 8265069188806141919290) (lf 13758980237) (lf 13758980237)) (node (lf 2056363) (lf 1130506871300915232) (lf 2056363) (lf 2056363))) (node (node (lf 51129237069845) (lf 3219847) (lf 990888681353740336) (lf 51129237069845)) (node (lf 135802505322647) (lf 9297996777246626889772) (lf 135802505322647) (lf 135802505322647)) (node (lf 16443449541) (lf 9298239989218691383372) (lf 16443449541) (lf 16443449541)) (node (lf 2056437) (lf 1022425980218163268) (lf 2056437) (lf 2056437)))) (node (node (node (lf 7158066364012550996100) (lf 1148555360443678910) (lf 5903633721598635327502) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 112159112495180) (lf 127005875298467) (lf 127005875298467)) (node (lf 8523341879) (lf 9298167915131978907694) (lf 8523341879) (lf 8523341879)) (node (lf 16980353243) (lf 1035951067651424352) (lf 16980353243) (lf 16980353243))) (node (node (lf 112711552868493) (lf 3211553) (lf 8117288050842128351254) (lf 112711552868493)) (node (lf 130304007577765) (lf 1144046255808168048) (lf 130304007577765) (lf 130304007577765)) (node (lf 118211393167559) (lf 7896125297933001785398) (lf 118211393167559) (lf 118211393167559)) (node (lf 8781695141208057757862) (lf 1022407285298987028) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 118209782161559) (lf 3424599) (lf 8117414157129253093408) (lf 118209782161559)) (node (lf 12282405043) (lf 1026940568519524380) (lf 12282405043) (lf 12282405043)) (node (lf 13893198023) (lf 8412724206189379584058) (lf 13893198023) (lf 13893198023)) (node (lf 16175177901) (lf 1022438072698765348) (lf 16175177901) (lf 16175177901))) (node (node (lf 85837127663780156267462668) (lf 95666437472284) (lf 990895278423507004) (lf 85837127663780156267462668)) (node (lf 101717107974297) (lf 8486484153190006341676) (lf 101717107974297) (lf 101717107974297)) (node (lf 52232641372183) (lf 981897976518230094) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389599349) (lf 5903597691702104670220) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1237127) (lf 1024097) (lf 8117423154432903200782) (lf 1237127)) (node (lf 7046832169) (lf 981902375571374166) (lf 7046832169) (lf 7046832169)) (node (lf 1144019321196298414) (lf 8855256909476329340980) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 69825364418639) (lf 1144039658134372452) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 13892968591) (lf 3506477) (lf 7969714100451206758426) (lf 13892968591)) (node (lf 26941189316623) (lf 1144008871808172060) (lf 26941189316623) (lf 26941189316623)) (node (lf 7047028805) (lf 963870383869182006) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404873) (lf 1022408384944848918) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5973155865) (lf 3277151) (lf 8117315080136474017828) (lf 5973155865)) (node (lf 93091568025198314593337380) (lf 1080990361923141660) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174915785) (lf 1135009369001230394) (lf 16174915785) (lf 16174915785)) (node (lf 7449731119) (lf 1022435874480783408) (lf 7449731119) (lf 7449731119))) (node (node (lf 104463940632718) (lf 8926461980) (lf 104463940632718) (lf 104463940632718)) (node (lf 105016045559963) (lf 9298194935630231552044) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777753) (lf 1135020364117508174) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 5903651734897633214476) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1646725) (lf 3260681) (lf 7010483405318030360596) (lf 1646725)) (node (lf 3959791659) (lf 1144034161046044762) (lf 3959791659) (lf 3959791659)) (node (lf 499745) (lf 8855401024664405458996) (lf 499745) (lf 499745)) (node (lf 123709890961569) (lf 1130488178260787212) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 11879587985) (lf 3178809) (lf 846761398649716762) (lf 11879587985)) (node (lf 131404458745999) (lf 1080963973643681820) (lf 131404458745999) (lf 131404458745999)) (node (lf 13893214411) (lf 9371972910223507357750) (lf 13893214411) (lf 13893214411)) (node (lf 909387) (lf 1022418280818081818) (lf 909387) (lf 909387))) (node (node (lf 10404369013426366930962) (lf 3457387) (lf 8117414160427787976742) (lf 10404369013426366930962)) (node (lf 34638441930791) (lf 783720901215895596) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761491) (lf 981896877006602316) (lf 1761491) (lf 1761491)) (node (lf 16175177961) (lf 1022421581634715708) (lf 16175177961) (lf 16175177961))) (node (node (lf 55528894308389) (lf 981880385204600878) (lf 55528894308389) (lf 55528894308389)) (node (lf 8389107771) (lf 9297978763947629002798) (lf 8389107771) (lf 8389107771)) (node (lf 1008925627905540248) (lf 9371972927815693402198) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121032793) (lf 720652912501719052) (lf 8121032793) (lf 8121032793))))) (node (node (node (node (lf 1335429) (lf 1139548161054703804) (lf 8117414146134136815628) (lf 1335429)) (node (lf 56628540153895) (lf 1026920779524898870) (lf 56628540153895) (lf 56628540153895)) (node (lf 139100905971885) (lf 8043744282121173909550) (lf 139100905971885) (lf 139100905971885)) (node (lf 51133398229021) (lf 9298194960918998990938) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 13624369291) (lf 3227927) (lf 846758100114833428) (lf 13624369291)) (node (lf 90673421238059478307651620) (lf 1080990363332509798) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758931139) (lf 1080962874669400116) (lf 13758931139) (lf 13758931139)) (node (lf 8707908163813707907236) (lf 1022408384407977998) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 10182728842672787832836) (lf 3211591) (lf 8117360113933724549152) (lf 10182728842672787832836)) (node (lf 132503030833297) (lf 1008919572671741980) (lf 132503030833297) (lf 132503030833297)) (node (lf 13758931085) (lf 9371873833230728282170) (lf 13758931085) (lf 13758931085)) (node (lf 7584194661) (lf 1022438072430329888) (lf 7584194661) (lf 7584194661))) (node (node (lf 18143888187405) (lf 3441021) (lf 846777891324133432) (lf 18143888187405)) (node (lf 9076626847213796245654) (lf 918828890037256236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443482261) (lf 9372081008709192351820) (lf 16443482261) (lf 16443482261)) (node (lf 2056439) (lf 1044959921273897028) (lf 2056439) (lf 2056439)))) (node (node (node (lf 303109) (lf 1040509) (lf 6493974567954688507918) (lf 303109)) (node (lf 8486322021408760414342) (lf 1144026464464650316) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823216705583) (lf 9371972905825460846638) (lf 69823216705583) (lf 69823216705583)) (node (lf 139103322218701) (lf 9298240000213807661152) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 918828891447050372) (lf 3195173) (lf 8117414151631694954518) (lf 918828891447050372)) (node (lf 103915460010125) (lf 139647037456504) (lf 103915460010125) (lf 103915460010125)) (node (lf 127008023044291) (lf 9298077847537477845046) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755045) (lf 1022420479438716948) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14429905047) (lf 3227993) (lf 855771896439357472) (lf 14429905047)) (node (lf 12550856883) (lf 1144034160575987740) (lf 12550856883) (lf 12550856883)) (node (lf 16040714383) (lf 9298167921729048674362) (lf 16040714383) (lf 16040714383)) (node (lf 16980484301) (lf 1022418281623388198) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805764239) (lf 100064618266652) (lf 891817186132803646) (lf 10805764239)) (node (lf 833265998702641304) (lf 8412724198492798189612) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 119311441748119) (lf 8855446074954330406990) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566517) (lf 5682263784414951669772) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 204817) (lf 925793) (lf 5903651739295679725588) (lf 204817)) (node (lf 12416524455) (lf 1035945571099918422) (lf 12416524455) (lf 12416524455)) (node (lf 516157) (lf 7896044232040197341236) (lf 516157) (lf 516157)) (node (lf 1843297) (lf 9372026979807314968678) (lf 1843297) (lf 1843297))) (node (node (lf 2214731791) (lf 3457327) (lf 8117315074638915878938) (lf 2214731791)) (node (lf 91277957943850287122169870) (lf 1080959575597105180) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564270279) (lf 8855419040162426601526) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110461640) (lf 1022424877619511318) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14563877015) (lf 3375461) (lf 6936804524210208047140) (lf 14563877015)) (node (lf 103915996995733) (lf 131949449314332) (lf 103915996995733) (lf 103915996995733)) (node (lf 16175079625) (lf 8855365009061525962828) (lf 16175079625) (lf 16175079625)) (node (lf 16175194287) (lf 1044959919931719728) (lf 16175194287) (lf 16175194287))) (node (node (lf 6509830173) (lf 139646903238684) (lf 6509830173) (lf 6509830173)) (node (lf 105015911276715) (lf 9372026947921477763116) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691900407449987498056) (lf 8486484176279750525014) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 7986798679) (lf 6936669403027247153164) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1384601) (lf 3195149) (lf 8560009907512451268628) (lf 1384601)) (node (lf 3154468875) (lf 1035951068523839584) (lf 3154468875) (lf 3154468875)) (node (lf 401441) (lf 8855419039062914973748) (lf 401441) (lf 401441)) (node (lf 1859683) (lf 1022408384273760268) (lf 1859683) (lf 1859683))) (node (node (lf 1543675923) (lf 3391803) (lf 990876586725834778) (lf 1543675923)) (node (lf 8781505959783715651726) (lf 1008908577555300380) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13893198019) (lf 9298239977124063477814) (lf 13893198019) (lf 13893198019)) (node (lf 614443) (lf 1022424877887946778) (lf 614443) (lf 614443))) (node (node (lf 12550627467) (lf 3441009) (lf 6936804530807277813808) (lf 12550627467)) (node (lf 93696104730989123407855654) (lf 810742498980167724) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14698602707) (lf 8486511192379956658252) (lf 14698602707) (lf 14698602707)) (node (lf 974965) (lf 1022438074309378108) (lf 974965) (lf 974965))) (node (node (lf 88255274414891845003001860) (lf 95666572296238) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 33539064438813) (lf 8043618181331607306286) (lf 33539064438813) (lf 33539064438813)) (node (lf 104576584825608357357961242) (lf 1080981566367072342) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643491687329514818043960) (lf 6936723446222775697420) (lf 113643491687329514818043960) (lf 113643491687329514818043960))))) (node (node (node (node (lf 1335431) (lf 2089087) (lf 855760901323079692) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 1144014369836744758) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 138551150198956) (lf 8265123225404600696878) (lf 138551150198956) (lf 138551150198956)) (node (lf 68725987057693) (lf 1135026961187274842) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 42333143965709) (lf 3162395) (lf 8560145015501272629268) (lf 42333143965709)) (node (lf 97318390292645) (lf 1135033558995271782) (lf 97318390292645) (lf 97318390292645)) (node (lf 15369609413) (lf 1144013269855305780) (lf 15369609413) (lf 15369609413)) (node (lf 108203214782563847118798918) (lf 1022425976594284558) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12147957909) (lf 3375437) (lf 7010591498306157215776) (lf 12147957909)) (node (lf 1080961229026328720) (lf 1144027563506122780) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8707854107422429315212) (lf 963872582892437562) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693645) (lf 1022408385884373028) (lf 7315693645) (lf 7315693645))) (node (node (lf 51129505521677) (lf 3383707) (lf 972878680890736696) (lf 51129505521677)) (node (lf 3825655861) (lf 9371873825534146887724) (lf 3825655861) (lf 3825655861)) (node (lf 1098999269854691476) (lf 8486466157483194499150) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2056419) (lf 1044959921408114758) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1351813) (lf 8523751521) (lf 8117306060842591354894) (lf 1351813)) (node (lf 2751782949) (lf 1008919575154917454) (lf 2751782949) (lf 2751782949)) (node (lf 140200551866551) (lf 9298239972726016966702) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690034767) (lf 9372081019704308629600) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 9961593089371192508422) (lf 3162407) (lf 8117540252421261557782) (lf 9961593089371192508422)) (node (lf 6936768500368374268044) (lf 1144052852877934716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8486466154191170060422) (lf 8855364996966898057270) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755017) (lf 1022435872601735188) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2214797335) (lf 3359067) (lf 8560172043696106668064) (lf 2214797335)) (node (lf 12550824083) (lf 123153356161052) (lf 12550824083) (lf 12550824083)) (node (lf 13893214409) (lf 9298185936127558189114) (lf 13893214409) (lf 13893214409)) (node (lf 7584211047) (lf 1022425978204897318) (lf 7584211047) (lf 7584211047))) (node (node (lf 12819062935) (lf 125353251864604) (lf 8560280146579838173246) (lf 12819062935)) (node (lf 34638710399003) (lf 9298167914032467279916) (lf 34638710399003) (lf 34638710399003)) (node (lf 118211661586583) (lf 8486529207877977800782) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549813) (lf 6789068428839538032652) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 79791760605869320014184452) (lf 3416479) (lf 6936669407425293664276) (lf 79791760605869320014184452)) (node (lf 15637749925) (lf 1135024762768031830) (lf 15637749925) (lf 15637749925)) (node (lf 4228259873) (lf 837768494790950964) (lf 4228259873) (lf 4228259873)) (node (lf 6510338137) (lf 1135039055815180400) (lf 6510338137) (lf 6510338137))) (node (node (lf 3288604689) (lf 3375413) (lf 8117360110635189665818) (lf 3288604689)) (node (lf 105015240155303) (lf 837768490630152220) (lf 105015240155303) (lf 105015240155303)) (node (lf 15638012101) (lf 8412724203990356328502) (lf 15638012101) (lf 15638012101)) (node (lf 1080992019110232232) (lf 1130524462816133142) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 12416458905) (lf 3408231) (lf 855774095462613028) (lf 12416458905)) (node (lf 103915996881045) (lf 139646433427484) (lf 103915996881045) (lf 103915996881045)) (node (lf 1080977173958426768) (lf 8265105227498765598796) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 17114718415) (lf 1022424879901212728) (lf 17114718415) (lf 17114718415))) (node (node (lf 123156108083344) (lf 1008900883457245228) (lf 123156108083344) (lf 123156108083344)) (node (lf 9224227824150620029082) (lf 8264952088618760306734) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12691900407449987383320) (lf 9371927891819419615318) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 17114783959) (lf 8559982881516640485388) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1138699) (lf 3162383) (lf 6936768486617095995412) (lf 1138699)) (node (lf 11611234443) (lf 1135030260326170720) (lf 11611234443) (lf 11611234443)) (node (lf 13356277955) (lf 8486511179185817124916) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 1022421578413490188) (lf 1892579) (lf 1892579))) (node (node (lf 10403094675) (lf 3522875) (lf 8117306070738196004896) (lf 10403094675)) (node (lf 3288719405) (lf 1135009369000722460) (lf 3288719405) (lf 3288719405)) (node (lf 14698504331) (lf 9372080996614564446262) (lf 14698504331) (lf 14698504331)) (node (lf 2056429) (lf 1130524463084568602) (lf 2056429) (lf 2056429))) (node (node (lf 120409073868939) (lf 3391859) (lf 828759094768107568) (lf 120409073868939)) (node (lf 105015777091763) (lf 819749698234925100) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698569875) (lf 9371954907919625748556) (lf 14698569875) (lf 14698569875)) (node (lf 958515) (lf 1022424880303865918) (lf 958515) (lf 958515))) (node (node (lf 125905692565667) (lf 1144009971924451374) (lf 125905692565667) (lf 125905692565667)) (node (lf 4094074909) (lf 9297996778346138517550) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439131) (lf 1144031961552978006) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007675) (lf 7010555458514021908492) (lf 1007675) (lf 1007675)))))) (node (node (node (node (node (lf 155659) (lf 2072701) (lf 6936804511016068513804) (lf 155659)) (node (lf 125906229502117) (lf 98964972961844) (lf 125906229502117) (lf 125906229502117)) (node (lf 33538661785629) (lf 9298077843139431333934) (lf 33538661785629) (lf 33538661785629)) (node (lf 9224362949183415074970) (lf 1008926171352268890) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 10403029131) (lf 3326223) (lf 6936804515414115024916) (lf 10403029131)) (node (lf 12550758539) (lf 1035953267681312868) (lf 12550758539) (lf 12550758539)) (node (lf 14161633475) (lf 8486529193584326639668) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 1130524462145044492) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14161207443) (lf 3178821) (lf 747685505382268960) (lf 14161207443)) (node (lf 91882494582086001678942224) (lf 1035940071326973980) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12249124504285601153036) (lf 9298077849736501100602) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1958059) (lf 1022413883174158368) (lf 1958059) (lf 1958059))) (node (node (lf 51129505521691) (lf 3449251) (lf 855780692532379696) (lf 51129505521691)) (node (lf 105015642841239) (lf 8264979109117012951084) (lf 105015642841239) (lf 105015642841239)) (node (lf 14161584277) (lf 9298194953222417596492) (lf 14161584277) (lf 14161584277)) (node (lf 679987) (lf 124807321206846) (lf 679987) (lf 679987)))) (node (node (node (lf 1335443) (lf 1148555360443678910) (lf 8560262104693537964044) (lf 1335443)) (node (lf 127005338443943) (lf 1144016568860000314) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228341807) (lf 8412724199592309817390) (lf 4228341807) (lf 4228341807)) (node (lf 123709890977997) (lf 1026943868396666976) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 81000834017453136196747268) (lf 3490077) (lf 6493974572352735019030) (lf 81000834017453136196747268)) (node (lf 103915460059277) (lf 1135039056419192944) (lf 103915460059277) (lf 103915460059277)) (node (lf 98530627489893313900199942) (lf 837769594302578742) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 1022399588717477908) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 84023517546404981246148614) (lf 3440975) (lf 828750298675085344) (lf 84023517546404981246148614)) (node (lf 3959857203) (lf 1135024762163740700) (lf 3959857203) (lf 3959857203)) (node (lf 12322920488879339946054) (lf 981886981401952314) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16175177957) (lf 1022424878559035428) (lf 16175177957) (lf 16175177957))) (node (node (lf 51131384569869) (lf 3539327) (lf 855787289602146364) (lf 51131384569869)) (node (lf 8120639541) (lf 9298122878036193493036) (lf 8120639541) (lf 8120639541)) (node (lf 52232775721031) (lf 8265123242996786741326) (lf 52232775721031) (lf 52232775721031)) (node (lf 1728691) (lf 138003474006108) (lf 1728691) (lf 1728691)))) (node (node (node (lf 319495) (lf 1024121) (lf 8117360104038119899150) (lf 319495)) (node (lf 3825541157) (lf 1144027563976278094) (lf 3825541157) (lf 3825541157)) (node (lf 140200551833775) (lf 7600878312461798129716) (lf 140200551833775) (lf 140200551833775)) (node (lf 52232909938767) (lf 9298240002412830916708) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 13892722831) (lf 3375405) (lf 6789122479731647971354) (lf 13892722831)) (node (lf 8707709976289488437388) (lf 1080958476085461020) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5973286983) (lf 8265105215404137693238) (lf 5973286983) (lf 5973286983)) (node (lf 108807751488355205487591464) (lf 1022401787874983958) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5972893717) (lf 3539291) (lf 990879885260718112) (lf 5972893717)) (node (lf 33538930286613) (lf 125352379449372) (lf 33538930286613) (lf 33538930286613)) (node (lf 16175079631) (lf 1080966173204283450) (lf 16175079631) (lf 16175079631)) (node (lf 7449927727) (lf 1022418282294476848) (lf 7449927727) (lf 7449927727))) (node (node (lf 104464343318678) (lf 131950321729564) (lf 1044953867785846872) (lf 104464343318678)) (node (lf 94905178124557991190806554) (lf 9371972904725949218860) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076770979996205891734) (lf 1080977168320561230) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523817079) (lf 8559955859918876213260) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1187973) (lf 3178761) (lf 6493974571253223391252) (lf 1187973)) (node (lf 1400875) (lf 1080983766396960858) (lf 1400875) (lf 1400875)) (node (lf 499769) (lf 927840487338524724) (lf 499769) (lf 499769)) (node (lf 6510321697) (lf 1022398488668962828) (lf 6510321697) (lf 6510321697))) (node (node (lf 10805715085) (lf 3424567) (lf 828747000140202010) (lf 10805715085)) (node (lf 105015105904783) (lf 1144013269854748700) (lf 105015105904783) (lf 105015105904783)) (node (lf 5302231115) (lf 8486529194683838267446) (lf 5302231115) (lf 5302231115)) (node (lf 893003) (lf 1022407285701640218) (lf 893003) (lf 893003))) (node (node (lf 50031738724379) (lf 3309929) (lf 7231952430489609371686) (lf 50031738724379)) (node (lf 9002857884217955877012) (lf 8043564137036567134252) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107619411) (lf 8265123241897275113548) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510992432) (lf 101161714303032) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013887651) (lf 1144008872278605868) (lf 12013887651) (lf 12013887651)) (node (lf 4094124085) (lf 8264961095818015064110) (lf 4094124085) (lf 4094124085)) (node (lf 123709622509721) (lf 9298167937122211463254) (lf 123709622509721) (lf 123709622509721)) (node (lf 1144050110474928310) (lf 7010483400919983849484) (lf 1144050110474928310) (lf 1144050110474928310))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104664395965) (lf 828739303558807564) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 837769595174993974) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 103916399665325) (lf 927837188803641390) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725987057755) (lf 8855464095949909688410) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 11476787339) (lf 3277077) (lf 828743701605318676) (lf 11476787339)) (node (lf 26941055082509) (lf 1135032459349426276) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926681079912863791333380) (lf 8855473082258443518004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474179749) (lf 1022399588314824718) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1220629) (lf 3293509) (lf 7231916398394055458848) (lf 1220629)) (node (lf 132503030849705) (lf 1144026463994478620) (lf 132503030849705) (lf 132503030849705)) (node (lf 112713566560397) (lf 8855364999165921312826) (lf 112713566560397) (lf 112713566560397)) (node (lf 1663147) (lf 1022424878290599968) (lf 1663147) (lf 1663147))) (node (node (lf 33537051025421) (lf 3375485) (lf 8560280138883256778800) (lf 33537051025421)) (node (lf 7010591510958326464662) (lf 9371783753541599313964) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564237461) (lf 9372026965513663807564) (lf 14564237461) (lf 14564237461)) (node (lf 2007267) (lf 1022435875822960708) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1089541) (lf 8523849849) (lf 7305586271203111387150) (lf 1089541)) (node (lf 127005875364007) (lf 112159246712908) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523341871) (lf 9371954891426951331886) (lf 8523341871) (lf 8523341871)) (node (lf 139103053766861) (lf 9298194964217533874272) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 774698310208405636) (lf 3244321) (lf 720658410059857942) (lf 774698310208405636)) (node (lf 103915728511117) (lf 138547391594616) (lf 103915728511117) (lf 103915728511117)) (node (lf 127008023060679) (lf 8265060179407863906358) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870067985174806694) (lf 1022408384810631188) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12282159251) (lf 3490135) (lf 846764697184600096) (lf 12282159251)) (node (lf 12550840499) (lf 1080983764853276700) (lf 12550840499) (lf 12550840499)) (node (lf 13893197967) (lf 8486511182484352008250) (lf 13893197967) (lf 13893197967)) (node (lf 16980484325) (lf 124805576376356) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805797015) (lf 95666571690012) (lf 8560280145480326545468) (lf 10805797015)) (node (lf 833265998702641304) (lf 8855419034664868462636) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 103367511432038939215151174) (lf 9298140911126400680014) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121131109) (lf 6493893502061884063756) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1368199) (lf 8121098337) (lf 855762000834707470) (lf 1368199)) (node (lf 7046897705) (lf 1008923973201428566) (lf 7046897705) (lf 7046897705)) (node (lf 4228358201) (lf 819754096281436212) (lf 4228358201) (lf 4228358201)) (node (lf 12913153249393756520526) (lf 9372081021903331885156) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 7600842263877932630150) (lf 3522861) (lf 8117288053041151606810) (lf 7600842263877932630150)) (node (lf 34637904994319) (lf 1008901980485435420) (lf 34637904994319) (lf 34637904994319)) (node (lf 7047159881) (lf 9298122883533751631926) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404841) (lf 1022413882503069718) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10268893333) (lf 3318163) (lf 6789194542823244169252) (lf 10268893333)) (node (lf 93091568025198314593337364) (lf 126451891093532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16175079629) (lf 1144016568390189114) (lf 16175079629) (lf 16175079629)) (node (lf 16175194343) (lf 1022438073504071728) (lf 16175194343) (lf 16175194343))) (node (node (lf 1318945) (lf 8053293063) (lf 1318945) (lf 1318945)) (node (lf 103916399648939) (lf 9371981911925203976236) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526963769431) (lf 1144027563506466894) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800679) (lf 6125012663782550487052) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1253521) (lf 3293449) (lf 7969714097152671875092) (lf 1253521)) (node (lf 3020251147) (lf 1144034161180262490) (lf 3020251147) (lf 3020251147)) (node (lf 3825606689) (lf 963869284357554228) (lf 3825606689) (lf 3825606689)) (node (lf 15101304993) (lf 1022405085738827788) (lf 15101304993) (lf 15101304993))) (node (node (lf 1319057) (lf 3277113) (lf 8117423161029972967450) (lf 1319057)) (node (lf 7010555477762724118670) (lf 100063611633692) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980291) (lf 1035927977907241014) (lf 13758980291) (lf 13758980291)) (node (lf 909355) (lf 1022420479841370138) (lf 909355) (lf 909355))) (node (node (lf 10404369013426366930954) (lf 3506539) (lf 8117423167627042734118) (lf 10404369013426366930954)) (node (lf 34638441930775) (lf 9297942734051098345516) (lf 34638441930775) (lf 34638441930775)) (node (lf 1794259) (lf 9298140910026889052236) (lf 1794259) (lf 1794259)) (node (lf 16175177905) (lf 1022424880169648188) (lf 16175177905) (lf 16175177905))) (node (node (lf 55528894341157) (lf 1008901982968873006) (lf 55528894341157) (lf 55528894341157)) (node (lf 33539064504365) (lf 9371765740242601426990) (lf 33539064504365) (lf 33539064504365)) (node (lf 1794139) (lf 8855473100950141190230) (lf 1794139) (lf 1794139)) (node (lf 8121032761) (lf 8560009903114404757516) (lf 8121032761) (lf 8121032761))))) (node (node (node (node (lf 1597573) (lf 1139548161054572732) (lf 846753702068322316) (lf 1597573)) (node (lf 56628003266595) (lf 100064484589622) (lf 56628003266595) (lf 56628003266595)) (node (lf 103916332548268) (lf 8265105211006091182126) (lf 103916332548268) (lf 103916332548268)) (node (lf 68725718605853) (lf 1080983765390327898) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 7453250302387237781643) (lf 3277079) (lf 8560136008302017871892) (lf 7453250302387237781643)) (node (lf 90673421238059478307651596) (lf 126451891093509) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 125907840311491) (lf 9298239976024551850036) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074083391570215076) (lf 1022413881966198798) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10182836929063844724740) (lf 3260743) (lf 792721501656055840) (lf 10182836929063844724740)) (node (lf 797232803100295312) (lf 1080977167783411740) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14832738445) (lf 8043744288718243676218) (lf 14832738445) (lf 14832738445)) (node (lf 7584194637) (lf 1130524463487221792) (lf 7584194637) (lf 7584194637))) (node (node (lf 33537319477269) (lf 3473789) (lf 8117423177522647384120) (lf 33537319477269)) (node (lf 9076653869361651826838) (lf 9371864818334892130348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443285653) (lf 8043744299713359953998) (lf 16443285653) (lf 16443285653)) (node (lf 2023651) (lf 1022435875957178438) (lf 2023651) (lf 2023651)))) (node (node (node (lf 565253) (lf 8523817073) (lf 6789122473134578204686) (lf 565253)) (node (lf 8486322024707362447494) (lf 963883578881130574) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 11732696719070832541742) (lf 1035923579860729902) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 16980353229) (lf 9372026976508780085344) (lf 16980353229) (lf 16980353229))) (node (node (lf 918828891648401540) (lf 3227941) (lf 8117423158830949711894) (lf 918828891648401540)) (node (lf 130304812884133) (lf 1144052852273938437) (lf 130304812884133) (lf 130304812884133)) (node (lf 127008023109831) (lf 9371864823832450269238) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273498697) (lf 1022421578950361108) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7896026202252887867526) (lf 3277145) (lf 8560145022098342395936) (lf 7896026202252887867526)) (node (lf 12282388643) (lf 1026943867054456860) (lf 12282388643) (lf 12282388643)) (node (lf 113813078204559) (lf 9371954898024021098554) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484269) (lf 1022420480646676518) (lf 16980484269) (lf 16980484269))) (node (node (lf 12819112087) (lf 102263507337244) (lf 8117540274411494113342) (lf 12819112087)) (node (lf 101717040758936) (lf 8486511174787770613804) (lf 101717040758936) (lf 101717040758936)) (node (lf 135804250415303) (lf 1008919574282502222) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852564533) (lf 5903624713299868942348) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 335889) (lf 3195139) (lf 6125012668180596998164) (lf 335889)) (node (lf 15637749927) (lf 1080981567373705302) (lf 15637749927) (lf 15637749927)) (node (lf 4228325425) (lf 8043618184630142189620) (lf 4228325425) (lf 4228325425)) (node (lf 53332690051161) (lf 1135033558257041510) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 3288473615) (lf 3522863) (lf 6789194537325686030362) (lf 3288473615)) (node (lf 91277957943849737030778894) (lf 95665565057052) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15638012103) (lf 981884782378696758) (lf 15638012103) (lf 15638012103)) (node (lf 1080992019110461608) (lf 1022425977131155478) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10805780629) (lf 3391845) (lf 8117396144929766834212) (lf 10805780629)) (node (lf 103916265447589) (lf 1135039055815114780) (lf 103916265447589) (lf 103916265447589)) (node (lf 16175079569) (lf 927853681478058060) (lf 16175079569) (lf 16175079569)) (node (lf 17114718439) (lf 1022420481854636088) (lf 17114718439) (lf 17114718439))) (node (node (lf 10625756950164750401552) (lf 139647037456412) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 105015911276699) (lf 1135001672419835948) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691792317210438467608) (lf 8855419057754612645974) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7986798647) (lf 7010456379322219577356) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1646745) (lf 3244301) (lf 6936723450620822208532) (lf 1646745)) (node (lf 11745468587) (lf 1080987064931844192) (lf 11745468587) (lf 11745468587)) (node (lf 11806195463340117327904) (lf 981883682867068980) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 827491) (lf 1022413881831981068) (lf 827491) (lf 827491))) (node (node (lf 1812111379) (lf 3440955) (lf 8560280126788628873242) (lf 1812111379)) (node (lf 8781505959783715618958) (lf 1026922976333217820) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698537163) (lf 9372026953419035902006) (lf 14698537163) (lf 14698537163)) (node (lf 109412288176133264657432618) (lf 1022425977399590938) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14698111115) (lf 3457393) (lf 7010591507102250238000) (lf 14698111115)) (node (lf 93696104730989123407855638) (lf 9297969755648862617644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134467) (lf 8855446073854818779212) (lf 14430134467) (lf 14430134467)) (node (lf 1007733) (lf 1130524465366270012) (lf 1007733) (lf 1007733))) (node (node (lf 88255274414894044227608580) (lf 1135002772535476270) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 68723570860077) (lf 8264979110216524578862) (lf 68723570860077) (lf 68723570860077)) (node (lf 104576584825608357357895706) (lf 9298239994716249522262) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1024123) (lf 8117315066942334484492) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1597575) (lf 8523604031) (lf 8560145011103226118156) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 1144014369970962486) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1135011022429913260) (lf 8855419035764380090414) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 68725718491165) (lf 1144034160576233562) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 42334217805837) (lf 3195163) (lf 8117540251321749930004) (lf 42334217805837)) (node (lf 103915728511147) (lf 1144040758115811430) (lf 103915728511147) (lf 103915728511147)) (node (lf 8412634141899923931268) (lf 9372080995515052818484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798886) (lf 1022435872199081998) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 810731505810817156) (lf 3457357) (lf 7231952427191074488352) (lf 810731505810817156)) (node (lf 1080961229026295952) (lf 981902372551442460) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1695823) (lf 9298122885732774887482) (lf 1695823) (lf 1695823)) (node (lf 7315693613) (lf 1022413883442593828) (lf 7315693613) (lf 7315693613))) (node (node (lf 51131384602653) (lf 3408255) (lf 990893079400251448) (lf 51131384602653)) (node (lf 66524279136309) (lf 8043744281021662281772) (lf 66524279136309) (lf 66524279136309)) (node (lf 1098997070428668052) (lf 8855401038958056620110) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2056403) (lf 1022438076188426328) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1613957) (lf 1040497) (lf 6789149494732342476814) (lf 1613957)) (node (lf 3288670247) (lf 1080977169327194190) (lf 3288670247) (lf 3288670247)) (node (lf 12819325103) (lf 9372026949020989390894) (lf 12819325103) (lf 12819325103)) (node (lf 69825498701915) (lf 1035953266674679908) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 81605370723237347941498886) (lf 3211559) (lf 972859989193064470) (lf 81605370723237347941498886)) (node (lf 8707709976289488486564) (lf 810742494416699420) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8486466157489772093574) (lf 927841586850152502) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500754985) (lf 1022438071625023508) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3825410071) (lf 3391835) (lf 8117459193125526880288) (lf 3825410071)) (node (lf 6863008549520194945170) (lf 1135030259721961500) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101190349) (lf 9371972912422530613306) (lf 15101190349) (lf 15101190349)) (node (lf 7584211023) (lf 1022435873809694758) (lf 7584211023) (lf 7584211023))) (node (node (lf 12819062927) (lf 125351036682247) (lf 1044939574134685758) (lf 12819062927)) (node (lf 94905178124558541550665770) (lf 9371954890327439704108) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135804116066455) (lf 1026933972792016974) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007269) (lf 6936642381429482881036) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1187975) (lf 3482023) (lf 7010456383720266088468) (lf 1187975)) (node (lf 12416589993) (lf 1135024762902249558) (lf 12416589993) (lf 12416589993)) (node (lf 516145) (lf 9297996781644673400884) (lf 516145) (lf 516145)) (node (lf 53332690018337) (lf 1144046255204139120) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 9731956877) (lf 3424565) (lf 792718203121172506) (lf 9731956877)) (node (lf 97318524477583) (lf 1008905279020367900) (lf 97318524477583) (lf 97318524477583)) (node (lf 1777865) (lf 8855446061760190873654) (lf 1777865) (lf 1777865)) (node (lf 1080992018976014504) (lf 124804636852246) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 14563942553) (lf 3424615) (lf 6789194543922755797030) (lf 14563942553)) (node (lf 6936804533563976614036) (lf 1144052852273938460) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1080987069697327248) (lf 8855401037858544992332) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 17114718383) (lf 1022425979412856888) (lf 17114718383) (lf 17114718383))) (node (node (lf 2617548835) (lf 1026915281966759980) (lf 2617548835) (lf 2617548835)) (node (lf 9224227824150619963546) (lf 8855247898978539700270) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101272279) (lf 8412724221582542372950) (lf 15101272279) (lf 15101272279)) (node (lf 17114783927) (lf 6125039685380314759180) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1006739467) (lf 3211535) (lf 7010555462912068419604) (lf 1006739467)) (node (lf 11745452195) (lf 1135030260460388448) (lf 11745452195) (lf 11745452195)) (node (lf 13624713411) (lf 8855446060660679245876) (lf 13624713411) (lf 13624713411)) (node (lf 1859779) (lf 1022424876948422668) (lf 1859779) (lf 1859779))) (node (node (lf 12013707411) (lf 3309887) (lf 738678306127511584) (lf 12013707411)) (node (lf 62125695688749) (lf 1144016568389681180) (lf 62125695688749) (lf 62125695688749)) (node (lf 8043708269824413548682) (lf 8043699252721969889338) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941707) (lf 124804905287706) (lf 1941707) (lf 1941707))) (node (node (lf 981886983751221386) (lf 3424627) (lf 8560118009296671146032) (lf 981886983751221386)) (node (lf 105015777091751) (lf 9297978762848117375020) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832836819) (lf 1026932873280389196) (lf 14832836819) (lf 14832836819)) (node (lf 974947) (lf 1022425979815510078) (lf 974947) (lf 974947))) (node (node (lf 125906229436579) (lf 819754097153851444) (lf 125906229436579) (lf 125906229436579)) (node (lf 8389107765) (lf 9371783754641110941742) (lf 8389107765) (lf 8389107765)) (node (lf 121510733373595) (lf 9372081014206750490710) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072827) (lf 7305703363693911605260) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 286731) (lf 8389566525) (lf 7010591487311040937996) (lf 286731)) (node (lf 6641602578041397330052) (lf 98965107179572) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 68723570810925) (lf 7896134300734210031662) (lf 68723570810925) (lf 68723570810925)) (node (lf 1126020317460381850) (lf 9298167939321234718810) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 11476770955) (lf 3178773) (lf 7010591491709087449108) (lf 11476770955)) (node (lf 6862972516324592599178) (lf 1080989263820882020) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8338874188302428700867) (lf 8855464075059188760628) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 124803965763596) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 12013756563) (lf 3195205) (lf 6789194540624220913696) (lf 12013756563)) (node (lf 97318524526761) (lf 1080976068271767580) (lf 97318524526761) (lf 97318524526761)) (node (lf 100344827939107644646129676) (lf 9371864826031473524794) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859787) (lf 1022418281220735008) (lf 1859787) (lf 1859787))) (node (node (lf 15944730714125) (lf 3473785) (lf 8117540266714912718896) (lf 15944730714125)) (node (lf 105015642742935) (lf 8855274919476792344620) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832836805) (lf 9371981929517390020684) (lf 14832836805) (lf 14832836805)) (node (lf 111830139851395718072385586) (lf 138001460740158) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1597587) (lf 140204511772862) (lf 990868890144440332) (lf 1597587)) (node (lf 100617059360931) (lf 1026932874287022156) (lf 100617059360931) (lf 100617059360931)) (node (lf 8523341883) (lf 8855446057362144362542) (lf 8523341883) (lf 8523341883)) (node (lf 139103322218715) (lf 9371972933313251541088) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 81000834017453136398098436) (lf 3522845) (lf 6789122477532624715798) (lf 81000834017453136398098436)) (node (lf 103915728511141) (lf 1135039056553410672) (lf 103915728511141) (lf 103915728511141)) (node (lf 98531217785703672605851654) (lf 9297996782744185028662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394310) (lf 1022401787740766228) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10256777044238822162438) (lf 3457359) (lf 8560118000500578123808) (lf 10256777044238822162438)) (node (lf 3557187603) (lf 1144031961552699420) (lf 3557187603) (lf 3557187603)) (node (lf 12322920488879339945998) (lf 9298140900131284402234) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980517101) (lf 1022425978070679588) (lf 16980517101) (lf 16980517101))) (node (node (lf 85837127663781805736280084) (lf 125353251864583) (lf 8117459208518689669180) (lf 85837127663781805736280084)) (node (lf 94300641405253634983526424) (lf 9371909854331165917228) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 52232775720983) (lf 8412697195586731589710) (lf 52232775720983) (lf 52232775720983)) (node (lf 9224480056518695862450) (lf 1044959922884509788) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 581639) (lf 8389533793) (lf 8117396132835138928654) (lf 581639)) (node (lf 7046766629) (lf 1144027564110495822) (lf 7046766629) (lf 7046766629)) (node (lf 17114325175) (lf 8043600170231632674868) (lf 17114325175) (lf 17114325175)) (node (lf 69825364451415) (lf 9372026978707803340900) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 11745222795) (lf 3391789) (lf 6936696432321592819738) (lf 11745222795)) (node (lf 1433647) (lf 94566053412892) (lf 1433647) (lf 1433647)) (node (lf 7047028807) (lf 8486466144289054965814) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205353373736) (lf 1022405086409916438) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 3825475609) (lf 3342685) (lf 8560280130087163756576) (lf 3825475609)) (node (lf 31339638464533) (lf 1135032458745249820) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101190289) (lf 9298239979323086733370) (lf 15101190289) (lf 15101190289)) (node (lf 8523735119) (lf 1022420481317765168) (lf 8523735119) (lf 8523735119))) (node (node (lf 104464343318670) (lf 131948911755271) (lf 1044956066809102428) (lf 104464343318670)) (node (lf 105016045559987) (lf 8855473077860397006892) (lf 105016045559987) (lf 105016045559987)) (node (lf 1108004270018969750) (lf 9298239990318203011150) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8121147495) (lf 6493929530858903093260) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1253509) (lf 3211529) (lf 6789122476433113088020) (lf 1253509)) (node (lf 3154485291) (lf 119855693889626) (lf 3154485291) (lf 3154485291)) (node (lf 4094042145) (lf 9298086853637220974644) (lf 4094042145) (lf 4094042145)) (node (lf 6510288929) (lf 1022399588180606988) (lf 6510288929) (lf 6510288929))) (node (node (lf 11879456909) (lf 3473719) (lf 7010609509406131847194) (lf 11879456909)) (node (lf 105015105872015) (lf 837769590141796380) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107537483) (lf 1026920778652483638) (lf 6107537483) (lf 6107537483)) (node (lf 892971) (lf 1022408385213284378) (lf 892971) (lf 892971))) (node (node (lf 50031738707979) (lf 3359083) (lf 8117396146029278461990) (lf 50031738707979)) (node (lf 9002857885867424645268) (lf 8264925065921484406828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6107586627) (lf 8412697194487219961932) (lf 6107586627) (lf 6107586627)) (node (lf 16175194345) (lf 124806918553656) (lf 16175194345) (lf 16175194345))) (node (node (lf 8338730055520019054755) (lf 1144008872412823596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4094124077) (lf 8486322024702932336686) (lf 4094124077) (lf 4094124077)) (node (lf 15101272265) (lf 9371954913417183887446) (lf 15101272265) (lf 15101272265)) (node (lf 8121131113) (lf 7969714092754625363980) (lf 8121131113) (lf 8121131113))))) (node (node (node (node (lf 1138821) (lf 139104127525053) (lf 7010609501709550452748) (lf 1138821)) (node (lf 8412526040113757855876) (lf 963870384875814966) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139100906021045) (lf 9298086850338686091310) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555816989) (lf 8855473103149164445786) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 13624270987) (lf 3162391) (lf 7010609506107596963860) (lf 13624270987)) (node (lf 33538124849165) (lf 1144039658604183652) (lf 33538124849165) (lf 33538124849165)) (node (lf 11953940559313576148996) (lf 1035926878395613236) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074085041039229124) (lf 1022405085873045518) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 29139004465171) (lf 3342661) (lf 7305703374689027883040) (lf 29139004465171)) (node (lf 132503030849681) (lf 963883575726948380) (lf 132503030849681) (lf 132503030849681)) (node (lf 121509793849485) (lf 927843785873408058) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224444023323630321834) (lf 1022425977802244128) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 51129237069837) (lf 3391869) (lf 7010609525898806263864) (lf 51129237069837)) (node (lf 9076653869361651925158) (lf 8265060173910305767468) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443449493) (lf 1135019264605880396) (lf 16443449493) (lf 16443449493)) (node (lf 2007251) (lf 1022438074846249028) (lf 2007251) (lf 2007251)))) (node (node (node (lf 106501) (lf 8523849841) (lf 8117243010447808053262) (lf 106501)) (node (lf 6715398561535624495238) (lf 1135019265209892940) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 34638576148527) (lf 8486529190285791756334) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305037) (lf 9371981940512506298464) (lf 15101305037) (lf 15101305037))) (node (node (lf 918813498284261508) (lf 3277089) (lf 8117360108436166410262) (lf 918813498284261508)) (node (lf 130304812916909) (lf 138547525812344) (lf 130304812916909) (lf 130304812916909)) (node (lf 118211393151171) (lf 8855355989767643299894) (lf 118211393151171) (lf 118211393151171)) (node (lf 1908841) (lf 1022413882368851988) (lf 1908841) (lf 1908841))) (node (node (lf 14429642899) (lf 3178841) (lf 8560136014899087638560) (lf 14429642899)) (node (lf 12148170915) (lf 119854821228572) (lf 12148170915) (lf 12148170915)) (node (lf 16040714439) (lf 8855446063959214129210) (lf 16040714439) (lf 16040714439)) (node (lf 15906676941) (lf 1044959919126413348) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805797007) (lf 98964972404764) (lf 882809986878046270) (lf 10805797007)) (node (lf 101717040857256) (lf 981879284820557868) (lf 101717040857256) (lf 101717040857256)) (node (lf 103367511432038389123694614) (lf 9371927887421373104206) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131061) (lf 6936615359831718608908) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1630343) (lf 991345) (lf 972855591146553358) (lf 1630343)) (node (lf 11342766245) (lf 1008923973335646294) (lf 11342766245) (lf 11342766245)) (node (lf 4228358193) (lf 9297978767246163886132) (lf 4228358193) (lf 4228358193)) (node (lf 12913288357932669026390) (lf 1080990362460094566) (lf 12913288357932669026390) (lf 12913288357932669026390))) (node (node (lf 1187857) (lf 3408175) (lf 720660609083113498) (lf 1187857)) (node (lf 34637770711055) (lf 1026916379263352860) (lf 34637770711055) (lf 34637770711055)) (node (lf 13490512069) (lf 9371909859828724056118) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388489) (lf 1022418280549646358) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10805780631) (lf 3342687) (lf 6936768495413189017636) (lf 10805780631)) (node (lf 93091568025196665124454420) (lf 1135033558256893980) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101173905) (lf 9372080998813587701818) (lf 15101173905) (lf 15101173905)) (node (lf 17114734831) (lf 1130524464560963632) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214830105) (lf 9060679708) (lf 2214830105) (lf 2214830105)) (node (lf 103916399648923) (lf 1080958476622889004) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426882121) (lf 9372081009808703979598) (lf 66526426882121) (lf 66526426882121)) (node (lf 8523800663) (lf 6493947545257412608012) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1384593) (lf 3326217) (lf 8117288049742616723476) (lf 1384593)) (node (lf 3154468899) (lf 1026943867054456837) (lf 3154468899) (lf 3154468899)) (node (lf 466993) (lf 9298122882434240004148) (lf 466993) (lf 466993)) (node (lf 15101272225) (lf 1130491476795719692) (lf 15101272225) (lf 15101272225))) (node (node (lf 1450129) (lf 3309881) (lf 855768597904474138) (lf 1450129)) (node (lf 8781505959783715651750) (lf 1135007169977434140) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698520779) (lf 9298194941127789690934) (lf 14698520779) (lf 14698520779)) (node (lf 811083) (lf 1130506870898262042) (lf 811083) (lf 811083))) (node (node (lf 12550627475) (lf 3539307) (lf 891803991993270310) (lf 12550627475)) (node (lf 31339772698647) (lf 9371729710346070769708) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728707) (lf 9371927886321861476428) (lf 1728707) (lf 1728707)) (node (lf 16175145137) (lf 1022425979681292348) (lf 16175145137) (lf 16175145137))) (node (node (lf 88253503491431971867082756) (lf 1080959577006932014) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 33539064504349) (lf 7527109347266800336942) (lf 33539064504349) (lf 33539064504349)) (node (lf 52233044189211) (lf 1035945570093285462) (lf 52233044189211) (lf 52233044189211)) (node (lf 8120901689) (lf 6789140486433576091660) (lf 8120901689) (lf 8120901689))))) (node (node (node (node (lf 1138823) (lf 1139548160517701820) (lf 8560136003903971360780) (lf 1138823)) (node (lf 56628540203047) (lf 1135007170581987382) (lf 56628540203047) (lf 56628540203047)) (node (lf 1135011022429913260) (lf 963865985822670894) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 68725987057741) (lf 9298239996915272777818) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 1155085) (lf 3293463) (lf 8117423157731438084116) (lf 1155085)) (node (lf 90673421238057828838834188) (lf 126452763656294) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15369543875) (lf 9372026952319524274228) (lf 15369543875) (lf 15369543875)) (node (lf 1892455) (lf 1022418280012775438) (lf 1892455) (lf 1892455))) (node (node (lf 10182836931263069331460) (lf 3293511) (lf 8560081971703559094304) (lf 10182836931263069331460)) (node (lf 1080961229026328744) (lf 113257751363612) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 15906480269) (lf 8265105217603160948794) (lf 15906480269) (lf 15906480269)) (node (lf 7584194605) (lf 124805307940896) (lf 7584194605) (lf 7584194605))) (node (node (lf 51129505521685) (lf 3506557) (lf 855785090578890808) (lf 51129505521685)) (node (lf 9076653868811560468630) (lf 927836089292013612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269854691524) (lf 8265105228598277226574) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2023635) (lf 1022438074980466758) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1155205) (lf 8523817057) (lf 7969714093854136991758) (lf 1155205)) (node (lf 8486322024707295297670) (lf 963883579015348302) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 105015911309487) (lf 9298194936729743179822) (lf 105015911309487) (lf 105015911309487)) (node (lf 1135030266232520908) (lf 1135030259722158176) (lf 1135030266232520908) (lf 1135030266232520908))) (node (node (lf 1171471) (lf 3260709) (lf 855766398881218582) (lf 1171471)) (node (lf 130303739076749) (lf 1144052852743716988) (lf 130303739076749) (lf 130303739076749)) (node (lf 7896134315035445444742) (lf 7896134305132256542774) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273498665) (lf 1022424877485293588) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1253401) (lf 3293529) (lf 7305793446681575456800) (lf 1253401)) (node (lf 12282388627) (lf 1035951066443415580) (lf 12282388627) (lf 12282388627)) (node (lf 131405532684431) (lf 8486529196882861523002) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906480301) (lf 1022421580158320678) (lf 15906480301) (lf 15906480301))) (node (node (lf 12819112079) (lf 102263641554972) (lf 972881979425620030) (lf 12819112079)) (node (lf 101716906541208) (lf 8855446056262632734764) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311441649815) (lf 9298167932724164952142) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549861) (lf 6124985642184786214924) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 598033) (lf 3260675) (lf 6493947549655459119124) (lf 598033)) (node (lf 11879653541) (lf 117656670634070) (lf 11879653541) (lf 11879653541)) (node (lf 4228325409) (lf 8264979113515059462196) (lf 4228325409) (lf 4228325409)) (node (lf 6510338141) (lf 1144040757646000230) (lf 6510338141) (lf 6510338141))) (node (node (lf 2214731789) (lf 3178801) (lf 6936768489915630878746) (lf 2214731789)) (node (lf 97318524510375) (lf 1135002771930857500) (lf 97318524510375) (lf 97318524510375)) (node (lf 1646789) (lf 9298140897932261146678) (lf 1646789) (lf 1646789)) (node (lf 8855486620552901755048) (lf 1022435872735952918) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12416393365) (lf 3457381) (lf 8117414159328276348964) (lf 12416393365)) (node (lf 103916265447573) (lf 1144046255204073500) (lf 103916265447573) (lf 103916265447573)) (node (lf 1080987069697327304) (lf 9298086866831360507980) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 16040911055) (lf 1130506872911527992) (lf 16040911055) (lf 16040911055))) (node (node (lf 15100813465) (lf 783720902088310828) (lf 15100813465) (lf 15100813465)) (node (lf 105015911211163) (lf 1144008871808794668) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900407449987498008) (lf 981902374564741206) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 7986667575) (lf 8117261023746805940236) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1646761) (lf 3260685) (lf 8117315071340380995604) (lf 1646761)) (node (lf 11611234467) (lf 123154228772960) (lf 11611234467) (lf 11611234467)) (node (lf 1597507) (lf 9298140896832749518900) (lf 1597507) (lf 1597507)) (node (lf 843875) (lf 1022418279878557708) (lf 843875) (lf 843875))) (node (node (lf 1812127763) (lf 3473723) (lf 6493992592248802672672) (lf 1812127763)) (node (lf 8781505959233624260750) (lf 1080966172666970140) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13893197963) (lf 1135007169977974838) (lf 13893197963) (lf 13893197963)) (node (lf 1958125) (lf 1022435873004388378) (lf 1958125) (lf 1958125))) (node (node (lf 14698373275) (lf 3482023) (lf 7231952435987167510576) (lf 14698373275)) (node (lf 93696104730989123407757334) (lf 9371756731943835041836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430134419) (lf 1008918474770874444) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 124807186989116) (lf 958563) (lf 958563))) (node (node (lf 95119098552483) (lf 1135002772669693998) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723570860061) (lf 8855274920576303972398) (lf 68723570860061) (lf 68723570860061)) (node (lf 104576584816600607743361050) (lf 9372026971011221946454) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1040507) (lf 6789194529629104635916) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1204363) (lf 115457101795695841518534718) (lf 8117450174931155845132) (lf 1204363)) (node (lf 88859811120685952419553286) (lf 1026922978548154426) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 138551150149804) (lf 981880384332185646) (lf 138551150149804) (lf 138551150149804)) (node (lf 12839366271999406604316) (lf 9372081016405773746266) (lf 12839366271999406604316) (lf 12839366271999406604316))) (node (node (lf 80999653353768227677749252) (lf 3244315) (lf 990873288190951444) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 1144040758250029158) (lf 97318390292621) (lf 97318390292621)) (node (lf 1630279) (lf 8043618185729653817398) (lf 1630279) (lf 1630279)) (node (lf 108203214782563297027211302) (lf 1022438071222370318) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1237015) (lf 3490125) (lf 7305739403486046912544) (lf 1237015)) (node (lf 1080961228892078224) (lf 1008923970718318620) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 43435743043599) (lf 9371909862027747311674) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389501005) (lf 1022418281489170468) (lf 8389501005) (lf 8389501005))) (node (node (lf 33537050976269) (lf 3441023) (lf 1044936275599802424) (lf 33537050976269)) (node (lf 3825655849) (lf 8265105209906579554348) (lf 3825655849) (lf 3825655849)) (node (lf 1098999269451923604) (lf 963883578008715342) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2056371) (lf 124809066037336) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1105927) (lf 1040481) (lf 8117315068041846112270) (lf 1105927)) (node (lf 3825541159) (lf 113258624122958) (lf 3825541159) (lf 3825541159)) (node (lf 140200551866543) (lf 1135002771931463726) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690001999) (lf 9298194966416557129828) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 9961593105863934074886) (lf 3227943) (lf 8560280124589605617686) (lf 9961593105863934074886)) (node (lf 8707655931444491223180) (lf 837764092583575580) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8486466157489704943750) (lf 9298086854736732602422) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 1130524462681915412) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5972893719) (lf 3440987) (lf 8560181050895361425440) (lf 5972893719)) (node (lf 1482805) (lf 1144037459110920220) (lf 1482805) (lf 1482805)) (node (lf 16174932173) (lf 8855473085556978401338) (lf 16174932173) (lf 16174932173)) (node (lf 7584210991) (lf 1022438072832983078) (lf 7584210991) (lf 7584210991))) (node (node (lf 12819030159) (lf 125353386082332) (lf 8117540278809540624454) (lf 12819030159)) (node (lf 94905178124558541550665754) (lf 8855464070661142249516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108004270019068102) (lf 9371972923417646891086) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16443547829) (lf 7010429357724455305228) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1253511) (lf 3514795) (lf 8117261028144852451348) (lf 1253511)) (node (lf 15637815465) (lf 1144031962022789206) (lf 15637815465) (lf 15637815465)) (node (lf 516129) (lf 9371783757939645825076) (lf 516129) (lf 516129)) (node (lf 6510338081) (lf 9372081028500401651824) (lf 6510338081) (lf 6510338081))) (node (node (lf 10805715087) (lf 3473717) (lf 6936804518712649908250) (lf 10805715087)) (node (lf 105015240155279) (lf 1080962874132037660) (lf 105015240155279) (lf 105015240155279)) (node (lf 1908937) (lf 1008906380142968886) (lf 1908937) (lf 1908937)) (node (lf 909421) (lf 1044959918186889238) (lf 909421) (lf 909421))) (node (node (lf 14564139161) (lf 3457383) (lf 8117360117232259432486) (lf 14564139161)) (node (lf 9002857885867424759972) (lf 6715398563727063498796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1080987069697294480) (lf 963882478497087564) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16040714415) (lf 1022435875017654328) (lf 16040714415) (lf 16040714415))) (node (node (lf 11208532131) (lf 1080958477495304236) (lf 11208532131) (lf 11208532131)) (node (lf 9224218816401005428890) (lf 810743598491795502) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564384969) (lf 8486511197877514797142) (lf 14564384969) (lf 14564384969)) (node (lf 16577781975) (lf 6493974566855176880140) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1812045835) (lf 3244303) (lf 8117360107336654782484) (lf 1812045835)) (node (lf 12550791339) (lf 1144037459580928096) (lf 12550791339) (lf 12550791339)) (node (lf 14161584323) (lf 1008905280631341108) (lf 14161584323) (lf 14161584323)) (node (lf 1859747) (lf 1022425976460066828) (lf 1859747) (lf 1859747))) (node (node (lf 14161191059) (lf 3350935) (lf 6936723457217891975200) (lf 14161191059)) (node (lf 7583703087) (lf 981896874993221660) (lf 7583703087) (lf 7583703087)) (node (lf 1679437) (lf 8265060181606887161914) (lf 1679437) (lf 1679437)) (node (lf 1941675) (lf 1044959918455324698) (lf 1941675) (lf 1941675))) (node (node (lf 18143888236565) (lf 3539315) (lf 7010609521500759752752) (lf 18143888236565)) (node (lf 105015777091735) (lf 9371765739143089799212) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564352197) (lf 9371972922318135263308) (lf 14564352197) (lf 14564352197)) (node (lf 974931) (lf 1022435875420307518) (lf 974931) (lf 974931))) (node (node (lf 99517413531813) (lf 837768495663366196) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094009373) (lf 8265060175009817395246) (lf 4094009373) (lf 4094009373)) (node (lf 1126020867820241098) (lf 8412724223781565628506) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2089211) (lf 8117360102938608271372) (lf 2089211) (lf 2089211)))))))
set_option maxRecDepth 524288 in
private def p35613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12417b52c590fe22d64c088b4a587038c03c494382be01e2376c7cf0c8e15942f9894312a223e44d183c10dda207a960c6491b414afe18592bd8ea60bca95dc3c1256a17e22d0c24303dd16662cc878f0b414ae6241847b0b2d4ade19d833924ed4a163ff875d25094ad647d890312894ace3ff87d90eaa209292ac80124a9494e3fe92529257261449551cd8ada4732494c95112514ac60778078a42f1fec0b28613242d4abe48188faa55b239c4afc97712bd4aae902898ca4bb1fec211925ca553159431c85f0a513200c94452a7a4ea1c3a932c67724c94a5638387a10c094a2e251869aa5130f643c88812a4f31c9c409525f830a065c82e525984ba0eda928c4ef0ada18a4302489b9312226a927c86b00b547fe12d86da91df25344774b738bba4a7a491c8031246497c94a8c9a9247248c64c8b7319261d3c9444b7392464962503c803087e20a2431c8631189248e4918631140e31d48ff8803249e10445b9925092d725ac37a4c638e9e208a5b9cb7315c22814399872718c6324c309809d0606409c8c580e70169493e4018817102a1bdc39387891926208c9274a0782ee248c4018a0709f6188c3014a07a54e32645028a07131e200c93c928b07c149e6401870d050647524c7c8030f4a0ce419d92790c0d216e42d898ea54f248c40186270ada1802479c33311e54a9613f870ea543200c13f843f0eba20ac3cc83e0a53f15ac2e1529b8f221e942cd5299900609fc21f875d07b21e64415493b933624ea8fec74f1051248e8fe892318fe1c0c4018829253147f694d8c7e924731fc95089232532200c22083e10f32209a491cc7f23fa31d4401816315c24a7c64d84411052183c3fc91ff10061ce43ad875518ca323c27485f5127a216c4918525094631b43ed8826a4c3200c1999260a547200c199843907b54a8618d8c9b253f20fc63f456f8ade15c4015529d9006110441551fd9006281c50281770c0e1e948fe880307c24a6e2209299907e326a8ffd1ff050a0a0c3868803140e281494d929918e94a6e94d8c9b0c9218f46328c7f107a1514649529ba3fe0c6e3829296862f0c6c0378316a53305dc8ea51ffa3fe497c64d929790064a562208828a3ff4a54636925f1936200c381875b18ca191463a8177088247fc1f05295a4be326c949c7db2523200c220882690bb200c42e45c78fc604cc1cb45c18b8e1e5c2e0528f8ea21c3a279c4f709e600aa34fc6770d3d4a362759270a5171104944c83319354a1e3ed8822a50b10fc4124445888a2092941c255049e1a42940c67b0cfe08c24b3c86312ce1bd292fc83d19264a04393925ea503200c419883f1932494c63f49698dea0b444b48991119d49fe40586f5131a266c4b3485f90be250a93ec991127949ee049817924f313e4015527789e213b4015455d8aba24f293ac67d0cfe00aa48ec977123947b631991eca4e705bc0b9802aa4e31cdc918526f8cf21edc3968690a4db032c13f843d05e523ce3f18133072121760bb91da8a3f19dc47988f710b62174467895b12d60b5428f869e91ab1e942e4451f8a3e1bd2430c86111a949ae230837292bb26144ae526984e20b42933c26705fa0b42932c4a30d3d498e37a894112ee25aa930c43907b1497e4198c98a3f347e440f525d86520ef292dc27106520f1292cc8491931495e2b987e30266172292ac7b90c562042929c63124a31ee4408524f907a326a926c5f12497141449d899b123549260af83b6a48f19ac0e452459276266c4c648d392ee234a435c97110d5490e23d84b886cf00ec12781df04150d761ae879106cd490607581daa47f013412882db045d02b601b82ad015948f6444816d931622aa0b5c5730c0103fe0b6800502d503f607f80fd0f4d48ee19683d8a3a70cac1c846a38fc2474a297c4d10a5e156a1c4c3890d461f9291cc03902ae01e2352c67b0d4a1c3a91bc1df041148d63e08360a467013c24084eb096d44fe33c867d093944de89b913f098644ea89bc4c7099644da918c80304f21c3a917c04d04a601e2916c0fb023948ae07d8157023948a6277870ea44f0ab418f52258cf61ffc3ec87a6a44703ec1ac811ca44300dc05648b3931622ca90fc24f009a077c119521d85b6486e0268251046924464c48910a4331fd437285f5077e24ec3bd8863131a202a372c7f511e223e4431885f131a250c2f985f50ef21b94405521787861e142fb52158ffa1cb43db8812a427137c03c5211a41e202c4c6886311e225e41de86f10f0d483e37086e70f0e0ef4906c97d130a23d2905c56d0c4647a640091e8a4131d7c29c520782e205d40155205933623c22aec85b1339155e2ab80710ab9480e09981caa403032c0e551ff8f4a181a8fec283050a47568ea8606a3f712bc01542978e460a5a8fcd1e3078147de09985c2a3eb071416f81c28d1f19e434751f38fc61e9a8f8c1e923df0be414951ed8e66205a8f5c8010ae647a627a85fea3bb20048ee51e7840a479633c849b0d29478e4ce91e1932223ca14bc09d052d477e19283bca3bb13d48edc5730c0d0ec637a899d132225a21d7c3b100e60eba8ecc3ff013a3f8a8ebc3ff013a06a28eac5790af600aa8e9c67b0eb208b435651d1890212fa8e7c7dd1055473631585fea39718fc27284a30a4947260368073063d1b56138826b16d51b4e36980770da9) (ReplayFast.packedGroup 6 0x1a1e33a8686822300c4088469b8cee1a6a0f8c03303e107ce01981f283df00cc0f7448d806a1232245c0350915123e01a848e814700bc05140a5805e029204fc02f013d028601780a0814f00bc053412580860492091c0430245049e02181268243010c09041158062045205cc041017102f602080bc8183010406040bf808202fa10dc04504350876022821c8433011410c41178062045a248c035092107d601981f4843f011410f41138062044a253c047094d12a602384a8894b011c252469d8cee1a72463c991118d25464c8895490df266c43749159336256242bc97110ad242e4b8890a918325c446048b792e222da43bc97110ed22064b88880921325c448a49039302242245fc981117d224e4c088929117260444548e9920623a2470c90311c1233648188cc914f240c453492d92a224b248fc951123d22964a888a492d725dc4b5496592ee25d24a7c985130523764c288dc91ff23fc4a7494791fe251a487c8ff121d24e647f8938923323fc48c494d929a259247ec94d11f9230e4a688c29173253445c485593162152483c98b120d22764c5889c9177262445d478792fe1e1a437c9790f0d1bd64b786f490db25b437a405b90de016a433c86d00b52196433805a90b3219402d400d90b2003242bc8570019215642a800ca3f310cc3a487f702ca09c48fc48fb91f6240c4d2881e927b26744c8893d0bf10ef63fd83bc878b1fec1e243bf8ff60efa1e1c7fb0785202e3fa880a903f1fdc40f45f58ff217d22fcc7f90bf117c63fc85f08be71fe42f945f78ff217da344c6750d114ce60279338a677013c99d48258ffe209295fc275257d47f63ff91fca4f31ff493c4c638ffe318a503c75d140d4a1e3ff9286815b039c05652838cf24a0a921c04f248549b63af926ca3db1ff48f651db9002476a0b5c80102d548ee401923aa46f093c91b522b807248aa916c039245908be026822e846301341184233809a08ca11bc04d046d12ee02784ba897f013c25f44b9809e12e225bc04f096d12f602784bca3a3013c8e848278ffe209a414c7ff105120ae3ff882aa39f1ffc8e74235809a08d2104c03b0411180e40086028c03200430043e190060f82303c8010c0d17fe40085fe8c0b200430251cd9002473240ac7fd102902ce01b80b2815f00dc05741e78cfe079a243c67d090d047601c811c819b012406646ad8cf61ab209ac04b026902c601b80b0816b00dc05a46918cf21a42355c67b0d551aa633d86a88d4f19ec35342078076081a107c03b041d082e01d820a841b00ec106449d807a12721ecc80307b10f6e40183da87bb200c1ee43df90060f7a349c6790d251a5633c869490331ff440c48178ffa205a409c7fd102520463fe8810a6671fd4999525190024942984c72b26114a564009294a5030134940513f807a44fa411c7ff10454d3e047870ea69b4d3417f830316d94d3661d82fb17a14d2e61f82ff1cb54d2625d867d09061e9a9a3c7a702164d029a2c709050a0a0c3d393438aea15dc01553418e124d02975c145006a4baa9a0c707012a49d299fd33f223211bc884533f88e211cc8b9533d8e821a7299dc52b2673120425c53378092013417842938e3a07b41495335866610e42e353338ff21fdc70f5331809e1702997c67f0e12082c15f532da2f211c4889532b88de11cc892532988e211cc7fb818121a94b8601184f725c14c9e80c9097032644c2992c4f701920252991c15d03b54c860bf81931fad4c7e7f2906b034244c298ec04b009a0e5a478c6770e8a1f5410b869c90c7218c47848c992ee232298dc1871dc14c662518f98a3bf430c83281871fbd45262148323073619d43a287d5042e45241b986af11d21a744818962a2c7085c8b150c184e24972831c27123bd3f768608fdd030e418a98bc29d0e1d4c563a68770a26b10ec412509b8aca191c2f9492792ee249a80ed09b203a064c89a5313a6223f8c0c390c6a62305fc0c98fd28b6316c43d348df83da237a987c32506954c3619e87a692af4ab498348df8e3a19d43da83f906460e6c344834b12ae25dc46f530b84d60f9c92e5309806e00ec1858275057d4be617d92f8a60f0c8c1cd8372a60b1e942ce530391a623da980c419058548369068786a5ff08ec7a152e5a5ca016a97ec2d905be0f8297dc05b25ca029a8b2c06500d20c52412c74f1049452601d803d229245a43429164a5f3099c16852f7909629fa97ac97712ad02ee02080baa5e71d0434d4869930221a402d52cb80b64b2c0f752f185b608c2977c92f111f262444752ed92be2502967c15b259d25ee4c8897b0f0d4b6e0ea92db11254bae2648113126222264c58888a5d320cc4258a80a5cf2ddc1f88b8c899313242ed52e5a5aa219a51bc5ab0a4628da971c049009e14e26edc0f30245368e6ed86390c7618f46d14ddb9bb636e43228de69bb7191c3248d969b5f36943258dd09b2b376c31f8dae90e719043218d9482db05b443952e1897614e296fc55500f123964c288e496eb0fec1ff8b74a5bb1ed44bec98512fa1e1a499c981126521ee4c4887aa5b7260445652c1a5b64b046ec52db8c8e192c6d652d9884e10ac65352d792be23da96ac98b10e54b4e0998392a5a30574967c0eb00f14b3607680789b33191c3248d98a59722cc43352c9a3c2238a49ac5db10d7016c4358934a58f)) (q (ReplayFast.packedGroup 6 0x2312a6dc84f15a92386a2f832311c11dd63bd87770eea25ac47b93e7077953663ff87dd29af0cac3d354d584d60ef2a69c6af26ad53463f087a6a99f077c11751e78e6e479aa66c79906bd532e1ad8598a99315ac2f554c789ea4d729eec73127b94fce40193f2a98b111c09a54c3868e07baa60c1350207041408187a6a97f13ac3af948ea97b1d64177451981e60452287c5190a1e1c3aa5dc33905060f7aa5cc699043552de3988690a96b223c09046a18d4216d425d54b381ae00bc02180f310ca2224a5654b18326029aa57c4df0ac21dae3b587670e1d52b60c98112a95703d40bf8112a953246444c54a7885a10942148ca8a8f351e445854a58db6528e03985eaa94315f43d3549f80ee527603a83b4a93703bc2b0549980da17aaa0bc073282d002e090800b0431525e0ad81daa92b06c4413535f89de4d7aa49c7890f2e166aa48c75d089220a2a47c73727e9523696a80a4a91705742f5548981ca4c8aa43c4c710d15216077855f290701dc18e48d58fc604cc46a85c6a9031f843ac822d0d5151fe37e870d0579145e39a87bb10310e5628585170e1d0e361ca8799071951f60a280f30b520492a3dc5310199041e0838085079e05f2a3cc8bb043551de08387a6a8eb03cc089468b8d16082aa39c881129551c604280aea8df0dbc0ee821ca8db01f405d80a125aa21f2a35c07d0179227e07b81690246224c44f54698f461e541c95467810e03a4057546589ea181a8fdd343288e16fc09791faa8c7095c105546184b20822a2fc32307360d2aa2ec6110c2a2c02a2dc0cb089551662b985c28b5b1f242e686390b59515e3e0856f0b3951563eb8329241d514e0ab8357076d514604080baa89f055c1b2544d9f2a3cf434c8fa08d8f219c4a686c6a89738e43598e26a89351245ea83eb1711512620083e71a95511e9a185c2a88b1e643d285c2a88709c4169525b899e496aa20c1dd03dd50fe1548208a87b3b0c1a48f2ea8770f941fc83fb157d50e620083eb07fa2dc2a1bc49f0b5d50c613c9431282150d6401833323e550ce13c83dca8631e441ef541586665052a17c0e5016950b6088942b91122242a14c1e9052d509e06e80b4a84b1d2440f542391ba0d32a10c7bb081e0cb440986ff07bd507e41f88511cb95076199843b28165032a0dc8771119506619283e5077d505e036831ca82b10dca09c27f07c1228e49d88a2a68b4d141ec54118e6a1044409540f845a0e5aa06c7dd087620aaa05c70507c150261389216a80f1cd440954058f821e9aa01c7570fbe12d4353540183da1ed434453ff864625f29efd3cd1cbe4f7c71953fd8f76204a222c7dd0eba11129fdc7c712f94fe613a82c0a7ef09d417953f584ea1c3a9f9c32d268a48ea9f8c3cf0f4d4fbe2ae85f4a7db13cc387536b8f7e4daa9f5c3f702ca4f0a9e5c82d279505ee41388290f3205ea9eac7b30e424f529f4c6af11e14f9e2108826a7cb1f543e58e4ea7c7059437653898f664e22922c71f24894f8619683dea7bf20dc72d53dd840a1a429edc21705a14f663ef86a8a7af1f5410b88f1255b4ab41b953d5880e202a9e9c6770faa25f29e8c32d07b54f3e41888431cb94f369e68843105a38d29e6ce5d279720c471852678e96499a9e4c28507b9479e3de91e690df21bc4c653c790d221fa9e2c329077d4f0e37283be91c323843c352a784a608d20bdc70507b105e60bd817907ae4a9a9e0c5dd277f15ac2cd53bd82b60ed29ddc4930b2d4ee60368560a76f0cb41b042b5856a1c3a9dac20527671cc434a53b1881e20629d7c3e7275b09ac1e053ab84f20f629d4c32d0f4d4e9e13c923aa74b0a0c142856ea747021c91053a183f20af2312c4ef0c494e7e4cb939d914a06a29cdd1cd0dfa49529ccc7d90eaa208a9cbc02106794e562b68596a72711ec25b53918c664d929c7c56b0b2d4e3624e8596a717095411753898812202a9c3c48b121e016a9c2c72d0f6e20429c1c7ad0d0d4e0613f82f6a4ff139493f537f804e12e29bec2610dad4dee13c83dea6f3098436d53778c62166a9bac2f305ea09f411953738b5a24ac49f537182ae04729b7c27f07b14db607e811ca33f1fbc3f5919ea38b47148cd536b840a0d7a922d24510154da624d8596a6cf223c42c53658e6620429b1c6fd10214d8630584e712e14d7e314935d8ada17fa9adc75d250d4d663ae8828a6af1cbc3de849b0d1d4d56399862d10214d461389350a6a71cb4929535187ee202c95583c0a67b249c4a0532f8e66204a990c75b250d47163f691c4a6231ccc31a8810a5fb159430884e70be1189631285fea5f71c0c411527f8fea09c41fb927ea5e7097c36b52f189d217c2970c5730bfd4b3e38c880aa57709c41e252a984be1b6a945c925125616b2933c26712d5496e23d84baa49b1bdc41152278eb6208a28fc74b0a3d488e01792faa42f1fec95d52118ff24932907c7f5242147de33c932ea3ab005c97051cb89ce485a376c7fb0dd944d640091d48dc71b8c907509b8fa64a2a831c7432395376e33b933c93371f8c8fb49918ffe44d2222c7ff0889262e0cb93209313200c97e4985832a4c424c1c7fb20c526060218dda92ff19dc9794979809a4bc24bbc25d259d25d63fb909a92e31fe495445a1806616824b7c73f24cd25b6217925a92b3055c911495581ce489a1e0c7fb0781) (q (ReplayFast.packedGroup 6 0xd344bf8f071e3229bc36c84e10fde3c42537c1cf0e6a104c095956303e20d344bf8f1904be54aa4bfc6790cf619fcaa5897f03b601d4039814f02aa082c36c954f2a9a3da435ec3a318910d360f881cf2ac604ac20987350d5e0d34783954b12fe4c8cab2434d8cf219ec1a686b3074a31e21a6c3a518f507c60e79563082619e433d8735069a074478082151e3207c471086851e1a1aee26b89b083e3073c39a8413069a04ac10a8f192ac607c210ac6790cf6098436c8075076d07c638086792af21facaae92491e21073e09584130e121cd4aab957d039e0744ab682be83a319e433f9532839f04acab195452b0207440e7957d039a104c33d95712ace54a42c482a703e231ec1d28e7703263ac20f8c6790cf619fc14486b30d761af4abc8c7914e229bc432831106160e944598231184a3c7c0f882151e65560633c867b166e1acc59a5571839a54fcab8819b1d021fc473b55719ec21fc47ce5545aafa555c09584130e6a5514ab8956d84ba0edc03a815f136255b2aa2c7090cf219fc15f95332a8955f6aab956302561cd4156957d2aff11cc7a9557d8e0219e433d87712af755e471086bf1c5155e635986b91c45236e90288daaaaf19e433d95572ab155de29884b8aaeb1a1478655738276048a485c90b112955c62388f68aadf011c0218ed4aadb1e843c6956528a61672ab5c0af003e0472aabc6790cf6555c36955698f2a1e842e15565aaca559e3f587ed1ebd55967b487ef1f41558e428812aaac319e433d8b4b0d662d0aaafc6790cfe096c105552f8c7215942f949b1a62244fa4d7c4e109b616724d6c94d10cd255e3ea842911e2085c4ab49ab935e26c403c4673935626b403c412b8256104420983e30f2a1c0433d87350ce62b8457c8b4d2a5e20fc5ad882b0842557c3b882f906162b541388745130623dc46982d1042e111c576555f8cf619e4aab955989be1b62aabc06f00e60c4413081db2a515556288955389ae1272a97c85316a519cea97812b0ce6507e429941eaa5f1cd420984110256074c33995530e021e8433c867d0f1a555441f8c9b2aae33e4aac955d076e514c03a815f262254baaaec3112ab709843b85559aa520a9c188952d2a9e0534096811caaaf0da41cd83af1e0d555638086790cf60d34aa5897f03b601d4039814f0db2553c3b8830b089620fc64d8cf90736108c7ac5553907e3532aa8c443075d47de01c91f6aa9f1e543d1867b0cfe0e441c98443046155367978ec3068e3da2aa5c06500ce076aaa4c6790cf6243e5a28b530d622d32248c05b121e1242aa3d5471d06064c75e5547832e066c73255459ed211b47a955439e3e1a147ad55419e263d842368f4caa7f54fc7898e830326060475e95011df154fea9f8e6d030a065c73495011cc954fe0cd818f03423b84a808ea8aa7b2cdc3588b38869b0d340ad806503b54c667d38185263154ee0c98ec2aa73057c03c825d04b20afaa9bc0e90ab154d60ba817124e954ce12c820aaa6311cc757552f893a1672a59c141048252ca6d7c81b1b4636baa96cf071e020d1c7545529aa5254ae783846f1e0954a623884731e8954567cc8f9f0b523b72a21c1bd0a710d364bf9496864f0c2c3b8410f821e0c9c1a653199dfe3e9c0cb819b1d863a248fbc0fb010a49d24bfc06f01d603948fb46838f1a2042339c7950e02208a290c945255e0efa169c4e90be904ae33d8e2b0f2a54a47188c631c721d043e684111a6254943fd86791c4a104c63f8a7914ee0f8c38087070ce61cd43fe897f0d5e1dc417c8311054e03bc1859281185209c44c188f7255e234c4d282d305a2207c05b8699042e337c09585391e4e36d4341852112d504ae3ca87a10f4619ec3c684d1269201e409585c302be0e4a4bfc67b1c561e54a948e3118c638e43a087cd082234c4a92841318fe0f8c38087090cf219f439a897f2632127ca8a84d50d361b6425c895b062247844c1853105e230a298cc79518c638e433d8e2b0e6a510c6da952b1bc6192c98c552b8f2a1e8433c867b0b7e138436c931100de1562a21c7010e0e1c2433c867b0a9214e43b784df0a7e1b6412d82bf010602ba4bfc67b1c561d043e687010e0e1dc47d482f9061630a44c188f711a6257ca21897f016e127c29185391b6954a63ca87011046549e41e8e38aa4b108c66f8421084a109c6148e390eba473aa91c4df0ede03bc2af55218eb6473a9eec7bf27b9547e323863d1a2d547668a86411a41546e43585d4aa331bdc37f82f2aa2b0954a8a55178e621a3aa8ac4d50db1544e0a985b7026954462dd85bd0f4d543e1298232aa1b077c10353118f724c42a85c0e7244116b62b285acaa130ccc3f08390aa0f0ce414183d8aa0b055408e538b8d5a4e2c35355038d2a096c347550182b248b2a7fc76d0ed21c3a89ac04b0092072a4c7c177131e05dc89a83e0931f1e944c751358e1a0a0c1429134a9cf2b54422885129cd53f633d87df25f953ee3939405881e4ff297ec56b2809491697e8611248953e60f688e0a13719dc84d54f78eb64a72a45d48b00e24c8aa7ac7db104d53ce26884bc931f181c27d898ea9e312d43ef85bea9df18d440b54ed810a0f728f2c7bd23c953ae118838ea9d3095c18a54e7959a5396a6d8ad6a61f0e9498754e386660f62a6dd4db15a653863939252a9bf1d3c94354dd92ce) (ReplayFast.packedGroup 6 0x467c8e25651865259b2b25c13f2ca15916266964aac53050cb2252c980964b22ad5c62d2c510a6606c8298894f132c253555d827e56aa75dc1491d75530e395955ca95b0504a56546d81a251b2a5cc2412971517612294c2a79f1834a2e4847908e4f3a9e5c82f2795589e07396568baf054c2eb55f984b657e2aecc40f2c4d1a2e12d868aaba30574ae854578232515aae5c0dd2bb156e633795caa88308eca20558b8302562a84dc74321351a8627086a0a8631044a18546b81a251aaa1fc257287d376e3e68dda930304e44c0497984a225e24b6c7fb12d9256601c895892ab09744aa49918fba2642ad0c0832b71533e12794ceaadb0384ad0552181ba55b29dac4472a411efe3df93b4a9df1ccca775393899e4e4a99dc4d12675490e2679242a46f00ec91b566f8ebe032c17b566d84d610c41de566b8876538ab19c3312c6559a60c99084a61f1ebc98753f986164fe2b33c7dd18c5599632485f4acc7159490b56618d921444347565f8aba207ab2ec7e10d59596e6798d47085e30ea4a1c25d128559663ac86aaacaf095c154831e92f7095c10348e389be1dbc12f86dc8baf16e409a45d392f6238c1b940598ba601642eb565581d202d2b29c733103157e626d95f8aca316a407b8124a69f038406695a1269d0ba614082e9269d593e07a81450316044ab26c14b10d1592e0a587f10bb559260739618ac8f1c143868538ac8b0d1c08b564381da076a162c0e9058904564468114ac8319bcb1d563f8ede097cb1ec0ef063d58ee0769322ac73038c066521384be484ab1bc09301221c3ab1ac7bd28ed576e07495daac670cbc015563181c61562966c75109d61ca438752c9829e4b321bcc32906f24b241de53a990064ea2b17c75d089220aab16c32f066213ca281c4e50a0521be9c4832310dd58ae33e867b0f421e542df949989a212e28e3d1c30fd61fbc8e3826123390bd6038949885db0bd438282ecac5313bc39985ff0f1e2062b13d23b0f76589637f8818ac4720d4719562183f6079ab0fc33326dd58761f783beac370394b0cc0852441585e13d8094a29f07b48a75475827251d2b0ad4fd023951de392869091df0e9c477812082130424a3b561386ca0ebab05c07d2c1558460688ff8ac1f1b4c8f2c72f23c95836039806f03b5582e06880a0ac130a8c387560783ba0862b02c395015d580e00c801102b2137403c560181d2007caed48afa49e22bc0ea558981d25622affcb3d108a2ceaafec15f2ba50b1628a947085770aec37f82c4a8af007c00c8011004a515aa3ed4a90951242e23c947d1216123aa68c025045e08c419b94d0abf713742f555f98d1a1b62afbc15f076957d60c395ecabe7081ca8b820aabe3039405755ef81ca4882af6c07f0141567e0a0959eabd71f6cad855e982764b6c09155e784c201e2477c8ef112d579637e8538abc701f4af0c0d10175577e0af922eab3f03ccacf55dd8106037405755db8a2602ba1c0c4790b5612921bdc38106f61e9aaecc43d2ad9575e2b68600abab1d6c41455d384c20edaae8c4dd0cde17aaae7c047290d005e008801900f1003e007801700f1573628080a0ab9713740768558ab9311f424e5387808e11e49c355c784c21b62ae2c7570d514dc61ab9370a9570504a5555c3821215b40be55c186ae48aaadfc08701121c3aa86c24f2a1948fe1c3923eab1b00c4ac644a788f21a6425355bd8c6256ee3dc8814ab73037491055b78ad61722adac52d0a661c3aad9c4c308f212942458907122556c63ad882aab5f0f9421289828a2f104c28b54438eb6510c41455ad8a6a14dc38755ab8b52048a058c0e90a1602240584299851a028a148c2910dce0a62ad4c1dd118622e40f782fb0431219e02284c70d32219c461821cab4f008c06655a5847607740f955a38e52146aad0c08d05b20332acfc1972b3b075491e8112a42703bc909559b810202e24c2c9851f66060c7de55998f761edc105412b8e6a1e340958812ab2f0af416180e7015d3d1e2d48ede88cf119c7a3846d1ea952c606b94b088cf118c2338f44ab2b3e8432e8fa8ab27022c93a543da87a3de2a9ed53d16695646025804d28d1563e1a28f1f1eaa0d247585587827203cc0904c898f2a1e8c0db81b3072d321e3588d82990b19e433d8c8519121ae464352ffab0e4bfc797558da49e2234089558b81ae518e03f809e991f19e433f946292ff25fc6474345868a3acc1a18eaa868b0d141a38f20ab131454057544f875e513c1da5587848e090478d5585806a00cc79252cb83ba4b2aac0d581032a060c75355819d6605fc7764b05ab022cea581cb050d662c0aac1c031006a3adaab3d5671cf2064c7595567832a559aabec01700ba02baabcc35903a155c602280411d2555b604180ccaacf06647325563aac63d4c11e8f42aac7092c1208f30aac3225409155579e1a05fc779554d8ede4df21a6c0d700fe0d32aa5c17f01ea4baaaa4c96b11ee0f0a435c86b099155160418e8eaa6701bc03683b6aa5701d403b83b6a5df3e8c0c28efc9d7704ec0a08ed703e23aea710c66d102131e62f78ed8984b0efc0d388a511f12d0609192ef0ba929c6aa4884f2ac129be35c86bf168125fe3588c9283e305340f8434d813e05b60b681d483e303e408e412b8256073e39a92528257104c33c867b0e6a04acab181cf03e2)))) (q (q (ReplayFast.packedGroup 6 0x5c4e33b9712ad0719dcb415711866a5c42be4c0d303a95a3613a968caf8f1eec39a841310255f1638191daaf8705dc0b557c18fb61e9abdfc72710214f6e13382fb27b55ef69708703250d5eee41c8b3eaf7300ec01c8364af6f027480757b58f76535abd9c7db10552b06560840107fe2cf2bd8d3991c595ebe3cc882a92d319dc3a2821712d12b065dd840315815eb63a7872710261e2441154038d92500a901c44324055eae20183e91a655ea60bb969caf1b13bcbc6544ba89638babd3c24f04615e9622191d2af47213c71a57a18aba4bc2bcfd2b50bf15e762168bf4af37031c04a57998392071404580ccaf2f1d4c95257959072211471d566d8ea659b22bac5c30b8215d425c5793aa42070abc8c427084a30b2bc7c7ff0eba4a92bc6c62d26aa5e2e3c785feaf131edc34a5787908a38caa41c07129055e163ee8447104d5e0e9cc8e28af03213c697577f909e3782bbec7bb26a95de61f29778aef7059490b577987d22b72ba6d74d07c15b6e22081772db55dde1e8870eaeeb5b84b775773888e473ab38c4112ce150b6079813928595a4e2079692ae131fec3e5842306525c24b8b570dac6e5c32bb8c19f1f955dbeb709496aedb12cc9c553a788824e9a9d5c41127555dae4668944a7eb1cd409593f4aed31cb434a576788924acabb2c03d00761a52b49c43f2d255d8e3ed85be8d7b0e9435e57618e965ceabafc1df057d5d7633b874309d225aabadc1310aee042abacc6c929014fee33b93faa3e347c43484d878d66361ababc1f9057d5d563ca833308725a7c0b9931d02de49d2ba9c26705f65bdaba8c09d20260f2c80c574f8e0e1e9aba6c279083d5be6b7c83c2ae971d5c3535749ac661e9aba3c6f10f060ef2ba2c3e107ba0cb420f5743ae3a45e2246c68509195d06972960aae7f061c7f4573d865a5a72b9dc4e512d549fe38f874b24fd5ce63a5896aae6f013402786acae6b1c3415f5733843223064608894ae630844b42572f80ee08c2b8ed71d23055cb610b896eae572bb42228ad4ae53077c11857278e761ae43e3869cae4b11542369130ae471cbc347542da85a048291ed23d03a95c1633b9704ad1f0cd4b47530d804e00a4986520d8ff60ca498587d724195c860b2971aae3f110ca07571d88ae444ab8dc42504e20f02b8cc3e904d65bdc1f4809d275e116c0d4571788464f12b8ac5730f4d5c4e3a18966892b00a424a96a2ae230cdc01546f38de60f02987c3e5261d5c3e042817c86fb5684178837d05e55c36084817cae1705fc8715709878a23d42fb86ef12f95c1e8e496bcae0b1f4c4be5685865e5a12b81c423084a2faab80c7550fb21aa21e2c7fb127e25144be92af0de20f12b42c2772d095bfe2749216adfb09f411481e6adf70fa41f38ac8adf31e0c4b552298e5248a29ffc7cb27fd174e33b85d2adef02743918294adeb01cc0368314ade74244809819322555bc6391896aaddf097418a56ed833e068489556eb88fa13f2b74c279065a10341ef56e78d72255ab72c40d274d5b8e27485f8adc301bc03683b4ad535aa464c839b19ed5aa61d196a8adbf396c72286b31ca15b7635f8e54adb70f84382870d10565b663cb8606adaf41fc86d81871ffd504e21f9412adab19dc3ea85d3842e174ab69d0e32246060480556d189ce17dab67d5bf015d5b360ca81991f755b2eacb808505855b1e07380b4ad7b09741da5625ac4a0f7ab0fc3ff07f62dda993d6bd2d8e065c9934437886e587ab64c43d2d254c9eb63818b21854c7e993931f032e066c7df56c7a0ae061483256bda22641fc0bf90daad635af4b588bd2ad8b422c871818720155ae6b5c8c9b073633e2b61ccfb0852310a259c04f096600aa8a7c3f9229d5b063818606ad4b48dc17782f704ae5a92a5ec22d29795afe12f831ead7b0c0c17d8c3ca81f1f84a0756bb8d723902b5cc3a507463142b5bc2c12bba4fdab5ac04b00920722b59ce1d1b9a19146fd56b185fe2dbab57c09d29d95ab6096802aa5074a0c1195503aa061b6c34756ab8e2e0a52b54c3a5189d5a9e1da8362ad4b038418f56a38d2a540c10356a192be1a7ab4fc33308720f82b4ec27f087a0f82b4dc4e70dea25ac957894123955a6647b88f91192229414a84730351594e04280b28c6718ccb29569784e20ca410b969586e60b4446988e6a99b1e24a6653a184ee4e82b49c27f24755a363a9830b0e561dc415e86af03d25a32b48c4ef0e5205e2b47c27d044e079ab46c7190f621a22b45c4ef0c0515ee30086030af65a2627d802a8af315e427c85fead0f513c1af568583f2079ab41c2710e8a5522b40c727104a1e2440955498ff65522b3fc3e503da535446d930eacfb0fe417d8267052559ee38d867503da099c2028967118a0a5ab3cc39b0852463ab3bc217255a1acc47856758ea609d4185872b05de0d9c15e56738ae6266ab38c27929c559b613a872b0e1d598635194812caf135425b55e98ae61892a76c2fd04ce537414a40878166021ca7652898e6a09e494452df8aa64b7aa6ac32507da53529a2c803268905e64018178ab530914ad4559d828256729c3c4c3270d23be09e88ee90cf09044335349809e4d22908c4e72421567e3979660aa3f03dcaf454d1a5025342485c4c51215547632c959ea94b547ca8e434d83020d329f5c4e12949471630a93eaa33f) (ReplayFast.packedGroup 6 0x59447a970911ba23942b2834b06e6379c0f48211077e112c61690e10d9651e471743bf8ea609d41859244852f0e8c211883906520ee43e58369108a5facc268b5d26ca0efc3d487790f5e1eb43f48c9d1c9a1c94346841b17b209ac98588f711ea23244af88e5052e0dcc36486d11cb25e2c62186e31b26595404e9011200a17a41da46e38c5e1b8a4bec723013a184cb4c46e3a6d214f4371468d8e4a0da48f393dd040a1efc3648e592f16310c3a9827506160afcaee95db05e2008494143bf90722114bf58b5d309a0e8c211832907721f2c1b483bf08362f6498588f511ba23941ba8373023e084434683af193a59fc1a58e4d03d24794b2a8d93013a4012346c845309a23dc464826b16ba1a3470f86230af2188c2b68abb156e575c2ff862502ea481c3868d932c6650a2346c8f7119223d4135884526ca2d74c2687fb02ca1a34304862f1b261c8cc37468d8f82253c4be8e4d0e4a0a5c35786c90da21fcc72c85cb27f6158c2b2859b0b2e37f408d868d0b860ed4a6643bf90722114bf59365309a0e8c21183b906d20efc1d784191eaa463c7ab844b0ea60c2ca3f81d7267d0efe42288392fd661341d184230f960efc41c88452fd64d945ae984d0746108c19487cb302a059447b88f512be23941ba8373023e0844bf786092e12158c2b28dfd0bba17042e187930f2a1f7c72c978b18864cecb3657ef929e1f0441c83290ff61f2c4be8e4d27ba1b243578e590fe623c42e58c430ea609d418598230ce206dc178497d8cea1a044be85630aca37f42ee85c10b2e4ae4267854d09395fae42783a3084620e419487cb29c24c4492995bd30d6618c37b86ff0e6a0f8c5e9826b2616027447b88f511922394b7696f706e630f417c847304220bc41779427037a06dcbf581651f955faea7086312bae386214bc69126ae07a414b8d92877f387c3118329156e2aec70f856d0af218040b19207077e5a14bf788f4acb30fa41f38acaa8f31d343ef970ca48b5fac17851f18c8a49128f7c7252fa61b248f846e39b9e08446fe82c70dc61eb43f38e4d0e4a426c72c86c90d1e4e4cb2c46e384d61fec4be86e327f619d472c94791c9a47bcbe9587981e65632a3cc23b28f15e564289794af2f200cbcb57b58882263aba9c7fd2f695bb61ff9752891b132c246472f83265bb224ac72f09295bee1f596faa4532004914580b8f9e602a9fac7fd27e95d563849754a8031c74a00528988224a229bcc4e126f121be3d9886eb0ef1cd440b58598d924d5a9b4c56b0bba4da2bf8c271042e61625bbc3ef07e62dda365c7cb21825e2c47b87ed0d955e2e19497f121814bee313987510225e2c3c492fab0eb1bdc37e987390461e5c2ff587187460dd2c37c09d2d3161b64278b54b0d7213c5ab5869909e37d2c33c4dd0ab161964278d5cb0c7213c6c65861909e325a9b2c84f1cbd1bc649f894512fa4abc37883c287db0fb45ec47bb8f764d92c28c07530a1617e0f18236b0bb1eec9c857658e5a5d92c2dc069007600e403383b506b9616628f896cb0af1b24349585580da1562c29c0cb24116146036855ab00b027480c547f8e5659b413a930906164cdc3b8980528fd613e13883bcb097612c5d6584d87d20fac5ae580d8fbe6032c25d7c718e560960f49824b0930f941a558478e6a61163dc8812b02b0fa4c0a584384ee08bac20c3e907ca2b8ac1fc47b0939545e3de9516864f1cac3a98326b07b1d4c3b8583b89ba0bd42ac58398ada5192c1bc7472de160d66e186c91b8d4fb63a893ec968304fc5a058278f82165c2cd8499304d58760b2961cb067166c2cf85e709395cee38f973ab05f19d438d982eb0631c0c28d582f8ff61d24138896ab05b112c0e3582b89b2167abd0d3630c925e82c14c04b02524b7ac13c11b00f15ade13a96b6b04b1abc3d6871b0d114fbe9b1864927dd49e63dc9278b0271d7cc09582384ea1d4c18582eea85350a40f346eba55e269447c885f0aca191c40f86eb0bf160862e1981f8fbe490ac0ec56b0bba17042e187890fbe606e921859cb033177433858178d72426aa3cc1dd28f207caa78c56b29e160560b293c4b027032c17858118c56575aa78c5dd29e1603e0b296d18c265b42c06c4b50b914d8e3a38649103d180e30086030f1e4d8ac05c7470c96207ac03c749300d602637e87030ee14e769ce88f885570a6c155870eb00f1d1c607580584b64b7a355c74d0d555fbe10897ee8d97257c47844ad8d961f7c3a684ad0d4d600e3ef85c2b003053409a57c5af8a4a1abffc27906295aae13883f3013a0bf41de88632d555ff60b193c4af175e2c40856d989ea5b6491357fb8e561dc2955d2ab10155f4e3a697d2aff323741a55623a79a588c71d57f789be571abfac03d006e146aa11d42313255fce3c48824afe3085c47a97ef91ca0dcabf6c7b72b3e4e129bac06f01864dd2bf5d5dd057d4b5e35c896d25ae23c2bf4c2ed04aa4dd2be9c7252fa55f9e26f8558a79b21049e657e58ff609acb78c4e52de15f8e12a8234afc3103c91d86ff28094fce3dd840f27e55f7e38e886cafbb58dc0be56f987e609ac38b96f8ae971f84ba555f1810a57c2bedd3430b895f6638b8715171d5f5e3dd8814afab02dc17b57d38d921dc2b9cc4e92e715f4606581c8af9f1c9434757cd8e560afab44c5792d1217fabe5c72b0581)) (q (ReplayFast.packedGroup 6 0x2cec40d81632b3a4f9cb46c4e723ad4f9e40d959d107a38c4a7d8c7f0e4e05e45dc91d707fe1c8c309809d114617d42398941123a23242838291091207a40f697891c494a660bc8bb914ee4f9c6149299308e0ccca0a816316765a3471c97a92eaa3814c3e841f107a117c40e8e310e4e5e5c27188a323af4c446bb48a38c2617d445191d6b0fb5a3494c9877881e5672c23ccdf085638e4b46d3e72cd7524461452658e864992b32c45f1fc14a669f38c29086e337c21592991c714f9e2168e390852337c3ee93e6a7df191c4c78e0490df13a4b32417982f238944378e37082248529c4c61d0e3e4e22437c80510925674718881f888247f20bcc81f082238dc38c817918fe2cec9f78e050c2a4e244c6893b0fea19d4b358441256653d47158de30fa61ea42b28db510de59d69da8cdeacd7207c208959ca7df207c2088a7914ee5ed4ace5271907a38c240fc81f308e567240fc2792cd6337c40f868102f231fc1d78b3b07f611041ec96790f3230a4a7b96750aad207e40f94ef2b39207e59d817918fe53bc71b840904f229e453b966b19be0ebc1cd8f55103e4adc22083d8903f49c43a792ca82f305e4be392cb1c6d05e6b72988130fa29e4395840d14ee4fbc0bc8e052dd209e440196cb03f2207c3248db502de05cc93a93ec903f0cb4401987d14f21cac2068a7727de05e47028d771676184cb7482792d960814712816330ee139cb7284210bea250442f92f51346207c3a48c29280a5a3471b587d96765ba4c3e988382ee3812c3ec74f1c721d3471587cd0ea236d4b7284212dd2058c274864926c6267493e85f50c2661f46bb53efadca4fbcc40c4411c714fbe196880330ee620471b812b0a2e18249f7588190365a46402959ca7df5b94b748a7914ee5a44702842102c609e440192cd24e236d427193eeb0fb1034a778e3730fa3814b7284212dd2058c19688030e9e1d4471c8db530ee13a43249363133a49f42fa987f8c2a2ceac3ec1772dd161ee3a4842d103d61de3e687cf1c5653f46f157158c6a35da95dc8012e2923ee3c2877f086623ec95d43bd877a61bec30842319bd6186222842518515fe60e2808b03915fbec268afd0806353abf5c7c1007600e41b14d959b463652b53c7c100d200ec01c80672d4d5f263e097730e025362bd1c6390c7e36b2264c04509915b06b60882aae731acc84d417982f25ba29c5c74d27155c9e26a84b8abcf19d4af353f98e564fe20bcc1792dc9597e3b880ef0ab1579e38e9266a2d7460482482cb22d5552e1389738a99709fc96652198c2a0fdc90c52eb8f1e1e242e452db8fa233da965c8491c6149fe30e927ea4f703bc2ad51cd909238da0bcc3d702f25b2c0fc927aa37b12bc2e451b78e525e5a8d9c09d200d26b641a8e4492eb191cb2f897492e725cc4ae97268d731ae43588e488d8b26b436251af89a612ea6a1c0eb063d350626f95e69a7f184c8d74d2d89ea614a435cd411a5a350c9298d430e4e21ac69f51af8e4602749084d4190a23502826c4f52399350e8268d42a34b18543d450b78ada188c2ff504d908a35027c3c0cb2412150c25d4f858bba266e2b5899a934f208c45fc6f724a521ae4278d408bf70084012817c85af09440f182d7045d132611d92ca8017224c45f800a869b01f405c42d98f4e04242fd817c805b11cc22f846b08e246148cb91a52f4603bc0e696b5236609747c38f85005a255418e831f203609d414482af01ae0b648db84dd247242640a081d511564b5404f94b100fa13fc82695b50ab50b6606b8149069a075487788ab2b824b5484c809f00fa41340dc94cb216d00b60e696b5236609743b6876f237a5fac8db87eb005a055c0a882d9213100b60e696b5005a135c8d792db02924bacaa580f3099243bc85b8933037222b4be4904c805b46f4266814900f200f401d802d006e46bc349915b20361a144d3824701ae21aabf5c76f237a1db412e84dd128648e401e803b005a00dc84c91af0d26456c80d81410d0a132c4d3824701ae22babd1c1cd2d6a117c239918508e2465c23591a52366097441f8667236e057c26e80ef00f2274c8fe949106395e6e4249779909e2d62b84c83310722d62b4ccb5710722d4ab3fc83d109e2d6aaced7951c6e20cc71c542789b200f402480e1128546ce12e91b325b7514c84c51b382fe064c877901b05c70ab4b2442d9a16e07340e491b305c60b6496d94272996064cad0901aa84f3e1c7c280d720360e54a1354cb81e6567296dc0f3055a406c06b81932b3946ce0e681c9216e03cc09b806d1f0e3e14bcc9417062a1cac156829d2b5a406c8d980d703264b6caae547f8c6219c2a3cc41130ed50a60bb95d6a7f705549165283a5062144c3094e119054da613f979aa507211464e5245881e5f5a870c06d023940463dc94109eaf1ca4b4e87a3256e5e5a4c9d3d5080e07b4bfc89928fd3120427e47a98aca191497846e380ea076a365c6232bad0b4e0b2860f0c760b4a346d1e50936532a1a5c10d0b3d0a5e14b9795052e0d2c34688392cb21b2c3938851262249545de8d7b1c1209ac985816512f91b2e14b883910a25e8a346c83910a22cfa1a5c29710720d2c3d788512f8e320a1a5c73502561ee43fe82970746108c41c832907721f2c1b48851109e4c4440897c724aa2cfcbbc8e350c120ebc6418e092c3a) (q (ReplayFast.packedGroup 6 0xef442f80b11a621de48bf897b1aed46ce39f873b18525d9c715517f88ea4c4471b4475b0fe5a4423a8d77077a217c4248e3129be378c3d491758a7e36d28b9c7810eee1df43c1920e88eb11d40588d31077a217c3bc897bb01e2cea23ac6110e3e02c469883eb1016263490284750f0a15946f187db26b6209c6148421309d11d638f80b11a620fac308880b131a481423a8de30fb64d6c4138c29088e430466f4475877a217c0588d310f5236d423a93b528aa337a436c67b0cf21b621dec3bd1c6e25ec96543bd92f638c41de95268c5b18b463f43bd91f202c469883bd18fe56bcb35462daf8e2ee21dec62d11f202c469897c7177209ac1f383bc8c5b02c4698862d07d22cea316c0b11a6218b41948cdf10da618471c486d8c5a02c42138d308c5b02c4698832919be45cc71c897b1c6223e42228c2904e20f048e6897b1c6202c4698832919be1114614873f04e21f741928c7f0f061fecbe38bb90e2e21b44808d770f7618b459d81651c0924062728900a2e749c44bdc0b11a622cec8b98e3712f61cac47c97c718fe0c9492a8e052a4a58728b9c0b11a6223e41f5917324ba337c40296672b3945ce0588d3104e230a440294912b39454e1fa872104d623e44cb861502ca202c3bd83c2a21719d43fd826b2fbd436633a871b09ca21b24bdc8f9177202c4698930b19be0f9c465826b12f630a42228e392b3a109ca6a93af18fe1f0459d81651c0a110c9aa8d772caa5bdc04e847308de401c7f280ed292d25ee47c80b11a624c2c66f83e7119656bcb8d8c7f0f82599cace8b3b02ca5bb470293551aed24069138db491cf1ab435484812cad164e0b28b3a88eb1084aea43d5816234c4211967486eb10bc860821726060b4218dc25b041105e619c828307c102c61ea80b1282a337cb4e832d18fe0e6c1d7843d253205e45dc8a7914ee4a8471c883d1c622cec7ab8d772caa46ca058d29902f22ee4614826705f6586c4bd831b1c721d241ba843919be1f44ace840f167631fc191839b107a5a5471882171c5602c423a8901119259f4b7b8e252fda35da058cc2912f60c6c1ba843919be567471c81791772103c63f883d1c621c9c1e4874904ce4a641cd87d105f60c8cb4a82171c5619ec401874d0e1e2cec47383d521b2454c05881850b2502c60588ff68b2725ec614831b06ea10e466f959d1676200c1ea817917720bec71c87d111ce103c63f839b107a38c4393874904ce4a641919695042e38ac33d874d21b2454c0bf81cd07921c3c27187f72dea442c7dd96d3023a164c2c89311004a35dcb51967b1c49454e86a8fd1221756fc05650d9839a0dd421c8cdf12f60c6cace840f18fe0e6c59d81791772239c1ea809703360274b8a96d291cf61dc1d7437592f605e45dc8c2905f60f5494c91531c6e103c59d8375075e54ccb4f96ef292e0a1486c910b244206047fd437592f6454c71b840f18fe0c6c71c8c292c3605e45dc82fb07aa4a648b988e7120226848ba8de311e6337c191839b0fa20dd423a811f039a07128bac31b1c7230a453c8a770f9e4fbcc3d5173863638e441e8e3112f6454c71b840f18fe2cec61487492c3605e45dc82fb04ce0f5494c8a7914ee2324469967d2dee0b447128d7704221edc9c2959f092a38ac10b8cdf2d3e0e3414282832d59454eb48831b87aa11048a9832d06360f828a9c3d518fe454ca0e83aea2a70f548a9941d19bd454e2208179177230a417d929906d20e6c8ba8317104a1f64715921b22c525ee614961b02f22ee417d83d525324a8c66f897b08820f6c8bf832d2dea4964b3c8c7e92f70f549518cdf2976586c0bc8bb905f6532c63f83af073645ccace897b242a454c0f68e24a997532cace561b82f22ee41ea83f90802586c63f564984ae03bc18a561ba84238daa65c3d528414f9e27388a2a73f4e7c9ea43d587aa620a23ec7252a0e5e5c9b7847d0f225a8a83ec7c106ca0d8412c93bc87ab0f5471c844107aa38e48fe83d51c7241f43ee8cdf27ce38dc0bc8bb916760ffc94c8e310606532c8bf840f18fe0ebc1cd9174a9970f5471c907d0fba337c9f38e3716764a640bc83172c924724b839693245a490463f839b210f401c8438193223541f69f38e3716760f5471c929902f22ee44128e310606532c30486132bb235dca7783cf250a0c5cba8907d032e0684885961b1ff55d4663f922b03e245d41c8839b19bd532e0bc8bb907aa38e44128e3106064a64ba897892996460abc4d3e70c6a38daba8c17917720f5471c88251c620c0c59d92991aee594c04e8ffb29974a1418b53e796760f5471c85ed100a18549f38d77299621244128e30a99718540bc8bb90e420ffc40187950fb61f643ee8de31c56337cba8894110be257c4cb880b0f6221247128e3126ae1abc84d88f11b6a532c61457518fb6378c30a87a92baa36d29f3c4ff253205e45dc8b3b2ca618dcc0243d58ff205e45dc93e70c92191c6da8de316765d44bc48d772ca61c8c04e84e70f7215ac59d8a7714f205bc0b99275253205e45dc83ff308e0f541e7900eb08f50d466f929902f22ee440187a70fbe38acbd48c29087a4dbc2078c7f075e0e6c80357a984ce0bec4b457898a7e49c2ba8d3e7167619246da85ed02f22ee471b840b0c2a5ea4bc48b3b253205e45dc8d772ca65d42bd4ce370c6e5e2629f93caa7cf) (ReplayFast.packedGroup 6 0x108c61c844519e1174e6498bcf2f8e396a2c9c63124890dd65038c38866b1d141ba41a78162069c5a942d58f9e1baa0d3c7cd1a8a1dd470a816507d20b544198e5b066a23e442f88a50ba637cc0d386130ac74c446c441a78eea38540b2886f1b8a14f46c4980f0ac6177431887b90b3604340d381cd0ce10cd62139419275e324cbe38bce85ab1f346a283e90eea38540b287f91cba164c3b992b3066a33c472787890fb60ca4b8b8df311ea23e42b2885f2e0a5b446c4939105aa396a2c9c7cd1a8a1dd470a8421088e11246788c39114636242c993111cb5164e2248c3902ca111c678827108420fa430a82d527324d4472793e50dbe164a451c7751c2a05944b688f910be09c41f4980f0efe15946f987db16e6047c1bc82172732393a3e6c8cd08721dcc72e87cd114630e446684390ee6397421687751c2a59c45e7831705f64614323890091472334a0a84390ee639744198e5b2ce2088c6e288cd02c62d4c21c87731cba1dd470a864912fa217c4d184e92ce22f3c7c28df33016117c98888a31b1125f63ba8e1509d217e42b289019f0a37ca111c27f087249b4b3782232c792336466890129223972480c7cd119a10f45a98cf10eea3854bf08c93075e10ac1cd93110c6236243099194919b24044198e5b18721d243188c39270a390c9888d89119a51e45e748cd8e361dd470a84e70cea1fe413386f5119a5bb45a949019cba1104480440b8e42102c40547758c461dd2480ce5d077e0cd23e6c8331cb51dd69cd8e5b0eea1f32403c38f03760e4a3bad2fb1cb642dc2778d890e3e13d46e287030fea208c41493990f321e5c3e187dd1c9e1804678816308421124b6d8c392fe235123b9c81b0fba0cd2356c4e90f524cf4294451f8326403a16ac8070ee6147c6e282d50e961d0c61c97671c9d0b5616a8e150ee6201c28f8dc50d5a1fd43ba949118711dd627487772a9609c447b877521821f74678451fa76a489c3ad8cf10fb252444148e4f187210843a282710b250b5640386ad0eee1dcc3fa8aa315421f34bc297b50e7233c46a29399292223dc7278c3911a6257c3a28217085e09c434f82d50a3e25ac24f80b71b8a138c3ad85388f9b20cc72e473995462a84bc297b519e23514a4890c118711ab63d98c930f62390c390871f179e479c6c4462d8f32504c0b1827f0fb637cc3ca879315462a84bda926d2cde38545a986ad0aca52fc3168d89131a24ecb6846ad84a258f2316c7950f325b9413c928d19262d4c1ec8d8908224e2472d43bf8fba33c43ed8df30f864acc727882926b21ce43ad8c391b8a10a410b850712c62184474930719265b9497c8bce866b209c72e42d18aca5b8a058c3bf0d5a38dc0588e310e4e0cd492a8e048163549ca488c290f9a38c417f873f016234c413886ad1c6e0cd470287fb0c5a31fcad788f7255e234c168978d273235dc71587150cee085c48086f48c5b1f34718862d292230a439f86ad1c6e2cec19a8e05016234c43fd977d2f8e35dcbec8bb92d5602743c1832929da240666f87dd120118b63568e37167602c469883f307de18b24bdc4d109751f3619a8e050d5a38dc379c72724a91ab659d80b11a620fdcb48986f2f0a52449cc8cdf185238ac13887450faa164e1ba846f2f15141e3e9926488eb1f04400870709f65d221eac8012e9e181a1dfc0b12a4a34c21ded1e90f2e489a19bc7d52f150cd623a8e370f720cd41ea8e3908ea1bcc71b4335816234c459d816507aa38e421385931bc60cd471587df066e31fca0c88f5255e23944d283bd26c636d425a87570d5a08449838cdf026656da1dec77f016234c459d83bd10be603c8bf8d76866f164c6f183351c561f7c33d83d51c7211d471b841317720cdc3e88cdf0ad65d4a19bc3d51c7249c40588d3107aa38e42138b3b02ca4ebc95789a526c636d43e084751c6e1c9c40885931bc6500c712871d0eae12d43ef867b167611d471b87fd077a247c53c8a770c1214fc6bb86e109ce02742b592fd2c66141cb168489090d0cd60588d31167605941f483d51c72109c23a8e370f9a0cd42098bb904d64ebc957883d12fa26947188d7726c645d219ac0b118fe10541ea8e39016234c42138b3b02ca506495789a5107a38c43e693631b6a23d447288dd08ea38dc39a812b0b26378c3fe83bd10be29e453b87b90ad64c446bb980f0ef20efc66f87e302661e9c2e48335066e12bc9f6827b2e210efe0588d3116760fa41cd945f260e5e2c0f48211077e30a2379c83d10261c9c71846e189ee032429c45d3884e191c3e7856507d205942fc86eb0de5164e59d856508ea38dc1de885f016234c4c0791d687ab11d471b968d0dc22ee423a8e372f8e31fc1ea8db50b26378c0588d3126b653d4a6f8c29088e38c49cc83e504e21d2c17f8cdf06ea38aa1eac0b11a621b845dc84751c6e5f1c63f832512f61fec9908de30aca0f549da922719be4e64a4887c3073638ac2e98c288dd31ee44084593877a217c0588d310aca19142c985f88dc311d471b968d12f61ba40588d3104d61fec3708e310e2e4a644b588f726165e1466f46e1816234c41f3826b08ea38dc8d996670cea19dc3708cdf1c4a38ac98587b710c647ba94cc677273238aa907c7b92f7d46ce058920f1a611ba6374897b016234c48d98e31241f537cb338de319be47362b2920c92f7))))) (q (q (q (ReplayFast.packedGroup 6 0x4e7ca1c8f5508b23daa9cfc67917b232746a783e7273e3c82a6ad1ef27ca1e543d181b5071d532e038806f10d947be1be87950f465354a6591eea9ab1e543d1838f29971c0433c86f90cf61dc426f82550db1517e7a68f2b051a3a0a403c03b06fa1e543d186790cfe517c12b820906164a04403838ea95b11c47aa545f86fa508c12d8e4e9e3b3c743428f48a827144c24e54038cf619f42db84ba900f19ec33f897927ca56443ca87a30cf21e346479299287e0d8407c81bf100e4d02362c6990d894fbe78d86851e710d1633c94130cf219ec1a28e371cad0d16a01945527ca19eca0e959106fa1e8c3c68e15068a323c94c825706c2053496f4345868a19ec9f794030f4619e43c6945f06be3c841fe8e2aa8bf500ca2a867b283a0df4a2f867b283a5d521a2c67b283a5d540f493ef28065154359867b27ca50741be8d4d07d60d14a2fc41b258756443ca87a306160c44156928125860e3a1a2c1e90cf61e8c33c878d06be3d5471581f106895156357943586fa508e38086f90ee1507654e86b31561361e6c38d90a8071abc1be87010df2500c3b8540597ae1acc5e6540384ba4fbc1be867b283a501470a8d4525be0eaca01541d8cf2504e33d8e371c95501654f86b31565500e3d086790cfa1e3492c952b02be055c2ce859b0c5e12729f7c6790cf6393472c86b31cc14f963ca87a30cf619fc1c8897928d14f36aba8f00a5871e5438487a30df20afc9d6830b06220e4c961812d037e4d029d6c7090df20afc185831125014e7e72681ed17b14e7630a8e1c86fb0df49b2c6530df2494c479437d86fa4d949bbc84f01614d96429837ca6ab095494053518cf219ec038806f0dad4cd633d867d2e4d4c0e33d9302a60f3da42378f52a6074b2c35f86b11cad4b2e33c867b2d76392a961c7950f4619ec33f8231100d4a8642988f288cf119c7848f0708c23c1294cc6790cfe0a9c938c25704114916a9d8e88870f0e1c179437da4e2325c1be8d490df250149225271867e49c40e886791c8e19ec72986d306ea1acc9228f2f02564a360f68bd286fb0df4938d1c524d719e4723867b1ca61be43c683750d6655947b49245102211c47218f190cd638d28f9c38f23df06d41c9437da3de19e4723867b1ca647cc4aa837ca4d33cac3428f8ea4cb1e843c6925589b2166a903c005295925564aa825d0cf2391c33d8e530da60dd4a2986b31d864914744812b063e03ac78c819316ad0df61dc86791c8e19ec72992070da60dd435986791c8e0df40e88c971e5e07b45e9812b08310df67a987010e120d54797924502562f4cb58828d06fa3a22922c375108a397a903d1ef0cf2391c33d8e5323e70dd435986d31ef147be1f383eb17a604ac72f51d78202564a8e2c6790cf61b4a8d9cea31f120b3c7a1517f8cf219ec03785490dad45d64248b569cbb20e40584e5b95622adc4218a7e9c9f137c4364e4390a2214c1ba4e39861e60f271bce37108a396271bc6b3108a3932718c56b0bba1ee49bb4e2b9936322c3598c9096932d6c5a486b316a1381637f87050ee123ce47993651cc123ce4248845034d211e42393cd11e6588a423c847016123ce4268e5e908f211c73044b388724cd4479825302661f8c71583b70966057c0ad8e05039214c42e04e2b8fc6337c199975510064bf270ad59d107e5e544258e609aef0a140b9969e8967337c3f1833308724c7447993350266057c6bb817302de12ca702c07502be15d26f9c0eb2ddd378e26e92c29b8b134403c4d77887223cc0ab815f19be4cd412987e306664c7409983e11aee5d6c14284b38fc608ac25997da9b6b231c4674d899c76214c72f4d77ad3a05e41184d31ae9a0f6a66fcd31100a337c9ad8c7f1a8b21145584d3199be10dc9ad9335087223cc1298067076e103c63f8ab699e315ac3dc943499bf10e44798013266a094c11892b30666019c1db87c12f72103c63f8c939562211455b4c7f907220cc5564c3985f60c0c4f74c298cde17025e7c95f1bb52ee6a11880a96a70d5c1d64b3bae2247ca551c6f72bc92a863ad84eb0a7129e602f80630bd61f6c2b588a494ef1d543ec9736934b25ecc29457b8af2481c2bd497da57e02dc293497182ee6042480c83906e9233604e939e914b012c02785c891471dcc719477590a20dd23b9c84506e91ce60bb96db0f321e94b6046eb815e02d439595be8dbf1d2c19484230fae085c283895b12c6478443088e9218249ac93445d38e1a1bfcbfa437586ea174c6a281a70882507a1bac5d31a8a0dd470a8aa31542263a316c3f3013a4e741df45d3834e507c1ba8e152f0a52449cc8cf11872393c9f2862d0e7256bc98583eb0ba518b621782170e8a0ca447b88f511a62394934846f06e5158e192961c877f0fcc9d64375834e507c0d386eb16a618b41df8c39088a33c41ba8d4502ca0ca4c0a91c511f2396c42f856286eb0dd41dfc6df077e35122b1c1a716a6183c2b146df834e2d4c307816507d25c6c47c86e510be396c2b1c5f509ce158a316c4212566393c3168c3908521dd4678462d8dbe351421092b31c9e4d6c6f9827f0eba069c5a9860f250a18b46e2874309461dcc35687cd84225f523bac42116a6069c3078745276a3714a7a8df309461dcc16786ac8ee713a44b892ed0a0d1bae31d86391b8a4c846f943bf88820efc41346df884a) (ReplayFast.packedGroup 6 0x19e47208955179a0a54648840f073d0e861d18d86873f19ec10b8e59042a0b1c4228d86852b0e6c0f68f1e813319ec33f8215058e08dc4aa8f3307462d6c33d867f042a0b1c11b846312aa3ccc04c96e92d71026679887a30e12118c1ef92990cf619fc10a82c7046e3c6c01989551e660e7c1d0839b07460f8c17c8679062e1d8454f8a911c82322c5e287450faa103c13392f91c9a2344467872112ba231c478869f052a131c04c86c6953f19ec33f8215046e25547998a9f08e23c0a54fc3172dea085433d867f046e1e543d087a30cf219f43c680eb062a076c1ea807704be3d0c9f7849d29c218bc79f939d1cc1118e33d867f042a0b1c11b8955153e3ccc79b83cb03623cd42318f02953f0b1c10a867b153e085c54e942c9e630b1c10a867b1e622a7c10b8a9d285a255438487a307c2543c7a2836f1d9a06d4a94550f8f461c241f0867b042e255416582fb179a5ba4648839b1d2e52760db95289e6319ec33f8215058e08dc798867b0cfe0854163823712aa11bc79952cb8faa1d1421796969b0f395c67c8217188125566c382150cf219f44aa950f293a23cc2a692cb00ea1272aa6c6f924a5543e70a949d92aa26c410a949ea87b50f478754558a3a490a78ed3031e39513e26384c51f41512e33c867d2aa950f678186991e3150d626584cd1f19508e79295a51e714dd633d867f2a1d4d9625c8f8aa5971c0437c96bd0ee13626a16969c92ab361c37c89550e021dc412e82152bee361c37c89550e021dc412e82150f421e341da81570b392a7e50e8a9f042e27ea4aac6790cfe255412c943d04112d4e12e963c92ab361ca118b531b123c744aa8f789e3b19e4723867b1ca61acc1ba4d8996a609749b288491b1204acb1e4b53842a1e8437c878d16a60ebc479881306ae16725a9d43d1b0e3c74b588473042a19e49658aa91c8e50e4479815f0e121c0499b87950f421e8c3cd86f90cf61e3440988110cd6525c03780e501be4dd40d881b516a64d1a965c6f90f1a214ca1a8303102219a45de4f1d8cf23d4c78e92cb1c8d50f609588f2a8734f3478c543588e621243b18d890cde3c62a11c2150f461e341f194232c2550b60b7942ca847508c03080390f1a1be41f188130e121e8cbf783df01f650b60b9927491e723cc3298846a8471e341f182150f46513a946ce47251a325aa02c4731e194c6e29f95caa5cf19e433d84df2a9949ce07594969b7f085438487a30cfe19f44fc8bed13f6108c5fe927307c1361e33d867904c20854a4e86d8875713845a4437d90a22d6a10ac21506fa53841d54807a6360fd60c981811d4d0eae1d5837d07ea201c644c7010df21dc462fc9af2a51201e1d583f5100e0854095837d0ede3c64238845f1ed23e2422196ee9693097c43648078756085409586790cf651542038b49100e32241fa8c5f03a61aec9e64c89842a53841be48078df208543c6837d28aa20440958c890cf619e45a487950f4219f47208e4b1b0e4e442a285530cd25b1c40384b91b7e16fc04e8e7f094637aa6c3c85118bd322633c867b280a2f1262fc6790cf6512a403c6790cf6361c6bf44078cf219fc93843f5a92e076c0a780732a9d0eae07780710cf619e403786d928690a2e782828b1e110d16973840707ea317a10ad42d28462aec10a8807068a0df438086790df219fc3b8825d287e32241d58157193a50e4a1e55278c46387aa11c215100e0d141be94230e121e8c33c867b2a4e098436c93ad28a6018c27091f72a4a0f7c7768e15108a35343d0878d0b2e2d6c31181651c39549e38086f92a4e09743b85527a8a63de420189d52a4b1c243d191f707be5fba9d6c6790cf609849d6543981ce0ab41719439082d508ea169525042a201c1be942301ce0ab417196ef282a106aa92c215068a0df438087a30cf21be433f878d1ef20ff42018ae506ca50fc3b85439a82a5bbaa16c807135f09847274215900e19eca938215075226bc1ac942d2bf250e2a16c8072a4e08544d7835506b20cfc1a28e891d863de40cf8453285950e63d086790cf61e34a9286d8a85b0da47618f8906fe50b476f49af900e549c10a83a9068a26bca1c94531c9e5672af2c8451b21567e1f58401171956767448f2f1ef20a3c5ec83eb171950e64d79527042a1e8c3c683652a4e106a9d6c4db0db1322664992df1c2926be4039527042a0ea43d087090cf21be433d878d05860d5c4d78c88a73f1e843c6859ca36721146a64c8986fa1c2437c9527042a0b0c4038357275a0a2419f834506d23a247978f4325fe3b0ca2081dd1162223c45d8219273e0dfc8d98f89084a2bf464481931e314e7e1b495871dbd085640383450e121be40e882152602105c9cf94391ef1564e6219575908a3102a9dd30913c9549e6499754935f26bc36c552589c21672a56ce6d1e0a0a3478052c3908a2d6a8f7c84517ad201e8f788072a5148fe7728ee9051a39a2403d1ef100e4f9491f878d0f460d7c0f8958f15ca327420194ad1e1148fe403837d0f2a1e8c91f82ad275a0e3c21c92c2a6374c6c75452c38f460df491f880725865fac20c523fa47e106aa71c251250153567b384711e2d48fe3d1841f2fd65d528f7c37d0cf619fc8f793e529aa0944118830b247e106c0d69414a47f0df48f794d50cf619fc128823106164f9491f88070e121e8c3c6835f29c6)) (q (ReplayFast.packedGroup 6 0x8440228f2503ba0d1c10c88bd117622cc4759423074e0c041a188590d823e4a458c33f191e3c941a38eb703ba07c408e8ed301e20dbc09e8b6f118204821a1cb4909c21fbc7c64301847e2f8479281dd08de3d2423883011e1a22ec5b78c9104310c06458830111d62f847928053047e11c47868c511d32034473e83432a16007c67583a7067e0d1ca828eb699d70dbc648c36b1da6322e0da8f7a86870a24156944106863db2628c4711e1a22c45f08f2503ba1c243d1804918a20a24095944128ba0cfc1a18eb71eda27ec20c81b707c1314602484711e1a22c418088eb17c23c94029823f0e121e8c0db8f7b06d611341d38f6d067e0d1c75b89fb07c21052619c2ad062d0c061808be197c23d2406a80d908c23a6473e8f6d17c70accad04be1a53211947b64301874a3c94a2083011e92238e33c88e30fda3e4a5e6c08301592f1603e867b0cfa578428e852329323e2a5dcd3491f152dbe11f836f04312d467bd8ae58f2a1c0456ccf9110562a7e40e8098943b10ac5f143f18cf619fc16382cf046e3ce21c3c7010e120fc41c3935493cf034c06d8e9493cb20e441f8e24935b26b41ba88371c4526b641a883b1c49255641989ad1c91233e12a8e4e8d771acc358837488c71d8c1ba43d99d9a03e475742958e021c2410ac049009a0bda04cc09908c61aec4678099084236fc10a829508c6255438487a30cf21be433d83d911a22874035803d007600dc505841f07364c2415f954325e63da2467c4630852026210ac463013210a410a8099084236fa10ac2950132108410a87010e1219ec467921f05de279420348cf852a026421082150e021c2446789e715b20bba4f3c29513cb0c2c47948cf852a085446783f111e22a7a467c9550f461e341b1835f052a026421087010e120bbc17b804913f6233a14ac46301320a5435dc42313c90a560958099084225543d186790cfe5f8410686bb052a2d4446849e58132116423180990842255410a87010e1210a422f845d17fa3c1c7a288f105ee3ccc0d983711d9d1aee231809908521aea14ac7090f46026421083e108c6255450e829513ce2794a164a1d8cf22a3c46848cf9312106a231c215119e026421087010e12085450e88f108c62fb417b867919d625543d1878d02562dfc2038b6f1e3e07b422f8c511e0e0d8c57895a102aa2b9473b4b6f88b20262572c09d24824e4465a4a1d813210844aa82150e021c2437c846317da0bbc1f887711e3a4c1a231c2151436287404c84210e121e8ca53942d07c10266231821501325534671885119f1118e10a809908c633ea467c39f19f5118e10a8099073f211467c409995ca02641cf8bfd052e31021cfcae508c6233c479839f0616106a572c46301322b946498b6f11a231025b7c9550cf219ec71b83a31ed12b9646784630ede23ca478c67b0cfe094411948d196de01343808709087a4b1c5b748cf88c6255410a87010e12233c5dc88f115ca23425dcc4630d5e2a7a5b7c7a31b112d46bf58a0a95cb085456cc3f1153f1c0437c877111e527ee01c867f0cfa022c07d802a92cb0f2c20c48f18e021c2417783f11f11233e04c84632b251aee5b786791866255433f820d052a2f82231c6bb119e0e7c231840f025619e433d8f1d0746392c6a68bd71cae0dd438e930b0e760c0c47b89650ec91aee467839f08c60264207812b12aa08543808709074631046a68bd7261623dc46486bb07e21dbc46882ee8d7704ac5eb840f1a9a09ac5ad8ab30cf2392c4aa87a32fd60f8c38086f90f1a1dc471c82f925320c3435d96f706c63644238854b2872055403c48cf873e118c20789550e0219e437c8f59119e27ec7b4877125321aecaa188f093f7103c10a83f108962554380870913f61dbc1784a91852e37324fdc2df2939233e8e289551ed24c0c935446388c6233a468d49d05e1233e09586f90f1a20445eb88510c622ef2231c6790256255433f820d08c63c7c04c88cf11a23d6414a843d11e334f414b8e4a91a330cc0f68b6e919f4a0c64d48c7a6a25afa231c39b08c5119e0c98e7087e319ec33f825504650e7e1cf83f11ed5118e1d18c9a87e30fc476889551eaa06d42388f0887e30fc44aa8f55042a1e8c33c867b0cfe1e341b78f350466487c12a835f1c563de21f8c95507363d521cfc39f08c50fb61f6840907de353a1f6cb5d07e22bf21a2c3451a9e0fb464e446388c604acb0f8ae507f22b2a231c463193a0fec5ae446388060ff457243a19d963b7c34c8ed4873f085433d878d12aa1e8c1af921f01321c0438486790cfe0e7c030804913f60824178812b06164a84555439f92aa1e8c3c6836101321c241cf83df074220141f5959f2a4a2ff49fc88491a910e863d1870901320e7c1ef82150cf61e344aa835f243e1c042318bfd1a9e04ac203846705e206dc177439f873e0e84231d659025661321d0c9550f465fac1d0942d17f90e864aa87a32fd61e341b080fb24ea022c10a867b06be487c380870905e20bdc203812b087a353a1cfc9550f461e341b091f70806100456c8acb27f245d204cc67b042a19fc16382370132112c79b895507423d6204cc9550e121e8c33c867b1e62118c1ef83e30132085c7208b51073e04ac15696e91cb232443d8871906460e6c7758e77031e061c5dc439f88c63cc43d1870907be4a6404c82170cf6) (q (ReplayFast.packedGroup 6 0x25ee74c83611f221e843c6887d0b2e25ec2918f8b15b31374a01497b9f220d847c7809f1de617bc38387a10bfe369432c963b1e1923b62e185c91153137425c487d813e000475b83010385027e38387a106c217fc7c880011d6e1e5438080fb11c6027c73e91f7010a012c02788a502fa3b4c29c929d07e2368c525409f80023adc4718e9901a20d847c78f9111da03b40778f0d1e9219640cd8bc510fa21ec96a88a9013e07540a38f5a91db000475b88ed02b2137438386f906c2025c28d88e31d32034403e8f8f1f221c042ac851d0a72500c76980bb10f622a44bd81db1e1925ee32c819b02760752476c361097f1e843c6859686c30d847c880011d6e12fc476865f1e1923b60ac9642897f0d847c8865b1f190d867c886b51f1a22cc0008eb70f2a1e843d1878d06c217b41ea82c51cfa238c25f8e9891c701244fd48b38b4616944608f8a897f3e4433d867d116658ac6cb84bf0a463e2a459cf910a3a2f14a39864c86c31ad47c68f9100023adc01c87950f4219e433f88b30b46170c452962b0b7e053407c8531095649d474c804111c604ac31a96551cfa00bc06888ed259208240078f0d1e4a03bc8bf81491e923e4c12183612a3523b609596551cfa0344017804100023adc0a6803900de08e40ed8f0d0292546c1b08f9304c2484ca9448e38d6a1e843ca8f91116616fcb1585311d3222940008eb70072170c07c927500f614742d18f8d0c6e145429f8e7d01a2238c43f80ba91c719e433d893300b21b4c3f58f9291673e3430480011d6e23047c585a5163e22cc6f286370a2a23b45cf88e32af23d6c3f780b091c719e46ee87190f6219ec6ef87090df20b0c1f188e3101523b633c8ddd0e321ec433d8ddf0816238e4ca92f50d0e1acc05848b3963e04ac31a9655116639f2460c67b0cfa25ea459cb9f013a356a35ac0010b123ada1bfc0f707e2048a180c15501ca076a14ac1490b123e32092c25105ba4a02000c001052a3c32000c1251eb619ec33f80011e9204942378f5a8003000479c897916a10a56092813788e23d6a092c1251e9204dca0241d18496573a04fc0e901c639f474c837f00fa027a09bc6b50f2a1c040e841258d6a1e543808125026e3c340e8c1b1116504de35a8193032e39f41628f8e824b1ad40928889021a1e8c33c867f0f1a04dc73e8037010a50fc1718f251eda0d941a488e31e1a050408880f101e649d40258ed2826f03bc12e86b5024a4b543ca86f90f1a07444608e9900fa027c1448b53062a04dc786815b036258bc0ed82950132388463f92de826f074409292d511823a6403e809f051203bc12e84071e4a0c5416392e71f26091c09b8301111200c40a0811101e63b4c1b0886910fe0d32460c1370d6a049444481af1e1a050408880f303723b4a0e8c1d10d6904de35a813703a3035c0688f0d035e3a6209bc6b5024a4b543ca8701026e027c03e8e991f22208c04c881d037a3dea09bc33f03a23c949738f93048e0c04018828903da2d4c3b088c1026e057c7c694350fd61b1a460c33f24b11ad647686b51e1a049496a8ef3118239f40c38ad91e9203d444487010e0e04440298145027257d4a318f8d1da613fc14484dd2b72500c29c80cb1be523b609292d51de6230473e818715b223b47a44ad981b20dfca3148ed8d6a3c3419f88e382b6496235acef3118239f40c380f5024a222496a81412b16238c088828906fe3db419f8f4904ba03bc35a48c19de623b44604301808a0c049ba8f3891db03a40928889292e19bc3368f8d2c9e3e3a471c0f5024a22240c48111067e0d240e88f24918303a477980f5024a222478695570282044419f81d11e4a0d247b694051e92097415686b5862a0ebca0a841486ff19e433f8289051a5184792412591220dfc9ba838306d204921bfc37f1da6224435a8980916313043ca87a30f3619ec3c68f8d098a55a45dc437f91623d240a8837f2d7922c64588f7b11c6036c46048e39e7208f44588f7b1e72011401886790cf6238c43284c106c223aeae38f9291c70504460c1b51e1922c62108ae486ff1e5438088b106fe22ce56c8f7a91630da444881259da604e407981250d6b3e441f8c5a30cf619f42d385ab1f1a46bc7c543a7808a09044324301808a010c79c83831da50006000830106d20dbc1d38ed28603238c18043a7836a06cc7bd83f11d310c061cc82110f2a1e8c10f91f31f2619e433d867d19da339c34c86bb1f16134425d84b90a8a4c84058883f0131087e26f8b48800308fc02286790cfe0c0401c86b51166238c46084711e1a03ac0aa88b1043e0e9c76988eb11da223c45d8219000207749278f2504ae50fc73e80d11d3201244fd8de300f23bcc7c684d12c963e2a10fc301029a012c45988c111c600e411f80eb11620e9c90988eb1f2622ec10c821f03ba1a647928f8b04ae3712460c147027a3c3476987950e023e444118099103a322a459c6b5060200e411f80450e0e1c2433c867f06de0dac7698f7b009603e493a8ceb037e06ec04a8f0d1d323bcca1f81470d82566cac293c68d6b0e6410886790cf6238c4598ed328d20dbc4608f9319ce1ad467648c189822d22459c4c106c22d247c946c181a606fc74c4301860211c47864361898250d426394031f150c061cc834319d60c021a1c7a30f1a4a641b08c8e86033adc0a19583047e) (ReplayFast.packedGroup 6 0x3e40898e64817f136c05f80d101aa04dc5a48e74817f19e433e84db093a13fc2ec887510fe582c09b8b491cea02fc16382cb26aa39ca2ecc6790cfa136c24e84ff008251b4449888b0cfa19e426d849d0f2a1c0438387a1289604dc43985ff0caa14fc2ec8e690dae399c0da882b1cf62a7c74346d7a8ea03dc732955d110917663ca8701035a3a1c41185d88cab222c33c84db0cf61b5c9be823904b639dc73880332c52195473288858b1a3a02439c6790cf61b062a686d28cab1314b2644998cf219f426b8137093a39b427f946c87070e0c9ba43f18f2a1c044198654852b1e8433c867d0f1a495424e405b8002016c14a81371dc239b4403818f0b223c4a14ac05b0d6a0004a2584d701da0a543379322852b19ec36092430f42010405b803d0f1a166c14a806104724d0407880f909323bdc7348ef507e23b1224cc499031e399c73f8e810b5213143308b40893301047cb8e831f3a3b641f8c02f01a2131409f93672ab90a563d0878d0b3619e433e849d01da126433d86c1248600f496483f100f255a44398885052a3e8a442c04d0322063c73c8e671cfe3a0473983570b5239dcac8836f141d21ce3d087070c0a010477b8e691dea3be476284c5005e03440d2813f0b523bb4525835706b6183c7758ee5048a546a24cc03d0f4219e433e807500e6017c036815d09321272360c7070e0202dc3608538905f183c4bd46c18e121c1c04a803d0f2a1e843d1879b0cf619fc3c6804f24b64d0409791fb0b1a4d1a35ac13700011266c1383f18f421e3424c859b02aa005c08e437f86fe355c30a8d5086ff184c30e8dac826f19e433e84d72825016e000805b06fe04dc1f8465590460262326c8332581176e7d18f970b563b6225fc43301310fc605b80010f2a1c0438387a10cf21be433d867d0f1a0fc42ff9265093a166c33781ad036220ac04c84bf0bb2147429f853924b6168c36985db0cae20744d693cb10223e2435d8e2c8bb73af47418ed9130201f40688895110202ea2ecc0990f2a1e8433d92430b92368c2a0c8731b5d12fe7608fa303423a1a1f8d44b00010e1ea8a83870b4a169c76a43879f2a16ac76b437f80b60004754809f8cf219f426b944b093a3c4c289809e81473aa4789809f834239b202dc001013e16442c680410cf219ec33e84d7093a13fc289837f24863e7c7d18e871e2e3e64017807d01a206940aa84c51eee48b4ae0835b1ece3cb40a5824510d2016c43a89390532028c7a8828916a2194c2a685db118e467a1bfc0b70b1a1e5438087070f4219ec1bf8f16813f00042c8858d016e1e5438087070f4219ec04f8f13052a0dfe29c81ad0b86496a14ac6790cfa135c24e858d1f3a19ec921962b1f2e148c2d28b510f2a1c0437c878d1c4215344118da11b3a20bc04c409f8002027c09bc0852bb5027e30480010b1a19e433e84d7093a027c29e854d0ce258ac38387a10c1217fc3ca87010df21e34710882301324b0430a8137105e36a209bc7950e02208c04c864b105e375204fc58d0cf604dc921809f0a462d44787413789ae19e433e849d0b1a010405b803d0f2a1c0438387a10e121be433d85390a82013c92d85a30b8605340f88079047206b47888e6d0caa00bc06881a51e1257041ad8f070296546c2668f1924260e1c78282bf295a0bc478182cb16cd027e38387a10c1217fcb15809f0f2a1c0433d867f1b5e36c404c882b2c5e111c0d88c0b046e32e410b8f02813f19545a88f108003027c1bf80010cde3c32000c7950e020dfc04f8823013204dc77982951f1e2f8438387a10bfe3e440008e990bba23047c585390a462c443238b0e826f0a543d0870702c618140008e9906fe3e3c04f86530f2a1c0437c867b0cfa1e347c885ef026e3c3426e8823102202641f8851d0a464d921f8c0d30e021c1ca28888511fe19342d18833118214e4960413786fe19bc04f40018f2a1c044118f91013220747bd8001037e3b4a000c09f06fe19bc786804900023adc4fd8ef31f220a547c7818501c61374329803907e2547c06d8f49128604da1bfc4bf052b027c14a866d1e190a5604f80011d6e19e433d867d0b123e3414a84c1099a13147c98f8b09721514369429580023adc1bf8ef30b123e344718e99052a027c32982c51f2239f44598bc510fe24cc2ea437f852a027c32980011d6e1e543808f910d6a3e341bf81f11166208c04c881d1ef61b042ec8933115a07540c184711eda0d5c7ad45d9813e194c33c867b00b217543f787eb098223ac7ad437f9f221ad414a8ed306fe226449c8f911da60fc47c6809f0ca619e433d88b10bb21fbc3f58f5b2fee3e4a14ac001052a3ada645c7950f42012c02785c498a303dc0914be180023adc0ce819b1eda39f417195c11e9211b47ad4bb982b257ea5a9c6790cf655ea585c0f924e92bfe9e78b0b15fd2c0e33c867b16052d460aa9642966305549204b0b8c1e184c6bc4affa79e2cf43058b0a90fb1454b2a46179662185c57f46838c32186c6b643618df21a0a04fc7070f423e441b08f8f0bfe027c77985ef10fa39f40c78657165121f67c883611f1e027c77985ef0e0e1e842ff80011d6e00e43ca867b0cfe19f443e804901065684015812b01f23b4c1f8897b0b921344abb497b9ba22c7430d8dd890fb0d84380870712f614e4268887d0f421e34572d4030b2d)))) (q (q (ReplayFast.packedGroup 6 0x21c626688711d4522ee017867910d2488c43a8289051a582c91b8e90910b092c12182491e5e55e47b448718cf219f400084d7093a13fc33d888324861474a36421980b6036c17c85d9051e052433c867d0002135c24e84ff0d6a558cab886c1005e08647a18e93099a5d0210cc05b0d6a19e433e800109ae127414785d90d8200bcab882f92ac6036c1b4814909fe21c475184cd074e488c42c92d505f622ec0508007043121c6017867b2c160b2c43a887110d221ec441945528d51b06384870105f20bc433c867b1d123a0c7318e730cc60b2c5678ad1159a1ac42a68ad28bb3016c147800109ae19e433e849d0d6a1c04384867b1692227c467888505e217647398e631d0639d416586630d822b322ecc00109ae2d2402d81490cf219f424e84ff0bb23d3474a866302da582a442c8cf0f2a1e8c9d68393037e0e3a2ecc05b000217649d6846d1e65176638487010002135c5a482f10bb20b2ca7345d98002016c9d6846d1d2d0a3e147800109ae2d247a5847300b50a3e3d0878d0002135c2cd86790cfa127427f86b51d02016c06b85d925aa24cc0178fa1110a220ca268f3d051e0e9a2ecc0a12c1601fc74e88e31ded0a3e74087090df219ec75d85d906ae55e41618f711e520a3c56148858d6a3a0449988831f423e54023805b01ae00bc33c867d0002135c24e84ff0f421e342cd803d009a25fc74e80e311c6049477b8f4b00fe092c050888510ea07c44aa982692ff035c017867b0cfe582c43a887110f6255411882c70699255611c82530bb2573a499c6790cfa000426b849d09fe19ec92180bd0a3a51b474e493196062c22475c8eb1df205fc75e48eb830a065c75348c78b521752459c67b1dee3b947628033048e010ca8d85a30b52496c77a487790ee06140c18f729163012c58548779df20674776446380b6034c33d80012ad2496c44188772ade04dc26d84631d123a047418e671cfe39c433185a9048e546a231c001026e136c02d80d30cf219f426b849d09fe01f4b05887510e221a443d8463058e02e2457c67b0002135cab4925b110655bc33c867d093a13fc3d0878d0b3604dc02d803d0cfe55e426d88730092038c015923900f608e412e8885113f036c06b8e74910b21dc457886525aa028474086631d05220ea278f95099a3e6a43bc14902763b5a439c4db2ade3a8c74e8e9f1d22398c7468e9b099a0524331824701ae16a4a8d461f808e011479d45d9829217160a38f5e89b700cc0178e7088c708e494092fe86373e847a38f9a814f3b7c2638ed4813f19ec64285c50d761afc646408180be076a02dc05b00021e8433c867d0f1a0204747804909ae512c09b80e3093a3c4c73684ff06363c6404f80a70512118c788859b0cc2238cabc8ee11e0e063c03f85d92c89118e0538f19007a1c0438486f90b1a54e478383430fda3c143b88462814f3c6438086790df219fc104840704b23c143b88f07014b1d8c26d409f86363c6426b80e3026e1e8c3c68f010c3e1634754809f014a52b4a138f072a5a0d8c3f68ae0814b163475486790cfa127427f8e6d007a21cc4468877116e029c05280d9000e3c14a2e94271e0d21ce75480490e121be433d94752c523b1c783940302a654e4917943d1585187e18d8f190cf219f426b849d026e39b4a258f130f421e34788859b0cc21fac47180b11dc215340c78a708bb35234498431b826e39b433c867d09ae127427f944b1e261e843c68b491e0a036418d85d91e22166c33088e31dc2063ca318879128e187c36bc5ef1e2d195613092388bb304dc26b8b49063639b478280d90cf219f424e84ff0b1a26bc7548f07013e050c05388751116045c19f955f2a590c6e33c867f05120c6ca5644db8fda0dd2040d641010102f629892428103000405e867d0cf21e843c6944b0b36136c04045c58cf625fc64240bf96a602c205ec0010f2a1c043d086790cfa135c24e89b1017e14f42a68625017902fe00087a10f1a512c5a8859a817b58ac41180990cf219ec4aa883325823e7c7d487eb0d763952040c49d10e62d4202dc00100b6020405f80bc818320e44e740bf800202fc3d0944b0f1a166c076866f01811266218809881831e843c693230b3502fe0008137016e00f405f804b01f206b49a040bf8002163433d851d24861e843ca85c50e021be43c6838716a23884411809910662c9205ec67b0a3a490c78785231e2d020602d8081000219e433e84d7026e127427f80bd28da39fa05ec6790cfa135c24e867b248614fc27f813728da1b4c5388e888103016c0008499017e19e433e84d7093a13fca368137008202dc74484c7018239d406a824b010206b409b8e67017a3994089c13930f102f609b8e67093e1c04383858d1d0255a42d48539161d020606a84d7026e00f473480811cce514443f888b11261b5a040ce690102092c06a84c701da010405b804b2592053c9a080f101f23994ac681431cee48bc12c8e731ce20b2c0ee80bd2972230c44140c1826e135c05b803d022639a404080c100a602ec43f888b11261b5c733804b268225dc07c8e7702863992060c13728963a0c06082c729c639cc1678e7b036a39a40408e671d0e17bc2d5889e822704dc24f87950e021c1c3d081ad1cce172429c8e870b562c3a060c137016e00f47348081018221fc44588930dae399c025934101e2) (ReplayFast.packedGroup 6 0xa3c02d814102da000400c84d90b0e163414a8b49042613fc01e82e32c16028403d8003000a5634231951d014e012ca01927502023bd2053c67b014e02f4746446380023a8433d80bd1f310e9e0b68001003213642c3858d052a1ad45a4821309fe016c01e8e8905c6582c77f8ea30092475c7d4951d1dbd044e023805b028200c400080190b0e163414a86b501de084c27f84d9007a131c147811310ca56344448005022e028419f8e67191e012c73889432c5239da147c00100321ad407784d9007a09341238241051e39dcaef8e72851f000400c84d90b0e163414a8b49042613fc02d960b29620a2420392ff024a3a420b6c001003213642c3858d052a1ad45a4821309fe016c75e8e831f4e118c0a080d71f2e011c263816d2c160284a588e9f000a0a24092958d080e4bfa0b6c0010032161c2c686b500b63a0c06b8ebd02820864109816c84331ad400080190b0e163414a84ff00b6086418d8e8301ae118c7cb83a7051e3be2231c0010032161c35a8e830b1a0a5410984ff0cf6490c05e851d28da3a7a1d3c05b000200642c386b506363a0c06b84d90b1a0a545a48fa704320504018821309fe131c2318e9f2c1621d496a888b2b9e0e9ca3a824d1e7e3b641c18f6088c7000400c858709b21ad45a4831b1f4e3a0c10c805b007a012409291d71e7e52cc76c431b8cca016a171c0d7051f52aca0d81308433000400c85870b1a016c3328ebc8427000400c85870b1a016caa3821305c6086475e819d1d65086600080190b0e016c0cb81951ee5084e00080190b0e1634475805a80330004a2580188417559c94c84671d55082690380a082630604af640198032016c0e980190f421e342cd805b026200bc06b819b030206647ce8ef91ee6052447195c11d3e3d8402082091f4e13343f8824d1269082602d801903361e843c6800109ae166c0c08ef903323dccae081cd16925502098c0190f421e3400084d70b3619e433e849d0d6a016c7408e83029206140ce8e691cf2238cae08e631cee01040698131169211b473a41319cee3a0433c867b1d1213343f8824d016224d42a68a950d762a2200cc00109ae1ad4098801910da000426b805b169239d4130846d1ced006602d86b50002135c0988b49113e233c00c828f0cf219ec01786d30d5e016c0a4800109ae19e433e849d0df219ec3c6854d0a7e2044921861f0cce2ba459a8b13167a2cdc3ea87430e321ec43438953122a1a7484d869b04261314a8d413180320a3c33c867d0002135c24e86b500b619ec33f820900de03bc071820b046604c436042098032016c14781490cf219f400084d7093a13fc3d0878d0b361ad433d867f0432227c1048233047226b4231831b2ad2496c441956f1362238c45d431b80b61ad433c867d0002135c24e828f0f1a006410489ad0cf6487c26d867f046608e411b8219113e052427f87a10b3600f4458807b018e0284499885884130864147800109ae19e433e849d0d6a016c4d68131aac6016c35a889f051e052433c867d0002135c24e84ff0f421e342cd803d0cf619fc01781312ad2496c441861f10ca488c96a82890142582c03d807f041249d408c80fb041a48fa104c6790cfe0184024820910e5086600c828f0d6a19e433d88f10a9e012c0278c8b138626fc4dc83a1063616a435b82191cfd153e00c88f1051e000426b86790cfa127435a805b007a22144d68219803223c402d828f029219e433e800109ae127427f87a10f1a166c35a867b005e035c098956924b6220c30f886524464b5414480a12c16101c03f887311c63be477f8663116504c602d80d7005e0524000803d116201ec05092d5115607543318fa71e7e13341d34019851e1e843c6800109ae166c33c867d093a1ad402d803d0f2a1e8c33d867f0bb2086400c820b135a035c098846312f2094491c8079029a0e42231cf5312fe3d32105c6790cf603bc2a8854f1ea63d34331953c8263000401e84d70cf219f424e85d90416006402d828f02921ad433d89ad005e118c05e89330262216643892e488c7016c35a86790cfa000426b849d051e176401e8019135a00bc10581491106187c42c886910ea04c200cc5d90f421e342cd804b00325644457957908c504c62ec836900b60a3c0a486790cfa000426b849d09fe1ad401e867b135a219c050925b00f655a4098927484171e843c6859b0cf219fc11c92ff2ac655e410593e5009603bcc134867805e0284b0580071d463a4c4338e9a910b1e8433c867f110921662ec836900b60a3c0a486790cfa000426b849d09fe1e843c6859b0d6a00f433f804901c626b406b8859110b08e497f9827041508662ec836900b60a3c0a486790cfa000426b849d09fe1e843c6859b0d6a00f433d80db110a086405e8883137a187c4d6885991c600bc434885910ea028403d800500fe22c4a5a8ec4937b176433d8001043202f444187a10f1a135c2cd88e3110a016c06d828f029219e433e849d09fe1ad44d689b1008e26f44e089cd0d663e6a4d8c02f0cf2488c4348289051a21d491b95ed1dc908663d0878d0002135c2cd85d9110a016c06d828f029219e433e849d09fe1ad410c8933135a21c445d49ad9d123a0c4bfc66314e2153458249558cf219ec29f853d2a7924ce33c867d09ae127433d8047008226f44e08e9b1d461ac4921853f138d)) (q (ReplayFast.packedGroup 6 0x2a144a193e51d2e0dbc672405589ba029c00080d30032014c74d84790006087c751867f0cf250fc7488685006e015c06787950cf6012c0a9894300f23a5c1288e930d3236ec02a890d091a13fc2ad8c63122e3a8404c864b095101560ee805700aa230c45c894d043a56941ce86c2814f006402987010e0e14e2050c04d11e2250c9f240538002000c10f80d300323a8c33f8679287e3a4434280cf009e230426880ad1d42014c32f80a080a7033c06980030032000410f8ea30cfe19e4a1f8e910d0a230426880ad014e145475085a300a6015c02a84890f421e34a018e9d0cba16742ea814d01f2047449b9655067e22e414481f4814f3a84027800109121e843c68e9f0cb22b94050c037039a1e543d086791d1a170c4a193e51d2e23c4749836f19b6070c29e9470813f14c4056401980321e341628001091201248fb803f8f42167a00cc049006e020c93a8003024a087c33f8679287e014406787950f46006401f80cd058e0b7c4c480a1015a027c053962f1e5a2a7c791409f81e2000438387a10cf63b147648ecb1daa0e84ac481dd08f252e44358605013e22f2056c67b0cfa5262053c00101421a1404180cf007e03340018049006e49d409287950f421e8c33c867b0f1a22c409783d52c5e230404c80ad014e3b0475680bd1d71029e0418795019e0334b1780990f461e343d083d500021a14024803724ea03c409286790cf6029c1a48bcd1eee3cd47b780bd9b321a6470540ad815a5602053c05300aa19e40888887111a226c45b95a503e63b9c7a080071b3205a2050c0030106033c01f80cd05be087c3ca8f892c5e2a7c7d4403f8032012401b808324ea03c4001821f0cfe19e4a1f87950e021474298803f01423b7c0df882b153e3e22050c67f000619e4a1f80190a3a14c4050812500021e5438087090f4619ec7738ee51d8a3bd425381dd037e1a6448b882b07c23bc443588c3013210cca5c40a18cfe000c33c943f043e020c024803724ea03c400c851d0a6200fc3d1878d0f2a1e841ea8125014e06fc05040a7800219e433d8ec9074256243428c791c150286065867f000619e4a1f821f0106012401b927501e2006428e8531007e1e8c3c687950f420f540e687010e1220ac0e283e1013204b4050881d1ef902860248037010649d40788003024a19fc33c943f00a2028440e8f368143000423c867b0d32129c4358913013e3c8c219843117cd027e00080350cf219ec0ee868510aa059c705403f8f461e343ca87a107aa000c0928051000200d438486790cf63d047968efd1dba3e647d481dd08f21a1434c84a71c16244c0df885507c2059c69b40198006020c024803724ea02b433f8679287e03c4ac4803f024a014c02b80cf0002027c066851d0a6202847a08f3b08f216ac00c812281431e843d1811f021603c40018053019e0284ab98121070e0dbcb01825d1ece16ac7ae40a18006015c02a88971122225445c889d121202840c280a71f323c9c7b785ef03ba03fc1f383e503dd029e08f800108f2129425385ab070e0eac7d440a180023bf41c08ef4813f000c0418049006e49d43d087a3023e042c16f809f01e2000c092804900a6033cab981210b462304050837106de3df47ac955d04ba055c6f18f7e814303c479b8f3b06da55747998f3d04ba580a04fc00305be0b1c04180ad0092049433f8679287e015444b88c3013e028479b84511e69028633f8679287e00dc02a80cf06e20dbc7918f5903ba09749738157043601e47c484d10d323df204fc8c3013e114479196071e6d027e79a96071e4100fe001812500a601540678f2b1e7e077401f80cd058e0b7c7c0837100b75ccc090403f823e014c02b80010a3a14c42ed8f97024611e400cc89512121292001c0db13ce227c04180032b123d32001c0db113e279c02480190c12033c001811f006e020c93a81cd0002122438387a10f1a167c8fb81191dd21814aee8f510cb217bc594853d038a0334aa895288033065c0c28eaf23ee3ba2001c049006e020c93a800109121e843c683d9021a167c28a95dc8003016c00180010032161c01f84731e9900fe18d805b007e05040188003000200642c3858d052a13fc09b889f2a8e028405380bd115622b404f8e7503a239fa05ec05b000200642c68587026e551c001889f007e05040ea40a78142000400c85870b1a0a5433d92430a7e14f405f40a180b6000c0e6952900b6000c4d7957e813f4b544448208807f016c001800100321634a984003800200642c684d9007a03bc5a480031d86027c75c803f049a090475895df1d59027e35a8001003216340018e650b0e0a5410984ff0cf6490c05e851d28da3a2a01fc05b0006000400c858d007e3ac40a386b51cca035c01784d90b0e0a545a48ec3042613fcae7887508ae582c0988eb51d1606f4753403f80b61ad400080190b1a000c73280d7005e13642c3829516923b0c077821309fe00f4a1389431d16012c01f804f2c163a9475c88750276521a001c2190002006426c85870b1a0a5435a8b4900b61e8c33d878d0006035c0698e891cc602f409294271cfe39cc1a183631cee1a64738834718f6153404f40038426000400c8003043205b42c3858d052a13fc43c894707e21882001c219000200642c3858d052a1ad4109867b074e044c0018e7f12aa490a001c3a70226) (q (ReplayFast.packedGroup 6 0xe8455b8015143604c450583b3073a02f200ad49107022a3c0f68a6b07422adca708a7f0c16139ca9d93091562019c01b806900d6005449f894512564abc109856b14be17ac2e685ad093e1a8c4e986d9283a027481242138ffa02640338039007a01ac2ce85eb19e21f8c4e98a250f4e5d4c5bb826b02ca0c841e1401580d2019c032806b002a52442fa8163282a084c51243a1a92235121c1d49115620e0454787ad2a764f544ca92f528021abca0e948114360c8c1ce8992870300ec01e87bd06931c9434a431b8c52174c91441eda9220c6c55b856d2a7600e401e83490c46167c3e08a0b03da274c01b803b0c3a02747f8431b8ada00e401e87b906350d26a4892f6868b19d496e42e380ce00e401e806b0f120b8a18dc62b0b3d0bb68368fe7030e432a171c7970fb617ac2ce42dfad4e1e64411416982d2616a14fc29f140a0e6c50a429f87460e944fe42958f4a167a149c3eb30810a3e3c487970b3d087629085f2843741bcb9f90cc842705944e942099f7a41a40c0905a83df051c84441d58fb651620e8ca1f02da288a0b3ca1302da285a098cab114365a9c14b832d144902f601b803b02da2a3c4e981ed013a3fba00ac00f002e04c403c81d5019602f400a8cdf240605f422180cb026607240e6920302c63e1466f8445013247ac9af904d038218245198561156e282c4e983ed119a54ea00ac0150426059c696920b26be12ec2b0876f2901059e00a821305f2111452f80cb088629ac31c8a7f0a7a15140f78a3315522a3c10d8715041212ec54e96470e7659bc3b28ab1042225ca05ec13100f2075405e81d1043a191c0b3421d9072295a10dc6dd290107be221803b007a1ef40f78695045a1bfcb37421381961d7c22182f305da1c3411689a483e719d44b388c5052507460658443002a34b425d9481045a0744b3740bd83aa032c221813100f2003c00b81332406072410e80bd03b50756098807900720a540ea813303e6607410941f3826201e400a844303aa04cc10d9257097219ec14741d5852a04c403c844503aa07cc14f82df146a190451d42df8c86192c526429f807200f414f86230ada167c3dc8a3f105a290a14fc039007a192c311856d0b3e1ee452b882d14b50a560988079007200dc00a803b007a111452282952cc212dc0ea8a5f153a29ac31f84a30ada29fc85b86cb0c461bf438681770b3e1f043de87b926021b64547841d068a50748d44295826201e42228a450132110c00a81330fc63e142b5821b14fe172431d84b914d60a3ea4081c12ba5084e1098a630c8628e210eccdf02f9086e3f18391071a1e94116821989721722109c63d0c9228ea104caa90d622a720f9ca490c9628e20eac1d50c8e191452241d583aa297a0f7c015007600f44d285450dfa1b6c34941d58c9228d20e8c2ed04ea1dbc18f41c18fc61f0419592ba82db1edcbb241698f820cacbdc41679072299a098c4450092013c0988167148e4824221813682cf013c2228131009a110c46a8a610c7e19145408a6d216e04de02680490e1a1c0c17b4131888a04dc0b381310c9620e452c4167809e013402587e30b921e942218396826f013c02680490ebe591c22182f68263290441c8a468227133cc1f4111819a008c010808d011e1a94b9784b881ff05bc19d969c81eb038c26885312b4e12e2078c7fd10061062067c5810b1e1e9a05ed1eb026659cc0659246814f0a7c9d140a190662bf204fc84515f5015e4288af880ab318c57b401980320002029c83310723262028c2ad083d00fe36b8b2a803312243c6803e801b0004244939e8007015c00080d701a6000c00c8e63043e04947448e73013e39fc23c8699001a399c0288e6901ee014c25494a92ae5014e04f8e7f0b563a1a028c001013e39fc23c88e31cca3a1c2d5947d1301003606b80190006087c74480d31cc60494739809f1cfe1a64028804923ae0032028c0010cf219ec01d80511505003600c80d70006034c73181251ce6087c744809f1cfe1a6438487a30cf639a40068e7907be21ac1dd80a080a31a14738400d801a00e4458801901ae000c0698e63024a39cc10f8e89013e39fc34c8001253239c434281bf0f2a1c0438487a30cf219ec73d83e110d6031c41584bf185d003606b80191cd2000c0698e63024a39cc10f8e89013e39fc34c804900021e5438087090f4619e433d8053253239c4342800d150606fc93a8e7b07c221ac096882b09323392006c01901ae000c0698e63024a39cc73881dd0002087c7448e6501ea05fc04f8e7f0d3211e40288057006a01ec00688571232228425384a902d2191474340539cd239940bf81251ce6087c74487090f4639e41ef805300aa02860df8e7a80ab19ec1dd886b0d3203240568e7e80a70494739821f1d12012433d81bf1cf60eec4da886b24ea1a6409788c11cfd006633f80030cf250fc06980010cf6087c00c8ea31d221a140298e9b014e015474e80bd009a23c44bc8369019e0e0c74b80a10fe236f425181331bd1033e74e8e9b039a0004746890b1d1647dc0e040bd81a6006402a8e9d00a63a6c0008003043e3a8c33f8679287e3a44342867b1d261a6471e821f0fd63a8a050ce9d1d4619e433d8e970fe238f202ac0d30032014c74d80010006087c751867f0cf250fc7488685006e033c33d84dd00aa3a340508e930d32) (ReplayFast.packedGroup 6 0x54d239cc01127491c6600891fa8e270044a2346dd80224d1236bc01126851b0e00893408d8300444bb46bb80224ada279c01109e51ade00892768adf00442b746b5802249d2356c011245d00ae008802a80f3004403c46638e92198a352c09309f91a763d892ce8d271ffcbe0468bab32204a343c01109ba4ac2341c1652431153e39f854e8d03191435644c980661322339c6531b29198e3e789748cbb1f2cc3846598ff2552a314c60f0d05188638188e68c231d2447d460b82e64da2032c4d300c9181622087388be7188ca14434d81a20d322ecc7c1276d17563e093a88ba71f04a6c435f8f820d7a1b2c7c106c916b63e0868a8b531fecb7c454f8e2e53b2290c7d52ced140e3fa973a89b71fdcc1b44bf8f5e4ffa24dd7252e39126601a9386891b108cc0a441d8e2a140a1c1c01109c2097c9684009827203cc2d580092ac10d3e22f845922310d2e201838283f71cc43de849b23ca07a40fd834f0696004424d85710ade49dc054851a87e320fc53a43ed906a02c21d9d361267a418a1b1c7c106c50e3e195838e873b1b3498a4393802235021c7c7e325f900de01b8b591c36184c6c74037806e18743088b2e87070ff42008abc817729a44e78615155d00264408909017600242524335a67653fa17ec26705fa25bc6da96f685c71f843f187970f12496c25e84d30b2d0b7e401832d29f90b36038806f0db508c6065875f087a4e020d3c4e50e7a14920b6c2cd059645b20b4d045207e0b24825416780221e7c95b92a48263008c013817c80d7038ca3d4069a6be05f2033d815256a5b42032c5b72a26009c25d4037961218546b54011806e2124422837500ce599c03380650021019e1f68d45006d00ee3cc8c62806f00dc1f68ab700762a94b338011006e0fb455b803b154a01963a782de807b099c1f996f710c6430201dc03700790046008803700762a9401ec84f155900ee008801590921dca008c011140a00dc00888451411004601b83ed0022324a009c5650bed004601d803d002204c40348067076e01944229399152e004c00a823113e21d3c54591492ee62852008c06900ce0edc03288450d5e00440358a8a802300544f880670022004c01d803d00d21c941c1869504622a5c3c4879112ae05a450a406b80d201ac340841c80cb01a403383b7006e00540088013007600f44fa8065151a1c941c186930d2a08c454c86af0f121e444ab816702d30e4c1c794df2989019601b8aad076600544fa806900ce0edc0328a230ff656bc13888f710a229ec2a68545145e290c38d976080cb00dc00a89f5002601a44c8822f142e45249cc8a9880730c94ad788db309100de01c801500ca01a401b9279063900de01c81a7002a00ec01b816d18720cd48a7816905c50cde4299376866b05b41f842e39402214c501416d891a05b4034806b083a114201bc039006e00ec15d81a713b621444f04039891a4e6401c816d00d201ac36c40bd88460cda01cc48d00720054209916508a2069c032806b017a1d6c2af41d1832605fc7e740bd80721234bb982de807302f4407848d03a21f7401c8415104600540328037007601a4382874f0739084e408873508290746246816d002a004c034806b045e07443ec970118c61b720e8c03900d20f8c24681a702da201403586d904261c9c3a7877105f20cd417181d1144227fc506886b0d66255a171c2e31422214450a4335834e00544f6885113e10b8e14f8a9710a229ca14fc2710669084e05e880f002a0194034831d007212340d3803700760b8c20a82bf0e0a208a05ec1a7017900e60348067076e123400a801300721f74a06833308761d54a754039834e019c03281db002a10448b28069076e05b44028037007600f403584990db20a7c2538039220e43e47f0911d051a1a14109403980d2019c1db8015082245940d3806503b601ac0b684990db20a7c2538473007200dc01d803d20f23fdc8bb914d03261a144dd44a7a24e11cc8be4499a732123205ec7b9017912361f681a714fe21445584463842e141a0d3d4e1034e0fc60b68a8b02da213c54341a782da0054033806500d201ac0d389f10ce6538436e83f1262227a21f8c01529c227bc35f83ed13f24bec4f580370c26494c3188735205202744eb41a7a9c20fc433a8653034e1c4c39f83ed15624bec53387f913964c4492995bd14561cd41f184e72d5e27821f8c01500ca01a41f894e106390fc61f882ff05f6538423144678ff25a6a231c1cf13bd1146393874f0ee10fc631883f0883b4e6436c43f182da53841f6806900d61b744278aa9138a0fc4359939915250fc601c80372006420c0d0918c83e71c740f943ed98fe0f6641c883d107e0dd4a7080b0876719d433b8a8d07062a621d3c43304e25dea1d0c5fd02f90e7618e82be87071c9401d803d30ad0c6e19183448427278c0b689dc82631c9434940158262084c00a831b29c20e0641e8374863731fc00a4213802a04c40f6c83f016104c641c8014817b019c01c803d00d602f200ad491156200544278aa8802b52443a98381151e00543e087b914162adc1c18131146607b43088a6a8263026418d854d14d6183453f4015a92200545198131042618bc72d421380ce00e401e806b0b32167c2a694c88263019c01c803d00d6538431a80bd8b3253242cf4015a92254ec558806700d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ef2397c1a30e5e3fa2525cfe30e5e41a251fc4410391134e3b084d2921f28fc8398fed030e4342269ca6f121d0ad626984bc85430a8415a4a4982b24db2523d417290617aa522c39b1979290e098849c94830214ae14a3f9316428451dc19703363f1251cc1a11fbd28d60d08fec88af115c22a846d2265115e8c28457222928ce33a86771c81284e1818a128f7b1ef4a5b42b7856e5822517c6fd2e69233e467802a8d731ae4b6e8e3e9157303c60c8c3711563082515c86b1a3a34444558d26941313848ff4a03808e28221bdc58f0b020dea500c36d06e2459a14ac7910529223e08586b490eb19f498648698fba4ed406e8083140116ae36d86d304b65da203ecfdf221a429488b91130b5640cc017813d099601f2248c0330d0a132c248407d90d201f443a95cc8b57010c2d54887809a094403c45ab808240aa0f7c14503dd07760ee8b6e822f095c12e835c81e7050408b8887111e03cc06b8a0281e73f1c8008ffd0b5603ca510ca21206603447ef4a2588920722511c25704ba0d8a510c0d701a63eb250fc853109229f250dc8530161285e3b08756942b0c0c17f8b6494270bfc5b54a118dee540a507c7c11232489436d4a0d88d24cfa505c7592e6d133e02784cf00f11ac635f86b117912826020902c940b035406c8faa9407050491e8116940358bc06649d98606251a423c30305fe276241dc10102690fb63b0884710760fb24ffc6410c722cca3cec981285651d22dbc4d30b6e054c2f544c98f3a1e4c0a7815d0b850e2e1c585d68497052c2644249851a43f2121c24922f2090c8aa4249848a09248a8423d93fe2804125823d22d128064ff915d048245f24ffc23f049a09248b0483b8ca620ec42349fd85ba094411749fba79200aa4fccb931b0632c4b968c02930b08240cc898493eb50ec56d83e71579277e0c4818d1f6908269898208800b0b2c00240098a4600223c3cdb11a16302c05e8cb883db2b3436f8ae880af130c29189de80775f1c02b803b065653845758ac526164abc19594e115d618c401d87fb0f4a0c843c895bd27224d4c1a99833168638c42bc867516420dd459687d70aca1eb43c3405780ae1dd459c40578f320cac01d81ed18c6015a0f6c03b0656206c4fa829703d927d641f8ae893e318f458e405795e20a5c5ad403b865a00ec02ac05715e500ee196805515fa00ec050caf7109e2be202ac32d00aa2bec41e94e115ed01561968055014127be249802a80ab0cb43cc884900a927b61a8922a93d715949b987a893d31f0433d87e129ad279e338839382b603b41c941678f46059a4f1c70d0e0a61ca4f0c049113d277e0688008828b05140a4814b20cd277628980e909ae0554aed96552afa01e401182012aa503ce079957293b7548c2f2876493af0c6c4a349d38f824ec24e6d131212e05fc876433d80420cf24e5c0272aa508760b2821c938f06140bf909e931f206c4dd898e938b01d408e88d6931f263c5d449c1963e191c59449bd982a191c60d49bb937618f43208b9c93772ec431c8ba69373009408e49b1864a26c24dac9b5204e3f0c0c58fd8936b26d487981a120c126d60c3818f213d0cf600f833c93630c8c65049af809a095403c49ad8aca34fa4d2c1090f4e4e5c0be4993833e0664838498f8c8e2e7a2a3c5470a8601e249bc6fd0dee4b8a28fc51f1fca44a40cf906a8a3f147c0ca89369313405484981932259119e1f98466842b1bfc37b821492ff486c0f3497782ca18e42b2821c92eb059443749738c720594273966292df19a4c3345419b461502007c00f002e05f22a0c5410ce63822233c26b0e46119a363c68509961b1a4b3cc550646327a4aac7c1065a103cb12451f8a3e423a0f2c1e50e1d254e2149162928f2f04427884510a22efc4a38bc2929b09c421983c0928f53845d9447589f211d24a1c7a70b2e122400043db867605bc1ed4937a0d606647df4935833e3f821bcc3790b561a7a499c0752771246612d826106c5245e42280b0922b2694221870d09e6089cb3748d9864a0d12116c6c92f9d04b6116812c91af60ac2cd48b58bba02c22d0c2772c41001e06a88d911ae22d443d85a1000e02e2489c2753085231e12e82590575131607582a729d10a8e07482a32b7e581209fc13f098a231a486c3df29761e8c19d88828b530c0c17d8c0080b725044a292af0b51002e195835e800b08f4005887f01720014003805a8eaf23cc1c0c839070105ee220817a84fb0fa4860412d8eae597425880cb08860bdc140827d10e200ac096971e921710cca1248fb89ce184c2f848f184ae0d7a475c4d10a6258c21dfc165077d239e127972891c71ee42ce48db89be1582466c40d119923564288dfa890f13b424348d18052233e2b78486919b08148f382790e625b2cb7448bd81d2156a45dc4d70ab522de21597a0916710acc0548b183ae076403c48af88226112456c75b252d22ae3e984a30e861914274856525161492450caff0c52381a008c0111161227e0088de2913b0044468489b802250b223ac01108e922360088b3a8af700442bd488980223d5a442c011304d220e00893ec90f30044c14487380225db2438c0112e21219e008968890c700449f9485980225ed2407c011131d1fde00892de8fe3004496447d5802258ca3d8c01112851d9600892128e93004498c473f8022) (ReplayFast.packedGroup 6 0x9dc28d88cf00c601742ad4009a7321d8408381030012489caea87dd00ca06fc55080f280131d840048547020752443b0800902065744619888f26224e6457f93570f8d040e08381530012223c289828f104e006408187c109ba17ac29e93110a164d74ae893990b965e1422083af0afe28ac99f488f820e00243b084dd117a489c9da85d72c020a3a426c4e125511a462b686068a8f145458e410780124e643b094910a8e574457f8691020e589c18b8a47055a1ef40e7862f0f8f2a7c525979a8d23057c00495d1082e151cbc29491075e0ed43e088070c5e14f428995210b3e29040e14107aba21364ae88009082e151c348810726221ac620d841905660d8a083d35f020d105ea488441082e28fa348d5d10a8e524400487ff03860124a908083111e1d6c2758acf2b4102ee42780ba8a8f0024aee80092ba203a4a3881c289b328345524417abaa5482004d5d129221d849cc800915fe1364523931126ae18bc9cc979b153e105a26cc7612732002457f95d1066e1364988979a89b319a451c8763082f28ec8a38a3520e5086e2f3927a84071ac44a34105909e284a004c76101e60024add95d10e5e5e6a004c761001203ce26e86691529002600495d50882489c3cb87990f124e643b0828f11ae496c07994430dfa204408292a91412283c20b41058012489c3c49399051e496c07994430dfa20443cb88d72b925754220857f27ba2a1a079c76100124e64913828f24b61e5c3c488d72baa574422087990eb65e142bf8a0f01e6012c0a994c5020a06fc2a380270a72127437e82030d2103ce3b092270f321e5c3c488d72baa11042bf8a0f067e52449cc81c30092031410d86530bd2227c51188ab2f364e14a6d84d305fe445c079908280131d8458e8008852b52449cc87bf150e5e64414807114210026bc287c714fe1364ae89399056a52442e58295051e209c4118441037a1bdc382870326ba290c3e08811083621343df82bf06aa1d8436984c70011290e26c8b2a8f8f1d8458e87c6909b288c55b47c7aba2288426c876100320a3caeb882710461bdc2bf87c1020620440e1884d0bce162e071855a8aff084c3dc841889b3574426c85870afe1f1c2c58a8327364e142078a4295075e1453f84d9227e4e643b0855b01c601742e982cd147e106c54193dd1485162e2c58587166a204437b88290882084a59ad5d10f8e162c2c38b348013002423888490d72129a59ad78514fe52441098965147e038cbcc47c78b16161c26c95d1292228841098b35270a127401180272c721f1a59aca2109b24e643b0841b0ab6038c16687c727ba009c24e4b2b851e209c41184410dee1ba420c421384261062510c441140b4a444148799281507d696281f482071ffc0a981032989243e6e184e91c2522ae9938763121d131e5028a20801322ac88b8009098e443a58ec6690aad2a96552933e80134454887903320ca002485248ab90920bfc4554a7394e606040bf8fba952f4c4420c484d952e2132587c7d506c92c2e0b9833900552c0e03783ac95ff138436d825b2c1d2b960d18a6f0316431a200d6fb157e100457d4ad183c608ba567c737054a1c3a0e8c1d123bd262e4c5816d030a066c7d94a0581b62812564c1a103463f4a55ec73705812ade20d8419054e57dc1b14ab18dee60c2556d43b07fe2dc2489c913299e0afa554c849109e363a552c46b08ca441a534ca6b14d244aa54fc8490d7122864508fdb033643d2450c181030a40a21bdc7ff075e1f741bd882a8c2f228430b4a9d80c6017c2f54a998f32042a54bc8a102d92a5649985ea930b213c01b484d90922d644268b3c882f28bc20b42cf855a5b1a10dc4dd0ac105b64c2821a82d305b40b482cf23052a26ba2841a94df065c0ce818520b504d609a8a6f033a2a22537cfdf034a444a09ad1812212066c7fc410582a604d42f5810511ad001609e8004812b13c404a47c783861f1c0e34a6b94d629bc809818121d12a3e0c881a51f9529ae0c1819d14d528ee51d90a1032640a253dc40307fe2e2a51cca39151e066c0cb8fb883a329ec0e881811f712a4e14280cc951f3ffc0c9907e951b1be4383851a87f30d2c56483f915c527be35b89ef119d27eea8383db13f52a2e142802a951306647ff4a878796106a30bcaff0c2e2ca2167c2cf22bd228631488a10c3a18546b2488f8f461e844474a85831243323e5c0f930011f1e0a994c486bb1f243e587c7198d0ade91a835d0f460ada002c36f00090b6e16d831c9407010c5014a838c0a15ec5418419065e0d8a541c6050af607e420c4a7f82a620ea4efc45b23290abe1579316930b262c82f81811f8108264c2820913be5dc48294a7b83a2415a539cfd103264162403c07729450fd64038e6d07ea39940bf8e6894df066c0c28fd29493292406747318e62540a524c353149129ae0cc8fd694d33fa40c690cc94cf3c4c78481911dc105b60b6816894c7057ca9585ea94570a4c515840307fa2b6a51cd11314724192530c35b057d297e08483cb2fb9296e52d8a5f202e06748144a5f8332066c8d64a5b9fda44bc0d29146949b07c407c97c90269292e5258a4d032a06748504a4da35a065c84a45d3aa66174cb704a4ba25e41cc0d191468e5f2934525872f1f6a06948374a5796b20fac57c4a4d949a06640ca819d1f812936b7981970336)) (q (ReplayFast.packedGroup 6 0x196c32f9140848f091c3634b1b84ee00aa330c6570cc12c468e1866722890fb61f693de927b24f49b146618cc219948a14b0d89c617e2585c83f1c3d2bfe57f8615167d2bfe4198e0895cb529469a4347a132465c1a3915a959f038cc334ac9987e10cc6a54ab78e564a3a504ca0928312ac6307861b141d2aa6bdf8774954b0dd46a4829719e92a5677d8a8b9e2a06047424a85854a54dc285870e9507320c69a8c2d074a1ebc01c40a9815227ba537cd35052e338a52dd09721da061c80c4a4d90722d72525c8391c7529266bd86131c11291e6bd809d1779290e41c8e3493bf277c8388feb030e433a4efc9df20c206047e149df832605fc7ec449b8936277c8914a41821605e454583e094770084b4780cc946b057c92c48cf945e0afc13d88ce93bf126c4ef974294571d4cbf487708b5709d419387530b5528463a8853881af035c88980d91fd1035e06d80d71ffd283e70d8a0d9072387a504c8f511ba4c3a501c3a3074a31124ffc3a3194127c67308d4f052e33ea4f6c7e32f4927665ea8d4b2ca233da39fc7070e7e476a016c02d22652756115802a938f270420f433986720cec1e68882861f0c34187807893830c44189807893770bec14f48b7a65645ec23891148fa31f4445b498f8e4620824c5c1c90796070a061c75301864fda4c2c425309d235e02581c2916b478c48546a98eb25c3210cc6a9043122ae025812f037e1b0a450c5811815227e8ed91dd09f60332447d5a12c32072a439c0f72ae5213617f829e89ef033c3c884f6820f4a9c083451982de2c2a16dc25105b507be0a081ee87431fe4bae409381260e8211dc23b28dd04e609c851888fb19e423e482188525ea23e3c7df10e50dee75f837b1e29144eadf85128f3f0724b5a810100551d8ead082a52b691cce429884f11691cc606f81da8d7f096c0f3464781da157a2d5c9af05dd163e2dc81c88b17200c9f843cf90060f3c44d87a68b031604321863d18111606611863b1821151e29191b08a37146c2a38b1b0c7a2c422a3c63b0c862cca28dcb3f162619245944513959e488227bc79f0f462922278c83d161912464c789bb1779030606089d488e72e3414b8b7e88af115c8bd919708b6449220bd6b3082e19243238d9e882f36ac3258dd6871735ec6b286471ab50e163e589e903e10dee0cb817f1df5080610087bc82db05b41bd818503363f621bdd0cf031e3faa184c1c70716070a183c2ff06062d8a17ec309060e01e2166c1c703860e1422542b5856a2cfc4ff8b26856b27044ff89f0852b0a5415a90cf033a43ca15ac1830322451214ad12d21d606148d5423d847a0a5415a906f0306417a15aca6f0322414a14ac23d15ca0654542423d847a41a45379090847b2b94895817f21d1086e10d823d219e062c838423d938e065c830421ba1e6427c0bf914484074bbc78b416da04e43cc0c09144826b04d40c1819d1df504d67ba81851ddd041ea678237065e0d7a082c16d131604147e581a120a504160c7818b1f69040e27b961680cb062c5644009aba201940048589298e163491387950eb6575408c93990ffe1d84a488441020a21345238317290614f4a8b81cf0206577429682af2f362a7c52d410580ca575422095d100121634913878927321d8408284e10da64de42d5873108361362082c0652baa1104a4895d100121624a63858d0842489c3c4875b023205649cc84dd177214f408181bd13c2577408393852b76073c1f1821306b60d5c131837b0422041409a911708e245f209ac4d30406213c09a82fd0c26307a09acc871af9041ebcd8aa9020e084c20d87bf153e22848a3913b0a023fb2081d1d5038601a607d817c80cb0024081811900ca039cae8841700d203ca08cd7850f95040eae880090b021d840328159149a04642c4858d04362ac441187990bce0564077888729220c5c18e873700c2095c081851301f6070a08cc76100ca524452340f3a9225e4a03ec815102e1e24926406580ca0024a4897852a421f2cae880e9038628fc034c08501f601a4a38406580ca1bdc4149491001216249cc876101e606c403e8aff0e664d5c39b8a872f36296c09a8a130d7e276203ed78529224e6403286f71052110407980090b121bf49ae80fb02fa008411b81b1037a131c3e582b51406056491686f90b02163c2c6876109ba2ee42ad82cd0ba608f408c93852b761cd41ad837b052a134ca6d84a705fe11c403e437b86f604148c6437ba70a080c181932c852b0a5408291170336400a14ac23d04060c0c14a819b08e23fda14ad0a51fbe443487b9107027a027424841198dee20a40d881192f0a4e643e58761052a261454f914708e64632079c0650dee20a422080090b124e643b080f315fe1ccc39b95d108360466bcd810794b61d8c09a40f380125e143e587612ba203cc0e1406580120464380858f0b021ffc083837b088220840d880650f4e27b426c437b801216242c687612f0a1f2ca4895d10206072208cd785292200242c4858d27321d8441187990f2a13c41bd96e12bee4a9c08c835900ee01842ad85138a361c340f386b689e320a42208065020e06c426c410780125e143e594910b1216343b095d10206070a032c00927320ad4032410381c603cc06684f10a3503ce26e858a80cb16242c788110b1a1d8420c841b02320d6c15f8a2f04f6) (q (ReplayFast.packedGroup 6 0x4fa21fac0bd08de0a7a1dbc795076d0de66248bdb017a31ea17ac2110a0d0abe47b895f06f102d605a8009055e2ce440f82f48673110495942f581620abc05a800916722bcc17a8727308a599c1f18ae923fa112456683a3017a4e6459b42f5abfe0abe05a82af088247f405a82af14420abc0b98a9d016a002419c88591c06378422082f5100e02c4a4592b327d60fd418f978514fe3374afb83a308ae133c32297d11b65133e66e8e29184e08d44a943f58f72104413c96e528f21cd4a7795072b2e161caf942af86721ee405a82f5100e02c4a4582af07ea5efc2c486352cce133c22495f70e9e1ffc63187950dd60b3435e97c7062a11bc0e842cd94e62622157c3390f7202d43ff82f50162058c1fa874f0e4e5efcc2286090c5618d4a38966707c617ec09884cf084211240de8c6327321e54b1b82cd050e1c3c2718687055e331460a83091bbd1a1e6908ca117ea33fc5c2886b0ff2263a157cbcd11f2217c0098ba9055e0bec60d42cda73246bc1f1874f02c65f1cc33853909c61a1c17c82a70ede49bc37086a105991b866508bf513fe315c4358d2b13621482350c2af0aca2f842fb4687af8e114451786af03d21a843438a0918d11a866508bf518ae255c4354687941231c46308c490b6f159403344cf87ea47f405a43f5816a00240588d2f07ea111c2248cdd184e2ec41d180bd2f050fd619c80b50012172c959939b2baa133a1e2c72b15090ce605a8339088247f41e2438b8716381a1e2c00911450e2e3228db6869334843228d0a867302d4bc2800901625e1cbd591fd0892245c6998ce118560e8c05e97b086130e8c05e42cd998a305414f8dde855f306c668829f1c0102d605897bb14860e2c2db82af14860bd454e8807291602d470a87fd0e4e2f045df82cd08220c5444e83392d390b36a4582af0b6e290c05a8e1517820bd440382cd062a02c4343815306920712166cbbf0ffa02c4185812b08260a745c692cd107212446f38d351c1235ec6418b710aca603c3d78325078902d62db82af1486522c16688031c2a1c9c20880b5177e13742f5815302b20fd40e283c92b6a070a05ac72705ea2a7405a42cd8b6e0abc52180b129160b3426e85eb02be05640e8932908de20e45b890c4859b385439387fd05ea2a7416680b5816a48849d186350042007c5dc801911062f92166ce150f721ff417a812b054a0b3431a92cd17722f92166c0af2bba1bac00f87510ea6150418482cd29422eca2dbc2af302238522bed17324fd12463e28b32855f290c157838ba4f238521c4c27f2ffd0abe70a82af07a22a7444d8a430e4e1ee4a4588110e4e1ff417a863509ba17ac0a9896f0ea21c3c296898a855f290c70a87270f7220441c586f31c2a0e243dc8a4305ea201c05885870c6a25bc3a882af0693110c5e242af8e4e1ff41f18163062a112c153812b08260d2452f82af0fc2138c41c8d351af630b46418e271c5e0c9438d96828717385452187270f72204437981310bf638541c48a430e4e522c2be863507161d442db84908d0f2a7440386868b6f032c3cf97d10b6e1b82248c7b90ffa0bd440380b1062a04ac20997dd14c604045f3438b85ea25ba1c4ca431c2a1c9c3dc881105ea290c70a8c09182204c40de87270f721ff440380b12916161c31a84dd0bd6057c59d87510ee2393c52f83890d42591cc09844b0fc21b641a481e9116e2b941c58839137a38247178a830cee1d14be3846709213046826935f30cd302e3a995209813290c70a87270f7220443798a431c2a1c9c3dc87fd05ea201c058948b0afa18d426e85eb02a6057c4b787510ee2393cbee97d117cf53441c68bc5907229ba379ca430de638525c6cbc517192f962a0821a977f15045df4a438162213c5214be1928a4abc5e6d71b2e2e2f925e2d7912f3922d621988b513052bfe68b8cff15fe34825e1d1730a050c46188800e929b2534c054bc1a6220b3a5dfc16d0b12277a0fcc41908360cbc0fc83629313419c7f08187218906560ca8988929b478c4a64bb3852a086c10184f69677150445b49938af64d7438681e6832b264c7f581951f8503862a0816c8117022c07081b916760332348d35f28e202bc044869097630fa4697400581aa0012460c701118214e25cecb9d232e11bc8c24b9fa1ba40040c39080973b117422c917a899f36cc6f08e030c8a133a5c9d0e7211e061c8074b8d985a109469a4b77a00a42140c390de96e338240b28d3496df380c3098d74918f200437e870309de5b3a267cb391bc2380c6d98e290fa6128c4f586150c2638cc9888d74876f1e343d187a1128508060898201099d0aee46382bb06b20eda367c6d10d9e01e20f0c1e124e12d9e70a8aa990a62aa204ac28101292d969c992332b452d76195923491b703bc3b788da96a753fc2ab4b418ade4eec0154a11ab922842525ca4b016126f64de8c2c80d302140344b3b85ba0e3257fc56511f5292e525883915fd2cd67f1818f218d2cce3e48de688ff11fcaa94b2b81d22cacb2a40d381a6444481b9121215200148804b2ba7460e52593c7970b2d28460898a1095a303a4a3840db8f82535a069cad101b6034c8214ad1a222035481b425384a62b4258ec8391b1d29365268b5891b31fec46c4a7bab763852363c30b2d6d198633086c688031004b7d8a7a962301d4c2a46c79622) (ReplayFast.packedGroup 6 0x37d470b8687128a4abc48f94911875247e0b2896d2f0a33ca217d49127325e142178df91bb230646f889eb199910be4de89ff123e2824c0b895b24fa1a1c66b842f137528267098cef02ca1a1c95a896c923f386c48f8e5493ff372c6d68dc3197e27ae0b292d6937b3084607891f186d1bbe5f58c21181e1bbc246488999ae32fc2b28165111126ee1f4890f13762134610891f181d26ee66b891f197d243e6e1890f1c2630dc4d8c56502ca1914a0446218c42351c4c8c84f1a951886310898fb0d237e2310c98f1b8e2a9c1ba87c907d21b2c31190b70c42058c2bd870318765dcc2248cf32566108cb8b8e5123a223dc3a184a32342257c34f841b2e621062310c4250f92371c36590b702c61c0cb8d977311ea33cc472832907461b7c1b98e5104221f64310498fa9224e64bc283e9131e30dc5f58c0f187e108cc0b895b23c25ff4365498f87d20bfc4c7829f109e39524c7c84f19ed16963128d030c4642dc2cd861d23a21f2c8df85a52381254e10885a0923f128c3a1864509d21a1c465c941124e149245dc1d9117522d60fe968e90cf058c365408b844e0bbc04582f6845742dc38187e12e6e1f843658623216e15b40b88867045618823c3c6af27ba3912377d2b50d0f191437043bf87ee31046c882710e9618745e143398aca059432288590dc10b461f788b483db0efc05a81ed05a222b457942d1a76a2ba4aff80b107460b4439393992922611459b8acd07c602f20f6c0b5163e0efc58981ed0c0a2ca43fc856505a202c419c8b370cee1a1c39389910f7253ec4088ae90f0e2b72343c0b52bfd07b605a8b13163e0efc579868713d62cdc0f691fc8d0f02d4168d377167107b6223844903d902d61df80b5088247f41df80b50882575416844cf8852158a168c0b1077e0b4405a860508824a2495994912622213c6f08e03184e36cc7148bb716de35d43fc87450f5219dc13396f112810de6214835d8e8a158a1a4c32312dd02d616883bf016a1c9cb338349244e57549cc949101621e2421097bf102618241f1904d06ba345c650886b17ea27fc690856526221fe467f84e70d0e5f1c62b87af13625b521aec9bb11ea23e442f835d06f2159466283a314910de60b287fb0bee603c37788cb074612fc1bc97c72622133c5ff48cba62232b21aece0119a20c2460d4349877e0b4405a835d1a2e342c9cd8d21069213a49888aff1282249c4c7886b09461d0c2924787897e182449f87a886bb02d41df966727320fa4058835d198a0e8ca488a4886bb0efc16880b501624e649cd966729220d72346c30b257e608cb3695dd243e28ba1aec35d07d226ec4a988f910be1a34304920e8d1b26f43d483a30f0d02d6058977f016202d4bc0438b82025f7205ac3bf11960b4405893b5071602d43fd904d123e19dc9bb8cdd1c060ca4211848d0aca059447a8067097e4f4c6ba8c7d0f5a18d4a77868d1c45247e4278e289197232c9bb8de09197232c9bb8d2e9197247c4658a090aca0594058884f19ba36cc246864509d25e7a504d3771c05232e9cd82d091131914b7f438ba7320efa168c3bf066e282448b8e2d11961104aea8a5f19c20efc22080b10c0a381c6f287d30e9e0e2c6db84e909461d0c1d18a63185609fc1688941124e257c29487cd0d3d0b466db83bf0c0a381c53e8de505a222243d44a638e8610a410b896f0a0e0c8c4b18c8110c25b949ed8bba94bf26441df48cbaf56245c5048337077e1d3cbb98ce101620e8ca4888ca8b4b169c2d290b892a738046688da512a6306c2518743042e5a8447b4a499a2e377c05e8c149113058c444861694130cdc4f5c98f077d26f666287a9197126ee4a981651799263e3ec8c62931315943e4864509464bc44f5894112be1fac84d496f8fae085c21492ad0a0d0b461c582d092a7306c8608cd0923f5e141df438b871637921a4c3491a2d232e6998c2b1c5a02f4670433781620cdcbc343bf877e22be72e8b3e877f0efc9888e14877f0efc5218e1529f639744b783bf1bce290c70a88af177a291c64189530e4e0264540880301620e94465827f01fe10f4a0a81792caa0ebc44185412019232e6bd8e0909ce29245de8723148e30b4b7688cb123e14124b7c3bf1cba379c70a88af177a291cc0889539af61c8c0b181771c1229242b284e724965b42457c3bf1c2a290c39388ae91b313a493187a885a3379470382d11b6d1c7644e80ff087a1c74bcb480f913a03fc21e91b72a0e04dc35b471d82f213e227dc11f286d13e627d84f9026e00aa379c177226a203a2b1d6ed1b6a4f6a267ccad1ae626ec5c744b785f600f2248c4e510410efe1df8e5d1a690efe70a87b9016a02c45218e5d1bce1bcc5b88e090aca29bc4a994ef0c6a12445de84150d1a389c33a871d077e12dc71786b30a7e133a1dfcb8d185a0efc47b86590a7e36e2248d4ef07d2379c704856516e2026424887fd0826320c19287af0de2158ca5f966d0a822c322b1cc83171a2a0c2b181e911ea479446c8e2692a70fa47048d7b14925b444a089451192229c95797192e362ef40618c2c9147184c9f140c388860c2c95f80c301965f9c1934859864a1ebc378c7fb0de11b860b282d0896f1f843519481141604b426a92b9096d1a862b2980e8b57110c18580c30b55133e6f38e090aca36e42a084e921364bb42fc445792be)))) (q (q (ReplayFast.packedGroup 6 0xb5441c8dfc873f0fa46218c191842301421388a285ab23e442f816505aa1a846c940379bf2398461f80371c362b240b28662873307b401c854500290dde86088f910be0fd46c186a11c210dce67c8e1d1b22108c157c1650b6d07de6c88e1d18825c842b281f6845710c437641f7a56a603a0efc42d1439014e3f08052825b20cc47941018262040448a4053941604b201cc1ed085e014c63194912cce47f49cc87890f321e5c3e1842103be00e468e8d1117f6352c653886b0e86128c10b83a30d3e25bc4ad896112c6257c3bd832312a224a443088e9130e31749ed8377171608ac69d86b30fe6169c0fb8d2709d214920fbc62503ee3412115c7bf27ba4e4c35786d10fe608d42d3916e83ef1acc38d87f32706188c2e58489272900e601c8c19199a37e46f883a307d202f201cc42107d200e448786ef07d209c41578309111100e61f484210c4a08ac33b8039181e27dc61f8beb180a1d0c365862302c606c42bd93c50ce223dc2f4895f2fca1fdc84d973916da07dc35787bd186100e61578309055e189465f8cb3007223dc433971a80731d1433b895f2fca426cb9c8b7d0d5e1fb43f38ce928ee4f740f48039189d0abe6e586df19ed08ae2108cef1caa30dc54d8d8506520e8c13e88f711ea1b2c31188c911ca06c42bd96ed06e619c45e582110bd2264c0fb87f683bf4e64b33949103be08ac4228d1a845721141fb8c1719960fd46f741fd980e32dc6cf83091b35077e8fe842118c61f0c9cc9667292207f415781df10d608ac27491a50c8a1d0c25188ca83bf15941fb816503be13a432286830dce485a0efc16507ee18541cc8329108a077c9e14399908a32f2157c2af108a3492157c2af108a307c66a86df1c210abe4228daa83fb47f42108c630f2e1e643c493992cce52440fe822b108a100c43584a30e8618945fc8ca51a06085c2b1871f0c3a141c5c4895b10b64e24405869d18b61dec69c896f0b4a1efc10283990b1a0d8a115c8451a1d07f642294912cce4e6463191fd08421e5c31281fd07ee08ac33b874309460abc38f861d09ca0e7c4f98be906521b2c31190b702c606c44f198750af619c48e895490bce17a48d386d515a22704bab8418873f0fdc138857d0a061dec31042af98061b7c658422b87ee1fd461a8d8319da09c43a590c10e3e187427292af22e61bd20fec3f7108a32f460683f51b81077e65e8c0d1b8209f41388745042e0aba029c42f03da014c0fe81df045637f46e78d4f1c3e19143708945255e0e7c2468cfa873f353c32286e1128a4abc49f892b1282257c0b2856508865fbc73087c910b23274195826517b209ac1e1878305ea39643a1846706ff15346c942f58d4613eca07426584ea0c2cc1194bd0422141c72c422b86fe08aa05bc4a30cee1594978868111b2250405b826512be0bd417b437f8c9626ec960837f12161b821bfc3e9084e4f8c168c54d06fd077e02981df10661bc20efc83303be0b441df81650c2a0fdc2d786450dca12341cf42d183be20cc4a684430c2a0fdc49684e9234a19144a0885f124e265c8a9869d108a2f5c725897d2eb21d0c72b41fd83fa0b440fe81ed085e014c1d38c431bfa373c70f8687128a4abcbf79720874f192c0b292c11002368460c84e90c220fa41d348018f9e2004343890b90be268c213980a9003303c1f491f88c9720e470d41fd83da10bc02981fd0c961bc66948d1f1a263534bf787ab23e21534683464b8c96261430a87cf0aca20b46878bf9085a5e82325c82d1a4907f641981df03fa2532178c7810efa1e0c37885f683fb059430a83f7125a191437288452e4231020efc83300a6022e4228e1c80a707f416881fd03be27c4045805283bf07f44dd81fd00a6022c4cc92d9301626748f0854d0d96188c85b856d03be5bec41c89d883bf1c1c38686fd02ea1d4c400830b266e15ec4ac81bd05e208a40ef87e52b2e11d420c408b8a9a1b2c311808b216d014e0fe82d100a607f44f889bb137a266496c980b133a478413e8433907233da029c1fd00a60b466a7822b9072352a029c1fd00a6310cbf78dcf04e210943a5935f1b26373c2728abb1bfa1fec36586230456058c0ba85790af639641e088710cee23dcbf2896b12be2f6438d850712a63932029c9bb13d62664c0389bd07d2192c3e782d100a6242c4ce91e109ca2684c17895f08665d1cbf288391c922f549ee86af0d92426c72a49eba6be2c724dec839187d26ee41c8df8933320e46e54985905a346a0fec1fd12db20cc8d943bf9bf60a5c66741fd90660efc2a686cb0c4642dc2b6884503f92566c1182290d19022e38681710886022c27c41fd8e1a15e40ba816307ee2acc6c8857b0c3a022c67c9717255e26649c4869d1936392c23a87d503fa5bf43f2408b8ea6110c04582272d1e608c17b89590836594c0d7872e877f0efc419894d908a37ea1dfc3bf106655d21dfc96d07ee1b2c9af8163129a0fdc212971b11ee21141df494d886625324b6c833125b21146e6462191ee26122d7ca91198115f61fb861d0af910be0f68757002a18842178d1d1a22351c693873d0aca1914274896d17f61124b1792b30f8621ac6a584a3302e256c4b0927d125224b42fc85290b5e058c05b811f039525b627486451a8e1cf49cc978510d6329c251891f842e141c4b089290a4910be310842f1b8e) (ReplayFast.packedGroup 6 0x43c3e48d930e5609e44a78dcf0e962ae455a809910061c6c86c9739068a09cc1378e590e9a073c91886af09fa1fcc34484770b9e17440f5834110aa026c0d5422d802608b44dd4405af421f146fc43b184ce13a43fc84050efe1e041d89362880b13a43fc92f12f4225043be9266845b004c1ae81ed0eae08b4309854d16390fbe41c8e548783217c4d1987a845b1f3c1ae8565002604b64cc97a1085a26f2009c35d006e0fbc0968833129a0cb4b4e817302c65b241f1843d2dca1f0444e86150bda004c8d2885f132e1a74479875323de1c8420580b70f56392c72b8725045a61641e040138c2a21246e4801310be265c20440138aca004cb6884e3236e35621f7c35d025a20cc233894d125a185432291a510be265c8f783ef0809119e01b892d09d218542f688cd2dd2058c2338deb08061a744c6893b0bea211420b44678c2a469442f89970806211434e8e4a888710a43a293da880b1014620440997363734202c7ab08150fbe27486150ff21c8420583ef0ef22504978412d86ba20cc096894d03da10144228c9a880b24b420487b323e21534af243ef88161ddc933435d806e07b41ae85f3141d0f06b7597968733128c493895f0a521f34283435d806e07b441985f30115084e1d28212816f19143fc8743016d0c1e24188fa83fb1cacb6584fd299e120435541cf8e9a1f8438787e90d4d00f66378405174900de0f68037007200f403381cf292253843ad88230f124e449cc886b105210849da92fb03fa34045c38bf706ba328a0fec6770e7607f43fc830709ce0e641ff809d0a9e213c5fc4399909e2e22183c84f1a0507f65c18bf319fa158c64f4067807a00dc0f6844329c20fbc6a4403d83da00e428e803703fa206c97d875b276a20a44119491273210843c49391007a073ca70839902ca0fa41e083070652123447a88f90c6256f4472885f0afe197419f98650c26139c03385f50ad219444a4888b112604e4ab98c24860f0fa46648b7919560c1c27d43c187d2357c5d1850306e90e666618dd307d2304c4268dd4807b1d6c4118789272220a4210939929224ed40e794e1007a05942b283e907320f04033884f172230046c085a9053d0f061f4816507821a843098941128a232445392af2e425c645af43c1909e32ba1ccc1650daa0dd41e088f711f2234c42f86a113f100f697d93b529221d6c4118789272218c4ade857f067e00f41cc884f183a334c25b984a8733213c6b4403d9ad60dd466a8c1f175e284c01e41fd806e07b4a70844303da00dc01c81fd08ce37dc1f481cf07322e9c6b18503860613ee13596f7118a24ec90291ca89f3213c6c84467888607b401b803903fa05940e7839908ce618c35086131282251446488a7255e5c64248c84f17a5120ebb596ec88cf2f5c1ba84670a7a3642233c7170d42184c273809d2495110e0f68037074353841c04399b0ba10548f641fd83fa482c1cc8339a9c238620fed04d109e07f2109cc75073633520fec83d1c3900e601b81ed007207f4a4893992f0a21ac109833929c20e82217cc532f8e2e021d0cd0d1a322fdc6518743094613a4322891e8673084c9cc886b2f0a524497d8d091a2a348c5f98c9f0e86318c8fe8789084234949c883a312de33f44b385632f8e2e0a109c76100121ee431889a726221e5c10941fd807200dc0f694e103fa24046a441fd83da00dc01c833907424c44929873503fa0fbe4278d4c83fb192441a81fc8743494c37e90b7107a34a219cc83d1a2507f668d8d03135a2e2201cc03703da07f401c42afa9ba5bb20fed7852732524497d87fb0f7218c492994e1039e269c98895bd0dee1c443cb83e310521054210833f042600240fe82af02ca0ce41e088f711f20e8442f86871bd90ce6135827116d10abe60e984b1ad2383c2488cd283fb07f46d48d53055e32ea109c597117619c202dc84f1bf500e60f6803700721ff431894e100b60e646e48df70672145c5528bd306ea0fdc3e48e530cee128c3a182131c3213a434384671282217c6c6895f22161a6ca698e46842718c428b94e1302242dc0b88212867353841cc8df71b92325c1f783750f920ce49cd8e188733538448042138e061c3422183992d4a120a02dc1ed006e18c441e82130a2e494c37e90b7085e213c39e8e1d1bf62f5c0b284e900b61a1a241c4432d1e13e2217c84f1b990fde3519661090627a2109c6310f72084cade4399888622d427c4039a622538401c83e927360dd441c8dc9187a37dc70c8d8d09ca10944d84039a62218c43dc939b007220f442781f71bf500e61f18814806f07b401c8399006e352c42785451a8d00de01b949107ed0b560b282d487ef00e40f68545073200e401b93b503da482c29e9703273210bc1fb4431831e439a217c3e9109e37e461f837719ed0fde6798df51c2e0abc6c543bf8a8a1d5a04dc09b10c90e9ea0b876485e72c746c9422b8d725b7a01bc1ed00720e6401b410188321362029c1c91076071a01bd20b006e032c29e875f0456110c029810103b2075c2a1866d2ba20e9c38682f3110e59ba1d3c0cb2416614c7c383a724b604c43e0859903e2072a115c9f1141e2c7430983e902ca20e411543a7b0a64ae47c3439f8f2e1672080c44301965ad40e3810103910b562118066845737e41158cf6806f14f49058037073e283421283e92e42)) (q (ReplayFast.packedGroup 6 0x56ea18dd2b505a50bd622094f70f324eaa063c6af018d0a4631c810e816f387430780b68447088c418883719310996329882e84ab186c3078c76816f38746a680b717ad094630c860f1add088e64e88431935073e21c9670816f0c94135816507864ad4a97405b8c36183c70f401583da00dc0098251002a0a441f18255270a538498892530dee1c441c0831b0446073c02d87f90aca1914132867506720dd464b8d8d251a1f243d78613060e23ec4708c3d127e33d421e80b712560ccc17a8e52867334fc27c431b9c3a213c19c42659a7e35fa02dc05b1bed0956009863103d9088e2488bd6839f37344278dc8832f065c0e7819b030a3f3a0e7d0db03023ffa0cbd0c32226063c7ef40b3ada602cc0cd81851fa102ce05990c482df05bc0e78197030a41620e7d70b211505be86291230316419a059c18f1fc10056009803703da164c0f680132b7a07b401b8013039e538414882231aee0ccc21c825502de02cc0ec81d7035e06b4916801504ca18c4929831b051d09961cb83912a561ab200ac3330fc2542498e95d3002902ce12a80b32a0251fa059c2910a7a0c5c6bb80b30c62099212ac2552d3d073e0f6803700260a4429e96550742073a18dd25b15450b462d48b9084cb28e422e8264839f07b401b80130a8a073a12ac6ff24a5073e14881cf0c620952157c72304ce0aba0e7c545039d0a4620895bc84e74014b34911884df285460e4265820a0f2c98f4255862e0ebcb5896b91fee45e40cd818f0342441c86a907903ae48b2128c62702ee180a009c167002608b6456803684274ccc5ec8e1f1cb2364c62184e704231c8c33b82670e8a0aba0fec2c705f610a47fd9775200d07ee29f9654839f10f4065926d046247241288d4300a5069e611842919b1059e0f683bf002504b601484ba821f084c62383a318e9021e3e987c91cad00563f0974b2b8a12c44ea4013806e004c22086052566005404396e529225e148fe898f01374d3418b809b1c2e371c61d8cf30c8a10a48c2409b909e386c6e58e5517aa30fc67b87f909d21c5c41040878026524400a8013006e1104959978523fa00f40438c191be237d463796e71999021e01e96a9109e371c64a8c3b1ca20d24679403d9bf232646e58c3f1caa33dcb548348802b00dc009844123fa0052009c03703da0d74009809b087a00f404396e517b21d5c1bf8dfd0aca373c3228d3e810f373c6fe843d113a043c72f854d193a0fec322856504fe200c6c9861311f625044a2895f114e04b45ec841f2e8a02740438163201e117c0d4412db0460c2c95f966d04ca57743468a2f2fa60d9a087cc9d1bfa373c32284e90aca2aec21e827f0ff204b46c9810f083e5d1421b936f02c633ec3c885190bf21f5c24a893f06363932087cdfd1b9e32740968d9307f6159455d87f9021e33ec3eb832302ce24fc46e831b1c9a18bc73087af03f5059e39b8dfd1b9e19142748565157610f407f87a90bf218240b1969d02f21e443d286bb02ce27143ac84bd0152182c4f7410f887a043c730412d8e7a19142748565058e1fe430988fb0e2a250449f9211123a249c20e81a70a4e130c24f84a109460d3472c887f0d46240c67d87d70636123a087c7c90c8a13a42b2941502c617e44a0893f12be24acc0b810f1cb100f600989bb013600dc1ae8013007a1d5c3a9832d2d3a058c21e85ed258209fc4018565133213a43a385f91282217c1cc89a307de0fdc4598432818f4d5c115403d80260d742f692c1006e026c21e889d100607b43ab80c71b4213a4096803d174a107c21b880f010e33340e78d60825b1d1c2a69823064e0c2c95f966d12fa084435795dd145e24941b3895d2fa6376c6f840c7887a09fc44e85ed100615940fe8613025a13a4063841f2e8a10dc4078163196617e42ae88b2818f18242a69823064e0c2c95f966d1462095406395dd09fa5bac51787f7005212142d685e90b2d04b62b2812c83fb1f3c2b2843d04fe22743fc85ed025a13a43a387a9128224fc493897d083e5d1421b936f101e05cc190822d03fa0d143e88c4e845b1c9423e84fd2f2d07f63e88ce8825b10f444e880318ce0fec096841f173210dc4078087197e355c0e7c42b2f6d04b63b0854d30460c9c18592bf2cda355c10886af2bba28bc47d836712822f3cc1a410f86660bd204dc01306ba00dc0f6809b025a37f46e785650c8a1d5c08788fb06fd043e6e78c430c8a15942f6810f1282257c97a8c431b9e026413c96e5081a2334b74872b087239340b98cfb08c639643a692311cc215343958d932b2e60940fe412d8eae04b44dd89bd0bda4b0430981cf133213a43e785650ff261ec4d0899d119249f42fc818f03222c7411682fb2bce0a4441c81e923ca3922116c83917a9073e3e785650bda073c168412d8eae601c2f692c1025a368460c842d045a2e941d887230a9a3582116c42d09d25ba40b184050bea1dfc1e0412d8aca1f3c09641eb907a362a0e7c4e92dca5ba421081631279026e009835d006e07b41168dfd18861d5c04d861306fd026e6e786450aca026c087cbd9060e0dfa04dc54d1b9e1ea449f86450aca32743fc8e61074a026c67d83af1eca12fa04dc3a50e5609e41fd8dcf0f522514453894112be4bd442f893f0aca02643fc85ed100635dcb4f8163013639344c48e590d92073a04dc8dd0f5e) (q (ReplayFast.packedGroup 6 0x12da1a0c56b068112fe0ef96b8897712ec0c6819f20b112ee7dd81891fa112de05396ce8963078cbaf44a38ad6250c2cb981f0b8112861d7816d02fe02ca24bc56b0b3d125628696ea892322842c08c1b0c9230b2247c3c1277d12164de8c428907004c1d0823d03e22dcc0e1879926f65682240cab114950d368c890e3031a402a139d2bf27464af20bfc10f2d7218f4042c6bd016100c609595f12bba0214393813102fe0d34352875308c500be018802f1f75089e13996cd044d11f60f88589038607142e084d5266a4a7c3c987df267212e43878023004e0b9487080cc88ef3e1431b446783e21624a82937f0b81118e9fa923108950426084908c844f089c88c445f86ce0e2c5bb4437a3b61cfc4634433801a16743c595be884b3fcc83a819321fd10762e085c30fbe12e2205c8032eed0cee3f184b32e1905160a28fdc85730a9415c870e821715dc19d810a881344d44fd83dd095e591a202c02b0dae46f21fbc5c1009e1c4a1bfc4af019256b413b837e87831e243c785c2816f404c05b90e887674644845818921c50ec64da838b03435b140d0818f03163eea0d0cfd1034241621d2c16f07170e2c08743a194d229ac5478b34873343240c5906a872f16d42d8438b85221924b5c42918522280c52241f781c607da0f7d0ad222a44948828005207105fe0e481c7025e5c3a0a2c1451f6e060482a4145832605fc7e6414383de05140a1437f8dae1c6454c802a83ef14c40fb4143828644821bbc97f057d050e0a1814720d90d3e17d8bac869b04c42fd844b0f3d0d2e33d86a886935484c1642d986962dd2113c93520cd077e21381de812b089c04a86d6810f0fec04341e58ad6606cbb14109a24a064c80640938cf658dc08482d90f8e024c0f2434183e216242e14255a24242240c99008808b0114020903c84a3177494d423187d22ab20fbc4d10abd01c603886e280af464486f818b210900568c884552301004e00a805700261814bc2803703ee08c41a083af03a6021c20c834c8463318c3cb91fd0ca606c4303946509de073a0fbc0150026181401b885329224e64bc2805718b22f746258c8d07d202f41d183748027005400982510026015c00a97852732524472191fd0e4e1104c22931107c621446368c4d18b60ddc5ef4013802a004c12a81f70026074c02b8015109631bc63b863902f6021c89641f784620d241f181f6869308c402b801502f6021c0fb4231802600541188255883211041c542318026194c02b8255002a5e14a48885302f6021c118834918c508c61188c6b18960d3c6398c59043b0ca410e4349a9161e243cb8b5106910d9e8759093030e40521a7cc730c7231aa148ca0318c9029e07380a70a1d08a65bb822908aa2e4a118cc4b08522f7205bc1872121015e02b9311002a5e14148805707f6004c0e982311c8647f44b280b6846306c41c540b7875e446405b935f04610a4602b80150522288454b4291802a0e441bf81d32f0a0d9c02b83fb225a44640bd834f10a2212c32b96a92b560a421c8ca21006d0dfe00a837f00ad0e2e8fe8e4286ff194ca458b511c86318c3cb878906910d9e00a9785075d0d3688c884b2d510d262cd83258a221672183c15526d908a683d8ff9030e435a02bc0150452015c128c0b5006e110445f882880af005402b82290c0a0d0202bc8510ca608a400a87ff1c861c9c3a79667075e094491395d5273252443c487990f2e1e5421084412f7e204c20a86090a921bac1488057291606c40db81b503b6040c03a807300be055411a88e30216284424b85a10055015e00a84412732074c3ff91250cb644842c48587059a0e2c02b429187f60e6c05b810f064a329202bd1251fc20b34833911d214e04c40de91af206a015c88f4251802a390cb3383af10a2074c329939904a2073c32991250cb660ec89042518736043c6588cbd19da0ecc05b4231875e44b4148911884530fec00a801303a6214442581f72f0a4e64a48803d0c0a1064bc295d530720ebcb5481b1223107de009884b10a2194c00a86370c5207dc6fc86530c6e5e8c1148441083246aa114d2b31c36372c6c783b31ca907de9da83af2d52386c6fc86392339073e5889642834f525c0ad8b0281ff2204af140b787360e946654015802a059c3298e14810f0fa42018c5c802b021c05a80152b79021e41f8367107e23541fd80b7107e390c0e9808701fe0dfc31a81a7039e18e41cc41cf90a238746c88c4117ae159418341a78e4e1ff420881cf04f25ae41d79119232619cc31c8a6d034e24340d8918e81ff25c405b408180ba0202061c1872139021e1fd80b7107e026472187270ffa03fc21e827f2f2e0d24271813726220d34128837f0f720e441cb823111065434113822902f2021c3f281630b16160c34a8a33018607dc1ccc8511c390e5e33988511c3a36444d68bd687230264bcb813704fe10dca8396b9075e220c339919286ff483c7214373adea49020fbc1d30aca18e43fc85f127ce24fc4eb8b7e818735bc5ca8cb51afe1fe42b287b529f102de41f8367107e235441f837f07f60d04988883f016e21440fb40b79c8620fc988834107f6194c42880b701860dca1bfc8511a990c961928976843b159410e436790a2326a1aecd4d084a31021a6c7530e4e1044363434982ee1c721a2c9332c850d0631583398afe) (ReplayFast.packedGroup 6 0x1704a2d83c92b59043e00f80130412204c3c4834081eb1d443fe81fb0256152429f96ce8043004c07a81f1021e03d40f880130522008420a929310fa086a010c01f0f72007ca18812b002600840b780f50b6609cc3fe88110f4e0cf4ac442918026007cc22816f8dee1c9c943802e804309cc07a81f1003e1ff4009829100421054ad09293038e086c1e3880d0ad600343d34021852203d40f8801f004220340b7866101090086009801f052250c4095827301ea07c43fe83130b7621d4010802f27320792189c01304e615ac2df4291803e004c13980f503e21ee490a932f0ad6238c08985be84e703d40f8801f00261e543ed8291005e086c43e87270ffa50c41a487532b7e562207ac01f002609cc07a8311021f0b344ef85772f8a043a188c7fd0ad60d042e1836109ee56ea07ac013003e09cc3c487db0fbe00bc39388110522162407a85c085231f6c166857713bd03d639388111026070c0e28291082a10f407a42918e4e070c0e2943108960bac23e832684e7070c0e287fd2b9603cc1a495a104ea04ac2b1802e84a34c443dc8e3126a618c42ee811d13964e3a107c631303107269cd856b0ffa07c4a80922d01f660342e085c300e6017c25787990f2a0944bfc81c92fa205f401585370a6a140c141870f03ce1cb4107425180da01d49888251308a1c9c2b0425187961052114d13503960dfc2e042278a0e119a087c10f010a18ec1484195805e4a2495f805100af214441f835d19360fec02b4143948e5994803410180a2214441f81d319f23534211911a81e3021441f96b881cf10f407340eb90a220fc0e996b918822f5c17d910681cf09fc95e405790a220fc6e68c411936353470e831b130501465e280b0805f390c521402189a20f143a684b8803f004c017929300ae00840f881330096007c07381ad036a1bcc69881790f3203ac02883cd01e219b41d840f1a64a19bc38c40eb805e008407381b50de606cc0d6801f01d6004c94981f1026610242a183dd074a117a073c013005e4a4c02b80210252012c00f80e70eae154c4e340e7802600bc9498057004207c4099801f0eae03c40dd819501ce1534a3840f1802600bc94987570042012c02b81f10252007c24180f1041100be0098021020206d4a7a81ad010e10640f88133005e0d9c5bb8229172500be0098021020206d4a7a81ad003e03ac043841900ae07c4099804b086e19b401784a72d72043c96c881d0c2a46aa080c013003e00840f880570832040494394df29ea06ec104823d01ce15ac2ee862f0a5e5d8a080c013003e008409781f100ae106409981010376050c0cac195044e147c114c81d2d71050e073970f2bd251c2080c013003e00840f8805708321d5c094804b041208f4078c62f2d8e154c4e0405780263854a6f8e43066d0086010801302860084009805726420fb202bc021003e004c1f6935b290900be1d980570322068c82c40218042153c01780128043004c2a78021003d0116189831080432dcc3c987950fbe177433885c10aa615143118335097255b40118027038607241eb817c803f0084009822901e2106420f9293096609e421997c3003e0114025812f03e206b40d981b50d8626d40d08179071613cc55b8756803f004c00f81f10866040401081ad045210640da82511a61007e114841900264a4c3ab8013020200840eb8433003e13ba114c101004207640098045026607c40d681b3036a53d42a1843300ae1d5c1148273094e128c25f44a7a11e439c0c591a289470e941ee4433820219b401043a584f24e8a131c7db16e5007e2b58b73023a17743c4801f2bb6165a022c045002604040a1cb730fb61d5a022c02100260404017cb730bba1e243c987990cda1514251402189b2004c20c92930eae136420f8013083212cc010896504f2098c0dc92bd020205dc1d28433098e1cac15f854501e213f494986530b4617740a188790472096c2ae802f04aa0114a8d84cd094d15761c588b6874b1534568426389b21064009810101e2107c27e84ee8043004c26c841925261d5c2ae8013020213640788419083e13f413c84b325261cac2a2821b0042277c16682bf07162174c04825b10f1086e009816b074a086a010c57d038e10f43958129009612cc33495890aaa153443c80210ad608bc131455d8026040426c80f10832107c27e9293131607143ab843d002612cc949855d0a8a277c166838b0aaa227a27ec1f116e6262c3ca87df0afe540491684fd0ce2170403a806d24da4cec317966d0ab515fe0f88b730f325a740f884fd038515f62a695dc8203004c2a7810100e2385499086468aef0214b5c863d0c86043c8ee82908203004c70a92930201158eaee853f18160e522aed31b2bb9153e00994df1c29150e043943305b114a6084881d210d03fe291865101fe252a293c7ed0fd60952176c2ed13bd1466321863d1b55143e2b585c10226238a286c56b078217042e1859d08f61e6452045078cf61f7c1834503846a08dc03989b889fb17745b985c10fbe03d21a5cb7b17122dac14f8bc881271c9c3fe87df0e9a0d2c04944ef8a8a6072271c7270ee21d44c33855909ae238a117c4e3045d12c670e863b1b9910ce39584b085db197c32d82ec84c71cac159958904c6008c3b386cf2aa610ca258c4b11226138e1ce823689ab060481144b781ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1e8c411800d06220d0c91a958f04450cae32f943883c70c4c94c87a306720d8c19b8041064e1c043ca882325320cac3d0878d082a078c19e810b879e1e543d087090f461e341ea83e10a360ad499288ab02161ad219ec7010f2a208c04c80010cf23ea4796868513c90ce6189831100190cde095831a864f21f4095832686570eac006432781d20c9a189c6f90e02317c3b8804106250c9e02085150d2218da18dc0410e021e544118e1486271e54411802e862303bc26e87b0851701045a88c5e848f1c2437c82bd0002122433c828a8447088c56e414999121b4a020c6690e021e54411804106261be42a2962b0f1a204c329816706210106318831b043e19a4193824d2aca19b40a492990e021e544118001006a1d5c3b08545015a58ac0208623082e3c5c7d48f2d0006091a193c66900190c6e3368c890e021e54411831a845720cc115431b87020262189c6f90f1a204c3ab43118e021e5441197090131093612e945284831c2433c86f9057e517c4a3423f847e09341208f32847f3da411f8f42860b20cc23592c11eed0ace553884b14e9083633c867f05660d6c10641eb906607aa092c83325825352020c041024a187a145cf0128720a2c4a342f195ea0fac5a34149829217147884041808e010474d42918002122433c867b1e263c24a1e9439101238fa139c87714cd0956000848924d21a140cd8e7084a3096c1af414982960524783422f87e613ea114c06300ba1582113c8131c2904d609a8f151dc60644785421ba3a6002c1c687e12f4d083e40a8e1484171a645294201957620dc55741fd928e1acc5da41fb80f212b411941e980c6018443640a38e121be415f835b0145078e94c80990cf238544f2812b06c20004244821f287221f41058685248905c619591d302e20e320e4cbd7013a36420dcc47317ad067ea8c8a2a832b144431b4007800e0c120c9c41b15120cb4b4e8a9282ff33e42118d4c827350ac09c41718fc25ca41b1416f8f821e6419594c082c306047fa41438dfe078c117410f8ade166a061d023018643c2084d5671cda3c240cf8ea882075fccbdf4101aa7e0eda051d547014503d6395874f01d25b3a049d311012503c626a914080cb01947de818f20b503ae011849c81271ee49c2938c810b01bc039956a80af1e241cf402b89762dda00bc9fb02e600aa009c057010a005c00983af09660ce202bc01300ae177402b85890126004cbc2801700ae0214afe8a352a6615ac98884e3005d024e1d78016810b004c00b83af2f0a1f8c0998b731c29015e009801713360eba028d0032106064c88b40318fc62dca00fc5e30b81005e009801f002e00c40eb8250808b40348728187211900c6009801f041e005a010c37510722a9200bc013002e5e1400f87fd02de00bc010875101ea00c43f181330ae6477427a9257114a05c40ba84af0e7e1014438870f03c64b4a018c4b30fc604cc3fe856b0f726114adb88a5082a12bc095888d2e1a032408140218042590400f939b0042004c00b9785005e007c0b784b30fc615ac98887b9308a177c2f08339114a0f8c20a85ab1382161c30488b700ae12440588b8d107234d45418db91af638246418b71283207a427487af11ee4ecc17886590e36389a010c013003e005c3f181330622043a00bc017002600c4990802f0436007c009816f0042005c0d680310b8212d4990802f0a7e1d44c2293fb03621ff400680450a56102a022c02f082a1a3402883e301e2214441f8d4d188233e405e8e56802f0a4400b803100264c840178751003e05bc010856b0f7201141e596b511360f3c205852d0b1d011600f801302de005c2f085df27360a440108031264200bc07a8751082a04ac2a48045001e1dc412d8a2f08c6024a00bc291003e004c0b78031264200bc07a80212622005c20883cb039203c412a85290212196c0a14017a7364c442b587510ffa105409585492fba04bc07d85c102c2238c28784ab002e1b44100403180625904009801f006200840d693fb021d00c6010801f002605bc148803127324a1ca7a92930e0206ec04297bd102204c41e088a925d502163ed880d0ffa15ac9cd89a48063004c00f816f0f722044148801f101a008401880130ad64c449cd808507965ad41e78acf0b1d021620a813102561a940428050812703c40804085805e1ff420a966d00ad00c6009801f004205bc148802f0dd205fc01887fd0ad64c449cd800d11c6024c208817307960f44b75870f2f2e02143b480ea810b021408485290922338c5de8a4703f9024e00f8013004205bc148802f0dd205fc2b588e3001a4e6c988880d0ffa105409880930d4a490cb3685c1089606e40ca417f83e248b41a085c1273601d403687950fbe12e499c802302625e5c066898a806300bc40693112736594ca0880308043007c009802102fe4c840b7802f052207ec10dc549264507ee1138b5101021ff40fd821b0829089e038960d0fe1086e10d8373087a480210dc5c10ea214fc2a487712ad214aca5783c90a1907ee3a88b5126421ff4095854903b604a42e082290a56118a0bfc01f00421ee4b20802100e258343f8801f00261ff4010807102de2044113810f8b824a7c3cb87df2486238a010c01f0ffa004c010932123ba05bc01780f50942043c0fd82cd02fe277a0fdc1f1068216240e281c30f2a) (ReplayFast.packedGroup 6 0x4c0b382df077e373c3ab809d04f25ba420681092dc9027672c8013067e364c2738ab9156a1fe42f6821317b25cf439183ff013a058c282891b124224ecb8988a70bee09b413481ab035215a42b3885702820452063c62f1066031a084c72b03760b1416083350b81031e2f6865302ce11dc304810b2fde2114af28cf91a9a031c38f810905a9042e2f6865302ce11dc009865302ce0cb416f87f9108a1d5caf28e570aa6139c085969d2dd231041088bd68217139c38f840300261fe43048163058a042c20681c90a0a246c48e893b132a5b443bc880a8217395c67c80132d92041c6208211042e2f5c21282792f96046c4e041098ef24aaa080c845164503a64248b4a818f35342468cf8817f2934b8492c2815b363c1578c3e802f541c00b40a38e5609d41858a6127f1026600088030baa4db2044d28529cd02162138ae6808f0ac4b6340418a7e2d92001c023000500fe16b8142806b1dbc1d3401d826627b200cc23113e900460448494801b0a6c0f04003803a2342000c0012c82078a000c00100820422000c00d000212240238a8d01d2078c26e84ff008219ec33e800301323c64265808502b22ee48fb80790b4600441398a710a7e526478784790916241448884a9287a093c4438246802300340008489008e2a34042800323ee3b8494a80991e3200d433c820d279a00fc00084890006026478c8085001a011c546820d279a078c0208bb90e6647dc94a8019006a19e433d867d0c1e383429f94990022369a00cc00301323c640008489001a011c54684ff03c6010433d867d017e2c1400c853f177247dca4c85a31e1e56cc008cf0f001a1e543d082030b92148caa280108007011c00680010912028c0208a8d010a47dc01a81e3177213740ac80e900f208e433285a300060004244800d151a13fc3ca87a10cf619f405f8b050a7e21dc0c280ad29323bd42e495b30932004407c8523028e020c9b88e96815b003497740a38146199401a40a3801a00042448047151a010401a808523ee026400692950e923bfc59485ef1f5102660f186790cf60eac0a44085801a0062023c00d008200d402380190002122438387a10f3619e404280a31cda140404c89310c1e04040d28f0906b617fc9e68d66814700340208035008e006404286650082003400087070f421e6c33c8099160a14043098101033a39e41ad82550bfe37fa023c0350082003400c80471e3200343a48001010a3a2428086651601021600691f72caa4a540958616808f078c006801900822ee401a94cb2fce0d848f58616806b078c020800d000200d42448f13000600640ac80471f4e132c04284ff151a13745dc80e923ee168c03c8ef90472028c76c804302764d9c43940a38b4600340008ad900223e8c7cb80832b66148c74f4085801a078c00c8159008e3e9c789804109ba2ee405180c7010a02b2063c4dd001a1c0437c878d2936597c9908b66815b00340f18019008e3e9c05695792a810216001800d000212240748ad12a6e5774b2a80791df2147474f8289047202140ff9451067e49a40fa8f2a815b0034000848924d20902051c041001a078c00c8159008e3e9c04c80bf01621374789879b0cf219ec58280ad1d0604040cc809d1ee607f44e080a2815b010400681e3003205640238fa7160a02fc26e8f1301d22b44b2a807910ee270404283572a81026605886790cf635c43598d72808f003433c867b07561384ae39540808300343ca87010cf601041b0882301320494023854d018d011e020812502161c043ca88230132013c38380490a721e84452800d0bfe0d8400080470a0207a40568e8683d301040f486f90e0201740278707009214e4031855b0ee200343d08795114a208c04c85ff06c2013433c867f287e0b3c1828290824b1c040278707009214e43d08795114a07a40258edf1d463e6c51b8fa882171e843ca88a503d2013c026804b001a19ec7d38f3f1f2e176c10540478cf219ec5168a290d66289a020c00d06c2042c023870100821e5441180990e0e1e8400685ff0df207ac2a287710622177409241eb83d614f438087951046026433d85dd043e031e41980c6843f1c043ca882301321c1c3d0800d0bfe19347d441eb8e021e5441180990e0e137400085dd03d6140410f88bd2bba230210fc6790cf608ac744410b8cf619e4369821f008102b6960882d082d011e38080410f2a208c04c800d000200d437c867b0cfe3c4c7d1810b000620743b085451f0202b47cb80470986087c7d38771062225e47b08f3f047e051c3f686c4843f0eac64441e38f3600341db410b8cf619e4369800d04563e9a020c671001b010408580810019042e0068041021307a4027804d00961e543d086790cf6229454e838714b2293c5288a530d665654a1e400d801a01043ca87010df21e344118226801b042c00680411662042c006824d2532078c08480412aca02c438087951046026400084890cf20cf419589e483c7087c085c10b05160032085c0410f2a1c0437c882303c504262c4800d86361be43c6881302120c6c09584070f460104006927306c6088c18987950e021e843c68415067a208c009810a862704ac43e422380e22d22084c0410f2a1c0437c88230212078e3b8802e82130034020960d1c9d003637c878d03c6204c19381e300820c4c08487950e02)) (q (ReplayFast.packedGroup 6 0x1124456823106ba04544228bf8822b168c985884511f2300c42f8115183e4d842a280b0822b482c42581ec81d3112408a88ad06ba04b417d8bfb180a4c2c47c885f264230640ba8c213072482cb2981b101d2106c0f681d323b105d64568bfb0d42539a096c46908920454456835d17162db45ea83a3017a4e645e5411584620be41ae875b18c65eb439394e108a24e644149321292215243c483e310221084220860903da105419f8115025a05d416081d3049e304c5f88b6302ca18b2127c2fb174610bc1848ba082eb05d417d824f0c7208744288b88849f2e0c5d58309175d05d60ba8851183d05d62b2863902ea08745f7417585aa34fc5b0412da9ce0bec55f8ac706122b0a08ac75b1052110426f949126424e643ff84f52db205d408a9443025a0a1a118c00906ba0a4c9cc932129220b44826824f0ff2139c721822d045f2d2ca738ac5045e2082004d32127320022050d0af2316169c8c34009a9220e1c1bf80090ec20a4c40293b50eb620a41de842108820d1411681ed29ca0284138884f04610d1632983450cc10e1e3b08387071718c4149423184622cba1c3c85303d90dfe3b0931105250d76a48835d276a214c990822d109e2bb21aed321276a0d7457583679c8608b21aec53f276a1d6c63187890fb60d74bdf97ad1052108422083e3209a18c40f68851194a2fa46658cb119aa2bb4138897286bb318c3ed835d276a22b467b8851006e2bba1aec80510960a4c42293b518c61f6c1168aec852752441b388ad0a3a0dfc61d8d470526390c1ba83a306ba0e1c5e8934d07ce0a7c1c5435d87460d7405e838ba73239421c3c3671c660dd44568d470a3a0a4c19493b52cb630ec1c38e5129e208b45aa43878a421e1c9eb437f8ee60d9e424932110a608b4bbc40ad8f821f5405642298092013c550822886c3201cafb42939b8e4ed467940878526021a1aec3e51929021e1ae808715f50d761f583fd010e2b6a1a7c01315c10d262e083c10ad660849c7434385f646121a0c83f1cb90bfebdf838080770bfc429803a867b07b445793112642537c2ab433b875e465a19cc789164d0cde07188eb03ee14c43948110866b0d4c056432b8106142c0fb819900d50c9e19f80128637137c4d74313806e059cbf0801285d7577409295a085cb07140e1952105ca0bac08543118bae16cc056430b8bd61982183c0130ca619ac2e08037072250840b342418722019a053c0510ce1011e12080a7008d04e609c8980860b012c99842ff8ad61ee40f042e98882004c05a87db10c5019e033816685830ba41608d611abe213ca708d5c85d3357c4288d5a859f06c4b7442c1908a357a15cc15516b9006600c840085632e4c0efd4a703bd0aae15587b90c622054158840f00250ac615585dd055f194c01b42ab8c621ee440887350dee20549a994e10bba0aac97d8009165a2c841ba8ac516861f243d686750aca1fe41f182af15ee103ca068adf29f22baa157c565241a5dcc57542aba9c20792033c01312aa019a137c22d02cd077e0ef826e854709ec58d42a18386071422480cc8537288c18a42918cd20142145cafd08462bc2139c7c12d0d09be5f6842317f909b623292ca849f28541a7826e84631fe41ba8b0915da2d3417f84e70e2a25a20f2c38103c908be38a872315890796c358b5a82e7103c0bd40518c62014207ac0f52ca90276181822e80330f8c9fe801880e70f8c9fe823080a3194c04e939929225e14028807329be151401b80e903ca2d3c5778173164907964228b4d15da2be458b86df164503a656b884515a901ce04e80512f0a52449cc8073049e09b4c3680e910822bdc57583eb061105ce58c86df15f501d636f8aea80e7027431780510ca600dc00987c10fb64e6403987ff0ad60794095976306a20d4c268927b09b101ce3299321045a0952028d78529224e64220929314424a44aea91fd058a05cc3c49639147e014c3e5807500e661440a886db0a225c8c12a807500e61b6c00996e5282e09cc293805108ba4072139c37514262a7c028426d95ae21045694269909e2c8212ad79b0ee62d52080c1011649093ebcd8374818f1064051841a813b093c063809d0c46192a127c0c7013a549a063c623013a20cc045409d817e18bc06385ed0ca6182404e816708ee27c496c83bf133219242748747049e26844cf899d124e239493e852525e225d424f8785194e352c2e0811f0cb9093e9b1883925b50006000876a81eb000407a416f800205ba126c0010675091e0008396814f00040534241800212da11fc001057108ae0008306844f00049b6422380022d4a10fc0011655036e00080da8427000427b421180021d8a106c0010a25082e00096ce840700042e941fd80020a820fac0012fb907ae00082a283d300041c741e380020aaa0f0c0010d25033e00080ce838300040e041c9800258da0d5c0012f1d067600094be83330004b36416380020ba20a4c001269d051e00085d482870004ada4141800253fa09dc0012a2104ae00092fc824b0004a474115800252ba085c001072903f600080fc8213000438740ad80021e9a04ec0010bda031c329860910060274009816708ee0cb497e82df0f860efc009832d0ff22c741f784e70cee1d0441c8cf71b9610ac9b1899d24fa21bc0b1969d2dd202b45ea409d8002200c06386530c12) (q (ReplayFast.packedGroup 6 0xb8457c840f124650340f98aed04ce237c04487d909a50b86bf288f726165e1457642d590a609a2168c84f162d09a619e8b3c82030404591826929c2214458f401787b6005a161c40f2d910b06429833c84fb19b413e42a5900e0d84be4924882170a9408542b383e22dca151c84f069d0a464e6925f073109c63b0838080bb017406d4225875207fc00540db8fc6036a092c2711c0902b63a686cd044a4f62026c04d0249003e00780ac851f003c17440a7801e029a143c00f05450146007805084fb003c1484017801e005a138c00f072507ee00781fa821f003c0874095801e025201ac00f006909be00788b0849f003c5a040a9801e02a2118c00f061d08be00788ce8453003c4e04217801e0bf210ac00f161d080600789ee8357003c4f34137801e276a060c00f070502f600786548177003c23a40a1801e15ea040c00f110901e600787f680c7003c3ea4061801e1ce202fc00f0db9017600786d6809f003c360404d801e1ada025c00f247101260078078808f2ee4147401b86c22ee491a400f80be017400781db00925ad2007c231001e012400d805f00ba011c0ed96b4808f004c32997e1006d003e02380810ca60124026801b00be0174027804b00c2018c00996b5226a19bc33682170b82003c0b396e5026e0c6442380bb014206aa023c04d017a28f400d80130102194c024805f00ba013c025806100c65ad489a866f042e17040078a6502ce2954b728645026e011c1da8319173902f604086530092006c027804b04de30a4b5a4081809a09c2024c04d00ba018c024855f04520302024c2150402013400d805f00ba018403180130f82085c0078049079602042ad86330ead020600d80130f82194c027804b126e020433488130179020600d893700261f0432988190101085e329804d003601740318177006e0c14af485730cd247a42ad421583620806143805f00ba076c143801b009e012c329866f0cda170412040c1842e01341f88aaa817b17040b340818462059a026c081017a0132040c01b0102194ca6f854523fa00e622080388093017c02e8049009601840318a3f001d0206060804d845e09f453e8201003609f41178a7d03a602040268049009629dc3a79773144a29e41828215049e4402117c2b30ca609f400d803729be08ba159c27d103e08ba143c04911ad09f613e862b0036004c3e097be84fb006c00987c12f7e017402f806104fa018c00780490096070c00d805f00ba013c025830703b509f600d94fb002504de21f813684e3287c159424f94fa29742e68aae842f214c41e8a80842b27dc54d8217143106ae52a884914b9011e3ee843b008d04de09b8215035502f64028833017908be55788391575080697482008183211442580b0817b2acc4228aba808f0ccc98e401b8036017402f81db045e2744031931129c2494c49b855a8037093c210822f13a21ff402f805d009e006c0308063017a03044d982710e6a09f490a94072f8e1a2c40b84d9137e1e244e789ab022a011c19194e7063a14849c589c2808f09d415e82c305c2011a13ec271018208bc4e8805f00c25f1c1d6427180c2030402f83b5017a08bc4e8805d09b249e418f40c18182093a05ec24f017a030622380c0817b09c44db83e3045e274402f805d00c2018c4d9827d1352104c4d5839b0182093c53b8449138602f4a73427d936609c44db824f261623dc46980c114ee11244e1844329cd09c612784410181093e06089cf23fa213c4e442318bba0c12117c845139d078e31d92f0813f20ccaf24087a92208bc456835d010e04b404f94e7169a0fd457c409f8eb60d74074822f115a5244043812d264208b404f884b187d027e04f884b1ca9027e04f884b1a95027e14f827d05f223dc22b97fa810f4c8404388510459021e9da835d045e22b4a48875b1052208c3cc80e9264214fc3ff83a329ce108412794e7010e0f8c04f832903c64dac178852107d62d3a0f1c72b2986527c13993bd2bee08142a295c703da1dc433081e309ea18da043c01329ce04541188087049f21145a780bd15f508c60968230845f03a41ae97ad05ea5f1c9cc949107c6004ca738115045e08c65a680bd15f108be07497c7002605d642894e1067904b652b840307d2352a08ac3a307360d3a074c0e90a7e01f2074c293262201f608a9491025a0f8cbd680e9071601f2074d39906ba04540049491025a0f8cbd68375074603a40bd81751c860f9c697417596d22e1c9658bc6825b4c840ba8367273205d4096800906ba2bdc3028b2d160e1fe4273822e82eb04b4990811506ba1d6ca709399105211044358055006e21445c48d0306f22fe2096c0e906ba4ed41dc92270fb204b436a834b24ba23dc46482312dee300c14f8d82825b4c8408a812d29c22144116833c825b0d7491387d9264203a40048e43045a05d45a54115a642045445680e906ba52449cc812d2892093c4258c3f053e3952127d39906ba08b4118d4e7053e2d32096c84506ba03a408a949127320e8c0968851045a2d3c0bac29f29cd04b61f583e716da4b2c5e54115822a211408a9321115a212c1168af8822b22b46828b8b06ba22b49cc949110d62fec3a284cf15f503a6aea88ad06ba112423480e9022a04b44228b6b07ea4e645e4412d908a2e2208ac0e908920bec08a88452642305a08ac2fb01d2) (ReplayFast.packedGroup 6 0x1dc09387df046609cc15482ee808f004c1988215246a07fc9de40418002568400985170016577406e875d0ea600c40d9801f03ae0fb200fc01303b602ac32984d1003e049a018c0310026009400095a1001650cc8988041047900c60098025000256840059433039a08f4018804180820712021d3a105ba5a12020d5a101ba57743e5814d0ad6010405595212bd6077a020c0770bbe0202018d0ed0306468a012c00b0002037401280310266074c09340258016000406e8041219a06cc012404180025684005943301ba00c40d99131047a44ac0f883bb0266145c348829510d2049cbf78653294900c6000800b01ba0714012c013004a076ca4b82b8804b194c018812680170004ad095dd0e6e020c06e8013036e06fc28b96e9004a010402195210896011c112823d0a7614cc0f5804b0015011eaee95a10e6e0842021c001036e57740df804101960b92020c001036e5684009813506f63c5415683571e9e11b47b14025854214fc1494001809e00040098025219a0e841ab847121c5009602780df02aa076c00081b3036e037c0098653024e009486d80412bd600ca020c04101be3bec0db90ed0ad6036c0ef93d1081e5ba418b8545032501060d98240806717741a44025809e00040db90ed0026113c22a90e906ae438a000c04f01820e8400083570025000601980c101660104000804f004a0e8402181bf0b82134429885a301e2052c5458013037e0d6c0d085c10aea0af407b81230d2e225c46180c904760cdc0b040338082000401281bf0066011c2e087df03ee14c4921933b2b45011e06080410002010e33080b48067030401281bf034203dc059804101e2052c000816d0b4e048c44c88eb127200cc330813e8083000406080b315160e84012804f042616340df81a101ee04f41608041006611e426180430b46048c4488895120e24240f784a509fe147456740438182013c1d0858d1516011c109404189ba16d40fb804111d5000606080b3000201f2019d13d03024082000c6ff0dfa194c0008033045a019a019c6fd0dfe000406580c1004a06fc0d080f7009e0e84009835b057a0cfc545812102c2030401281bf0dfa1bfc00080c51516013c2988545028617040cb815902ba11c405291468003030402783a100260d6c15e8025037e068409e80f700860d4c3e0833f0ca62a2c01980e30b46048c44b88c301920334090802300f605840a1819701ae0004123834880fb194c06080b315160e84012804f00fa004c0df833f06b6068415e804301ee04f407180330b46048c44b88c301920334011807b011e023409081610222050c0cb80d7000100ce01c8066800309140198891112a4b5492784c10002156c27f829908da3fa2000c54d0002067423891368287050416d4121827a0dbc0908897117256a4a2081970512050418b40c9858e0b9c0ee816080fb032429e8013028601f42a285170525050e06083a1004a2a2c0a183c928b50326329802506d2061c1ae80cb0192019c0df806b0b81061e0608a8b0742013c10987dd0fc6194c03340c1836e00960098187009e40640c09131036642d40c691a306a60d5c8ca80c106d20dbc8b6804f1f06055406f82d1248227f416e8653004a486cb0a81268183061c0279019030244c40d990b5031a468c1ab919506b64564122833f01ee23bc3f787ed236a46ec06082d188de460a0b0c1612205061e0c38012858344e40c0901e830f061c1d0804f06ae116405942bda1f606047f841a19f9206048554187809e037c0aa801303b6194c09394f5034220747c280df02aa076c32981270026575c0d9818702aa037c0ed81b302f2077c120c5dd01960d220d0d027031a46ac1ab84592339061e22c845308ba061c1ab90b122f227f45008cd919f205944228ca912aa33ea0c3d1912d7a4602061c0c31f91057627089ae829f462c22a919c81870634859404f8186041406f81b3009e0da40a781b714b60db41b881a102b60af47fa818720ed049e009812727a200da0a7d051030e3f22093c013006e019caec96e9045a064a027c105009e06dc52d404f8186041406f814f02ba076c32981b3048226d482885a3103a03dc0938897113223f447f864f02ca10d422c845d058e422c02796d682bb0574082414f820a053c0aec15b08b206820a7c0c3030e041406f81db0ca606cc12089b51f92168c40e9587112e226447e88ff0c9e059421a845908ba0b1c0d08fff009f013c12e80792905030e0828fd720be053c32981b321460b0406185dd0481053e0a787310209053e82f8fd7020a053c0ae90a301860b060868097002626d419f85a702710af6a4f86ac833b58d4aa94035806a58fc46d819d2a4507be23c84c3091500160f7866722e2413c85e9189000a466a147c5b9025509c60aa8048827707c42ca858506a604ec1c2925a84d30004a3b4147a6b6051ca6f9377184d051ea6f937704e2051c1478217002609a466e939907ea38a2147d4df1a5d09c610b83e308060fa413897ad051e34ba138c3e3042e004c69993a7158109a63ff81e8828f085c00987db0ad6051a10bc91704d102ae10b82750e6e2af415e80ab03fe0122133c34106f907cebcd81f32b7a0b020f9c7b903e618c416041f3900a0b54044c3e305a2139439e884f04e22d6c97d8811270a2cbc37b8735168a1fe456386750606)))) (q (q (ReplayFast.packedGroup 6 0xcfc0098b4d15da539c050895727221edc269408181020d3a050c1f3161100260048761005e00f40f2809d8026020613e807a8013020401e88530162028400997c730ba05cc0048b971b56343c04e8d548143002458b4081a73600f2030d3af283201845eb403d90921d843ab803d250e4d6c3aa92932f0a1d84427934b1322395461f8cf704da0a7a01ec7610eae5244bc287610eae0204149803c81031d849cc8756807b1d844c78757109e30fc67b8dcb1caa00f436f8d4b02f61814220840d01350086040827d2f7a5f0c010827d014205ac05b81ad016902de2a9855525c21c0c38686fd0af247ac2b980b70bca01e405e80bb0f320e7447640bd8e061c3405d980906361afa05dc137110e095c10c879903cd02b667c883319ed0206056808103aa02dc3138a16810302d433597bd2cfe020450b40b78af247ac2b998032932170205ac5dd014d02ce0e191f5029102b6af4862325c247ac0b5870303765ecc05681f309e102b6311816b25c206b40978573002602ec2eb80a6814b0cb483e4027855618c43388155004d01ae07c806a80db1f0419a406b86221f2a030d7c7069d017e056819e80af02c428c84b080a7014c8769019031a468a029c053201e06447ea4053834a10c2024c013006e53ec30281668037012405e825080070cb4030801b00a6381426f800301da049483e805706bd000ea7d817b000601ac02f401ba9f605ec001832d2476006c1ef406b80a23852030d6c902f6000c9308439254635dc141805307b605dc030805f024a06b410d406180a6381426f828329f6005c401827d0c6e018429f820113d212f202fc67114f5015e12d8270802f0cb43e080a529f60cb400b83df2476000c00dc1b100ad005e19687050dfe005c00d80790166556c19680b30e0a1bfc1af825b0ee1014e19680ef01660e2200dd4fb1c29005e00b94fb00da000c00d815702b6014a02bc0a71c29014e1d28e1500a21cbc05f401b802e09fc19682790bb20d7c0aa964909b1005e00b832d07be48eca7d8003100605dc0d880a70236123c095819500ad005e19683df037648ea001c32d0f82200cb64801b2476005c386828500be05642c480cf0b1a000c035824709ba17acae8854505c6014a02fc01b09ba0cb43e0923506ca057c12c804900f2278407685eb0b1e017a00dc32d087202ac00d858908821f0410740b384ba23c200dc5dd088253ec00d865302ce02fa055d23506ca0964afb401b865a10e400d4085851610ac04240a9a9ce02a42148af0815310b4a7340a58ad60782045c139064e1e72025c04b0116387a022cb9f08de011204fc47f0b31024e04f82f2811b002caf7823c811302340444087a44e1f64043408d869e21140ba8ae281130a8c56f408390a2085a013c7b900f61ff4113802709ae0ce2040c07b0025009e03d811d004e15c4049407b8f82204439383810106020403d86530f82204439386f72fae103c01b92871f0a2a92041c083010201ec32987c110221bf437b97d7081e145c3fe8037250e4b84044808d109e353404e8e1c811b07a40dc40898f820bfa041c0830f761f044088727070213e2041c08100f6194c3e088110dee5f5c2079287006d020604087c110221c9cbeb840f00f64e145a18517158a020c57587bb160e2bdc98588f701122c54b4c867515ee4bec9908b2d06ea04043d691cc811309ac33a87fb09ca136caf38b572922539a041c7c110221c9c04086f707025dcc5ab408180f61f0440887272fae1eec28b8381109e2d6c58480e9011101ee3e088110e4e01ec03ec047005d01ee3e08aa880cf06bc00040659c86085a02ec05d01aa584202ed04101b23eba027c639043901363ff80f4809720cc3254039845a00e2023c14703d9010e13b83768063055c15d4025841a082a00fc23f056d003e3c893048017019405b40018002568400f82ad004a06cc018800b1e2a116c7a7400b8062000401295a1003e004c00596e50f820374021800f024e194c025804710d22d9a025d5a10366145c358816f02a61982023c65303660544a4f830a801f000400f8013004a002c0188043010657743e08497277e15ac24985b9001d010ead080132dca1f0404180dd2bba03e41a98043026615ac14781e10102093c0ef82212d09010e07c80dd0f96049c3298be32b42577439b80dd04220cac51d80a88063000401295a1003e004c0d9800b055a0a441ab849a804b0004ad0801f00160374aee968b038a009406580311f0646e402181270ca615043ae810a80873e0c06595a12bba00cca44832b0b810106b47805c8063000406e80830026002c0e2801f2b420ab428b96e52bba5a2c01280cb0062194c0198126806352240ed949702aa1ac40fc87992c5e0fdc2a0814e804b002c0e280012b42007c00996e50a2e577406e9521004a14f40ed94972c1a055435881710f3256c40ef402580160004ad0801f2bba1cdc7c18210803f009400095a1001650cc018801f008601043ff81df1f05010e0008031003e5484ad080130a2e1d443ad875680835774a9084eb2b42004c06e853d03b6525c0aa82b6803f010400095dd2d1656840098517004a002ca1980dd0366010c3ff8efb1f063dd47d2801f07765fbc0eb84c92949010ead095dd0e6e004c02182750f82020c06e82eb009a13b4198804702aa03f40ed80ab0ca6) (q (ReplayFast.packedGroup 6 0x15e02b806100ca110400c80738eea0272030c0991036194c039405780ae0184039c0cf010d0186a0f805781ba01ec0308081292201cc36f939900ad026641f809c810b02b44228084812f129c84b818921d9025604d92908127207c013408392da020c41c809e8113184c049405f8da201e2017c653002600bc067404780321774023404b812e02c405f805f0096537c080802d01120064223844901324e64a7386df012902c602580bf00be025c6318019108a0fac3ec87dd169a2bb41fa844929cd017e02f8216812f2be442280968153281405f8a050626194c013407588820062031c331065e018c23d820080334d6495994f52baa5e1441391fd00320024329803702022c5457b94e700ea2d2a023c047014d026e2208019940e0024aea80190fba1f64302881f06ea012c422809b08825b94009405f9096214405440198fb6207c00c4059859e5b92010c6fb0e160afc05b401980120dd44228018802f53d40134011816204cc09485a3017a02843388021035a06d40d994f5017e00d4009854510f215342a987c100be033400b8f83236a412c8dc93bf271e0164497887b0022406402995e30276151a008c9dd28ce576c008826901d5005e0da94f5035a04cc0ef80172dca0cb405d891914463812066d1c701ce207442280cc81cf46d43f787eb232a06ac8dd40a18142009a058c0b1017b194c72194df004d02c600480bd01620dd42a28032817b02f48558edb21761fbc3f590b1217e056c13095d303d24ef205ed0bb039a199c33880b1028e02f200cc019131d02b600c80ac81c700641fc40938032024a06ec0190525031e00c80c681b7006409640bf803202fa06cc0190901035e00c82d881a7006424240cf8032059a04dc0190135016e00c805a819b0064b6140cb80322a22064c0190801031600c86168183006454340bd80325e5205dc0192e8902de00c841a815300645ac409f8032352a04ec0191c65026600c8aee812f006457d409580322d3a044c0191631021e00c8b54810b006467d40838032353a040c0191be901f600c8cf280f700646e34073803230ea032c0191cbd018600c8d4680af006472840558032107a027c0190c6d012e00c8254808f06d41314045808a3b8c0c78e6e808b06140cd8e6a80830064025403d80322df44228b7a80770064132897b0c1a2c9201ac0190ead00b600c80870525009e00c8e14803b00644258b0a8033006404080270032214403e4019803a009c00c8851008d00660138341005a009c0f68027013a2ef400e80b719061c9c00c87fd03d2338c53789d305be18d47178d7b06f20b0c616402d90a2007600c939b07b200d470e803b29f635340b28027016200b43fe803d003a14fc04281e919f1007601e802d07b200eca7d80351a9a09ac00c939b1c3a059401380b103a61c9c04e807300f618243e088130ffa373402b82d327ce25146c888a7255e06a4b8d80610786025c620842102fe0c843a980db003a171c1268355012a058c020403d805a0f6401d94fb006a353400c939b1c3a059401380b103a601ec6fd863927ce18d46c84035804e1c9c01d807b013a1ff43a791fd007a03a4224803501de0c5403b86352cbd00f600c80270e4e00ec3e0881318c61f748fe94df00f602c4016809d273621f4074804f007a5dbc5a881b10089013e05d8dab0c72367a01ec1d3116e3fac88a8355049100b6016803b80260062016d4fb004e02c404e939b175e006404e860f107e2f5ca6f91fd007a108463187dd003202749cd8ba3175e2e240278b7a8033006404e802d011202dc04f931102021f6c63180e9013100b604f80190202009c01d8216803300642108027042e01948fe826680334e6c0418065004e085c428802d0aca009c10b801904ce027456383e70772009c10b874f0206473c30480e9015100b60138055004e085c00c80bd005a040c133402d8112009c10b86390032027406080c507a220fc8fe802d159606bc9fd80c929ce0dcc1a140c9804e02743a980e705ee49cca868346818b03044068089004e085c31c801902f203141f0827f013a009c0168373024a2e72062c09d004e1ff43cc8333005a58340d3822b040e0d1a060c027042e0064b408266817b5f8400cd39b0032020e59780270105006604f806508820274393801901d2111c05e807b0c1215940138217013a214405440bd813a1054c2240a995f22bb45638b1704d6497495a81e280cb009c032409d813a5f1c01380bd042e4c44054939b011202dc5918b2f161218e49b08945255e404457c95af29ce5cac2248445022a108c19d409d804e027405ed7c7002502ee31f863b1bad02a6be380a9004e004c04e40a9a9be5f1c013801300c902860a394df1c8502660508374810b074c14b8423010a18643164085907e3642002c0050cbe196c069401783e201ec21094f5026606b404287c10ad605ac0d981290b46385432985dd271e135c3ab804b04de1534049861300be077c04c96e9002e16f4a17835708b2411c8ce900b2332207407f405f8462017a042c0a92e7a021205bc851067e004c0138216813f009c04ec267042d009e3dc8026810300241ba4027a72209f49a982ab004e027c2cd403d87d20ffc5c4402f83820082004c84f0ec200240f280090ec200bc04e803c8013286c004803d27325e14a48851d0102) (ReplayFast.packedGroup 6 0xa6386870b001200dc08a804a804700dc1e4844b04ea02da00ec01d004300240668026803b000413e804905220024006870d0e0a1c2c37f802f03b2009452d808101110006000827d00e5006e0e68015806e020c01f80410652059414b80db1849001e0048014800300040038301000e000407281550012194c0068013019e0204b2a8079015e07fc02f8023020200d4aa940018002029c00080178012194c00685dd019d000601b801b0f96070c00395dd0002005c00d925103da183c00e401b8036200c016401b802e05ac00d81c3023e004c3e0803700420044035832d005900860b580d88037036400040178012035c01b87cb00ae001e0048017000e005607e801a800f005c00a8009000e01f4050968b01c1005e0048081000d0056004800701022d42003c06f000e010c1d08015000e01a200ac01306a61f0401b81c3023e01b43e5400780de004c19f8009006e05540388073001a00640ec85a30042005c014805d202641248c0801506b2527c1da86ad22ae08e48b5828d000d0056874901300fe412402e8013001200dc1a6801500a606d4061813d18a2225444080b9058e000c225402982aa013481890db0052436c009803706a2527c01886ad019200f4869404d802600dc0c68fff1f6200a41a8949f00621ab40648ff5007b5a741658064805311841a64017806e055400480730042006400680710026177403c800300ea004408f801680435904038806f00e6055400c81d9004200a401e8013067e1f04004800d06b60d4c1ab804d1006016418a825f010a06d407585c10226017a042c01900260d4c3e080370396047c036c06b002101360048037016e112c0ef8017051203cc7c1904b232a40648b6915900d61304068824b236900f60098009009900a6004803705ae221c074921d2436034c065402180260d5c1a9835b00e600642b58009001a01c403787c1006e090c010806d0fbe021405b969d00ca021c06581b5007a5f8c11a823701d601dc014849d00bd00f6004800d006e00f4857915f22f20dbc01f403d807a023c1468fb105963fd2047d03b0596452a01ec037007a023c81f902f06de411a047c2cb08de459a043c3c930be05a2042c013067e002401b828900b2028c07f844b03be617c8ac904b230605a406a80068043200c01040738012024c0164071abae0024062800d011101be004800100de06ccaeb80c50067006403d803280df0004034d5d7018a019e05a80188093129c04b819103464172022c5dd0091005e22581df002d00e62ee856b0839006632980cf00720062021c045152900ee9e880c8806f019c32997851f0a033a016c0270037002403380470f8202f406b87990f2e00dc01680690076006c0389234803700b400480bd0f32035c04f80050ffe011c08c8bb90cc216440279457023602640398509010e07d4084801b016603b201dc0690012001401680cd089202f43cb879901ae4e6402380b7013a01bc04281190076010ca798009013a02f43cb80d7000a1ffc5dc86610b22013ca2b8487045e142414380e2810b1f041b18071854a080ca4f8661064a1562037c009013e1ffc0ff820503fa0a9caac80f080d300240668449017a1e649cc809f008e5dbc038960d16a20d8c83e80b7098a081436c80f480cf0024081802680b7012c064404dae7a031a025c0e708950126a498b72805f002400286cb005e05dc025403f810a20e4056403b80d2015a006c0fd01ae194c0858018800b02f43ed935f007600b4c1d803b005a4d7c58880bd01361f6c02580cd005a112401d935f0ada0014303804d039e07b404781c302320bb2002c56d019a02f43ed803b03da012404d8047005a11249af87d90fba1ffc0dd85fd037a06c4162805b001a00144738107007e03fc060400d8f12548cb5e822301761a3c00694cd053a0302002c067293e0012033c5590406001202dc4d70ab201bc0778203046a0012024c6010362198201dc0bd0fb6026c024804a802f071400b866d0141005e01d801700b600ee01d90ef237207140e580df0152063c0c5901b2132223c0aa8115055e076a01dc03b0ca6006403380cf015302a402540678076016e0e585dd0b8214c41a4403b802e044402d95d7007607b202dc1c50396019c15a86f3009500ee15a803b0c82016a05fc0bf012a012a08ac11500260472047c08f0a5a58e208ec095017d02260448040822b1034004800282230024066410b8072012a02fc5dd271e0ce42cc87c1056500d602f80348127024c01a4103acce00d2024c0490069000e00180348203067401a40ffaf9a00d207ec81f0069031e0638034809b013401a40a3814600d201fc03f006903e60fd803481ef4af401a40f5aff600d2079c229006903c6c04803481db381401a40eba8ee00d2074c4ad0069039e0cc803480f301e401a40e3828200d206ec8250069035ea6f803481a74afc01a40cda3fa00d205ecc63006902ee3b6803481631d4c01a409f8e9e00d204ec72b006902663948034810f154401a40818a9a00d203ec53f006901ee2a2803480eb0c3401a40738a9600d2032c065012601cc03a9575106601ce04a80d280cb002401a403b8ca600ea024c6530091018606b80e2807300e40674057805a03ca023c013009500d61ba884500e6015c023803480af015c03e838100ca390c04e84470031))) (q (ReplayFast.packedGroup 4 0x11200ec00b006a02da007c00b000202dc04a800f00520412007c00b016e025400496550102009a005c00700264f840168001001608f443e8208801700240058081285d002e0098009006e000483e832f03ae076400393e101920064006800f001602c43359445036a06cc07b82f7022e03e2007c001006e112c06482b0800f1c34382870b0002002401b8007003a008c012811501ce011c0ef800d000a5dbc00f803120fa00ac007844d001500c608a80470e1a1c1438581fd2f5e0d8a012c023004a02dc01a81d9006100d60048092806300040128055016e0f3413f829b004600240eb8031123203b2018c00900f100960118025000e000401a8031001500d601d80608063008c0038001006e004c83e87990e0a20ac014c27d004d009607293a28047001c0008023004a0824ad081c6804b008c003801d0e0a1c2c0008037016e01541e6827f004a0d8ca67821f000200dc166814506d6025401f4025804602dc13f8007003a1c34382870b0dfe000401b96e12dde094c012814503a20b240324023800e0074386870b001200dc08a80e7019a077a003c023000e00a2007c27b009e018cb20800e8053009c011c001001200dc0068023005200c41e98013014a08f405580508063002400680230e1a1c2c00080370896016c140827d0119) (q (ReplayFast.packedGroup 3 0x34002809f292a17ec3cc87db291600540aa907d016e02740e481f5001e043a00ac00b001200440069642802300b400b802d0002002c0088155035e03ec01b81ad0012194c01780cf026217ec0be81b103b2024403d8039069201dc30480f9002a077c05882f6802b0044086801b0015004601b8001001606b40e68047001200b4329802f019e06c40d7944520fa02dc06981df003a005400c827d0021007602387c10c124efa00cc653019e168c045400f809e1444a2b400b80ce00b2003c067004d0006003827d000e006400987c100024f02003c00700265ba40164007803a002c00380cb001e000400c81b504fa) (ReplayFast.packedGroup 1 0x17e004c0058007000a026c000800900060f2c06e400b800206c4010827d000206b40048032800b011c3e08001001200dc00580110ffe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35613 : (runProg 6 (evenMask 217) (s35613,get4 s35613 0) p35613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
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
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h104 h106 h111 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35613 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 (R u117 Z3148 117) 121),(R Z6826 u111 111),(R u1 Z6 1)⟩,⟨Z903,Z4286,Z903,Z903⟩,⟨(R u32 Z1515 32),Z5254,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2344 u111 111),Z5818,(R Z2344 u111 111),(R Z2344 u111 111)⟩⟩,⟨⟨(R u1 Z186 1),Z3386,(R Z7115 u111 111),(R u1 Z186 1)⟩,⟨(R u117 Z1065 117),Z4672,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u65 Z1698 65),Z5401,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z6010,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z424 65),Z3617,Z7418,(R u65 Z424 65)⟩,⟨(R u32 Z1196 32),(R Z4842 u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1942,Z5528,Z1942,Z1942⟩,⟨(R u117 Z2742 117),Z6294,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z654,Z3854,Z7648,Z654⟩,⟨Z1374,Z5106,Z1374,Z1374⟩,⟨(R u106 Z2166 106),Z5698,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2926 57),Z6586,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3255,Z6865,(R u65 Z29 65)⟩,⟨Z944,(R Z4410 u124 124),Z944,Z944⟩,⟨Z1553,Z5290,Z1553,Z1553⟩,⟨(R Z2374 u42 42),Z5838,(R Z2374 u42 42),(R Z2374 u42 42)⟩⟩,⟨⟨Z250,Z3446,Z7168,Z250⟩,⟨Z1107,(R Z4710 u124 124),Z1107,Z1107⟩,⟨Z1776,Z5424,Z1776,Z1776⟩,⟨Z2647,(R Z6090 u111 111),Z2647,Z2647⟩⟩,⟨⟨(R Z514 u15 15),Z3679,Z7439,(R Z514 u15 15)⟩,⟨Z1235,(R Z4872 u78 78),Z1235,Z1235⟩,⟨Z1992,Z5559,Z1992,Z1992⟩,⟨(R u53 Z2762 53),Z6362,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z670,Z3884,Z7734,Z670⟩,⟨(R u32 Z1400 32),Z5160,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u106 Z2188 106),Z5723,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2942 121),Z6682,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u64 Z3275 64),Z6972,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z980 4),(R Z4544 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u79 Z1595 79),(R Z5311 u124 124),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2407,Z5856,Z2407,Z2407⟩⟩,⟨⟨(R Z307 u15 15),Z3503,Z7294,(R Z307 u15 15)⟩,⟨Z1126,(R Z4761 u78 78),Z1126,Z1126⟩,⟨Z1818,Z5463,Z1818,Z1818⟩,⟨Z2680,(R Z6158 u111 111),Z2680,Z2680⟩⟩,⟨⟨(R u4 Z557 4),Z3738,Z7479,(R u4 Z557 4)⟩,⟨Z1296,(R Z4889 u78 78),Z1296,Z1296⟩,⟨(R u104 Z2060 104),(R Z5578 u124 124),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u53 Z2817 53),(R Z6438 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4031 u78 78),(R Z7827 u111 111),(R u79 Z752 79)⟩,⟨Z1471,(R Z5180 u124 124),Z1471,Z1471⟩,⟨(R Z2237 u111 111),(R Z5744 u124 124),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6744,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3339,(R Z7065 u111 111),(R u68 Z162 68)⟩,⟨(R u68 Z1016 68),Z4620,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u32 Z1617 32),Z5356,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u64 Z2466 64),(R Z5872 u124 124),(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u68 Z366 68),Z3570,Z7344,(R u68 Z366 68)⟩,⟨Z1164,(R (R Z4796 u78 78) u124 124),Z1164,Z1164⟩,⟨(R u68 Z1864 68),Z5492,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2722 53),Z6234,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z595,Z3791,Z7576,Z595⟩,⟨Z1337,Z5059,Z1337,Z1337⟩,⟨(R u104 Z2082 104),Z5678,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2859,Z6518,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z843 65),(R Z4178 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1499,Z5207,Z1499,Z1499⟩,⟨(R u106 Z2272 106),Z5798,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z3040 121),Z6782,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u64 Z3174 64),Z6834,(R u1 Z14 1)⟩,⟨Z913,Z4306,Z913,Z913⟩,⟨Z1519,Z5260,Z1519,Z1519⟩,⟨Z2348,Z5822,Z2348,Z2348⟩⟩,⟨⟨(R u65 Z208 65),Z3413,Z7123,(R u65 Z208 65)⟩,⟨Z1076,(R Z4681 u124 124),Z1076,Z1076⟩,⟨Z1712,(R Z5405 u124 124),Z1712,Z1712⟩,⟨Z2582,Z6022,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z431 65),Z3635,Z7424,(R u65 Z431 65)⟩,⟨Z1211,(R (R Z4846 u78 78) u124 124),Z1211,Z1211⟩,⟨(R u104 Z1952 104),Z5534,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u117 Z2748 117),Z6310,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z658,Z3866,(R Z7679 u111 111),Z658⟩,⟨Z1385,(R Z5112 u124 124),Z1385,Z1385⟩,⟨(R u106 Z2175 106),(R Z5702 u124 124),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2930 121),Z6594,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3261 u111 111) u128 128),Z6879,(R u65 Z33 65)⟩,⟨Z956,Z4496,Z956,Z956⟩,⟨(R u32 Z1558 32),(R Z5295 u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u106 Z2379 106),Z5843,(R u106 Z2379 106),(R u106 Z2379 106)⟩⟩,⟨⟨Z264,Z3469,Z7197,Z264⟩,⟨Z1114,Z4718,Z1114,Z1114⟩,⟨Z1789,Z5430,Z1789,Z1789⟩,⟨Z2661,Z6110,Z2661,Z2661⟩⟩,⟨⟨(R u79 Z526 79),Z3686,Z7444,(R u79 Z526 79)⟩,⟨(R u57 Z1248 57),(R Z4876 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2003,Z5565,Z2003,Z2003⟩,⟨(R u117 Z2782 117),Z6382,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z676,(R Z3980 u78 78),Z7752,Z676⟩,⟨Z1422,Z5165,Z1422,Z1422⟩,⟨Z2198,Z5728,Z2198,Z2198⟩,⟨Z2946,(R Z6702 u111 111),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u64 (R u32 Z3279 32) 64),Z6997,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z987 4),Z4590,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u79 Z1599 79),Z5320,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2415,(R Z5860 u124 124),Z2415,Z2415⟩⟩,⟨⟨(R u79 Z322 79),Z3531,Z7298,(R u79 Z322 79)⟩,⟨Z1134,(R Z4766 u78 78),Z1134,Z1134⟩,⟨(R u4 Z1833 4),Z5477,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2693,Z6178,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z564 4),Z3753,Z7490,(R u4 Z564 4)⟩,⟨Z1305,(R Z4893 u78 78),Z1305,Z1305⟩,⟨(R u104 Z2066 104),Z5583,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u53 Z2821 53),Z6462,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z4036 u78 78),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1475,(R Z5184 u124 124),Z1475,Z1475⟩,⟨(R Z2241 u111 111),Z5749,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3002 57),Z6760,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3353,Z7072,(R u68 Z166 68)⟩,⟨(R u53 Z1030 53),(R Z4640 u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u64 (R u32 Z1621 32) 64),Z5383,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u104 Z2491 104),Z5966,(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3579,Z7358,(R u104 (R u68 Z373 68) 104)⟩,⟨Z1174,(R Z4806 u78 78),Z1174,Z1174⟩,⟨(R u53 Z1885 53),Z5497,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2726 53),Z6246,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z621 u15 15),Z3803,Z7586,(R Z621 u15 15)⟩,⟨Z1341,Z5069,Z1341,Z1341⟩,⟨(R u57 Z2102 57),Z5683,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u104 Z2895 104),Z6526,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z864,Z4206,Z864,Z864⟩,⟨(R u32 Z1503 32),(R Z5219 u124 124),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u106 Z2281 106),(R Z5804 u124 124),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u64 Z3064 64),Z6789,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3205 u128 128),Z6843,(R u65 Z21 65)⟩,⟨Z917,Z4342,Z917,Z917⟩,⟨Z1535,Z5267,Z1535,Z1535⟩,⟨Z2356,(R Z5829 u124 124),Z2356,Z2356⟩⟩,⟨⟨(R u65 Z218 65),Z3424,Z7133,(R u65 Z218 65)⟩,⟨Z1097,Z4691,Z1097,Z1097⟩,⟨(R Z1738 u42 42),Z5411,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2608,Z6046,Z2608,Z2608⟩⟩,⟨⟨Z461,Z3642,Z7429,Z461⟩,⟨Z1221,(R Z4851 u78 78),Z1221,Z1221⟩,⟨(R u104 Z1961 104),Z5540,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2753,Z6330,Z2753,Z2753⟩⟩,⟨⟨Z662,Z3875,Z7693,Z662⟩,⟨Z1390,Z5134,Z1390,Z1390⟩,⟨(R u106 Z2180 106),(R Z5706 u124 124),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2934 121),(R Z6618 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u64 Z3267 64),Z6928,(R u4 (R u1 Z37 1) 4)⟩,⟨Z966,Z4508,Z966,Z966⟩,⟨Z1566,Z5301,Z1566,Z1566⟩,⟨(R u106 Z2386 106),(R Z5847 u124 124),(R u106 Z2386 106),(R u106 Z2386 106)⟩⟩,⟨⟨Z277,Z3488,Z7244,Z277⟩,⟨Z1118,(R Z4726 u124 124),Z1118,Z1118⟩,⟨Z1803,(R Z5451 u124 124),Z1803,Z1803⟩,⟨Z2667,Z6126,Z2667,Z2667⟩⟩,⟨⟨Z535,Z3726,Z7457,Z535⟩,⟨(R u121 Z1271 121),(R Z4881 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u104 Z2010 104),(R Z5569 u124 124),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u117 Z2786 117),Z6402,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u79 Z734 79),(R Z3988 u78 78),Z7778,(R u79 Z734 79)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5171,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2217,Z5733,Z2217,Z2217⟩,⟨(R u57 Z2951 57),Z6727,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R u64 (R u32 Z3283 32) 64),Z7049,(R u4 Z144 4)⟩,⟨(R u68 Z1002 68),Z4600,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u32 Z1609 32),Z5326,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R Z2426 u15 15),Z5864,(R Z2426 u15 15),(R Z2426 u15 15)⟩⟩,⟨⟨(R u4 Z335 4),Z3539,Z7305,(R u4 Z335 4)⟩,⟨Z1151,(R Z4779 u78 78),Z1151,Z1151⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5481,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2705,Z6194,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z580 68),Z3763,Z7508,(R u68 Z580 68)⟩,⟨Z1317,(R Z4897 u78 78),Z1317,Z1317⟩,⟨(R u104 Z2072 104),Z5655,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u117 Z2835 117),(R Z6482 u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u32 Z772 32),(R Z4044 u78 78),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1481,Z5188,Z1481,Z1481⟩,⟨Z2252,Z5789,Z2252,Z2252⟩,⟨(R u57 Z3012 57),Z6768,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3372,(R Z7079 u111 111),(R u68 Z170 68)⟩,⟨(R u53 Z1038 53),Z4651,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u64 (R u32 Z1625 32) 64),Z5390,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R (R Z2503 u111 111) u128 128),Z5974,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨Z387,Z3589,Z7388,Z387⟩,⟨Z1178,(R Z4812 u78 78),Z1178,Z1178⟩,⟨(R u117 Z1907 117),(R Z5503 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2732 53),Z6258,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u79 Z638 79),Z3823,(R Z7624 u111 111),(R u79 Z638 79)⟩,⟨Z1358,Z5074,Z1358,Z1358⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5687,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z2907 u128 128),Z6550,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z887,(R Z4242 u124 124),Z887,Z887⟩,⟨Z1507,Z5226,Z1507,Z1507⟩,⟨Z2316,Z5809,Z2316,Z2316⟩,⟨Z3072,Z6802,Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3209,Z6852,(R u65 Z25 65)⟩,⟨Z938,Z4364,Z938,Z938⟩,⟨(R (R Z1549 u78 78) u96 96),Z5283,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2363,Z5834,Z2363,Z2363⟩⟩,⟨⟨Z242,Z3430,(R Z7142 u111 111),Z242⟩,⟨Z1102,Z4702,Z1102,Z1102⟩,⟨(R u106 Z1749 106),(R Z5415 u124 124),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2623,Z6070,Z2623,Z2623⟩⟩,⟨⟨(R u106 Z476 106),Z3651,Z7434,(R u106 Z476 106)⟩,⟨Z1231,(R Z4857 u78 78),Z1231,Z1231⟩,⟨Z1970,Z5555,Z1970,Z1970⟩,⟨(R u53 Z2758 53),Z6342,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z666,Z3879,Z7714,Z666⟩,⟨Z1394,Z5146,Z1394,Z1394⟩,⟨(R u106 Z2184 106),Z5719,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2938 121),(R Z6642 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u64 (R u32 Z3271 32) 64),(R Z6943 u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨Z970,Z4522,Z970,Z970⟩,⟨(R u79 Z1591 79),(R Z5307 u124 124),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2402,(R Z5851 u124 124),Z2402,Z2402⟩⟩,⟨⟨(R Z302 u15 15),Z3495,Z7274,(R Z302 u15 15)⟩,⟨Z1122,Z4731,Z1122,Z1122⟩,⟨Z1814,Z5457,Z1814,Z1814⟩,⟨Z2671,Z6142,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z548 4),Z3732,Z7464,(R u4 Z548 4)⟩,⟨(R u121 Z1279 121),(R Z4885 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2029 u111 111),(R Z5574 u124 124),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2806,Z6418,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z742 79),(R Z4016 u78 78),(R Z7791 u111 111),(R u79 Z742 79)⟩,⟨Z1447,(R Z5175 u124 124),Z1447,Z1447⟩,⟨Z2225,Z5737,Z2225,Z2225⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6736,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3327,Z7057,(R u4 Z156 4)⟩,⟨(R u68 Z1010 68),(R Z4612 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5336,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2458,Z5868,Z2458,Z2458⟩⟩,⟨⟨(R u4 Z346 4),Z3547,Z7334,(R u4 Z346 4)⟩,⟨Z1158,(R Z4783 u78 78),Z1158,Z1158⟩,⟨(R u68 Z1859 68),Z5487,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2716 u124 124),Z6218,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z587 68),Z3784,Z7535,(R u68 Z587 68)⟩,⟨Z1328,(R (R Z4901 u78 78) u124 124),Z1328,Z1328⟩,⟨(R u104 Z2078 104),Z5662,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u117 Z2845 117),Z6498,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u79 Z793 79),Z4124,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1495,Z5192,Z1495,Z1495⟩,⟨Z2267,Z5794,Z2267,Z2267⟩,⟨(R u121 Z3036 121),(R Z6776 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3380,Z7107,(R u68 Z174 68)⟩,⟨(R u117 Z1058 117),(R Z4664 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u1 Z1663 1),Z5397,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5990,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z3595,Z7400,(R u65 Z415 65)⟩,⟨Z1182,(R (R Z4823 u78 78) u124 124),Z1182,Z1182⟩,⟨(R u117 Z1914 117),(R Z5507 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2738 117),Z6278,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z644,Z3833,Z7639,Z644⟩,⟨Z1367,Z5093,Z1367,Z1367⟩,⟨(R u121 Z2126 121),Z5691,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2917 57),Z6562,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z895,Z4250,Z895,Z895⟩,⟨(R u32 Z1511 32),(R Z5232 u124 124),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2321,(R Z5814 u124 124),Z2321,Z2321⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6819,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u121 (R u117 Z3149 117) 121),Z6827,(R u1 Z8 1)⟩,⟨Z905,Z4298,Z905,Z905⟩,⟨(R u32 Z1516 32),(R Z5255 u124 124),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R Z2345 u111 111),Z5819,(R Z2345 u111 111),(R Z2345 u111 111)⟩⟩,⟨⟨(R u65 Z202 65),Z3388,Z7116,(R u65 Z202 65)⟩,⟨(R u117 Z1067 117),Z4674,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u65 Z1700 65),Z5402,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2573,Z6014,Z2573,Z2573⟩⟩,⟨⟨(R u65 Z427 65),Z3620,Z7419,(R u65 Z427 65)⟩,⟨(R u32 Z1197 32),(R Z4843 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z1945 u40 40),(R Z5529 u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u117 Z2744 117),Z6298,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z655,Z3860,Z7656,Z655⟩,⟨Z1375,Z5107,Z1375,Z1375⟩,⟨(R u106 Z2167 106),(R Z5699 u124 124),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2927 57),Z6588,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3258 u111 111) u128 128),Z6874,(R u65 Z30 65)⟩,⟨Z948,Z4414,Z948,Z948⟩,⟨(R u32 Z1554 32),Z5291,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u106 Z2375 106),Z5839,(R u106 Z2375 106),(R u106 Z2375 106)⟩⟩,⟨⟨Z251,Z3451,Z7184,Z251⟩,⟨Z1108,(R Z4712 u124 124),Z1108,Z1108⟩,⟨Z1782,Z5427,Z1782,Z1782⟩,⟨Z2648,Z6094,Z2648,Z2648⟩⟩,⟨⟨(R Z515 u15 15),Z3682,Z7440,(R Z515 u15 15)⟩,⟨(R u57 Z1239 57),(R (R Z4873 u78 78) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1995,Z5562,Z1995,Z1995⟩,⟨(R u53 Z2763 53),Z6366,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z671,Z3885,Z7737,Z671⟩,⟨(R u32 Z1401 32),(R Z5162 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2189,Z5724,Z2189,Z2189⟩,⟨(R u121 Z2943 121),(R Z6690 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u64 Z3276 64),Z6977,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z982 4),Z4546,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u79 Z1596 79),Z5312,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2409,(R Z5857 u124 124),Z2409,Z2409⟩⟩,⟨⟨(R u79 Z315 79),Z3505,Z7295,(R u79 Z315 79)⟩,⟨Z1127,(R Z4763 u78 78),Z1127,Z1127⟩,⟨(R u4 Z1822 4),Z5473,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2690,Z6162,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z560 4),Z3739,(R Z7480 u111 111),(R u4 Z560 4)⟩,⟨Z1299,(R Z4890 u78 78),Z1299,Z1299⟩,⟨(R u104 Z2061 104),Z5579,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u53 Z2818 53),Z6442,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z4032 u78 78),(R Z7843 u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1472,Z5181,Z1472,Z1472⟩,⟨(R Z2238 u111 111),Z5745,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z2999,(R Z6745 u111 111),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3341,Z7069,(R u68 Z163 68)⟩,⟨Z1018,Z4622,Z1018,Z1018⟩,⟨(R u32 Z1618 32),(R Z5360 u124 124),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2467,Z5954,Z2467,Z2467⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3574,Z7349,(R u104 (R u68 Z367 68) 104)⟩,⟨Z1165,(R Z4797 u78 78),Z1165,Z1165⟩,⟨Z1871,Z5493,Z1871,Z1871⟩,⟨(R u53 Z2723 53),Z6236,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z599,Z3792,Z7579,Z599⟩,⟨Z1338,Z5064,Z1338,Z1338⟩,⟨Z2083,Z5679,Z2083,Z2083⟩,⟨(R u64 Z2877 64),Z6520,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4182,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1500,Z5208,Z1500,Z1500⟩,⟨Z2273,(R Z5799 u124 124),Z2273,Z2273⟩,⟨(R u121 Z3041 121),Z6783,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3183,Z6835,(R u1 Z15 1)⟩,⟨Z914,Z4310,Z914,Z914⟩,⟨Z1520,Z5261,Z1520,Z1520⟩,⟨Z2350,Z5823,Z2350,Z2350⟩⟩,⟨⟨(R u65 Z212 65),Z3415,Z7124,(R u65 Z212 65)⟩,⟨Z1087,(R Z4682 u124 124),Z1087,Z1087⟩,⟨(R Z1734 u42 42),Z5407,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2601,Z6030,Z2601,Z2601⟩⟩,⟨⟨Z436,Z3637,Z7425,Z436⟩,⟨Z1212,(R Z4847 u78 78),Z1212,Z1212⟩,⟨(R u104 Z1954 104),Z5535,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2750 117),Z6312,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z659,Z3868,(R Z7682 u111 111),Z659⟩,⟨Z1386,Z5113,Z1386,Z1386⟩,⟨(R u106 Z2176 106),Z5703,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2931 121),Z6602,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3263 u111 111),Z6902,(R u65 Z34 65)⟩,⟨Z958,(R Z4502 u124 124),Z958,Z958⟩,⟨(R u32 Z1560 32),Z5296,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u106 Z2380 106),(R Z5844 u124 124),(R u106 Z2380 106),(R u106 Z2380 106)⟩⟩,⟨⟨Z270,Z3470,Z7198,Z270⟩,⟨Z1115,Z4720,Z1115,Z1115⟩,⟨Z1796,Z5445,Z1796,Z1796⟩,⟨Z2662,Z6114,Z2662,Z2662⟩⟩,⟨⟨Z529,Z3719,Z7449,Z529⟩,⟨(R u121 Z1265 121),(R Z4877 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u104 Z2004 104),Z5566,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u117 Z2783 117),Z6386,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z677,(R Z3982 u78 78),(R Z7763 u111 111),Z677⟩,⟨Z1423,Z5167,Z1423,Z1423⟩,⟨Z2207,(R Z5729 u124 124),Z2207,Z2207⟩,⟨(R u57 Z2947 57),Z6716,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u64 (R u32 Z3280 32) 64),Z7005,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z989 4),Z4592,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1601 u96 96),Z5323,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2418,(R Z5861 u124 124),Z2418,Z2418⟩⟩,⟨⟨(R u79 Z327 79),Z3533,Z7302,(R u79 Z327 79)⟩,⟨Z1135,(R Z4767 u78 78),Z1135,Z1135⟩,⟨(R u4 Z1834 4),(R Z5478 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2698,Z6182,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z566 4),Z3754,Z7497,(R u4 Z566 4)⟩,⟨Z1310,(R Z4894 u78 78),Z1310,Z1310⟩,⟨(R u104 Z2068 104),(R Z5584 u124 124),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u53 Z2822 53),Z6474,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4038 u78 78) u124 124),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1476,Z5185,Z1476,Z1476⟩,⟨Z2242,(R Z5750 u124 124),Z2242,Z2242⟩,⟨(R u57 Z3003 57),Z6764,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3355,Z7073,(R u68 Z167 68)⟩,⟨(R u53 Z1032 53),Z4646,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u64 (R u32 Z1622 32) 64),Z5386,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2493,Z5968,Z2493,Z2493⟩⟩,⟨⟨(R u68 Z377 68),Z3581,(R Z7359 u111 111),(R u68 Z377 68)⟩,⟨Z1175,(R Z4809 u78 78),Z1175,Z1175⟩,⟨(R u117 Z1900 117),Z5498,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2728 53),Z6250,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z622 u15 15),Z3806,Z7593,(R Z622 u15 15)⟩,⟨Z1346,(R Z5070 u124 124),Z1346,Z1346⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5684 u124 124),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u104 Z2897 104),Z6534,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z879,Z4222,Z879,Z879⟩,⟨(R u32 Z1504 32),Z5220,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2293 u124 124),Z5806,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u64 Z3069 64),(R Z6790 u111 111),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3206 u128 128),Z6844,(R u65 Z22 65)⟩,⟨Z926,Z4346,Z926,Z926⟩,⟨Z1544,Z5277,Z1544,Z1544⟩,⟨Z2357,Z5830,Z2357,Z2357⟩⟩,⟨⟨(R u65 Z219 65),Z3425,(R Z7134 u111 111),(R u65 Z219 65)⟩,⟨Z1098,Z4694,Z1098,Z1098⟩,⟨(R u106 Z1743 106),(R Z5412 u124 124),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2609,Z6050,Z2609,Z2609⟩⟩,⟨⟨(R Z462 u42 42),Z3644,Z7430,(R Z462 u42 42)⟩,⟨Z1224,(R Z4852 u78 78),Z1224,Z1224⟩,⟨(R u104 Z1963 104),Z5541,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u53 Z2754 53),Z6334,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z663,Z3876,(R Z7694 u111 111),Z663⟩,⟨Z1391,(R Z5135 u124 124),Z1391,Z1391⟩,⟨(R u106 Z2181 106),Z5707,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2935 121),Z6622,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u64 (R u32 Z3268 32) 64),Z6934,(R u4 (R u1 Z38 1) 4)⟩,⟨Z967,Z4510,Z967,Z967⟩,⟨Z1568,Z5302,Z1568,Z1568⟩,⟨Z2388,Z5848,Z2388,Z2388⟩⟩,⟨⟨(R Z279 u78 78),Z3489,Z7253,(R Z279 u78 78)⟩,⟨Z1119,(R Z4728 u124 124),Z1119,Z1119⟩,⟨Z1805,Z5452,Z1805,Z1805⟩,⟨Z2668,Z6130,Z2668,Z2668⟩⟩,⟨⟨(R u79 Z538 79),Z3727,(R Z7458 u111 111),(R u79 Z538 79)⟩,⟨(R u121 Z1274 121),(R Z4882 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u104 Z2013 104),Z5570,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u117 Z2787 117),Z6406,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u79 Z736 79),(R Z3992 u78 78),(R Z7779 u111 111),(R u79 Z736 79)⟩,⟨(R Z1444 u124 124),Z5172,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2219,Z5734,Z2219,Z2219⟩,⟨(R u57 Z2953 57),Z6732,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R u64 (R u32 Z3284 32) 64),Z7053,(R u4 Z152 4)⟩,⟨(R u68 Z1004 68),Z4604,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u64 (R u32 Z1610 32) 64),Z5331,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨Z2454,Z5865,Z2454,Z2454⟩⟩,⟨⟨(R u4 Z339 4),Z3540,Z7328,(R u4 Z339 4)⟩,⟨Z1153,(R Z4780 u78 78),Z1153,Z1153⟩,⟨(R u68 Z1853 68),Z5484,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2713 u124 124),Z6202,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u68 Z581 68),Z3775,Z7512,(R u68 Z581 68)⟩,⟨Z1320,(R (R Z4898 u78 78) u124 124),Z1320,Z1320⟩,⟨(R u104 Z2073 104),Z5659,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u117 Z2836 117),Z6486,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u32 Z774 32),(R Z4046 u78 78),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1484,Z5189,Z1484,Z1484⟩,⟨(R Z2263 u42 42),Z5791,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u57 Z3013 57),Z6769,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3373,Z7080,(R u68 Z171 68)⟩,⟨(R u53 Z1039 53),Z4654,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5393,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2507,Z5978,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z389 1),Z3591,(R Z7392 u111 111),(R u1 Z389 1)⟩,⟨Z1179,(R Z4819 u78 78),Z1179,Z1179⟩,⟨(R u117 Z1909 117),Z5504,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2735 53),Z6262,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u79 Z639 79),Z3828,Z7633,(R u79 Z639 79)⟩,⟨Z1363,(R Z5085 u124 124),Z1363,Z1363⟩,⟨(R u121 Z2121 121),Z5688,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2914 57),Z6554,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z888,(R Z4244 u124 124),Z888,Z888⟩,⟨Z1508,Z5227,Z1508,Z1508⟩,⟨Z2318,(R Z5811 u124 124),Z2318,Z2318⟩,⟨Z3076,Z6808,Z3076,Z3076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3211,(R Z6853 u111 111),(R u65 Z26 65)⟩,⟨Z940,Z4366,Z940,Z940⟩,⟨(R (R Z1550 u78 78) u96 96),Z5285,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2364,(R Z5835 u124 124),Z2364,Z2364⟩⟩,⟨⟨Z243,Z3441,Z7143,Z243⟩,⟨Z1103,Z4704,Z1103,Z1103⟩,⟨(R u106 Z1755 106),(R Z5416 u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2634,Z6074,Z2634,Z2634⟩⟩,⟨⟨(R u106 Z482 106),Z3671,Z7435,(R u106 Z482 106)⟩,⟨(R Z1232 u96 96),(R Z4858 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z1975,(R Z5556 u124 124),Z1975,Z1975⟩,⟨(R u53 Z2759 53),Z6350,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z667,Z3881,(R Z7724 u111 111),Z667⟩,⟨(R u32 Z1395 32),Z5147,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u106 Z2185 106),Z5720,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2939 121),Z6646,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u64 Z3272 64),Z6955,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z973 4),Z4526,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1592,Z5308,Z1592,Z1592⟩,⟨Z2403,Z5852,Z2403,Z2403⟩⟩,⟨⟨(R Z303 u15 15),Z3498,Z7283,(R Z303 u15 15)⟩,⟨Z1123,Z4732,Z1123,Z1123⟩,⟨Z1815,Z5460,Z1815,Z1815⟩,⟨Z2674,Z6150,Z2674,Z2674⟩⟩,⟨⟨(R u4 Z551 4),Z3733,Z7466,(R u4 Z551 4)⟩,⟨(R u121 Z1280 121),(R (R Z4886 u78 78) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u104 Z2057 104),Z5575,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u53 Z2807 53),Z6422,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4026 u78 78),Z7792,(R u79 Z743 79)⟩,⟨Z1450,Z5176,Z1450,Z1450⟩,⟨Z2230,Z5738,Z2230,Z2230⟩,⟨(R u121 Z2979 121),Z6737,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3331,Z7058,(R u4 Z158 4)⟩,⟨(R u68 Z1012 68),Z4614,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u32 Z1614 32),(R Z5337 u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u64 Z2460 64),(R Z5869 u124 124),(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u4 Z351 4),Z3563,Z7339,(R u4 Z351 4)⟩,⟨Z1160,(R Z4785 u78 78),Z1160,Z1160⟩,⟨(R u68 Z1860 68),Z5488,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2717 u124 124),Z6220,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z589 68),Z3786,(R Z7536 u111 111),(R u68 Z589 68)⟩,⟨Z1331,(R (R Z4902 u78 78) u124 124),Z1331,Z1331⟩,⟨(R u104 Z2079 104),Z5673,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u117 Z2846 117),Z6502,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4162,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1496,Z5201,Z1496,Z1496⟩,⟨(R Z2268 u42 42),Z5795,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z3037 121),Z6777,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨Z175,Z3382,Z7108,Z175⟩,⟨(R u117 Z1059 117),Z4666,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u65 Z1689 65),Z5398,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5994,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z3596,Z7407,(R u65 Z418 65)⟩,⟨(R u32 Z1184 32),(R Z4824 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u117 Z1917 117),Z5508,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2739 117),Z6280,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z645,Z3835,(R Z7640 u111 111),Z645⟩,⟨Z1368,(R Z5099 u124 124),Z1368,Z1368⟩,⟨(R u121 Z2128 121),Z5692,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2918 57),Z6570,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z897,Z4252,Z897,Z897⟩,⟨(R u32 Z1512 32),Z5233,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2328,(R Z5815 u124 124),Z2328,Z2328⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6820,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3158,Z6829,(R u1 Z12 1)⟩,⟨Z908,(R Z4302 u124 124),Z908,Z908⟩,⟨Z1517,Z5256,Z1517,Z1517⟩,⟨Z2346,(R Z5820 u124 124),Z2346,Z2346⟩⟩,⟨⟨(R u65 Z206 65),Z3390,Z7118,(R u65 Z206 65)⟩,⟨(R u117 Z1069 117),Z4676,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u65 Z1703 65),Z5403,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z6016,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z428 65),Z3632,(R Z7420 u111 111),(R u65 Z428 65)⟩,⟨Z1205,(R Z4844 u78 78),Z1205,Z1205⟩,⟨(R Z1948 u40 40),Z5530,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u117 Z2745 117),Z6302,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z656,Z3861,(R Z7657 u111 111),Z656⟩,⟨Z1379,Z5108,Z1379,Z1379⟩,⟨(R u106 Z2171 106),Z5700,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2928 57),(R Z6590 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3259 u128 128),Z6876,(R u65 Z31 65)⟩,⟨Z950,Z4418,Z950,Z950⟩,⟨(R u32 Z1555 32),Z5292,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2376,(R Z5840 u124 124),Z2376,Z2376⟩⟩,⟨⟨Z253,Z3456,Z7190,Z253⟩,⟨Z1110,Z4714,Z1110,Z1110⟩,⟨Z1787,(R Z5428 u124 124),Z1787,Z1787⟩,⟨Z2658,Z6102,Z2658,Z2658⟩⟩,⟨⟨Z517,Z3683,(R Z7441 u111 111),Z517⟩,⟨(R u57 Z1242 57),(R Z4874 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1998 u40 40),(R Z5563 u124 124),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u117 Z2780 117),Z6370,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z672,Z3886,(R Z7738 u111 111),Z672⟩,⟨(R u32 Z1407 32),Z5163,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2194,Z5725,Z2194,Z2194⟩,⟨(R u121 Z2944 121),(R Z6692 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u64 (R u32 Z3277 32) 64),Z6978,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z984 4),Z4550,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1597,Z5316,Z1597,Z1597⟩,⟨Z2412,Z5858,Z2412,Z2412⟩⟩,⟨⟨(R u79 Z316 79),Z3527,Z7296,(R u79 Z316 79)⟩,⟨Z1128,(R Z4764 u78 78),Z1128,Z1128⟩,⟨(R u4 Z1827 4),Z5474,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2691,Z6170,Z2691,Z2691⟩⟩,⟨⟨(R u4 Z561 4),Z3741,(R Z7483 u111 111),(R u4 Z561 4)⟩,⟨Z1300,(R (R Z4891 u78 78) u124 124),Z1300,Z1300⟩,⟨(R u104 Z2064 104),(R Z5581 u124 124),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u53 Z2819 53),Z6450,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z4034 u78 78),(R Z7846 u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1473,Z5182,Z1473,Z1473⟩,⟨Z2239,(R Z5747 u124 124),Z2239,Z2239⟩,⟨(R u57 Z3000 57),Z6746,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3351,Z7070,(R u68 Z164 68)⟩,⟨Z1023,Z4636,Z1023,Z1023⟩,⟨(R u64 (R u32 Z1619 32) 64),(R Z5370 u124 124),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u64 Z2470 64),Z5958,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u68 Z371 68),Z3575,(R Z7350 u111 111),(R u68 Z371 68)⟩,⟨Z1169,(R Z4798 u78 78),Z1169,Z1169⟩,⟨(R u53 Z1874 53),Z5494,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2724 53),Z6238,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z609,Z3799,Z7580,Z609⟩,⟨Z1339,Z5065,Z1339,Z1339⟩,⟨(R u57 Z2095 57),Z5680,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2882 u40 40),(R Z6521 u111 111),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u65 Z854 65),Z4186,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 Z1501 32),Z5215,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2275,Z5800,Z2275,Z2275⟩,⟨(R Z3050 u124 124),Z6784,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3203,(R Z6836 u111 111),(R u1 Z18 1)⟩,⟨Z915,Z4314,Z915,Z915⟩,⟨Z1531,(R Z5265 u124 124),Z1531,Z1531⟩,⟨Z2351,Z5824,Z2351,Z2351⟩⟩,⟨⟨(R u65 Z213 65),Z3417,(R Z7125 u111 111),(R u65 Z213 65)⟩,⟨Z1088,Z4686,Z1088,Z1088⟩,⟨Z1735,Z5408,Z1735,Z1735⟩,⟨Z2602,Z6034,Z2602,Z2602⟩⟩,⟨⟨Z440,Z3639,Z7426,Z440⟩,⟨Z1215,(R Z4848 u78 78),Z1215,Z1215⟩,⟨Z1957,Z5538,Z1957,Z1957⟩,⟨(R u117 Z2751 117),Z6318,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z660,Z3873,Z7683,Z660⟩,⟨Z1388,Z5114,Z1388,Z1388⟩,⟨(R u106 Z2177 106),Z5704,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2932 121),Z6610,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z3265 64),Z6910,Z35⟩,⟨Z961,(R Z4504 u124 124),Z961,Z961⟩,⟨(R u32 Z1562 32),Z5297,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2382,Z5845,Z2382,Z2382⟩⟩,⟨⟨(R Z275 u78 78),Z3471,(R Z7199 u111 111),(R Z275 u78 78)⟩,⟨Z1116,(R Z4722 u124 124),Z1116,Z1116⟩,⟨Z1799,Z5447,Z1799,Z1799⟩,⟨Z2665,Z6118,Z2665,Z2665⟩⟩,⟨⟨(R u79 Z531 79),Z3722,(R Z7450 u111 111),(R u79 Z531 79)⟩,⟨(R u121 Z1268 121),(R Z4879 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u104 Z2007 104),Z5567,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u117 Z2784 117),(R Z6390 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u79 Z732 79),(R Z3984 u78 78),Z7764,(R u79 Z732 79)⟩,⟨(R Z1441 u96 96),Z5168,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2210,Z5730,Z2210,Z2210⟩,⟨(R u57 Z2948 57),Z6719,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u64 Z3281 64),(R Z7006 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z990 4),Z4594,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u32 Z1607 32),(R Z5324 u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R Z2423 u15 15),Z5862,(R Z2423 u15 15),(R Z2423 u15 15)⟩⟩,⟨⟨Z330,Z3534,Z7303,Z330⟩,⟨Z1137,(R Z4777 u78 78),Z1137,Z1137⟩,⟨(R u4 Z1838 4),Z5479,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2699,Z6186,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z574 68),Z3756,Z7501,(R u68 Z574 68)⟩,⟨Z1311,(R (R Z4895 u78 78) u124 124),Z1311,Z1311⟩,⟨(R u104 Z2070 104),(R Z5585 u124 124),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u117 Z2833 117),Z6478,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z758,(R (R Z4039 u78 78) u124 124),Z758,Z758⟩,⟨Z1478,Z5186,Z1478,Z1478⟩,⟨Z2248,(R Z5751 u124 124),Z2248,Z2248⟩,⟨(R u57 Z3010 57),Z6766,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3357,Z7077,(R u68 Z168 68)⟩,⟨(R u53 Z1033 53),Z4648,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u32 Z1623 32),(R Z5387 u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u104 Z2495 104),Z5970,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3585,Z7366,(R u104 (R u68 Z378 68) 104)⟩,⟨Z1176,(R (R Z4810 u78 78) u124 124),Z1176,Z1176⟩,⟨(R u117 Z1903 117),(R Z5500 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2729 53),Z6254,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z623 u15 15),Z3808,Z7601,(R Z623 u15 15)⟩,⟨Z1347,Z5071,Z1347,Z1347⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5685,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u104 Z2901 104),Z6538,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z882,Z4226,Z882,Z882⟩,⟨Z1505,Z5221,Z1505,Z1505⟩,⟨Z2295,Z5807,Z2295,Z2295⟩,⟨(R u64 Z3070 64),Z6791,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3207 u128 128),(R Z6845 u111 111),(R u65 Z23 65)⟩,⟨Z930,(R Z4358 u124 124),Z930,Z930⟩,⟨(R (R Z1547 u78 78) u96 96),Z5278,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2358,(R Z5832 u124 124),Z2358,Z2358⟩⟩,⟨⟨Z225,Z3427,Z7135,Z225⟩,⟨Z1100,(R Z4697 u124 124),Z1100,Z1100⟩,⟨Z1744,Z5413,Z1744,Z1744⟩,⟨Z2611,Z6054,Z2611,Z2611⟩⟩,⟨⟨(R Z464 u42 42),Z3647,(R Z7431 u111 111),(R Z464 u42 42)⟩,⟨(R Z1229 u96 96),(R Z4855 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u104 Z1965 104),Z5551,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u53 Z2756 53),Z6336,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z664,Z3877,Z7701,Z664⟩,⟨Z1392,Z5137,Z1392,Z1392⟩,⟨(R u106 Z2182 106),Z5717,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2936 121),Z6634,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u64 Z3269 64),Z6935,(R u4 (R u1 Z39 1) 4)⟩,⟨Z968,Z4518,Z968,Z968⟩,⟨(R Z1579 u15 15),(R Z5304 u124 124),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u106 Z2391 106),Z5849,(R u106 Z2391 106),(R u106 Z2391 106)⟩⟩,⟨⟨(R Z280 u78 78),Z3491,Z7261,(R Z280 u78 78)⟩,⟨Z1120,Z4729,Z1120,Z1120⟩,⟨Z1808,Z5453,Z1808,Z1808⟩,⟨Z2669,Z6134,Z2669,Z2669⟩⟩,⟨⟨Z543,Z3729,Z7459,Z543⟩,⟨(R u121 Z1276 121),(R Z4883 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2016,Z5571,Z2016,Z2016⟩,⟨(R u117 Z2788 117),Z6410,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u79 Z737 79),(R Z3994 u78 78),Z7787,(R u79 Z737 79)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5173,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2223,(R Z5735 u124 124),Z2223,Z2223⟩,⟨(R u57 Z2955 57),Z6733,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3319,Z7055,(R u4 Z153 4)⟩,⟨(R u68 Z1006 68),Z4608,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u32 Z1611 32),Z5332,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2455,(R Z5866 u124 124),Z2455,Z2455⟩⟩,⟨⟨(R u4 Z340 4),Z3543,Z7332,(R u4 Z340 4)⟩,⟨Z1155,(R (R Z4781 u78 78) u124 124),Z1155,Z1155⟩,⟨(R u68 Z1854 68),(R Z5485 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2714 u124 124),Z6206,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u68 Z583 68),Z3776,Z7518,(R u68 Z583 68)⟩,⟨Z1325,(R Z4899 u78 78),Z1325,Z1325⟩,⟨(R u104 Z2076 104),(R Z5660 u124 124),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u117 Z2843 117),Z6494,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4048 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1485,(R Z5190 u124 124),Z1485,Z1485⟩,⟨(R Z2264 u42 42),Z5792,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3014 57),Z6770,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3375,Z7097,(R u68 Z172 68)⟩,⟨(R u117 Z1053 117),Z4660,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u32 Z1627 32),(R Z5394 u124 124),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5982,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z392 1),Z3593,Z7393,(R u1 Z392 1)⟩,⟨Z1180,(R Z4820 u78 78),Z1180,Z1180⟩,⟨(R u117 Z1911 117),Z5505,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2736 53),Z6266,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u79 Z640 79),Z3829,Z7634,(R u79 Z640 79)⟩,⟨Z1364,Z5086,Z1364,Z1364⟩,⟨(R u121 Z2123 121),Z5689,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2915 57),Z6556,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z890,Z4246,Z890,Z890⟩,⟨Z1509,Z5228,Z1509,Z1509⟩,⟨Z2319,Z5812,Z2319,Z2319⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6814,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3221 64),Z6854,(R u65 Z27 65)⟩,⟨Z941,Z4368,Z941,Z941⟩,⟨(R Z1551 u78 78),Z5288,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2368,(R Z5836 u124 124),Z2368,Z2368⟩⟩,⟨⟨Z248,Z3443,Z7163,Z248⟩,⟨Z1104,Z4706,Z1104,Z1104⟩,⟨Z1761,Z5417,Z1761,Z1761⟩,⟨Z2635,Z6082,Z2635,Z2635⟩⟩,⟨⟨(R Z487 u78 78),Z3675,Z7436,(R Z487 u78 78)⟩,⟨(R Z1233 u96 96),(R Z4868 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z1977,Z5557,Z1977,Z1977⟩,⟨(R u53 Z2760 53),Z6354,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z668,Z3882,(R Z7727 u111 111),Z668⟩,⟨Z1398,Z5157,Z1398,Z1398⟩,⟨(R u106 Z2186 106),Z5721,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2940 121),Z6674,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u64 (R u32 Z3273 32) 64),Z6960,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z976 4),Z4540,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u79 Z1593 79),Z5309,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2404,(R Z5854 u124 124),Z2404,Z2404⟩⟩,⟨⟨Z304,Z3500,(R Z7284 u111 111),Z304⟩,⟨Z1124,(R Z4752 u78 78),Z1124,Z1124⟩,⟨Z1816,(R Z5461 u124 124),Z1816,Z1816⟩,⟨Z2675,Z6154,Z2675,Z2675⟩⟩,⟨⟨(R u4 Z554 4),Z3735,Z7470,(R u4 Z554 4)⟩,⟨Z1282,(R Z4887 u78 78),Z1282,Z1282⟩,⟨(R u104 Z2058 104),Z5576,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u53 Z2809 53),Z6430,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4027 u78 78),(R Z7794 u111 111),(R u79 Z745 79)⟩,⟨Z1469,Z5177,Z1469,Z1469⟩,⟨Z2235,(R Z5740 u124 124),Z2235,Z2235⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6738,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3335,Z7059,(R u68 Z160 68)⟩,⟨(R u68 Z1013 68),Z4616,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z5338,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2461,(R Z5870 u124 124),Z2461,Z2461⟩⟩,⟨⟨(R u68 Z361 68),Z3566,(R Z7340 u111 111),(R u68 Z361 68)⟩,⟨Z1161,(R Z4792 u78 78),Z1161,Z1161⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5490,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R Z2718 u124 124),(R Z6222 u111 111),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u68 Z590 68),Z3787,Z7567,(R u68 Z590 68)⟩,⟨Z1335,(R Z4903 u78 78),Z1335,Z1335⟩,⟨(R u104 Z2080 104),Z5676,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u117 Z2847 117),Z6506,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z814 1),Z4166,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1497,Z5204,Z1497,Z1497⟩,⟨(R u106 Z2269 106),Z5796,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z3038 121),Z6780,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3384,Z7109,(R u1 Z176 1)⟩,⟨(R u117 Z1062 117),Z4668,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u65 Z1692 65),Z5399,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5998,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3611,(R Z7408 u111 111),(R u65 Z421 65)⟩,⟨Z1186,(R Z4825 u78 78),Z1186,Z1186⟩,⟨Z1919,Z5524,Z1919,Z1919⟩,⟨(R u117 Z2740 117),(R Z6282 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z650 u78 78),Z3837,Z7641,(R Z650 u78 78)⟩,⟨Z1372,Z5100,Z1372,Z1372⟩,⟨(R u106 Z2163 106),(R Z5695 u124 124),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2920 57),Z6574,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z899,Z4254,Z899,Z899⟩,⟨(R u32 Z1513 32),Z5234,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2330,Z5816,Z2330,Z2330⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6822,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R u64 Z3171 64),Z6830,(R u1 Z13 1)⟩,⟨Z911,(R Z4304 u124 124),Z911,Z911⟩,⟨Z1518,Z5259,Z1518,Z1518⟩,⟨(R Z2347 u111 111),Z5821,(R Z2347 u111 111),(R Z2347 u111 111)⟩⟩,⟨⟨(R u65 Z207 65),Z3412,Z7119,(R u65 Z207 65)⟩,⟨Z1070,Z4678,Z1070,Z1070⟩,⟨Z1706,Z5404,Z1706,Z1706⟩,⟨Z2581,(R Z6018 u111 111),Z2581,Z2581⟩⟩,⟨⟨(R u65 Z430 65),Z3633,Z7423,(R u65 Z430 65)⟩,⟨Z1209,(R Z4845 u78 78),Z1209,Z1209⟩,⟨Z1949,Z5531,Z1949,Z1949⟩,⟨(R u117 Z2747 117),Z6306,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z657,Z3862,Z7678,Z657⟩,⟨Z1384,Z5111,Z1384,Z1384⟩,⟨(R u106 Z2173 106),Z5701,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2929 57),(R Z6592 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3260 u111 111) u128 128),(R Z6878 u111 111),(R u65 Z32 65)⟩,⟨Z954,Z4492,Z954,Z954⟩,⟨(R u32 Z1557 32),Z5294,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2377,Z5842,Z2377,Z2377⟩⟩,⟨⟨Z254,Z3458,Z7191,Z254⟩,⟨Z1113,Z4716,Z1113,Z1113⟩,⟨Z1788,Z5429,Z1788,Z1788⟩,⟨Z2660,Z6106,Z2660,Z2660⟩⟩,⟨⟨(R Z519 u15 15),Z3684,Z7442,(R Z519 u15 15)⟩,⟨(R u57 Z1245 57),(R Z4875 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2001 u40 40),Z5564,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u117 Z2781 117),Z6374,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z675,Z3951,Z7750,Z675⟩,⟨Z1418,Z5164,Z1418,Z1418⟩,⟨Z2196,Z5726,Z2196,Z2196⟩,⟨(R u121 Z2945 121),Z6694,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u64 Z3278 64),Z6988,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z986 4),Z4552,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u79 Z1598 79),Z5319,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2413,Z5859,Z2413,Z2413⟩⟩,⟨⟨(R u79 Z321 79),Z3528,Z7297,(R u79 Z321 79)⟩,⟨Z1129,(R (R Z4765 u78 78) u124 124),Z1129,Z1129⟩,⟨(R u4 Z1828 4),Z5476,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2692,Z6174,Z2692,Z2692⟩⟩,⟨⟨(R u4 Z563 4),Z3749,Z7484,(R u4 Z563 4)⟩,⟨Z1302,(R Z4892 u78 78),Z1302,Z1302⟩,⟨(R u104 Z2065 104),Z5582,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u53 Z2820 53),Z6454,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R Z4035 u78 78),(R Z7849 u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1474,Z5183,Z1474,Z1474⟩,⟨(R Z2240 u111 111),Z5748,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3001 57),Z6752,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3352,Z7071,(R u68 Z165 68)⟩,⟨(R u53 Z1027 53),(R Z4638 u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u32 Z1620 32),Z5371,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u64 Z2473 64),Z5962,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u68 Z372 68),Z3577,Z7353,(R u68 Z372 68)⟩,⟨Z1172,(R Z4799 u78 78),Z1172,Z1172⟩,⟨(R u53 Z1879 53),(R Z5496 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2725 53),Z6242,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z619,Z3801,Z7584,Z619⟩,⟨Z1340,Z5066,Z1340,Z1340⟩,⟨(R u57 Z2100 57),Z5681,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u104 Z2891 104),(R Z6522 u111 111),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z859,Z4188,Z859,Z859⟩,⟨(R u32 Z1502 32),Z5217,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u106 Z2279 106),Z5801,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u64 Z3063 64),Z6788,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3204,Z6839,(R u65 Z20 65)⟩,⟨Z916,Z4336,Z916,Z916⟩,⟨Z1533,Z5266,Z1533,Z1533⟩,⟨Z2352,Z5828,Z2352,Z2352⟩⟩,⟨⟨(R u65 Z214 65),Z3422,Z7128,(R u65 Z214 65)⟩,⟨Z1093,Z4690,Z1093,Z1093⟩,⟨(R Z1736 u42 42),(R Z5409 u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2607,Z6042,Z2607,Z2607⟩⟩,⟨⟨Z446,Z3641,Z7427,Z446⟩,⟨Z1218,(R Z4850 u78 78),Z1218,Z1218⟩,⟨Z1959,(R Z5539 u124 124),Z1959,Z1959⟩,⟨(R u117 Z2752 117),Z6322,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z661,Z3874,Z7688,Z661⟩,⟨Z1389,Z5131,Z1389,Z1389⟩,⟨(R u106 Z2178 106),(R Z5705 u124 124),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2933 121),Z6614,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u64 Z3266 64),Z6913,(R u4 (R u1 Z36 1) 4)⟩,⟨Z964,Z4506,Z964,Z964⟩,⟨Z1564,Z5298,Z1564,Z1564⟩,⟨(R u106 Z2385 106),Z5846,(R u106 Z2385 106),(R u106 Z2385 106)⟩⟩,⟨⟨(R Z276 u78 78),Z3472,Z7234,(R Z276 u78 78)⟩,⟨Z1117,(R Z4724 u124 124),Z1117,Z1117⟩,⟨Z1802,Z5450,Z1802,Z1802⟩,⟨Z2666,Z6122,Z2666,Z2666⟩⟩,⟨⟨(R u79 Z532 79),Z3725,Z7451,(R u79 Z532 79)⟩,⟨(R u121 Z1270 121),(R (R Z4880 u78 78) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u104 Z2009 104),Z5568,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u117 Z2785 117),Z6394,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u79 Z733 79),(R Z3986 u78 78),(R Z7773 u111 111),(R u79 Z733 79)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5169 u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2215,Z5731,Z2215,Z2215⟩,⟨(R u57 Z2950 57),Z6721,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u64 (R u32 Z3282 32) 64),(R Z7028 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z999 68),Z4596,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u32 Z1608 32),Z5325,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2424 u15 15),(R Z5863 u124 124),(R Z2424 u15 15),(R Z2424 u15 15)⟩⟩,⟨⟨Z334,Z3538,(R Z7304 u111 111),Z334⟩,⟨Z1146,(R Z4778 u78 78),Z1146,Z1146⟩,⟨(R u68 Z1848 68),Z5480,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2704,Z6190,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z577 68),Z3757,Z7502,(R u68 Z577 68)⟩,⟨Z1313,(R Z4896 u78 78),Z1313,Z1313⟩,⟨(R u104 Z2071 104),Z5586,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u117 Z2834 117),Z6480,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u32 Z770 32),(R (R Z4040 u78 78) u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1479,(R Z5187 u124 124),Z1479,Z1479⟩,⟨Z2250,Z5752,Z2250,Z2250⟩,⟨(R u57 Z3011 57),Z6767,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3359,Z7078,(R u68 Z169 68)⟩,⟨(R u53 Z1036 53),Z4649,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u64 (R u32 Z1624 32) 64),Z5388,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u104 Z2498 104),Z5972,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3586,(R Z7367 u111 111),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1177,(R Z4811 u78 78),Z1177,Z1177⟩,⟨(R u117 Z1905 117),Z5501,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2731 53),Z6256,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u79 Z637 79),Z3809,(R Z7615 u111 111),(R u79 Z637 79)⟩,⟨Z1349,Z5072,Z1349,Z1349⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5686,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u104 Z2904 104),Z6542,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨Z885,Z4238,Z885,Z885⟩,⟨Z1506,Z5223,Z1506,Z1506⟩,⟨Z2299,(R Z5808 u124 124),Z2299,Z2299⟩,⟨(R u64 Z3071 64),Z6795,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3208 u128 128),Z6846,(R u65 Z24 65)⟩,⟨Z935,Z4362,Z935,Z935⟩,⟨(R Z1548 u96 96),(R Z5282 u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2362,Z5833,Z2362,Z2362⟩⟩,⟨⟨Z228,Z3428,Z7141,Z228⟩,⟨Z1101,(R Z4698 u124 124),Z1101,Z1101⟩,⟨(R u106 Z1746 106),Z5414,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2613,Z6058,Z2613,Z2613⟩⟩,⟨⟨(R Z466 u42 42),Z3649,Z7432,(R Z466 u42 42)⟩,⟨(R Z1230 u96 96),(R (R Z4856 u78 78) u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u104 Z1966 104),Z5552,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u53 Z2757 53),(R Z6338 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z665,Z3878,(R Z7702 u111 111),Z665⟩,⟨Z1393,(R Z5145 u124 124),Z1393,Z1393⟩,⟨(R u106 Z2183 106),Z5718,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2937 121),Z6638,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u64 Z3270 64),Z6941,(R u68 (R u65 Z62 65) 68)⟩,⟨Z969,Z4520,Z969,Z969⟩,⟨Z1590,Z5305,Z1590,Z1590⟩,⟨(R Z2398 u78 78),(R Z5850 u124 124),(R Z2398 u78 78),(R Z2398 u78 78)⟩⟩,⟨⟨Z281,Z3493,(R Z7262 u111 111),Z281⟩,⟨Z1121,Z4730,Z1121,Z1121⟩,⟨Z1813,Z5455,Z1813,Z1813⟩,⟨Z2670,Z6138,Z2670,Z2670⟩⟩,⟨⟨Z546,Z3730,Z7461,Z546⟩,⟨(R u121 Z1277 121),(R Z4884 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2022,Z5572,Z2022,Z2022⟩,⟨(R u117 Z2789 117),Z6414,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u79 Z739 79),(R Z3996 u78 78),(R Z7788 u111 111),(R u79 Z739 79)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5174,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2224,Z5736,Z2224,Z2224⟩,⟨(R u121 Z2977 121),Z6735,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3323,Z7056,(R u4 Z154 4)⟩,⟨(R u68 Z1008 68),(R Z4610 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u32 Z1612 32),Z5333,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u64 Z2457 64),(R Z5867 u124 124),(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨(R u4 Z345 4),Z3545,Z7333,(R u4 Z345 4)⟩,⟨Z1156,(R Z4782 u78 78),Z1156,Z1156⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5486,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2715,Z6214,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z586 68),Z3780,Z7527,(R u68 Z586 68)⟩,⟨Z1326,(R Z4900 u78 78),Z1326,Z1326⟩,⟨(R u104 Z2077 104),Z5661,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u117 Z2844 117),Z6496,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u79 Z791 79),Z4122,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1487,(R Z5191 u124 124),Z1487,Z1487⟩,⟨(R Z2265 u42 42),(R Z5793 u124 124),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u57 Z3015 57),Z6775,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3376,Z7103,(R u68 Z173 68)⟩,⟨(R u117 Z1056 117),(R Z4662 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1659,Z5395,Z1659,Z1659⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5986,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z398 1),Z3594,Z7399,(R u1 Z398 1)⟩,⟨Z1181,(R Z4822 u78 78),Z1181,Z1181⟩,⟨(R u117 Z1913 117),(R Z5506 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2737 117),Z6274,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u79 Z641 79),Z3830,Z7635,(R u79 Z641 79)⟩,⟨Z1366,Z5087,Z1366,Z1366⟩,⟨(R u121 Z2125 121),(R Z5690 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2916 57),(R Z6558 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z891,Z4248,Z891,Z891⟩,⟨Z1510,Z5231,Z1510,Z1510⟩,⟨Z2320,Z5813,Z2320,Z2320⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6818,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3237,Z6859,(R u65 Z28 65)⟩,⟨Z942,Z4398,Z942,Z942⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5289 u124 124),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2370 u42 42),Z5837,(R Z2370 u42 42),(R Z2370 u42 42)⟩⟩,⟨⟨Z249,Z3445,(R Z7167 u111 111),Z249⟩,⟨Z1105,Z4708,Z1105,Z1105⟩,⟨Z1765,Z5423,Z1765,Z1765⟩,⟨Z2639,Z6086,Z2639,Z2639⟩⟩,⟨⟨Z493,Z3677,Z7437,Z493⟩,⟨(R Z1234 u96 96),(R Z4869 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z1990,Z5558,Z1990,Z1990⟩,⟨(R u53 Z2761 53),Z6358,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z669,Z3883,(R Z7730 u111 111),Z669⟩,⟨(R u32 Z1399 32),Z5158,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u106 Z2187 106),(R Z5722 u124 124),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2941 121),(R Z6678 u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨Z88,(R u64 (R u32 Z3274 32) 64),Z6967,Z88⟩,⟨(R u4 Z978 4),(R Z4542 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1594,(R Z5310 u124 124),Z1594,Z1594⟩,⟨Z2406,Z5855,Z2406,Z2406⟩⟩,⟨⟨(R Z306 u15 15),Z3501,Z7288,(R Z306 u15 15)⟩,⟨Z1125,(R Z4754 u78 78),Z1125,Z1125⟩,⟨Z1817,Z5462,Z1817,Z1817⟩,⟨Z2677,Z6156,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z555 4),Z3737,Z7472,(R u4 Z555 4)⟩,⟨Z1288,(R Z4888 u78 78),Z1288,Z1288⟩,⟨(R u104 Z2059 104),Z5577,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u53 Z2810 53),Z6434,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4028 u78 78),Z7823,(R u79 Z748 79)⟩,⟨Z1470,Z5179,Z1470,Z1470⟩,⟨(R Z2236 u111 111),Z5742,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2981 121),Z6739,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3337,Z7064,(R u68 Z161 68)⟩,⟨(R u68 Z1015 68),Z4618,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u64 (R u32 Z1616 32) 64),Z5339,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u64 Z2464 64),Z5871,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u68 Z365 68),Z3568,Z7343,(R u68 Z365 68)⟩,⟨Z1163,(R Z4795 u78 78),Z1163,Z1163⟩,⟨(R u104 (R u68 Z1863 68) 104),(R Z5491 u124 124),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2721 53),Z6226,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3789,Z7574,(R u68 Z592 68)⟩,⟨Z1336,Z5058,Z1336,Z1336⟩,⟨(R u104 Z2081 104),(R Z5677 u124 124),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u117 Z2848 117),Z6514,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z840 65),Z4174,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1498,(R Z5205 u124 124),Z1498,Z1498⟩,⟨(R u106 Z2270 106),Z5797,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z3039 121),Z6781,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3385,Z7114,(R u1 Z180 1)⟩,⟨(R u117 Z1064 117),Z4670,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u65 Z1694 65),(R Z5400 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6002,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3613,Z7413,(R u65 Z422 65)⟩,⟨(R u32 Z1191 32),(R Z4841 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1924,Z5525,Z1924,Z1924⟩,⟨(R u117 Z2741 117),Z6286,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z653,Z3841,Z7643,Z653⟩,⟨Z1373,Z5101,Z1373,Z1373⟩,⟨(R u106 Z2164 106),Z5697,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2921 57),Z6582,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z901,Z4258,Z901,Z901⟩,⟨(R u32 Z1514 32),Z5251,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R Z2342 u111 111),Z5817,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6825,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35613 ok35613)
