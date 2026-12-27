import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s35739 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3391789) (lf 8191201133424225517600) (lf 155655)) (node (lf 7046897705) (lf 117656670355540) (lf 7046897705) (lf 7046897705)) (node (lf 1908937) (lf 7896026217641687826484) (lf 1908937) (lf 1908937)) (node (lf 893003) (lf 1022405086409916438) (lf 893003) (lf 893003))) (node (node (lf 1646745) (lf 3375461) (lf 1153030368069730352) (lf 1646745)) (node (lf 12282388643) (lf 17046683692) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 8486529194683838267446) (lf 1728595) (lf 1728595)) (node (lf 17248952559) (lf 1022425978875985968) (lf 17248952559) (lf 17248952559))) (node (node (lf 7748434236364146507923) (lf 14630821978) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107974297) (lf 139651802185806) (lf 101717107974297) (lf 101717107974297)) (node (lf 52232909840411) (lf 8855401038958056620110) (lf 52232909840411) (lf 52232909840411)) (node (lf 16577781975) (lf 6493974566855176880140) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684796045) (lf 819754097153851444) (lf 12684796045) (lf 12684796045)) (node (lf 4094107697) (lf 1144026463994478636) (lf 4094107697) (lf 4094107697)) (node (lf 141302345441441) (lf 9298185957018279116896) (lf 141302345441441) (lf 141302345441441)) (node (lf 141304358904033) (lf 7969786154746709934100) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1204363) (lf 3227961) (lf 7231916400593078714404) (lf 1204363)) (node (lf 12550758563) (lf 1026938371845161046) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 8043708256622689763380) (lf 1679437) (lf 1679437)) (node (lf 1958059) (lf 846761398985261082) (lf 1958059) (lf 1958059))) (node (node (lf 13624369291) (lf 3375473) (lf 7231979464182001549372) (lf 13624369291)) (node (lf 103915996995749) (lf 113261777895476) (lf 103915996995749) (lf 103915996995749)) (node (lf 7852433429) (lf 981886979388637242) (lf 7852433429) (lf 7852433429)) (node (lf 974931) (lf 140754334187576) (lf 974931) (lf 974931))) (node (node (lf 118209782161559) (lf 17046757502) (lf 118209782161559) (lf 118209782161559)) (node (lf 105016045559963) (lf 125358956118106) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510256205) (lf 1080981565829988436) (lf 6510256205) (lf 6510256205)) (node (lf 17248886969) (lf 1153022669072302092) (lf 17248886969) (lf 17248886969))) (node (node (lf 87650737709102135901454371) (lf 837769595174993974) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 55531042021443) (lf 1135032458745249836) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076773038304280612) (lf 1022401787203895308) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178761) (lf 6493974572352735019030) (lf 3178761) (lf 3178761)))) (node (node (node (lf 122887) (lf 3178821) (lf 7010591501604692099110) (lf 122887)) (node (lf 26941189316623) (lf 1080989263820882020) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920488879339946054) (lf 9298167918430513791028) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7315497005) (lf 1044959918857977888) (lf 7315497005) (lf 7315497005))) (node (node (lf 113259295359110) (lf 3391869) (lf 7969876249829001691198) (lf 113259295359110)) (node (lf 31339772796967) (lf 126456051843126) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415255) (lf 9371972912422530613306) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056371) (lf 140752723607612) (lf 2056371) (lf 2056371))) (node (node (lf 5972959257) (lf 125353251864620) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860085) (lf 139653412798566) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418639) (lf 1135033558256894036) (lf 69825364418639) (lf 69825364418639)) (node (lf 2056411) (lf 1153012773601722382) (lf 2056411) (lf 2056411))) (node (node (lf 125906229436579) (lf 102263507550266) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 963883575726948398) (lf 1630279) (lf 1630279)) (node (lf 108203214782563297027211302) (lf 1022399588314824718) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195157) (lf 1153030366324899862) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598041) (lf 3178841) (lf 7969840213335401267248) (lf 598041)) (node (lf 16107577512) (lf 1144046255808168048) (lf 16107577512) (lf 16107577512)) (node (lf 16175079631) (lf 8855355989767643299894) (lf 16175079631) (lf 16175079631)) (node (lf 8523735087) (lf 846767996055027750) (lf 8523735087) (lf 8523735087))) (node (node (lf 1319057) (lf 1089582) (lf 1319057) (lf 1319057)) (node (lf 135802102669463) (lf 13690896460) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348809) (lf 8855419052257054507084) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980549813) (lf 1044959921408114758) (lf 16980549813) (lf 16980549813))) (node (node (lf 1270064574753816586) (lf 8926167086) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 8523341879) (lf 1135006070465789996) (lf 8523341879) (lf 8523341879)) (node (lf 1144037465621446862) (lf 9372081014206750490710) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 115457101795695841518534718) (lf 1153043559927758862) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 127005875298467) (lf 981896877879017548) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466157489704943750) (lf 1080983764853276718) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454227497) (lf 1022399588717477908) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244321) (lf 7010555469509138186272) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548875) (lf 3359023) (lf 8191210140623480274976) (lf 548875)) (node (lf 15637749927) (lf 123154362794068) (lf 15637749927) (lf 15637749927)) (node (lf 6107537483) (lf 7600896326860307644468) (lf 6107537483) (lf 6107537483)) (node (lf 909355) (lf 846759199962005526) (lf 909355) (lf 909355))) (node (node (lf 1006739467) (lf 3424615) (lf 1153043562209460272) (lf 1006739467)) (node (lf 6863008549520194945170) (lf 13690830894) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698602707) (lf 9372026953419035902006) (lf 14698602707) (lf 14698602707)) (node (lf 17248952557) (lf 140749300326448) (lf 17248952557) (lf 17248952557))) (node (node (lf 10182836929063844724740) (lf 15033491552) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416622761) (lf 15301640276) (lf 12416622761) (lf 12416622761)) (node (lf 122610245001371) (lf 8855419053356566134862) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249001689) (lf 6493992581253686394892) (lf 17249001689) (lf 17249001689))) (node (node (lf 103364831690892) (lf 98964972666932) (lf 103364831690892) (lf 103364831690892)) (node (lf 1441185969646010416) (lf 131948912214060) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 843875) (lf 9298240000213807661152) (lf 843875) (lf 843875)) (node (lf 17248952545) (lf 1153022669609173012) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597587) (lf 3359035) (lf 7010591500505180471332) (lf 1597587)) (node (lf 33538393350181) (lf 1008926172358901850) (lf 33538393350181) (lf 33538393350181)) (node (lf 7315496973) (lf 1026919677798547508) (lf 7315496973) (lf 7315496973)) (node (lf 1663147) (lf 1044959918455324698) (lf 1663147) (lf 1663147))) (node (node (lf 9887797105876965343236) (lf 3482023) (lf 8560145037491505184828) (lf 9887797105876965343236)) (node (lf 103916265447573) (lf 123157382692916) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232775720983) (lf 1144016568389894202) (lf 52232775720983) (lf 52232775720983)) (node (lf 111830139851395718072385586) (lf 1022424880169648188) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7896026202252887867526) (lf 98965106622508) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015911211163) (lf 139652607492186) (lf 105015911211163) (lf 105015911211163)) (node (lf 1567305452923551820) (lf 1026940568519524436) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 1153056760913526968) (lf 6493920524759159963662) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 11476983971) (lf 100064484294710) (lf 11476983971) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 1144046255204073516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705812644005) (lf 1022413881831981068) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293449) (lf 6789194535126662774806) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1171591) (lf 3293509) (lf 1153024869840420902) (lf 1171591)) (node (lf 91277957943850287122169870) (lf 1080990363332509798) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040714439) (lf 9298185932829023305780) (lf 16040714439) (lf 16040714439)) (node (lf 16980484325) (lf 1022413883442593828) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473615) (lf 3506557) (lf 8560262132181328658494) (lf 3288473615)) (node (lf 31339772698647) (lf 112162668904506) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 963882476215369804) (lf 135804653068487) (lf 135804653068487)) (node (lf 9224480056518695862450) (lf 1022435875420307518) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393367) (lf 131950455947308) (lf 12416393367) (lf 12416393367)) (node (lf 8389107757) (lf 98959536537644) (lf 8389107757) (lf 8389107757)) (node (lf 140202833862875) (lf 1144052852273938516) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224653501) (lf 7305703364793423233038) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8412526037914533249156) (lf 1026922978548154426) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98530627489893313900199942) (lf 1135020364117164078) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 1022408384407977998) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326229) (lf 1153018271965249562) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1187975) (lf 3293529) (lf 7231979457584931782704) (lf 1187975)) (node (lf 131953274978448) (lf 12080021548) (lf 131953274978448) (lf 131953274978448)) (node (lf 16174915785) (lf 8265069186607118663734) (lf 16174915785) (lf 16174915785)) (node (lf 16175194319) (lf 1022424878693253158) (lf 16175194319) (lf 16175194319))) (node (node (lf 1812111379) (lf 12214902838) (lf 1812111379) (lf 1812111379)) (node (lf 135801968320663) (lf 125358016593996) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691792317210438467608) (lf 8855446073854818779212) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523800663) (lf 1044959922616074328) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698111115) (lf 119855693643822) (lf 14698111115) (lf 14698111115)) (node (lf 69823216705583) (lf 918836583665713196) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510338081) (lf 9298167939321234718810) (lf 6510338081) (lf 6510338081)) (node (lf 141304358756543) (lf 7010438369321756573716) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1035927981128999046) (lf 1008918475777507404) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7047028807) (lf 1035951066443415598) (lf 7047028807) (lf 7047028807)) (node (lf 15638257893) (lf 1022413882368851988) (lf 15638257893) (lf 15638257893)) (node (lf 3178789) (lf 8191147090228696973344) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 8191327234213792120864) (lf 1138821)) (node (lf 12416589993) (lf 131950321729620) (lf 12416589993) (lf 12416589993)) (node (lf 13893214411) (lf 8264979113515059462196) (lf 13893214411) (lf 13893214411)) (node (lf 1958125) (lf 1022425977131155478) (lf 1958125) (lf 1958125))) (node (node (lf 9597722763) (lf 3211625) (lf 8191201146618365050936) (lf 9597722763)) (node (lf 31339638464533) (lf 14630469678) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569875) (lf 8265060181606887161914) (lf 14698569875) (lf 14698569875)) (node (lf 16175145137) (lf 846777891659677752) (lf 16175145137) (lf 16175145137))) (node (node (lf 12147925139) (lf 15436144742) (lf 12147925139) (lf 12147925139)) (node (lf 32439015923739) (lf 17046683732) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126020317460381850) (lf 9298167932724164952142) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16577667257) (lf 6789194529629104635916) (lf 16577667257) (lf 16577667257))) (node (node (lf 6509830169) (lf 1026919680013271092) (lf 6509830169) (lf 6509830169)) (node (lf 13356277955) (lf 1035947767908483116) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 9371981942711529554020) (lf 1892579) (lf 1892579)) (node (lf 3227907) (lf 1153024868632461332) (lf 3227907) (lf 3227907)))) (node (node (node (lf 106501) (lf 3506491) (lf 1153024869706203172) (lf 106501)) (node (lf 59926403915789) (lf 1135026961791287386) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906480325) (lf 8043744285419708792884) (lf 15906480325) (lf 15906480325)) (node (lf 8389533805) (lf 1022418281220735008) (lf 8389533805) (lf 8389533805))) (node (node (lf 13758472331) (lf 3424627) (lf 7969885255928744820796) (lf 13758472331)) (node (lf 103915996881045) (lf 139650057355316) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151126) (lf 8855419042361449857082) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007251) (lf 972880880249536572) (lf 2007251) (lf 2007251))) (node (node (lf 1677910037) (lf 102263641554988) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150619963546) (lf 138553498501216) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690034767) (lf 1144034160575987796) (lf 53332690034767) (lf 53332690034767)) (node (lf 1153055660596461752) (lf 1153003977508569102) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1351717) (lf 1035927978779656246) (lf 1351717) (lf 1351717)) (node (lf 125907571876035) (lf 981884780365135918) (lf 125907571876035) (lf 125907571876035)) (node (lf 8707908163813707907236) (lf 1022424876948422668) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244301) (lf 8191147084731138834454) (lf 3244301) (lf 3244301)))) (node (node (node (lf 139271) (lf 3260743) (lf 1153029267886997542) (lf 139271)) (node (lf 62125695688749) (lf 1144040758115811430) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609439695047) (lf 9372026952319524274228) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584211047) (lf 1022424878559035428) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956877) (lf 3408255) (lf 1153040265016705092) (lf 9731956877)) (node (lf 105015777091763) (lf 119859250413626) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798002144061571270) (lf 1080976068271833164) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566517) (lf 1022425980218163268) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563877013) (lf 139647037456428) (lf 14563877013) (lf 14563877013)) (node (lf 16980091067) (lf 138546786975788) (lf 16980091067) (lf 16980091067)) (node (lf 122610245099727) (lf 9371927891819419615318) (lf 122610245099727) (lf 122610245099727)) (node (lf 1153060609606975676) (lf 1153022669206519822) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 30239724216359) (lf 1135009369605242938) (lf 30239724216359) (lf 30239724216359)) (node (lf 118210990497987) (lf 125351037141038) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076843046387410583718) (lf 1022421578547707918) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277079) (lf 1153025968546758682) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1187973) (lf 3490139) (lf 8560145030894435418160) (lf 1187973)) (node (lf 3959873587) (lf 688172) (lf 3959873587) (lf 3959873587)) (node (lf 16175079625) (lf 1144014369366638646) (lf 16175079625) (lf 16175079625)) (node (lf 1974385) (lf 140752723427366) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 13691297868) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 139651667968076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384969) (lf 9371972922318135263308) (lf 14564384969) (lf 14564384969)) (node (lf 7986667575) (lf 140754334580840) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805797005) (lf 126452763508782) (lf 10805797005) (lf 10805797005)) (node (lf 139650796044470) (lf 1026922976333217836) (lf 139650796044470) (lf 139650796044470)) (node (lf 15101321433) (lf 9371972930014716657754) (lf 15101321433) (lf 15101321433)) (node (lf 9445881521099733975230) (lf 6936696429023057936404) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3288670247) (lf 1135019265209892940) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 1080989262411497518) (lf 13490512069) (lf 13490512069)) (node (lf 15638241481) (lf 1022421578950361108) (lf 15638241481) (lf 15638241481)) (node (lf 3309861) (lf 7010591498306157215776) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3473719) (lf 1153012775078117412) (lf 1138823)) (node (lf 1400875) (lf 139646903238740) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 9371783757939645825076) (lf 13893197963) (lf 13893197963)) (node (lf 1941675) (lf 140754333909014) (lf 1941675) (lf 1941675))) (node (node (lf 10403045515) (lf 3359083) (lf 8560145035292481929272) (lf 10403045515)) (node (lf 93091568025198314593222676) (lf 16912449582) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973385237) (lf 8043708259921224646714) (lf 5973385237) (lf 5973385237)) (node (lf 958563) (lf 1022425979412856888) (lf 958563) (lf 958563))) (node (node (lf 10256632912558071889926) (lf 16912523388) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 94905178115550791936065562) (lf 131955757547606) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8389402715) (lf 981902372551442516) (lf 8389402715) (lf 8389402715)) (node (lf 16443580633) (lf 7305703363693911605260) (lf 16443580633) (lf 16443580633))) (node (node (lf 15100813457) (lf 1135006071070359604) (lf 15100813457) (lf 15100813457)) (node (lf 14161600707) (lf 1035951066443415596) (lf 14161600707) (lf 14161600707)) (node (lf 64328477483045) (lf 138001326563388) (lf 64328477483045) (lf 64328477483045)) (node (lf 3482023) (lf 1153025968144105492) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155205) (lf 3408193) (lf 6936768496512700645414) (lf 1155205)) (node (lf 90673421238059478307651596) (lf 1135030260460388448) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062962225558880396) (lf 8265123228703135580212) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315693645) (lf 1022424878290599968) (lf 7315693645) (lf 7315693645))) (node (node (lf 9961593089371192508422) (lf 3449251) (lf 1153040264479834172) (lf 9961593089371192508422)) (node (lf 9002839869819446395028) (lf 12214501430) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881991) (lf 8855446063959214129210) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023635) (lf 1044938474623098940) (lf 2023635) (lf 2023635))) (node (node (lf 2214797333) (lf 117656804573228) (lf 2214797333) (lf 2214797333)) (node (lf 4094124085) (lf 138553766936676) (lf 4094124085) (lf 4094124085)) (node (lf 69825498701903) (lf 1135030259721961556) (lf 69825498701903) (lf 69825498701903)) (node (lf 1007707) (lf 6493992582353198022670) (lf 1007707) (lf 1007707))) (node (node (lf 88253503491431971867082756) (lf 1135007170716205110) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412634141899923931268) (lf 1008908577555300398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 65427989127207) (lf 1044959917515800588) (lf 65427989127207) (lf 65427989127207)) (node (lf 3211535) (lf 7969840199041750106134) (lf 3211535) (lf 3211535)))) (node (node (node (lf 204817) (lf 3457359) (lf 8560118009296671146032) (lf 204817)) (node (lf 3288703017) (lf 1135039056553410672) (lf 3288703017) (lf 3288703017)) (node (lf 16174932173) (lf 837769591886659638) (lf 16174932173) (lf 16174932173)) (node (lf 8523735143) (lf 140752723410980) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715085) (lf 3539327) (lf 1153043564893814872) (lf 10805715085)) (node (lf 105015777091735) (lf 131953878499386) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061472918) (lf 8486466156383682871372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072821) (lf 140752723673156) (lf 2072821) (lf 2072821))) (node (node (lf 1269787) (lf 102263507337262) (lf 1269787) (lf 1269787)) (node (lf 4228341815) (lf 98961684070444) (lf 4228341815) (lf 4228341815)) (node (lf 9371954918371161194702) (lf 9371954913417183887446) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 14093884496544902529118) (lf 1153025967741452302) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88859811120682653817520134) (lf 112159246417996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7896134315035445444742) (lf 981902372551442478) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273498697) (lf 1022439170734014478) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244315) (lf 1153011675298037792) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1253521) (lf 3342687) (lf 8191237171017337569328) (lf 1253521)) (node (lf 12550840499) (lf 15301640236) (lf 12550840499) (lf 12550840499)) (node (lf 1080977173958426768) (lf 8265123229802647207990) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 1657386792662171696) (lf 1022420481317765168) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 12013723795) (lf 1089620) (lf 12013723795) (lf 12013723795)) (node (lf 3825655861) (lf 123159127523406) (lf 3825655861) (lf 3825655861)) (node (lf 1008925627905540248) (lf 1080977167783460942) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2023607) (lf 6051198665889813790732) (lf 2023607) (lf 2023607))) (node (node (lf 12684845197) (lf 138547391594542) (lf 12684845197) (lf 12684845197)) (node (lf 4228358177) (lf 981896874993221676) (lf 4228358177) (lf 4228358177)) (node (lf 15101321377) (lf 9372026973210245202010) (lf 15101321377) (lf 15101321377)) (node (lf 141304359002353) (lf 6936768486617095995412) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 3825541157) (lf 1144026463994478599) (lf 3825541157) (lf 3825541157)) (node (lf 1646789) (lf 1135039055815114798) (lf 1646789) (lf 1646789)) (node (lf 8855486620552901755048) (lf 1022439171136667668) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260711) (lf 7010609512704666730528) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 548871) (lf 3440941) (lf 8560136014899087638560) (lf 548871)) (node (lf 11342766245) (lf 117656804573268) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 8486322028001467220020) (lf 15638143177) (lf 15638143177)) (node (lf 892971) (lf 1022407285433204758) (lf 892971) (lf 892971))) (node (node (lf 1646761) (lf 3391845) (lf 8191327243009885143088) (lf 1646761)) (node (lf 12282388627) (lf 12080021550) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 9371972910223507357750) (lf 5839167571) (lf 5839167571)) (node (lf 16175194289) (lf 1022435874480783408) (lf 16175194289) (lf 16175194289))) (node (node (lf 1220629) (lf 14630469639) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 14362001492) (lf 12416639157) (lf 12416639157)) (node (lf 104576584825607806998102042) (lf 9298122896727891165262) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16577781943) (lf 6936696424625011425292) (lf 16577781943) (lf 16577781943))) (node (node (lf 846764701211852940) (lf 837768495663366196) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4094107681) (lf 117653516222508) (lf 4094107681) (lf 4094107681)) (node (lf 17248821409) (lf 9371972933313251541088) (lf 17248821409) (lf 17248821409)) (node (lf 17249050865) (lf 8191147083631627206676) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335435) (lf 3277113) (lf 7305703376888051138596) (lf 1335435)) (node (lf 12550758539) (lf 1135024762902249558) (lf 12550758539) (lf 12550758539)) (node (lf 42336231399437) (lf 9298086853637220974644) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859787) (lf 1022420479841370138) (lf 1859787) (lf 1859787))) (node (node (lf 7453250302387237781643) (lf 3408241) (lf 7305766440476973973564) (lf 7453250302387237781643)) (node (lf 103915996995733) (lf 12080283700) (lf 103915996995733) (lf 103915996995733)) (node (lf 102762974708232082422267924) (lf 1008908577555513402) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974899) (lf 855787289937690684) (lf 974899) (lf 974899))) (node (node (lf 118209782145171) (lf 8925855788) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916399648923) (lf 126458467762266) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389402709) (lf 1135024762163740756) (lf 8389402709) (lf 8389402709)) (node (lf 17248755897) (lf 7010609501709550452748) (lf 17248755897) (lf 17248755897))) (node (node (lf 11208532131) (lf 837769595309211702) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 1144039658134208556) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076771388835266596) (lf 1022405085738827788) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211529) (lf 6789122477532624715798) (lf 3211529) (lf 3211529)))) (node (node (node (lf 188423) (lf 3195205) (lf 7231952430489609371686) (lf 188423)) (node (lf 34637904994319) (lf 1135032459349426276) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893198023) (lf 9371954894725486215220) (lf 13893198023) (lf 13893198023)) (node (lf 16175177957) (lf 140752723378208) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 3416479) (lf 8560181067388035842110) (lf 1187857)) (node (lf 34638441930791) (lf 131953610063926) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976631495) (lf 9372026955618059157562) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859795) (lf 140754334220348) (lf 1859795) (lf 1859795))) (node (node (lf 5973155865) (lf 126452763508780) (lf 5973155865) (lf 5973155865)) (node (lf 68723570860077) (lf 138554572243056) (lf 68723570860077) (lf 68723570860077)) (node (lf 12913153249393756520526) (lf 1144040757645852756) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 2056379) (lf 6789194530728616263694) (lf 2056379) (lf 2056379))) (node (node (lf 125906229469349) (lf 102263641767994) (lf 125906229469349) (lf 125906229469349)) (node (lf 47834058006599) (lf 981897974504865838) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407277777095) (lf 1022401787338113038) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227925) (lf 1153043560464629782) (lf 3227925) (lf 3227925)))) (node (node (node (lf 598057) (lf 3211609) (lf 8191201142220318539824) (lf 598057)) (node (lf 131953274978448) (lf 1144052852743716988) (lf 131953274978448) (lf 131953274978448)) (node (lf 15101190289) (lf 9371864823832450269238) (lf 15101190289) (lf 15101190289)) (node (lf 7449731119) (lf 1022420480646676518) (lf 7449731119) (lf 7449731119))) (node (node (lf 1450129) (lf 1105966) (lf 1450129) (lf 1450129)) (node (lf 105015642841239) (lf 117661435084876) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287332425) (lf 9298140910026889052236) (lf 53332287332425) (lf 53332287332425)) (node (lf 16443547829) (lf 140752723689542) (lf 16443547829) (lf 16443547829))) (node (node (lf 12550627475) (lf 9060384814) (lf 12550627475) (lf 12550627475)) (node (lf 8523341871) (lf 1144013269854748716) (lf 8523341871) (lf 8523341871)) (node (lf 1144036915530088654) (lf 8412724223781565628506) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 141304358953183) (lf 1153049057485979662) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 819747502366670982) (lf 981896874993221639) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1646665) (lf 1135026961187029038) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 1022405086275698708) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3277089) (lf 7231916398394055458848) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286739) (lf 3408175) (lf 1153025968949411872) (lf 286739)) (node (lf 11879653541) (lf 125353251864660) (lf 11879653541) (lf 11879653541)) (node (lf 5302214723) (lf 837768492375031860) (lf 5302214723) (lf 5302214723)) (node (lf 811051) (lf 1022420479572934678) (lf 811051) (lf 811051))) (node (node (lf 1812045835) (lf 3457383) (lf 1153049059767681072) (lf 1812045835)) (node (lf 1482805) (lf 13825065006) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 9372080996614564446262) (lf 14430134467) (lf 14430134467)) (node (lf 16175177905) (lf 140752723509296) (lf 16175177905) (lf 16175177905))) (node (node (lf 10182981044251920580612) (lf 15301910628) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416622745) (lf 15435874388) (lf 12416622745) (lf 12416622745)) (node (lf 1126021967331868874) (lf 9298140911126400680014) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17249001657) (lf 7231862344203410636812) (lf 17249001657) (lf 17249001657))) (node (node (lf 103364428988556) (lf 98961684070407) (lf 103364428988556) (lf 103364428988556)) (node (lf 1441185969645944864) (lf 138546787287084) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 811075) (lf 9372026976508780085344) (lf 811075) (lf 811075)) (node (lf 1157564759124345056) (lf 7010609506107596963860) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1597603) (lf 3391803) (lf 8560118002699601379364) (lf 1597603)) (node (lf 26941055082509) (lf 1026940570734198874) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980293) (lf 1080962874132299828) (lf 13758980293) (lf 13758980293)) (node (lf 9224444023323630321834) (lf 1022407286104293408) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81000834017446539126980612) (lf 3539313) (lf 1153025970828460092) (lf 81000834017446539126980612)) (node (lf 101716973625493) (lf 126455917625396) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 8265105217603160948794) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023669) (lf 891816086956720188) (lf 2023669) (lf 2023669))) (node (node (lf 963870386017198214) (lf 100064484048940) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 102816351084699) (lf 125359358771296) (lf 102816351084699) (lf 102816351084699)) (node (lf 1567320846489043028) (lf 1035947767908483156) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 1153056760913395896) (lf 1153002877996924942) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 12013854883) (lf 981884783385329718) (lf 12013854883) (lf 12013854883)) (node (lf 97926681115941660810297348) (lf 1144052852273938476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474179749) (lf 1022418279878557708) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326217) (lf 6936768487716607623190) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1237127) (lf 3342661) (lf 7231979452087373643814) (lf 1237127)) (node (lf 91277957943850287122137102) (lf 1080990363466727526) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13893165199) (lf 9371972909123995729972) (lf 13893165199) (lf 13893165199)) (node (lf 15906676941) (lf 1022418281489170468) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731789) (lf 3539325) (lf 1153040264614051902) (lf 2214731789)) (node (lf 30239992635415) (lf 113262180548666) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976533143) (lf 981896874993287244) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007157) (lf 1044959920871243838) (lf 2007157) (lf 2007157))) (node (node (lf 14563877015) (lf 138547391594540) (lf 14563877015) (lf 14563877015)) (node (lf 68723570810925) (lf 5637521452) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025162959) (lf 8265123247394833252438) (lf 123710025162959) (lf 123710025162959)) (node (lf 139104664527037) (lf 8191147080333092323342) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1026919682161262724) (lf 1035930177802911802) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217785703672605851654) (lf 1144027563506122798) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 1022413881966198798) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162391) (lf 1153022670011826202) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253511) (lf 3342681) (lf 7305766433879904206896) (lf 1253511)) (node (lf 1466419) (lf 12482723884) (lf 1466419) (lf 1466419)) (node (lf 16175079629) (lf 9298086854736732602422) (lf 16175079629) (lf 16175079629)) (node (lf 17114718439) (lf 1022425978204897318) (lf 17114718439) (lf 17114718439))) (node (node (lf 5570207763) (lf 12214919222) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 126457528238156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210304249880) (lf 9298167931624653324364) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 8523800631) (lf 140752723837016) (lf 8523800631) (lf 8523800631))) (node (node (lf 14698373275) (lf 119855827861550) (lf 14698373275) (lf 14698373275)) (node (lf 69823216672815) (lf 102260219002924) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690018337) (lf 9371954915616207143002) (lf 53332690018337) (lf 53332690018337)) (node (lf 140203773386943) (lf 6051252713483388846100) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1035927981061849222) (lf 1026932874152804428) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973286981) (lf 1080987063388209198) (lf 5973286981) (lf 5973286981)) (node (lf 128108608659625) (lf 1022418280415428628) (lf 128108608659625) (lf 128108608659625)) (node (lf 3195173) (lf 8560081971703559094304) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3473717) (lf 1153043561135718432) (lf 1204357)) (node (lf 15637815465) (lf 138547391594580) (lf 15637815465) (lf 15637815465)) (node (lf 14698520779) (lf 8412553066105004310580) (lf 14698520779) (lf 14698520779)) (node (lf 1941731) (lf 1022435872735952918) (lf 1941731) (lf 1941731))) (node (node (lf 10403029131) (lf 3260777) (lf 8560136028093227171896) (lf 10403029131)) (node (lf 33538661720085) (lf 15033172014) (lf 33538661720085) (lf 33538661720085)) (node (lf 981902380672499858) (lf 8412634134196832010298) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17248952497) (lf 1022420481854636088) (lf 17248952497) (lf 17248952497))) (node (node (lf 12147957909) (lf 16107217008) (lf 12147957909) (lf 12147957909)) (node (lf 94905178124558541550665770) (lf 119861129461846) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956382669815962) (lf 9371954909019137376334) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248985321) (lf 6936768482219049484300) (lf 17248985321) (lf 17248985321))) (node (node (lf 6509830161) (lf 1026919677798285319) (lf 6509830161) (lf 6509830161)) (node (lf 13624713411) (lf 1080983764853276716) (lf 13624713411) (lf 13624713411)) (node (lf 1859779) (lf 9372026978707803340900) (lf 1859779) (lf 1859779)) (node (lf 3260675) (lf 7231979442191768993812) (lf 3260675) (lf 3260675)))) (node (node (node (lf 172037) (lf 3522875) (lf 1153025969217847332) (lf 172037)) (node (lf 90671650296583557193433100) (lf 1135026961925505114) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758931085) (lf 8265105214304626065460) (lf 13758931085) (lf 13758931085)) (node (lf 7584194637) (lf 846764697520144416) (lf 7584194637) (lf 7584194637))) (node (node (lf 13758505101) (lf 3473779) (lf 8191246184813662093372) (lf 13758505101)) (node (lf 6936804533563976614036) (lf 102266795671606) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110882003) (lf 9298140900131284402234) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007219) (lf 1022435875286089788) (lf 2007219) (lf 2007219))) (node (node (lf 2214797335) (lf 112159112134700) (lf 2214797335) (lf 2214797335)) (node (lf 9224218816401005428890) (lf 139653010145376) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701915) (lf 1026943867054456916) (lf 69825498701915) (lf 69825498701915)) (node (lf 2056315) (lf 6493974567954688507918) (lf 2056315) (lf 2056315))) (node (node (lf 29140078338083) (lf 1080963975053443126) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840311491) (lf 1135007169977434158) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003056068993060733092) (lf 1022425976460066828) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260685) (lf 1153018271696814102) (lf 3260685) (lf 3260685)))) (node (node (node (lf 204807) (lf 3293511) (lf 6936804530807277813808) (lf 204807)) (node (lf 3288719401) (lf 1144040757645852679) (lf 3288719401) (lf 3288719401)) (node (lf 122609439662223) (lf 9372080995515052818484) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523751535) (lf 1022425978070679588) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805715087) (lf 3441023) (lf 8191327255104513048646) (lf 10805715087)) (node (lf 101717107957927) (lf 123157785346106) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191327264458147414166) (lf 1135019264605585484) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852564565) (lf 1022435875822960708) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416458905) (lf 98964972404782) (lf 12416458905) (lf 12416458905)) (node (lf 16980091061) (lf 139646432821292) (lf 16980091061) (lf 16980091061)) (node (lf 140202699612375) (lf 8412724221582542372950) (lf 140202699612375) (lf 140202699612375)) (node (lf 1153060609606910140) (lf 7010609502809062080526) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 56628540203047) (lf 1135009369739460666) (lf 56628540203047) (lf 56628540203047)) (node (lf 118211393151171) (lf 131948912214062) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870067985174806694) (lf 1022424877082640398) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326231) (lf 6493992592248802672672) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1253509) (lf 3342685) (lf 1153025970023153712) (lf 1253509)) (node (lf 3959840803) (lf 14362001452) (lf 3959840803) (lf 3959840803)) (node (lf 16175079569) (lf 8265105215404137693238) (lf 16175079569) (lf 16175079569)) (node (lf 1657386792662171752) (lf 140754334040102) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12013707411) (lf 13691314252) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 13825114190) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384921) (lf 9371981929517390020684) (lf 14564384921) (lf 14564384921)) (node (lf 2089207) (lf 5903597691702104670220) (lf 2089207) (lf 2089207))) (node (node (lf 12684894363) (lf 126452897726510) (lf 12684894363) (lf 12684894363)) (node (lf 139650796044470) (lf 1135009369000722476) (lf 139650796044470) (lf 139650796044470)) (node (lf 141302345490649) (lf 9298194960918998990938) (lf 141302345490649) (lf 141302345490649)) (node (lf 9445881521099197104318) (lf 6493992585651732906004) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3825541159) (lf 1135019265344110668) (lf 3825541159) (lf 3825541159)) (node (lf 1646791) (lf 1135032458745249838) (lf 1646791) (lf 1646791)) (node (lf 15638241449) (lf 1022424877485293588) (lf 15638241449) (lf 15638241449)) (node (lf 3162407) (lf 8191183119025716002848) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 6789194542823244169252) (lf 1204359)) (node (lf 3154485291) (lf 139647037456468) (lf 3154485291) (lf 3154485291)) (node (lf 14698504387) (lf 8265060178308352278580) (lf 14698504387) (lf 14698504387)) (node (lf 1958115) (lf 1022405086678351898) (lf 1958115) (lf 1958115))) (node (node (lf 11476787339) (lf 3391851) (lf 1153025970560024632) (lf 11476787339)) (node (lf 103916265447603) (lf 17046683694) (lf 103916265447603) (lf 103916265447603)) (node (lf 48933972254741) (lf 8265069188806141919290) (lf 48933972254741) (lf 48933972254741)) (node (lf 958547) (lf 1022435875017654328) (lf 958547) (lf 958547))) (node (node (lf 10256777027746147745798) (lf 16912449543) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178124557991190806554) (lf 138552827412566) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6107603021) (lf 1008923970718318676) (lf 6107603021) (lf 6107603021)) (node (lf 16443580601) (lf 8191147079233580695564) (lf 16443580601) (lf 16443580601))) (node (node (lf 123156108083344) (lf 1135006071204577332) (lf 123156108083344) (lf 123156108083344)) (node (lf 14161633475) (lf 1080987063388209196) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 1022395190134030348) (lf 57731139018789) (lf 57731139018789)) (node (lf 3514795) (lf 1153029266679037972) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1220741) (lf 3473729) (lf 8191147093527231856678) (lf 1220741)) (node (lf 90673421238057828838834188) (lf 1144037459580928096) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1695823) (lf 8855419039062914973748) (lf 1695823) (lf 1695823)) (node (lf 7315693613) (lf 1022425977802244128) (lf 7315693613) (lf 7315693613))) (node (node (lf 79174434898054) (lf 3187075) (lf 8560289152679581302844) (lf 79174434898054)) (node (lf 9002857884217955877012) (lf 119858981978166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653084887) (lf 9298167921729048674362) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023603) (lf 1044959920737026108) (lf 2023603) (lf 2023603))) (node (node (lf 3825410069) (lf 119855693643820) (lf 3825410069) (lf 3825410069)) (node (lf 4094124077) (lf 139653278580836) (lf 4094124077) (lf 4094124077)) (node (lf 52232909938767) (lf 1144037459110920276) (lf 52232909938767) (lf 52232909938767)) (node (lf 1007675) (lf 1153011674090078222) (lf 1007675) (lf 1007675))) (node (node (lf 88255274378863047984037892) (lf 1144014369836744758) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026930679425286276) (lf 1144016568389681198) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273252903) (lf 140752723214348) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244303) (lf 8191201127926667378710) (lf 3244303) (lf 3244303)))) (node (node (node (lf 335889) (lf 3490127) (lf 1153022671488221232) (lf 335889)) (node (lf 3288702993) (lf 1144046255204073477) (lf 3288702993) (lf 3288702993)) (node (lf 13893214353) (lf 7896044233139708969014) (lf 13893214353) (lf 13893214353)) (node (lf 7449927759) (lf 140754334023716) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456909) (lf 8926167047) (lf 11879456909) (lf 11879456909)) (node (lf 135802505339063) (lf 138550948364346) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798001593970114710) (lf 8265123241897275113548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007269) (lf 140754334285892) (lf 2007269) (lf 2007269))) (node (node (lf 50031738707987) (lf 102263641554990) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228341807) (lf 981883680853491756) (lf 4228341807) (lf 4228341807)) (node (lf 1008928926708973774) (lf 8486529212276024311894) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 14093884496544902529086) (lf 1153029266276384782) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88859811120685952419553286) (lf 963882479369502796) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486430125394151096454) (lf 1135024762163740718) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243913) (lf 1044959917650018318) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277083) (lf 1153012774809681952) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1384593) (lf 3473761) (lf 8560172052492199690288) (lf 1384593)) (node (lf 12148170915) (lf 15435874348) (lf 12148170915) (lf 12148170915)) (node (lf 1080987069697327248) (lf 9298140897932261146678) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 1657386792662138928) (lf 1022421580829409328) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 14161207443) (lf 1106004) (lf 14161207443) (lf 14161207443)) (node (lf 3825639449) (lf 126457662455886) (lf 3825639449) (lf 3825639449)) (node (lf 1794139) (lf 1135020364117213262) (lf 1794139) (lf 1794139)) (node (lf 17114783975) (lf 6493920523659648335884) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805747853) (lf 138547525812270) (lf 10805747853) (lf 10805747853)) (node (lf 4228325425) (lf 1008918473160097836) (lf 4228325425) (lf 4228325425)) (node (lf 141302345490593) (lf 9372081016405773746266) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304359002337) (lf 7010555462912068419604) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 7046766629) (lf 113258758045774) (lf 7046766629) (lf 7046766629)) (node (lf 14564270277) (lf 1144046255204073518) (lf 14564270277) (lf 14564270277)) (node (lf 909421) (lf 1044959918052671508) (lf 909421) (lf 909421)) (node (lf 3309863) (lf 7231970441589584003104) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155659) (lf 3457325) (lf 1153024869437767712) (lf 155659)) (node (lf 11879653543) (lf 119855693643860) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 9371765743541136310324) (lf 1663051) (lf 1663051)) (node (lf 909411) (lf 1022408384944848918) (lf 909411) (lf 909411))) (node (node (lf 7379454317793767374980) (lf 3424613) (lf 1153040263674527792) (lf 7379454317793767374980)) (node (lf 12550824099) (lf 12214255662) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 9298194941127789690934) (lf 6107603027) (lf 6107603027)) (node (lf 16175177961) (lf 1022439173015715888) (lf 16175177961) (lf 16175177961))) (node (node (lf 46732801122323) (lf 14630838362) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416639145) (lf 14630469716) (lf 12416639145) (lf 12416639145)) (node (lf 122610245066955) (lf 9371909873022863589454) (lf 122610245066955) (lf 122610245066955)) (node (lf 16577650871) (lf 8191075021639542636556) (lf 16577650871) (lf 16577650871))) (node (node (lf 87971266199692) (lf 837768495797583924) (lf 87971266199692) (lf 87971266199692)) (node (lf 4094042145) (lf 119852807913516) (lf 4094042145) (lf 4094042145)) (node (lf 1153045214564909216) (lf 9298194964217533874272) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17249050849) (lf 1153018271562596372) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597579) (lf 3309881) (lf 8560081973902582349860) (lf 1597579)) (node (lf 102266058326154) (lf 1144031962022789206) (lf 102266058326154) (lf 102266058326154)) (node (lf 5167996941) (lf 963869282075836468) (lf 5167996941) (lf 5167996941)) (node (lf 1859755) (lf 1022424877887946778) (lf 1859755) (lf 1859755))) (node (node (lf 1155085) (lf 3441009) (lf 7969849227131725791292) (lf 1155085)) (node (lf 99517816152213) (lf 117659824472116) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 1080966172667183162) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 1022421581634715708) (lf 811059) (lf 811059))) (node (node (lf 819738705199775878) (lf 9060073516) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 103916399583387) (lf 131956025983066) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389402701) (lf 1144031961552699476) (lf 8389402701) (lf 8389402701)) (node (lf 15638143161) (lf 1153024868095590412) (lf 15638143161) (lf 15638143161))) (node (node (lf 11476967587) (lf 918834388467810358) (lf 11476967587) (lf 11476967587)) (node (lf 55531042086981) (lf 1144040757645852716) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132933) (lf 1022407284762116108) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227913) (lf 6936696430122569564182) (lf 3227913) (lf 3227913)))) (node (node (node (lf 319495) (lf 3227973) (lf 8560118003799113007142) (lf 319495)) (node (lf 34637770711055) (lf 1144039658604183652) (lf 34637770711055) (lf 34637770711055)) (node (lf 14966972619) (lf 8486529193584326639668) (lf 14966972619) (lf 14966972619)) (node (lf 16980517101) (lf 140754333990944) (lf 16980517101) (lf 16980517101))) (node (node (lf 1140973581) (lf 3441021) (lf 1153030369009254462) (lf 1140973581)) (node (lf 34638441930775) (lf 138550679928886) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609976631447) (lf 9372080998813587701818) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859763) (lf 1022424880303865918) (lf 1859763) (lf 1859763))) (node (node (lf 10268893333) (lf 126452897726508) (lf 10268893333) (lf 10268893333)) (node (lf 4094074925) (lf 139654083887216) (lf 4094074925) (lf 4094074925)) (node (lf 123710025195735) (lf 1135039055815114836) (lf 123710025195735) (lf 123710025195735)) (node (lf 2072701) (lf 7010555459613533536270) (lf 2072701) (lf 2072701))) (node (node (lf 810740302977712260) (lf 963872583899070522) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 47834057990211) (lf 1035941170838618158) (lf 47834057990211) (lf 47834057990211)) (node (lf 135805324288167) (lf 1022405085873045518) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277077) (lf 7010555466210603302938) (lf 3277077) (lf 3277077)))) (node (node (node (lf 79791760605869320014184452) (lf 3227993) (lf 8560136023695180660784) (lf 79791760605869320014184452)) (node (lf 16107577488) (lf 1144052852877934716) (lf 16107577488) (lf 16107577488)) (node (lf 16174932113) (lf 7896134305132256542774) (lf 16174932113) (lf 16174932113)) (node (lf 16175194343) (lf 1130506871703568422) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 12080685108) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 119860458373196) (lf 100617327796375) (lf 100617327796375)) (node (lf 103971162662587912732344344) (lf 9371927886321861476428) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023543) (lf 140754334302278) (lf 2023543) (lf 2023543))) (node (node (lf 14698111123) (lf 117656670355502) (lf 14698111123) (lf 14698111123)) (node (lf 34638576148527) (lf 918834384642424876) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 8486511200076538052698) (lf 1843297) (lf 1843297)) (node (lf 141304358953151) (lf 5903633724897170210836) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1035920284480454790) (lf 981896878013235276) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4899528773) (lf 1144034160575987758) (lf 4899528773) (lf 4899528773)) (node (lf 13282160193960348811304) (lf 1022407285298987028) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3359011) (lf 7305703374689027883040) (lf 3359011) (lf 3359011))))) (node (node (node (node (lf 548883) (lf 3457327) (lf 8191237162221244547104) (lf 548883)) (node (lf 12416524453) (lf 125351037140999) (lf 12416524453) (lf 12416524453)) (node (lf 6107553867) (lf 7896044232040197341236) (lf 6107553867) (lf 6107553867)) (node (lf 614443) (lf 1022421579084578838) (lf 614443) (lf 614443))) (node (node (lf 5033271307) (lf 3539303) (lf 7010609525898806263864) (lf 5033271307)) (node (lf 33538930286629) (lf 688174) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134419) (lf 918836584202731578) (lf 14430134419) (lf 14430134419)) (node (lf 17248952553) (lf 140749300523056) (lf 17248952553) (lf 17248952553))) (node (node (lf 83418980840614172431630340) (lf 15435874309) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 833265998702641304) (lf 16107044948) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1126021967331868826) (lf 9371927887421373104206) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16577798361) (lf 1153011673955860492) (lf 16577798361) (lf 16577798361))) (node (node (lf 103364831641740) (lf 98965106884660) (lf 103364831641740) (lf 103364831641740)) (node (lf 1597507) (lf 139646433132588) (lf 1597507) (lf 1597507)) (node (lf 811043) (lf 9372081019704308629600) (lf 811043) (lf 811043)) (node (lf 3162371) (lf 7231970434992514236436) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 7010609514903689986084) (lf 7158066364012550996100)) (node (lf 33538393350157) (lf 1026940570868416602) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980237) (lf 1135006070466052148) (lf 13758980237) (lf 13758980237)) (node (lf 1941613) (lf 1022408385615937568) (lf 1941613) (lf 1941613))) (node (node (lf 9887797121270329483268) (lf 3359091) (lf 7969876248729490063420) (lf 9887797121270329483268)) (node (lf 134702591025317) (lf 131953475846196) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641372183) (lf 9298122885732774887482) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056437) (lf 1022425979681292348) (lf 2056437) (lf 2056437))) (node (node (lf 963870385950048390) (lf 100064618266668) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150620029098) (lf 126458870415456) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 1080983764853276756) (lf 1826911) (lf 1826911)) (node (lf 1108019664322756792) (lf 6493929531958414721038) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 12013887651) (lf 1008906381149601846) (lf 12013887651) (lf 12013887651)) (node (lf 97926681115943859833552900) (lf 1080962874132037678) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9003074085041039229124) (lf 846753702403866636) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178765) (lf 7010555464011580047382) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1368199) (lf 3162439) (lf 8191210143922015158310) (lf 1368199)) (node (lf 1450033) (lf 1135033558861054054) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 9298194940028278063156) (lf 16040845519) (lf 16040845519)) (node (lf 16980484301) (lf 846766896543399972) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288473613) (lf 3359103) (lf 1153043563148984382) (lf 3288473613)) (node (lf 65425170161703) (lf 12482936890) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804653068439) (lf 1008918473160163404) (lf 135804653068439) (lf 135804653068439)) (node (lf 8389566565) (lf 140752723623998) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780629) (lf 138547525812268) (lf 10805780629) (lf 10805780629)) (node (lf 12685107381) (lf 119852807602220) (lf 12685107381) (lf 12685107381)) (node (lf 140202833862871) (lf 8855419057754612645974) (lf 140202833862871) (lf 140202833862871)) (node (lf 1153060609606975724) (lf 8560081961807954444302) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1026919682362613892) (lf 1035930177937129530) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 98531217821732469624815622) (lf 119852807913518) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394310) (lf 1022418280012775438) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211543) (lf 7010609509406131847194) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384583) (lf 3359067) (lf 7969849220534656024624) (lf 1384583)) (node (lf 3691421747) (lf 13690830892) (lf 3691421747) (lf 3691421747)) (node (lf 15101173905) (lf 963870381587464246) (lf 15101173905) (lf 15101173905)) (node (lf 16040911055) (lf 1022435873809694758) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812127763) (lf 12483338298) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 131955086458956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509769) (lf 9371954907919625748556) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986798679) (lf 140754334449752) (lf 7986798679) (lf 7986798679))) (node (node (lf 981886983751221386) (lf 123154362794030) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 140200551866551) (lf 981886979388424236) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510288929) (lf 8486529214475047567450) (lf 6510288929) (lf 6510288929)) (node (lf 9445881521099734106334) (lf 6493974571253223391252) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1384489) (lf 1080976069681348684) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 1135030259721961518) (lf 7047028805) (lf 7047028805)) (node (lf 16175145191) (lf 846758100450377748) (lf 16175145191) (lf 16175145191)) (node (lf 3227941) (lf 1153018272367902752) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 6789149506826970382372) (lf 1335429)) (node (lf 15637881001) (lf 138546787287047) (lf 15637881001) (lf 15637881001)) (node (lf 13893198019) (lf 8855274923874838855732) (lf 13893198019) (lf 13893198019)) (node (lf 2056429) (lf 1022439171270885398) (lf 2056429) (lf 2056429))) (node (node (lf 11476770955) (lf 3309929) (lf 1153024871048380472) (lf 11476770955)) (node (lf 93091568025198314593337380) (lf 15435874350) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5704933397) (lf 8855355991966666555450) (lf 5704933397) (lf 5704933397)) (node (lf 9445818464107210014896) (lf 1022421581366280248) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 810731505810817156) (lf 16107233392) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550665754) (lf 123159664394326) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510305365) (lf 8486529207877977800782) (lf 6510305365) (lf 6510305365)) (node (lf 17248985305) (lf 7010555458514021908492) (lf 17248985305) (lf 17248985305))) (node (node (lf 1297089471455625232) (lf 1035926879268028468) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14161584323) (lf 1135026961187029036) (lf 14161584323) (lf 14161584323)) (node (lf 1859747) (lf 9372081021903331885156) (lf 1859747) (lf 1859747)) (node (lf 3293443) (lf 7969849205141493235732) (lf 3293443) (lf 3293443)))) (node (node (node (lf 303109) (lf 3350935) (lf 1153029267752779812) (lf 303109)) (node (lf 90673421238059478307651620) (lf 1026943869269082208) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15906480269) (lf 9298122882434240004148) (lf 15906480269) (lf 15906480269)) (node (lf 7584194605) (lf 1022420480244023328) (lf 7584194605) (lf 7584194605))) (node (node (lf 918813498284261508) (lf 3539315) (lf 1153030368875036732) (lf 918813498284261508)) (node (lf 9002857885867424759972) (lf 112162400469046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 9371927876426256826426) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056439) (lf 999902478013808700) (lf 2056439) (lf 2056439))) (node (node (lf 3825410071) (lf 8926167084) (lf 3825410071) (lf 3825410071)) (node (lf 9224227823600260169882) (lf 126459138850916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690001999) (lf 1035951066443415636) (lf 53332690001999) (lf 53332690001999)) (node (lf 1024123) (lf 6936696425724523053070) (lf 1024123) (lf 1024123))) (node (node (lf 29140078370853) (lf 1080963975187660854) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840344261) (lf 1144014369366392878) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074083391570215076) (lf 1022435872064864268) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293453) (lf 7010609507207108591638) (lf 3293453) (lf 3293453)))) (node (node (node (lf 598023) (lf 3342663) (lf 7010591507102250238000) (lf 598023)) (node (lf 3288719377) (lf 1144040758250029158) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092016033906830) (lf 7527109351664846848054) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 1022435873675477028) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879456911) (lf 3473791) (lf 1153040265150922822) (lf 11879456911)) (node (lf 101717107957911) (lf 125356808634426) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571222) (lf 1144026463994544204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852564533) (lf 1022439174357893188) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563942553) (lf 100064484048942) (lf 14563942553) (lf 14563942553)) (node (lf 138551150198964) (lf 837768490630152236) (lf 138551150198964) (lf 138551150198964)) (node (lf 140202699612367) (lf 8855446079352376918102) (lf 140202699612367) (lf 140202699612367)) (node (lf 1139548161054703804) (lf 1153024868229808142) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88858040197222780681601030) (lf 1144016568860000314) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127007486173379) (lf 138546787287086) (lf 127007486173379) (lf 127007486173379)) (node (lf 1908841) (lf 1022425976594284558) (lf 1908841) (lf 1908841)) (node (lf 3162395) (lf 6789140497428692369440) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1384581) (lf 3162463) (lf 7305793455477668479024) (lf 1384581)) (node (lf 3959840787) (lf 14630469676) (lf 3959840787) (lf 3959840787)) (node (lf 1080987069697327304) (lf 8486466144289054965814) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 13577312605488510992432) (lf 1022418282294476848) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161191059) (lf 13825515598) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 117661569302606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272265) (lf 9372026965513663807564) (lf 15101272265) (lf 15101272265)) (node (lf 2023655) (lf 6493893502061884063756) (lf 2023655) (lf 2023655))) (node (node (lf 10403094669) (lf 131950321729582) (lf 10403094669) (lf 10403094669)) (node (lf 17047216314) (lf 1144016568389681196) (lf 17047216314) (lf 17047216314)) (node (lf 123710025179297) (lf 9371981937213971415130) (lf 123710025179297) (lf 123710025179297)) (node (lf 9408965512754617893054) (lf 7010501419716539875348) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7046766631) (lf 1144026463994478597) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 1144039658134208558) (lf 14564270279) (lf 14564270279)) (node (lf 16175145161) (lf 1022425976996937748) (lf 16175145161) (lf 16175145161)) (node (lf 3211559) (lf 8560118000500578123808) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335431) (lf 3178809) (lf 6936768495413189017636) (lf 1335431)) (node (lf 3959791659) (lf 981902375571374166) (lf 3959791659) (lf 3959791659)) (node (lf 14698504331) (lf 8855355988668131672116) (lf 14698504331) (lf 14698504331)) (node (lf 2056431) (lf 1022413882771505178) (lf 2056431) (lf 2056431))) (node (node (lf 13624270987) (lf 3457387) (lf 8191327247407931654200) (lf 13624270987)) (node (lf 101716973740197) (lf 102266661453876) (lf 101716973740197) (lf 101716973740197)) (node (lf 7852433477) (lf 9298086856935755857978) (lf 7852433477) (lf 7852433477)) (node (lf 958515) (lf 1044959920468590648) (lf 958515) (lf 958515))) (node (node (lf 84023517546404981246148614) (lf 16912539772) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105016045559987) (lf 139652339056726) (lf 105016045559987) (lf 105016045559987)) (node (lf 8389353557) (lf 1026938369496236116) (lf 8389353557) (lf 8389353557)) (node (lf 16443449529) (lf 8560081960708442816524) (lf 16443449529) (lf 16443449529))) (node (node (lf 1335331) (lf 1144013270325116980) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 1135030259721961516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 64328208785445) (lf 1022398488668962828) (lf 64328208785445) (lf 64328208785445)) (node (lf 3547567) (lf 1153030366190682132) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1351813) (lf 3522881) (lf 8560081975002093977638) (lf 1351813)) (node (lf 90673421238059478307602444) (lf 1035953267547095140) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232104534031) (lf 9371927873127721943092) (lf 52232104534031) (lf 52232104534031)) (node (lf 8389501005) (lf 1022435873407041568) (lf 8389501005) (lf 8389501005))) (node (node (lf 927820697673220230) (lf 3219847) (lf 1153043563014766652) (lf 927820697673220230)) (node (lf 9002857885867424645268) (lf 123157516910646) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881943) (lf 9371954898024021098554) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056419) (lf 1130531062436134972) (lf 2056419) (lf 2056419))) (node (node (lf 5972893717) (lf 119855827861548) (lf 5972893717) (lf 5972893717)) (node (lf 8389107771) (lf 131956831289446) (lf 8389107771) (lf 8389107771)) (node (lf 69825364451415) (lf 1080989262411497556) (lf 69825364451415) (lf 69825364451415)) (node (lf 2072827) (lf 7305658328797149446158) (lf 2072827) (lf 2072827))) (node (node (lf 88255274414891845003001860) (lf 1144014369970962486) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026932878448541828) (lf 112155823800366) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563847118798918) (lf 140754333827084) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260687) (lf 1153024868766679062) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598033) (lf 3424597) (lf 7010609521500759752752) (lf 598033)) (node (lf 7583703085) (lf 1144046255673950320) (lf 7583703085) (lf 7583703085)) (node (lf 15101190345) (lf 8264979114614571089974) (lf 15101190345) (lf 15101190345)) (node (lf 7449927727) (lf 1022413883576811558) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187981) (lf 1089580) (lf 1187981) (lf 1187981)) (node (lf 101717107859607) (lf 139650460008506) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 8412697194487219961932) (lf 1777753) (lf 1777753)) (node (lf 2007221) (lf 1022435875957178438) (lf 2007221) (lf 2007221))) (node (node (lf 50031738707979) (lf 112159112134702) (lf 50031738707979) (lf 50031738707979)) (node (lf 8523341883) (lf 1008905279020367916) (lf 8523341883) (lf 8523341883)) (node (lf 1144037465621479638) (lf 9298194958719975735382) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 14093884496544902398014) (lf 1153030365788028942) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88859811120685952352403462) (lf 963882479503720524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466154191170060422) (lf 1008926169741606958) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243881) (lf 140752723230734) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178785) (lf 6789194540624220913696) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1646737) (lf 3490145) (lf 1153029268558086192) (lf 1646737)) (node (lf 12148170899) (lf 16107044908) (lf 12148170899) (lf 12148170899)) (node (lf 1080987069697294480) (lf 9371927874227233570870) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1657386792527921200) (lf 1022424879364341808) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 12013756563) (lf 14362402902) (lf 12013756563) (lf 12013756563)) (node (lf 11511025036863824265240) (lf 131955220676686) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6376087579) (lf 8043744299713359953998) (lf 6376087579) (lf 6376087579)) (node (lf 17114783959) (lf 7231790286609372577804) (lf 17114783959) (lf 17114783959))) (node (node (lf 12684894357) (lf 139646903238702) (lf 12684894357) (lf 12684894357)) (node (lf 4228325409) (lf 1035940071326973996) (lf 4228325409) (lf 4228325409)) (node (lf 17248821465) (lf 8486529217773582450784) (lf 17248821465) (lf 17248821465)) (node (lf 17249067249) (lf 7231916391796985692180) (lf 17249067249) (lf 17249067249))) (node (node (lf 3825606697) (lf 963883578881130574) (lf 3825606697) (lf 3825606697)) (node (lf 15638012101) (lf 1144052852273938478) (lf 15638012101) (lf 15638012101)) (node (lf 893027) (lf 140752723279892) (lf 893027) (lf 893027)) (node (lf 3326247) (lf 7305757417884556427296) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 286731) (lf 3522861) (lf 7969849211738563002400) (lf 286731)) (node (lf 12416524455) (lf 119855827861588) (lf 12416524455) (lf 12416524455)) (node (lf 5302231115) (lf 7527109350565335220276) (lf 5302231115) (lf 5302231115)) (node (lf 909387) (lf 1022413882503069718) (lf 909387) (lf 909387))) (node (node (lf 1138699) (lf 3457381) (lf 8560289146082511536176) (lf 1138699)) (node (lf 12550824083) (lf 12482723886) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 9371981917422762115126) (lf 6107619411) (lf 6107619411)) (node (lf 132507057856689) (lf 1044959919931719728) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 46732801155093) (lf 15033475168) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639129) (lf 15033172052) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066907) (lf 8265123242996786741326) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249001705) (lf 1153009474932572172) (lf 17249001705) (lf 17249001705))) (node (node (lf 103364831690900) (lf 918833288956182580) (lf 103364831690900) (lf 103364831690900)) (node (lf 3825606689) (lf 123151745450028) (lf 3825606689) (lf 3825606689)) (node (lf 827491) (lf 9371981940512506298464) (lf 827491) (lf 827491)) (node (lf 141304224686305) (lf 7010591491709087449108) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1335443) (lf 3326265) (lf 1153018272636338212) (lf 1335443)) (node (lf 26941055131661) (lf 1144031962157006934) (lf 26941055131661) (lf 26941055131661)) (node (lf 5167947789) (lf 1008905279020630068) (lf 5167947789) (lf 5167947789)) (node (lf 2056395) (lf 1022435873004388378) (lf 2056395) (lf 2056395))) (node (node (lf 9887652990688889487364) (lf 3457393) (lf 8191210156016643063868) (lf 9887652990688889487364)) (node (lf 103916265447589) (lf 119858847760436) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775721031) (lf 1135009369000935482) (lf 52232775721031) (lf 52232775721031)) (node (lf 679987) (lf 882808887701962812) (lf 679987) (lf 679987))) (node (node (lf 963853893275631750) (lf 98964972404780) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911276699) (lf 138553095848026) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389304397) (lf 1008926169741606996) (lf 8389304397) (lf 8389304397)) (node (lf 1153056760913527000) (lf 1153025967607234572) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 12013838499) (lf 918834388602028086) (lf 12013838499) (lf 12013838499)) (node (lf 97926090784102505085681668) (lf 1135039055815114796) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307766132901) (lf 1022408384273760268) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260681) (lf 1153009475603660822) (lf 3260681) (lf 3260681)))) (node (node (node (lf 581639) (lf 3260741) (lf 1153022670817132582) (lf 581639)) (node (lf 91277957943850287122169894) (lf 1144039658738401380) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14966972615) (lf 8855464075059188760628) (lf 14966972615) (lf 14966972615)) (node (lf 16175177933) (lf 1022408385884373028) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731791) (lf 3473789) (lf 8191327250706466537534) (lf 2214731791)) (node (lf 65425170178103) (lf 139650191573046) (lf 65425170178103) (lf 65425170178103)) (node (lf 118211661586583) (lf 8043708269816829296716) (lf 118211661586583) (lf 118211661586583)) (node (lf 1728691) (lf 1022425979815510078) (lf 1728691) (lf 1728691))) (node (node (lf 10805780631) (lf 131950321729580) (lf 10805780631) (lf 10805780631)) (node (lf 8389107765) (lf 139654889193596) (lf 8389107765) (lf 8389107765)) (node (lf 123710025195727) (lf 1144046255204073556) (lf 123710025195727) (lf 123710025195727)) (node (lf 14020088513050675347516) (lf 7231916388498450808846) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1026913085091496068) (lf 1008908580172857402) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 56630687948871) (lf 1080977167783411758) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 1022407284896333838) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293461) (lf 7231916395095520575514) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1106053) (lf 3277145) (lf 1153024870511509552) (lf 1106053)) (node (lf 131953274978448) (lf 376876) (lf 131953274978448) (lf 131953274978448)) (node (lf 15101173961) (lf 8043708257722201391158) (lf 15101173961) (lf 15101173961)) (node (lf 17114734831) (lf 1022421580158320678) (lf 17114734831) (lf 17114734831))) (node (node (lf 1543675923) (lf 12080701492) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 123158993305676) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691760790363645214744) (lf 8412724216084984234060) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 8523800679) (lf 1022439175700070488) (lf 8523800679) (lf 8523800679))) (node (node (lf 12550627467) (lf 117656804573230) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705591) (lf 1144014369366392876) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338137) (lf 8855446081551400173658) (lf 6510338137) (lf 6510338137)) (node (lf 141304358887647) (lf 6789077440436839301140) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8486322021408760414342) (lf 1008918475643289676) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973286983) (lf 1026943867054456878) (lf 5973286983) (lf 5973286983)) (node (lf 13282160193960214593576) (lf 1022408384810631188) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3424547) (lf 7969786161343779700768) (lf 3424547) (lf 3424547))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 1153029267484344352) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 125353386082388) (lf 15637749925) (lf 15637749925)) (node (lf 5302214667) (lf 8043618184630142189620) (lf 5302214667) (lf 5302214667)) (node (lf 109412288176133264657432618) (lf 1022424877619511318) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812062219) (lf 3178857) (lf 7969840217733447778360) (lf 1812062219)) (node (lf 33538930286613) (lf 14362001454) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569923) (lf 8043699252721969889338) (lf 14698569923) (lf 14698569923)) (node (lf 141303419314353) (lf 140754334122032) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10182981059645284720644) (lf 15436128358) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1531963) (lf 16912449620) (lf 1531963) (lf 1531963)) (node (lf 1126021967331803290) (lf 8855446074954330406990) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16577798329) (lf 6494001588452941152268) (lf 16577798329) (lf 16577798329))) (node (node (lf 1318945) (lf 1008905281503756340) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 1008926169741606956) (lf 4765294659) (lf 4765294659)) (node (lf 1876195) (lf 9298194966416557129828) (lf 1876195) (lf 1876195)) (node (lf 3195139) (lf 7969840197942238478356) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3473723) (lf 8191201135623248773156) (lf 1089541)) (node (lf 33538124849165) (lf 1080983766396960858) (lf 33538124849165) (lf 33538124849165)) (node (lf 112713566560397) (lf 1144013269855010868) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194661) (lf 1022413883174158368) (lf 7584194661) (lf 7584194661))) (node (node (lf 9731940491) (lf 3391859) (lf 1153029269363392572) (lf 9731940491)) (node (lf 134702591025301) (lf 138550545711156) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151174) (lf 8265123232001670463546) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007267) (lf 1130512370738184252) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 102263507337260) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 131956428636256) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690034775) (lf 1135026961187029076) (lf 53332690034775) (lf 53332690034775)) (node (lf 1153056760108089528) (lf 7305586271203111387150) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 8338730055520019054755) (lf 1026920779524898870) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681115943860034904068) (lf 1144013269854748718) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9003074085041039229092) (lf 1022421578413490188) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195149) (lf 7231916392896497319958) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1630343) (lf 3211591) (lf 1153025969352065062) (lf 1630343)) (node (lf 3288719405) (lf 1135033558995271782) (lf 3288719405) (lf 3288719405)) (node (lf 14966972559) (lf 9371981916323250487348) (lf 14966972559) (lf 14966972559)) (node (lf 1957999) (lf 1022420480512458788) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 3383707) (lf 1153049060707205182) (lf 3288604689)) (node (lf 93696104730989123407855654) (lf 117660227125306) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 1026932871938080844) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566549) (lf 140754334236734) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416393365) (lf 139646903238700) (lf 12416393365) (lf 12416393365)) (node (lf 139100906021045) (lf 123151745138732) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202833862863) (lf 9298140915524447191126) (lf 140202833862863) (lf 140202833862863)) (node (lf 9445872513900345131196) (lf 1153018271159943182) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1368103) (lf 1080966174076698682) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 123151745450030) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266394278) (lf 846754801915494414) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227927) (lf 1153024869035114522) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1646727) (lf 3391835) (lf 8191210149419573297200) (lf 1646727)) (node (lf 3959857203) (lf 13825065004) (lf 3959857203) (lf 3959857203)) (node (lf 16174915729) (lf 1035927976699134006) (lf 16174915729) (lf 16174915729)) (node (lf 17114718415) (lf 1044959919260631078) (lf 17114718415) (lf 17114718415))) (node (node (lf 10134659219) (lf 12483354682) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 138552156323916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272279) (lf 8855464088253328293964) (lf 15101272279) (lf 15101272279)) (node (lf 7986798647) (lf 140753059471464) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805797013) (lf 125353251864622) (lf 10805797013) (lf 10805797013)) (node (lf 12819316918) (lf 1008908577555300396) (lf 12819316918) (lf 12819316918)) (node (lf 1585320401457315872) (lf 8855464095949909688410) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 9445881521099734106302) (lf 6789122476433113088020) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2751782949) (lf 1080976069815566412) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 1144037459110920238) (lf 7047159881) (lf 7047159881)) (node (lf 16175145189) (lf 1022420479438716948) (lf 16175145189) (lf 16175145189)) (node (lf 3260709) (lf 6936804522011184791584) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 7010510435711887654948) (lf 1597573)) (node (lf 8560118009301034123428) (lf 138547525812308) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698537163) (lf 9297996781644673400884) (lf 14698537163) (lf 14698537163)) (node (lf 1941707) (lf 1044959918186889238) (lf 1941707) (lf 1941707))) (node (node (lf 13624254603) (lf 3342697) (lf 8191210153817619808312) (lf 13624254603)) (node (lf 93091568025196665124454420) (lf 16107044910) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5973385285) (lf 9371864826031473524794) (lf 5973385285) (lf 5973385285)) (node (lf 974965) (lf 1022424879901212728) (lf 974965) (lf 974965))) (node (node (lf 1237015) (lf 16912449541) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 126458199326806) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510305357) (lf 9372026966613175435342) (lf 6510305357) (lf 6510305357)) (node (lf 17248985273) (lf 7231916387398939181068) (lf 17248985273) (lf 17248985273))) (node (node (lf 15100813465) (lf 1080962875541815348) (lf 15100813465) (lf 15100813465)) (node (lf 13624729795) (lf 1144034160575987756) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 9372081023002843512934) (lf 1876069) (lf 1876069)) (node (lf 3416479) (lf 8560145015501272629268) (lf 3416479) (lf 3416479)))) (node (node (node (lf 565253) (lf 3375425) (lf 6789194543922755797030) (lf 565253)) (node (lf 90673421184014633310388236) (lf 1026943869403299936) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130305886822541) (lf 9371909858729212428340) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501029) (lf 1022421579755667488) (lf 8389501029) (lf 8389501029))) (node (node (lf 9961448974183116652550) (lf 3252619) (lf 8191327249606954909756) (lf 9961448974183116652550)) (node (lf 9002857885867424759956) (lf 113261912113206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 8412724206189379584058) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023651) (lf 1022439173821022268) (lf 2023651) (lf 2023651))) (node (node (lf 5972893719) (lf 9060384812) (lf 5972893719) (lf 5972893719)) (node (lf 1548349) (lf 131956697071716) (lf 1548349) (lf 1548349)) (node (lf 69825498701911) (lf 1080987063388209236) (lf 69825498701911) (lf 69825498701911)) (node (lf 1040507) (lf 1153009475066789902) (lf 1040507) (lf 1040507))) (node (node (lf 55528894341157) (lf 1135007170581987382) (lf 55528894341157) (lf 55528894341157)) (node (lf 918844288368394372) (lf 918836583665713198) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 1022439170599796748) (lf 1892455) (lf 1892455)) (node (lf 3162383) (lf 7305757412386998288406) (lf 3162383) (lf 3162383)))) (node (node (node (lf 204805) (lf 3408207) (lf 8191183127821809025072) (lf 204805)) (node (lf 7583703087) (lf 1135039056419192944) (lf 7583703087) (lf 7583703087)) (node (lf 15101190349) (lf 7600896327959819272246) (lf 15101190349) (lf 15101190349)) (node (lf 7584210991) (lf 1044959919126413348) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187983) (lf 3506559) (lf 1153043563685855302) (lf 1187983)) (node (lf 105015777091751) (lf 126456320278586) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076770979996205891734) (lf 8265105227498765598796) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852433461) (lf 1044959921273897028) (lf 7852433461) (lf 7852433461))) (node (node (lf 14564139161) (lf 100064618266670) (lf 14564139161) (lf 14564139161)) (node (lf 1564735) (lf 918833285130780716) (lf 1564735) (lf 1564735)) (node (lf 140202699579599) (lf 9298167937122211463254) (lf 140202699579599) (lf 140202699579599)) (node (lf 2089087) (lf 8191210130727875624974) (lf 2089087) (lf 2089087))) (node (node (lf 88859811084653856798556166) (lf 112159112200268) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023109831) (lf 139646433132590) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243941) (lf 1022435872199081998) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195163) (lf 6936714450018637217824) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1646725) (lf 3318163) (lf 7969876242132420296752) (lf 1646725)) (node (lf 12282405043) (lf 15033172012) (lf 12282405043) (lf 12282405043)) (node (lf 1008919579920498832) (lf 9298122883533751631926) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 13577312605488510992432) (lf 846773493613166640) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403111059) (lf 13825531982) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 119860592590926) (lf 1515577) (lf 1515577)) (node (lf 15101272217) (lf 9372081008709192351820) (lf 15101272217) (lf 15101272217)) (node (lf 2023639) (lf 1152999579327774732) (lf 2023639) (lf 2023639))) (node (node (lf 12684845205) (lf 131950455947310) (lf 12684845205) (lf 12684845205)) (node (lf 17047216310) (lf 112155823800364) (lf 17047216310) (lf 17047216310)) (node (lf 17248821471) (lf 9298239996915272777818) (lf 17248821471) (lf 17248821471)) (node (lf 17249067261) (lf 6789194534027151147028) (lf 17249067261) (lf 17249067261))) (node (node (lf 3288670245) (lf 1144026464464650316) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 1135033558256893998) (lf 15638012103) (lf 15638012103)) (node (lf 16175145129) (lf 1022435872601735188) (lf 16175145129) (lf 16175145129)) (node (lf 3227943) (lf 1153022670414479392) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597575) (lf 3211577) (lf 7010555471708161441828) (lf 1597575)) (node (lf 3959808043) (lf 1008923973201428566) (lf 3959808043) (lf 3959808043)) (node (lf 8043708269824413548682) (lf 9371864822732938641460) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958091) (lf 1022418280818081818) (lf 1958091) (lf 1958091))) (node (node (lf 11476885643) (lf 3285391) (lf 1153043562746331192) (lf 11476885643)) (node (lf 101716973740181) (lf 112162266251316) (lf 101716973740181) (lf 101716973740181)) (node (lf 5704818709) (lf 963872580610719802) (lf 5704818709) (lf 5704818709)) (node (lf 974947) (lf 140752723574840) (lf 974947) (lf 974947))) (node (node (lf 10256777044238889312262) (lf 17046741118) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 105016045559979) (lf 123159932829786) (lf 105016045559979) (lf 105016045559979)) (node (lf 8389353549) (lf 1035945568885194836) (lf 8389353549) (lf 8389353549)) (node (lf 17248887001) (lf 1153018271025725452) (lf 17248887001) (lf 17248887001))) (node (node (lf 2617548835) (lf 1144013270459334708) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 1144037459110920236) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 1022399588180606988) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3383707) (lf 1153040261795479572) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1613957) (lf 3547567) (lf 1153018272770555942) (lf 1613957)) (node (lf 34637904994343) (lf 1035953267681312868) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232104501263) (lf 8855446060660679245876) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389500973) (lf 1022439171941974048) (lf 8389500973) (lf 8389500973))) (node (node (lf 113259362508934) (lf 3375485) (lf 1153049060572987452) (lf 113259362508934)) (node (lf 1499191) (lf 125356540198966) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 9298185936127558189114) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056403) (lf 140750105632828) (lf 2056403) (lf 2056403))) (node (node (lf 3825475609) (lf 123154362794028) (lf 3825475609) (lf 3825475609)) (node (lf 33539064504365) (lf 138553901154406) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364451407) (lf 1144039658134208596) (lf 69825364451407) (lf 69825364451407)) (node (lf 2089211) (lf 8191102044336818536462) (lf 2089211) (lf 2089211))) (node (node (lf 99517145063587) (lf 918836587491065914) (lf 99517145063587) (lf 99517145063587)) (node (lf 1026932878649892996) (lf 1144026463994478638) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108203214782563847118798886) (lf 1022398488803180558) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178773) (lf 8560145016600784257046) (lf 3178773) (lf 3178773)))) (node (node (node (lf 335897) (lf 3424599) (lf 7231970450385677025328) (lf 335897)) (node (lf 11879645328) (lf 1144046255204073479) (lf 11879645328) (lf 11879645328)) (node (lf 16174932169) (lf 9371783759039157452854) (lf 16174932169) (lf 16174932169)) (node (lf 8523735119) (lf 1022418281623388198) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879587985) (lf 1105964) (lf 11879587985) (lf 11879587985)) (node (lf 135802102669479) (lf 113263388508236) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 8486484170782192386124) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549861) (lf 1022439174492110918) (lf 16980549861) (lf 16980549861))) (node (node (lf 1270046982567772170) (lf 113258623778862) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 4228309039) (lf 1080962874132037676) (lf 4228309039) (lf 4228309039)) (node (lf 1144037465621479630) (lf 9371981935014948159574) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 14093884496544365527102) (lf 1153040261392826382) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 100616656707747) (lf 981896874993221637) (lf 100616656707747) (lf 100616656707747)) (node (lf 8486466157489772093574) (lf 1026940568519524398) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454227529) (lf 140754333843470) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211553) (lf 6936768493214165762080) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1384601) (lf 3514795) (lf 8560181059691454447664) (lf 1384601)) (node (lf 12550856883) (lf 16912449580) (lf 12550856883) (lf 12550856883)) (node (lf 1080987069563076752) (lf 9371954895824997842998) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 16175194345) (lf 882802292242808880) (lf 16175194345) (lf 16175194345))) (node (node (lf 14161240211) (lf 14630469637) (lf 14161240211) (lf 14161240211)) (node (lf 101717107974313) (lf 138552290541646) (lf 101717107974313) (lf 101717107974313)) (node (lf 6107521051) (lf 8265105228598277226574) (lf 6107521051) (lf 6107521051)) (node (lf 17114783927) (lf 6493929530858903093260) (lf 17114783927) (lf 17114783927))) (node (node (lf 12684894349) (lf 139647037456430) (lf 12684894349) (lf 12684894349)) (node (lf 4228259873) (lf 1080976068271767596) (lf 4228259873) (lf 4228259873)) (node (lf 15101272225) (lf 8855464099248444571744) (lf 15101272225) (lf 15101272225)) (node (lf 17249067233) (lf 7305703368091958116372) (lf 17249067233) (lf 17249067233))) (node (node (lf 7046832169) (lf 981897977524863054) (lf 7046832169) (lf 7046832169)) (node (lf 1777865) (lf 7600878312461798129716) (lf 1777865) (lf 1777865)) (node (lf 1007725) (lf 140754333892628) (lf 1007725) (lf 1007725)) (node (lf 3375405) (lf 7969840204539308245024) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p35739 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcf41ae838923521d1a5b8cef11ce616ec7724a2b9bfe1af435a861d0d5a28ac6098b710bde1a542d687290422038c01f8085226a39943a18ec306920cf44984e658c3a1af435a85cf009e1d0c52789d31cca0cec4a64e659d7a39942dd8eae9bff1ad435685f518930ffc3934ba181c202125b8ca2b0e862e847618349067a2dc25d0ca2b0e8632fc5d0833b1d85304e51586b50e861ab45168ec318261cac750815507063912609c5ef0616304c65f83391891304e18585ef068e0cf46094a2d8d6a1ab439381570e5128ae35a86ad1bfe1cac5168a2b02aa3912515c6ad0d6a37fc39485f50bee47c45158b38999f010c3e6811a94571d0466787410a3a148c8ff8a2a999f333c28c8d28945b37fc39f87431d420df41ba8ece945728b45158084a3ff1d04237847319ce147c6b14dffa3fe1c9477691f1167248047228dff0e82481428c8ccea40b1d046944dff893205f46ff52019dda1d04900856d0a3a149c6b1846b19b91e9e3d3810b113e1f12901c4eb22c701948b18866a4033bb43a0856d199f34a4699851f08d6333a8ffc61d0d2a47f607191fb8422097a3f6c8b70fd947e65228a47010947c63a191f106a947de06b8084a1d343a41c451f582ae02128f9c53f1a0547c635e86b50dba17bc39482a70b5d47be10e8343062d47b617a82ed01ee052409351eb81c2066c040847ca3d31cfc37d866b0edd479e39d836710f91d7e39c85330ebd21fe06f819a90bf22e442f485b90fe216a8f2c1570422478e0718084906720fc419481990324786454888a901b183c406882ea2df1cec1b3916ea3bf093c124475f86ba1d7a8eec3d70b99476e466882923b31cdc3ad86a30625475e88888bea3ab1cec1ac916ea3a7038c23f91d1810609a22e0c5890b81473e37386590eb1473631186c30a21472e2eb8674a3930d24127838aa38f0ff404251958e86438c19990e5050a0a1c8ca51c58fba1f5645d87d4a387458c03250e38e8618a4110822321c5208645b8820904b21dc412479f8f3e1ffa8e0c6530eb146fe44e860ea37b199c3b651bb8ea21ac428551b98dfa1db28dbc7350dd21d728c9c7430d8e0a1414391930a2523063a188c10a1946d63a1816b0a1e143431488c18d8e0cd23cbc797118146ce36691b18f3e22fc3a3486d919e21b28d7c7370ebd46b632f875e86631d0c19851ab871646a646088c3107121f6375875c8f371e6c43e44d981ee04b2132c4df09610986132807b04c1134e26c86b909a5469e33087370dd60dac3ad51a58832105401651a3a2ee468639b86e70cb21d6a8cfc5910cda0f5c38085d2a33b082410185aea33743bc3ac48998f3e226430751998c1e22fc4678898a32f16442ca81e490e31e6c43851818e864602437c8c310dd465620e9193883600b223dc47b10dd464631a88cd0f3e22848c7c25d0ce9222644488d2a31b164c2ca802ca3171ba42a08758a313230446188a2a30f439c45051858c6a45cc33a91839012233c450518186a21d528bfc65322fb1cdc3ad517b84ba19e28bcc58f0dbe19242d75177a2da23323ccc7370f31222645c8888a2eb087c123517384360944123489b9136183a2e0c3c70b8145c606d82668f33086c1b18798901b22a444e47998ec223543cc880d049e091a8b7c27106250c6e10f8271063512be24184ae8eb31cdc3ac516d919e22fa8b5c8a9101945a640688a911a9459e0778114a2cb01340f15163913e1e9a8b0c39107b5457e01e82030346072215ec2d906190ace15986b305794576026820503c5456e3e09159917a1f7a8abc4890a19455607a80f30d91454e13c832ca2a304943828126a29f09dc177514d8d761b1c268514b896612ec3644ff59fea3f741008fea9feb07f40ff8ff4a29303fc2838492a28f00ec0a78084a25f171c1fb912ea28b16442e4862aa287068c0e381c50dc60ada8a0c1a3038d44fe36e82b6a27b192c32385f888a311441cb83d8a2770ca40d48224a2730fcc22383dea26f1044315512f809a44ba7e9c1ff03f63f4a89ac04d040e02127b8c17502f23dc2899c5090c5544c6209862aa25f079c01583dca25b0fcc223847ca257013c1fb8084a2530c34893c6dd057544960b781730575448e0bd817f05751fae45e87eaa243080c02681a303cd447e026820503d1213645d884ca23b119c042511b8802021288cc8bf0f3e20a445683130c161aa22fec5fd0c061aa41899117916222e441651018e82151c880511580f213e2889c48309be12ba888c8cf105111ee3cb88d088eb11d403e847aa1c34384289510f8e6e0da4330821f0ebe43f418b50f58b0e1b5431d90f4a21b09e415d510b8b1e16b2198c32f06621acc30c8754a2131f3c45b87baa20f1c14364483d8e82104c288479d8f3a20f2882c3fb0e4d0ece1d9802ca2071d0424485512203105c28550ff8e8212242a884170a2543e6368863f06961d1a415c73721f21e7c45f90f310561e5c468875d0ebe1a5c2fd8746a1e70c5434e90f2a1fb234487dc8c3105543e639b8829119a0c54351875ca1ef09bc18950f5836e168a879c3170c061d1a878c7370cc2086c3ad90ef8c1e234444dc8c3113543b61c883f10db60eea875c24f0cc20d8c1c4875b21d320dc873c8cf1199439628886c70665438e28890e1891e124401650df872e0f8286ec6ff0ee9436e03c807f04d1) (ReplayFast.packedGroup 6 0xcf48ed4981869a48ca445d017007e2814033801500ea412c0f1860f11160d841b189549117019c03a801503c6222c4b7897112a618dc3669233066e468a445c735007600f4445899513621b7413c92330dd60ae419b82f721d6250a445c6610dce468446a88a9111626049198337245926064c8898103a63b92919c03b007a48be36e910ca45b468446a88a911161b9c330901503a63b94824834d132140564d786cd2029412e038807523e6412c4ca825f2461412e80b91f312a60d8c01f8a0513221b3431b9047a3460d244935017a08e019c03a8015101a078c307803f140a48bc778c06700ea00540f1803d007e26ec4be8a4514a20dc44ea835f0b0e197437781d32096405c19e821f0b36475477885bea08f00ec01e904711c9486e01d803d1302411e36e921a901b47cc4724227923200fc5028067002a01d411381e30c1e2034820c073051601d4186806700ea00540f186d1068e41044b7895512e218dc1b091a2a0830d1c368873506c6405437582f921d6411c0e98942a02b26bc4d8888d8c6e468a406c06700ea005411381e30c1e00fc502807300e21ad4406881b0de648b240dc073051601d41868067002a078c4dd897d148a29441af826d05f2161c32e86ef03a6405416785d5103616fc41f888c901b019c03a8015044e078c307807305160c3435a880d245e26ec1b8897d14a20d7c820522f8de60dbc82150f7807600e40c25035843e475244ec21f21ed203601f8a050d6a20343799043007600e444e83210309227601d8039031920369178a448c1f17b437a9018844f203448c86d1007e2814038807504be48c4113896f128228f41a383630c7e468a113c637246606dc1a5858700e201d412f86d10e6a00e401e803f0e8e40d47869027118e089c12788a912e2227432c860f084e101421c895c901b1ad437c9235246e00fc502880d148948de0398071245b46f42bc819a901b0a2c48c8071007a01d435a85870c6e48b412f835524622032916c6f900e200f403a922b12fa097c9165235807e281448586f912321b44145807100ea1ad431b825f246248dc1aa92350c6e161c01e880d901a0d2c0db9030901b005400882250e6a253c49789231286199c19e821f04de0d6c32e862b06261014406523780e201d412f86370da248ac9179235a4660d2c0db803d1fb2409c127837f234625c2919c6d11246250c1a38363234548c62f686650d2948be038807504be00f44be922d929e093c0db9026a4570db482151db843e45b63a3916d23b5489e91390a890b322a442c522986c60d744ac52278b364282912d1a306c62382911c53d0eb146c68d88828a443232c3ce8388a3471cd48d18746a41b126c9065215836e485290fc2890d9148764cc91f38dba47ca820c1d305f2410240cc8192421486e13c834d0575486614a8887910e22a44095217843a0cec8ea52158daa161c31d824f04360d142d082352427221445c88029d9f093c767521184da0be4167520fa2d620ba88bd1170d5147ce01d803d04ee47ca404c8cf101147ce18182b8a0a306dc7274d5183de39ba056c0651aa202b2821c6670edd405601e803f202a41142cd9042a03319942e74eeda22220da772c587007a00fc80c85bf0b364142767c21b048d28162c78a04946309fc1764a058db617bc2d649e180e201d412f46b58d6a00e401f862708721d044f08a051462146c5094a058e82149c5024e5b9152221a6dece8f1cb608ac6de49e193e2278428e8a0593ae147c50245bd8cb216f23d2c8b70f4a0192722c6cd0c6e161c15c82b703620cdc2d087471bff221445c88c4945b05240424a2ba3fe13a24b3c307010922be43087cb91761f2a399c4f701091b060a98a2c8d7f230c45786a88d6b1ccc6ff8a2b0d6a1ab4360872b0d2217dc74786bf010a054c18389671c891e9e3d380649ce7065470cd1f30f9d259e39f874306e20dfc76746bf9dda3a3c35f86b500960124026804f1c32377c7398ee509ae09042558966a41b35640858edb90c61f0645e87c0999b14746b54a2b9bfe28ac39986c101ba0384239846f19993a8628f8cec9ab30fac2754ccd8b2e3bb47228ccd1b79354675e87a2999b0efc76d8497084e15b466646c18d221c9436080e11a273a846898e8e9a0f146468346c18e4a1a442fb8ea11d1e1b0404281551a270e1c7224d0d9a4e149c66d4d078a3e147466646c18092013402586b50d820bc47508e8f1c32377c73982c90482255a682c0e7023533fe67f852f0a6214cc6824cff99fe344c29d8d5899ff14f429f8cfe99fb341c2a08d4a99d7354429a8d0c99c714dc29c8cfc99a7338c6698ceb0a3634e2669c5150a2e334a671cd6919c614846975159829604923d7d1590f5d482e1ee8454a41313dc903c4730109205e45c8816a40b1b54458c8b911621aa2432c8b710c948063ee87b791761eda8ffc86523e722dc3f051f1a3e247cc6a751f18a7a15046854ef1a3c220ba75ec8bd0f5d3abe1ba82ec9ccb14546534b7182aa28b606f8084939b145450b4733945637fc35e86b50c3a1ab434a8729145a08440718733139a021489a804f0b9e2dc45274c138a36285a399c733139b00f401f8ef11cb6166c76d473381c61ab435a8729042209345168085226a187435e86b50b9e013c36686370d5a1ca417b873f0e661d0c5b889cd14aa)) (q (ReplayFast.packedGroup 6 0x52415e489f8cae45ca18dc365063521f639b887c912f05c47b848938966452218bc73b062d167e2c3859e821300cc08441bb806a06ea0dec035037906e601a81b8875b00dc1d643a9806e0ea21d3c037074d0eae01b83aa815700c405540a78062029a054c03101510476021811c8237010c08d411f8086047a08cc04302310436019810c816f010405b40b9808202e20ebc04503ad076602281d883ab01140ea41dd808a0772087c033021d0ebe01b83ae83b701140ed410b8066042a1e5c04707950f3602383cc8793011c1e443cf808e0f3a3aec7370eb9200646188009107230c44147ab919e1eaa3d4c8cf0f51003e44f800e908f227c42347f9913e1fe23f7c89f0fdd1ece44f87b290a3227c44947bd913e1ef2422c89f10a11e4645b8790907f22dc42247f7916e1fda3e7c8b70f9d1f0e45b87c2900f20fc4034895915246fa442c8a9114d068645c81a0902322e4408485d9172217243cc8b9110920d641a887890e720d4439484b906a212a43bc835112d21ae41a886a90ab20d442a487590ee22523fdc8770ff51fc643b87f08f1f22f43c74843917a210a3ebc8bd0fad1e3645d878c8fe722ec43a47e791761fca354c8b50d511f9645986a88f5722b435441a18fce06823d4c7e5034101963d580648f471ea403247a18f4601923c9c7a100c9003e3c9800e8f2b1e5400747918f22003a3c7c78f001d492646c8760a35b1cdc8d643138e760c4a18ac73b06290c6639d83188ec31cdc3b045038e72140a2d0c5870b41168e2c385a2872f013c1cb4443809e110a91dc049247545660259158901b1cfc40650438e7e410a80cc59120311ad639e86b4a37b1cfc8de51b98e7e46e28a8c04b22a148b61019164a33b163c8ce51678076459a8b0c04f22c1136602584d8a317197c8c551578e82455a8a9c74322a511460278450a283080c8a0513b813e44ea897c209225d079602681e483cf01340f341eb809a07aa1eec04f07b90f8602783e087b7013c1ed43d9809e0f621efc04f07bd437e02790de8ee31cfc3b8476f8e7e1dba3b9c73f0ee51db639f876c8eeb1cfc3ba50dd8e7e43720f4c04d03d1071e01e81c68a1f1d04287450d8e82143219ac7430669144e3a085128a171d0428545118e8214423a8c73d0ea106be2ca81ae873b164c1ce40c1809203022e9c5910ba5049e02581268253012c094412d809604b2095c04b025502fe02480be8177012405d40bd809202f205ac0390169045601d8114824b012c09245af8b1e16ba2d9c58f0b6517462c885d08b9f16442e745cd8b2217320e2c03d0389073601e81cc839300f40e441cb807a072a1dcc03f07710ede01f83b6877b00fc1de43bb807e0eea1dfc03f077d0cb63a1832c865f1d0c19743338e860cca87cc73521f116c62c785b08b6b163c2da47558e7a1d523a9c73d0ea51d3e39e874e8e9b1cf43a651cd8e6a48b280bc03d202d28163218a04a32f1d048e650ed809a465a786c03f21d92fe611682291e191e363c6800e813b02ec04d809d0c552e9e5d38b5184ae09745a84ba797f2093c5d3524787ba164c1cc86c8a48b189411182210d924836245848d0059028e31280a2a07304f401b920c8147188c051918c9f5740e482982c91f55490e8029241a12a0e1c833523f831a061c04980b48887110c1cbc39707b548f635786b70e4d48ee04e80bca4732bfc2a08b1aa46f1b6c2f78726a46b18ec0db8234a45b1ce439b8d7aa3bb1bdc33485910bda47728d8d1b12457013c2695225a13e0e1c8094d5d8dce1ba46ae4f599eb209048275047860e411a2d6c6db220a16b2905c1212095476e0128419241546c637b84d309aa0e641ed4731872e106c8d885628e5f1cbc35587308e6713d439951b38296052439551b189e6135a8b6c7270e52055c186504b89e6134a823c3050109410637c85f7060a1ca280bc06d003a072280ac04b009a0bd2778c735236116fe2c4865d0dde16fa772c6cd043e23361b488cc8b7f074c2df48cd8cc220a639a916c8f3f1e7c414488d8d6212dc395488b8b0e220440785a1052a175417b872890371b3431b87478e6a1d1a307c5910c1d20363799042900b204c3adc8a91009089e8188f91052242520f1c919007e281435a81e3044e1d6c35b8591101a0dbc8218ef124523b323adc8e103c6089c1458919068e0d5430d8071007600fc03a8ea91bde1d6c12f86951cf21c941278eb3093624d2113c1e30d6e164448c86b5044e206c446888b1302254a446c337069248cc493488b80ce01d48cb85912436222c73881d3069a2652445c5911cc648cc0e98994903700fc50291f3245626444a98995133a18dc3668363208d089e0f18591123200fc50286b5044e410435786b700e60a2c03a830d0e5600fc5028591103646f4821888b068e1d6c19090f6911701cc038857503351d6e01d803d1bde393c1488e92844f24641a386d103c61adc2c8803f140a1ad491582270eb60d8c4b789710c6e48923adc3470da21644485888d121d089e522897d00e200f403a825f129e06dc1278e4883c7246401f8a050d6a089c80b888b0eae019c00a807524523b948f981e306e2183c827875b12de25644b886370d9a0cf48d1475b8eb60cf44e581d313411d6e3308735202a1bac0e9875b147a233431b91b29dcb48a439a899112a6260c31b86cd0cc2) (q (ReplayFast.packedGroup 6 0x22543f253e5a5120edc1c884d0a20b0efc1fe9104a7c715243b653e1841e07329efc3fd077d4f76329835d26414f6e1ae821d26394f662f4872ca7af0f1c8c5854111aa21642204eed9dda0e229eac73f0dfe4f4e13b86c8a7a309741c453cf843a0c4a9e6c6bb0569220e44188a2a79705549e4c0e103354f1e40388aaa78b09f408882b6a787192c21c910b01ba17cc2f88084a7831ae439653bf8df20c0c8a753bd8da20d043a353bb82a213e29dcc16b276f122441e52c18e864b029d9d3ad0296049c8ac84b705c61c325cad3b3172a2e1428c8b8a972b14542918b94a76b17dc0f18084a7672e1c5c7851d17394ec623a847f01ae11529d7c37b21994eb607c80fb0e194d669ac83b68e1b1c6438686c8a75709140ea41b9852206e29d4c1490e4a1c7438885cf05ba4e9e09493a581f603e436453a380464e8606980baa73f052c25f8126a73b0a141108332a6ef0f941c7810b26ee0e9a89bc3bb076e192c89b539b8f9604629ccc5a508620ee29cbc6850cfe18aa9cac2ab02294e4e37185b4a72321543e9538f82060a4424d82b918514e363358774a6b70d8c1ad835f18bd1fa69ad87e8a4eb10041ff8083010249d29c5d081087e3d3a9c4c0e308fd4e1e06e847ca70b099c9c1c08300fe13e29c0d36108fd4dfe08c800b03a94df69bb810aa6f705540cd537984ce0844109872ea6ef212c3e453758c3e184421c537384ba095c5335371810601ec23e536f8ce209829b6c3e90f494dae07191d108f94da631886d1068e1d1a9b3c27705d94d96442883aa6c71b843aa5361885a10d431542f383f200d4021813523850bae17986bb05d54d7e109869104c54d768f087e4a6b71f9c0eb4d6581a235929acc4f908ae0f629abc0fd0d914d5606b844b01794d4e073810aa6a3069c0e4534f8b5207229a6c6db0b5d4d2e25284f8a6930b8416a86c8a68f16ac1dd534581d2042a04dc09b01794d0e22384cb07b14cd61489334a6831f3499fc7c102154cf627e87d8a6770014054533981ce4cde08587bf0f9622a299ac06100c606f4997810ea66706f4998c1d90fce1fa2997c7f10f8d4cb6164819f03b14cae1c88f710bd20eea993c089264d4ca675e87b8a5eb042497a811aa64f02e499387b88fb303b40b0811b0f9e1f62993cebd01514c9604880d101794766873911123b120e641c883721f6439c8ec53238d8a1adc17853218e764c7c44a882f11aa476298fc69f0d4a4c768be931ba1fa0c4a98cc20b03914c5e10681c6a62b09b417c829485db1be417651c782664c3c07687bb0f9e046a60bc03f238d2d8660b833b16c1359604880b49a6b359469a85191a553596291851d1ac94c4e24484d4a5e74bcc1c44dff9bfe167a80cc2db05ae4062988c0ed02314c3e04780b8a61b3b7473685bb1dd14c2e24c810aa613036c8fd530785b204aa982c63f0d9e1d1a981c8350fa516f637391a1111216f2980c21f04913dc61f88f70a5ff067c0dc52fd86920cf41a38b54a5f71d0c13f9106a5f3051c09552f782124bd63e087cca5e7200441c52f184fe0bba977c1fb23854bb613f836d065d4b1e31c92c6a5d709bc19c8314a5d31b6439352cd8df24b32973c6e90eb94b9607b8126a5c70c0c96948b9867a22e2970c36f0edd4b7e13f86c8a59b1b7496652dd8cda1c041eb85cca5b706dc36a85a0a5b31a8c3b052d78682227296ac661235d4b4e13b913ea5a31b6439552cf85020792966c3030e554b2e13b830305694b260db8294a58f0e942d152c586ee4aaa961c34d22a54aae1a692aaa58309e49229152a57f0c8c36452bda48a0cca95dc64b25731b8c88552b78de61dc295ac09100594ace37a85d2a563051409252af84f20cca956c1d3048d4aae13c832ea1c3198c87052a98baa173a132c48304c94a9e0a5812aa54b17542d752a3849e0e22950c07908fd4a7e13c82b6a53b051c092529b8f821e8294cc16b23294a5e0b5883ca52b0cec10e8316a5270c841b9529184f21b22947c35106614a360a98084a517104c2855289872a0eda943c6fb0cd61db2942c63f06921d1a941d0fd0eb94a062ea83c10b9949fe8bb8746a4fb069c0e2527b87220f6293cc74723ae0c5293bc0f722a149d639386dd061949ce1d3884b00c949c632486df0e9916b62f885ac876b192c1da910aa4df1afc46852578c92495a936c099017549ae1a7836ea4d3052409252678db247ba932c2150bf1498e1a68332a4c307d43d2525f81320302912d225211144e631c9138a4bb1e3c3dc525b86a20dba92cc11d0f961e4a92bc6df2215495604c80bca4a7142c928c6170e99493e379876c817f035c05f524d8c9a1d3a925c66f237148263268752a3df19343a651ed8cde153c3b651db841607328dfc2130bf146ee0148124a30b03dc092517389a613442468124a29315148a1c4890a1544e61d2859ea1e71bcc875c66f0ed9439606a80bea1c3086c44a4f7187220f72445c78d0f251cc636a888a882b105439840ad806202b2722c7351c890276024809c9a0b00648ed48cf88e24822461d01523d922f6128918491771d0487045ff807a450a2fec5ff0bf922e639a90f2916f1cdc87545ad8b1e16b245ac74123751e6633087989167013c89c48ad8e864392446c6b91119227639d889c9153010c68245bd8b1216f2360c2110d81229e39d91ee857b) (ReplayFast.packedGroup 6 0xff49a354d9848a02daa6bc203285d4576173915ca9ab01ec04180b5004a0eda3d3c0330f4d534e1c785bb079553460a592e4a99f0ffc2be847ea99b1f640b094cb80b21f6c3d980a8a99319bc3ba54c786720d6c44e524b86ba08748ec4d0d8aae492a683c6eb06c20be4874917c99a7341c6698d0d0a4614946654d079a0e334aa62c0e92987127c9bb54c18956046aa5fc0dd085a025c05a423d81d20a4408440ab845602aa119c2330c0608f2a5ec56d093247fe0ca91ff09c916a62d4915ea977052c25e8126a97300ac0e454b7806a04dc02183ef25dd52d609980ed1ce60462a59c0e9027a126476dc10b1db61392a58c4c501f6049aa57c0f722b152b622983d8a22b01f488a54ab804602eaa54c1ef033e06f299cc1312671529e23e8477294b191c21c515b832a456c085511b81c6446aa51c03707d6470aa50c08f016d37d66f385bb1be9527e2cd8d32a93b527473c83871d2552761c183851ce9526e04c918ca9330c0c7985497809601349915495a9062b741ac8ac6a9070d741b08ab29bd7520c7258e93052637aaa49cde3027a38f2a48c131291f039c08c54818b36393a6a8d4811aa2395aa46c29325fd522e0a081391bed034606880910175522606594878116029a98cc58f0b2a4c62a42c2931851520ea418def051a3792a41c28f0522393aa40c1fb03ea391aa3fc7bb017151f601980371be551ee1558f30a8f301140208dc8a8ef024405e5475a8ea3a1c0f88e6ea8eb07fc0fa8e5ca88b0fd4a2254738fa2046aa38c69124c951be6fa84ab1bc151b60749038a8d7225441783189be337c424d8ec4a8d304dc2549467823622bc2725465818a470aa31c0cb0116518605387af8f5e0652798c58f0b2a3cc2a2fd111101d51762cd8e38a8b704cc08d5459808e010c70854578d6e1b0c2c8859309ae135422383daa8ab127c61454538b1e165410781c8a8a33b6424d8eeaa89f38e424d8e3ca89b113c992544b8b1e164c1dd54498b1e164493291bf1dbd510ea218e2ca88f21d43d154458b22164c25c83dca88716ec71d544185ee0e2240cc6ef06be16fc0e98818a87f0b247004a1580762852a1cce571bf60a4474e43af80ca212c1d7543787f20374219847ea86b163c2c88d3f1a8e175c6a1516391a243ec18a4f639d3a0e1c7434f619c96166c74b4f5f81ba11da7aec6b70d8a16442ca807f02ae3d460f282f098931adc357840118913cee2a08af89e6308340e44cfd8eae33fc67e4f2b9c6238ac1488de29dbf390c74f83871d15385676f8ee7095638526efc20503c9285607880932319264e2c78591010201fc2fc48db8ef246f2423c4010d22038c23e45c98dbe1d52267c16902ca00b2000c04300023cc20d5d16309c901560a584bf025100060d586dd008a3d0400082dd1ea206ac0238f5d22ce3cac02a8f5f1e1a1b6c38c8f5b22be133c7b14055a2ce3cac0228f4100020b747a881ab0b92126c02a8f5a8b9301147a0898b05223cec36d915e80ab06ac0238f0d1eb900060d580471eba00047868f5a800350d47958ddf008e3d742e484bf1ebe132c7b084a5035601147a0849b11b600044c580551326165c8af8f3b0b360a447b1871b1ea10156025856b1e6e051c0708085226a080c7a882911e75000624d84a500060004029805505161b840868a150f8a1f24423886b074e1494272543583561b748b3542d87220eea6efc04707e63d724c9c00300a6015427283ab0b97211c43345c9835601147a080471eba44bc7b185cb1ebe264c04080830252009c07785c903cd264e2e58f5f008e3d740228f41225e3d8c4c994390251264e0d580471eba00a401380ef07ba172679580471eba01147a085c90d561b7478686db285a3d6c79d849b0b3628322e5c0471eba01147a0912f1ec606ac0a5812901de1b74786871d0db63cac7ad8f5122be133e79d82910b36264a0d5c0451e82011c7ae8ddf1bba06ac0a584bf07ea133c0948029274a172c1ee44cf80960ba417282dd0e52171c92341ab83563cdc0228f41008e3d74a1a9431008a3d040238f5d1bbe377494e8029004e03e40f384cf01060f72a1ac045286e3d020d5c0471eba377c6ee81ab099e50d40238f5d008a50c47a044cf898e133c36441ab808a3d04a1f80471eba0b940d5943103cd50fe1028207287b3d3c1c38f50a8771f7c3e08108a86b01147a080471eba50dc897943528730524397543785d20b743955435825244bc013872f2867081c0f354318b8e172c3935167828a459aa17c1a3038950b60e4915f041e173aa15c28504420cb2a14c5b5041e442aa13c70b0e2e1b22a12c0d324d9508e34586830c5550862f288750f8d507e209850ea3271b1c8c9541d8c52088411188baa837121c28150dd86da4372a0cc6eb22f9505e10681cca7df009c0e452318c1e48c410293eea82b1ef43ed54138df20bbaa08d27f0eb1503e0a38126a81b1b1c283940ba1c60cd2a04d2852312463aa03c02722c9501636c877723dd500e0a4812aa327144c20e9192a803122426853ff87ae1c0426852238dd2488a8cac50723294b7e37c874325bd4ff641988d922f94fee2a29156a7f30d848be53f78bae19448c753f58416097a9f9c54525154fc613e915505754fbe071825ea7db45f43048312a7d7097411a518f8c6a463a9f4c66723714f9e21282388fcb)))) (q (q (ReplayFast.packedGroup 6 0x17228a6d14d22b2136aaf6ca9b06be2b1aaf5d5df01060ff40e285aeabd32b141af8a98abcf18d411c55e5804a124aaf1c37d1ed95786a0e919306690ece0e083b2abbf16d4a1481c4abbb1dfc5a3541986c25062aedd18f2bb3226445055d7839e091a9e6c6ab2799316662c835d06b231c262ccca906c23162aeac5d50ce9182640d88bf2222439c366863724f20c5c351860922f9574e31b86cd0b41557e32b955eaba35734267850d0a1e1244ae7c41d00595736247841b0a154476236911cab9704440c3546b8e7651aaae4c3390c5e57043cf95b0ab8f194c1a2825d1a0d57161a2824f043648d2ae1c33d043e206c8eb91d4ab8306dc10e93eaab7f0cf43a388bf22220d7437591d50c1249faacdc8bf0c12566aadec3f707b1472e12b91caab7719742eb955ea7e712249f948b58ea6185c45a55b98696086c12890f9246a56de40388caab6b15fc397527fa4fe45f2903c471240d56ce9de91d725ad56c6137833f279d0476098811ca70303749c053b58bea4ed29e1c6db27854af63a192bc882b0e6c20a50ef8e6e43baad0c6272b415676318959cab0704e4ac145cb87d6172aa5ec1412979139e09e84e6a9c70f94a71539b826a4e6a157c14f055d456e09c915aa6b30fcc9ac53a98b224ea2922c7432489491e0279246a2df1bac8b75581818a5602ab0c6312ac1557e318955ea4970cec92551c781da471aa81c0ed2a0553be06594eeab5f15a4a7b53d78266065298fc65f27ad1816302931e917b195c45e45ff840617faad1c2712b4550663299418907f0fbc41f557d87f255f25d0c04b174108f609d823c8157033405554d387da534aa60c137298152360f7948cab5b04e40855327818a4c9a0dcc1f903714cae1fe932a834316340d047a98b1a1ea2ac9c14b2b25562e1fb958a8b4b10042d2539988024e622e1c3f70b854d8e1a99362a2a70d3c8a9534f841e4d3aad5c14529e953762b894dca9b70ff4a6d551584125452a73c57f29cd4bfe0f792fe9ebb052c7ae5395829e4e529b3c30326cd4d0e1f99342ab53082c0e3530782924c1a454c13111510c6e39d831a91270e5444955a7842245c2ad2c78524cd026e06a809a80030104000542d87e250b29fec3fb28954e3637d938ca4f70fc493d444387e6110a35ac6150d6948b60d1922ca2c30fc48b05141807a45028b7c36727fa45baad1c21d06ce0c4a877c58921de4682ad0d357014205b2acfc34704ae48849b4557184fa55c2aced27f28313b6e09e8edaaacf1bccab3559ba2220c4aaccc5fb0c064c72acbc7030ba547d610891f4ab2b0ee401280b4ab27130409448158d7e20541675533876e54cc1dd52b9838a4ae40e35591833e06eaac7c6f50b995636026802d03c20492ac5c5c707b5562606b844f24a9561e27784d2a61703a409e930a907f050c2754003806e20fc3d28003074d561606a926cab07127c8ad5581884e4c9aabfc241294155f601f80dd0866021400f83b8aaf706b4112557982aa038460b45a5886216941df55778dee136aa9dc0dd2a75446e109911a813f028404f862aa6bf038c9af557581c211fa2e1c5c308920f6aab9c4332a1d46768ce81e4aae309ec016556f81c6098aab6c0e1031955ae22780d708ed55a633484110c8e18aa5d0c1471741172e2e583a6aacf1df48de52918e864a42ab2c16702c64632ab1c0d50139558612e92852313462433c555f84ae19d2aaec6b10d721caa446c4d30dee2234268555b8b26164436186b709a255661f983da8a772c74580853b1651442698780ed2211092632b8248aaaf162432888988b9319242e45153a2a61b84aaac6190ea9554e46c91aeaaa3143c28884890ac1553e8c68f0d07221b24142802caa9b396c2d1554b81a64952aa4c4890aa6142aaa3c1b720394d060739340a6a704c49a95545a2a252c436455438996049aaa0c14905b20492a9fcebd2a1154f62cd8d1caa7710cc05a539b85fa4e6c40e5447a88e178aa9cc3d929c20f729abc0ff26ad54de04480c5015154d6047933caa67192c2d75531804202eaa96c7cd1d7a54b28e3c08f018e04cc8e387d90a62540aa97c3f5010954b628b80a8aa571c4438e91548f5f1ebc05455298fbe0652a93c3f308960f62a92c499266d548e8e1952190ce13a2a8fc85500c954761fc8433076d546e8e187e30329546638a87092749545e1ff815501c253b299fc49f07554426884811889cf139c99f88628b97172c27255158b8e079aa1dd43b0329544e1fe83baaa23006c00983f91741543e1c883f1076d54362198476aa170fec27c5509811602a2a7bc13929ed541e37e85572991541627e8b1eaa0704cc739811aa91f0854042534182624d04a4755018c2e1152a7fc089018a02e2a7ec5ef0c861a52a7dd3a5024d20363be880ca9f30fd41ec54f781ce456aa7ac0ef024d0b6e16d82d10d9153ce107912aa9df3af442194ee92431bfc3b8491f9242247c04254f18cde1dcaa77c427074e0024054536d808e4db2a76c01300360212a75c1a705110ab6008801901090a76156829d0d9153a621380a8a9cf0ffc0708476a9cb0ffc22384b907b1538e023838f24e50abe08a829f055e1b22a70c66d0b9d025e09c9344812b025404b862aa9bf12f4a68411d81ce1f0c3e78109023a0a2c15f8288a9bb0ffc0a584bd09f1536e2d583b8a68f) (ReplayFast.packedGroup 6 0x488ab78d14105e15bbe9099234acfb1c0cb3e56ed8c9a1d52a2fc26f043a06dc18c945f052d4c761b48661043e4c7297dc48925f51f9639b85890cb21f92b75d11111015ba637083530e9d5b9e87d95b0adcb1dbc3b8866f0ab5573eae695cf0a155b8e0b4841d0a2523361a1821d0c7e2332b70c53d16295b7e1b496baadbb0d0c98256db81a602f2abfc0c92afd58f6140963cadb3031c0ca482b86ba20aaaa4d5490c3e5a6ab6bd6a72d360c84b68c61f2da14c0e9818542adab1bf436456d3a4961ffa453d1d7114d5b2e32f96b0ad8f1904b635601ac4a5802b0ac2a10d911a9687d86a511354ab610d824f25590cc60b583312c2a1da43a886b10d665b2ab68c4890aa6144ab67c16b04f257c2b66d0e70ffd5b2e0b583330c521442847c16b21fd41868308387211d5b2601e803b05755b1e32f840726414a8e8d492a2ad8b1554a6456c3a22256c2b60c3632d7543be32c90eead7f19845ee56bd969e2fae5cd824f17d54fb639b93ecab7f5664adf517b8c6a45eab5dc66122f93cee79d8b14ad73194c318927ea5e70d14ae2824f25e5182e416860aa7db181435488b11066182e46993ec8c0b182c30256b7ad6e31041a28b9cad6f0d1c1a48b5cad6b2ccc58f853f15f15ace85c90af09363e42b58c63f069249fab57c4d509a6122c1ed56ad892e42bab55c33d06762e72b54c4132a915a9e37e85530ee1474603e91d0ad4b155487556a38c9a5a7ab50c46907755a7e1a88752ad3b05ac871569b8aa646e2b4cc3250c555a5e1ad8a92ad2b01dc01f803900e2529a951c34925455a4e1fc83be969f097412b8b4ea5ef039c09892f6ad230b2c458430184ee044c18082b6ad1f19ac2e6568d84ae581ab45c3fb077d590eb21811a999f1e3c0988ccead13095c32b8678ac4b00fc01e85b4ac035804b1250f78f1243dab43c06900595a160a78114ac6f18fc942824f043658dc463568382d60d340c456278246123408052a386be4a8a922c70524894466b1384388bfb0cf439a835904e21bc42fe91190e8d5a0631186c8a1ef1dfc87b8b44acff1bdc36e8279248a498ab3ec66d0b9959eeab886c8a9eb1b7413b8303277e0ae408994f4acf31b3c39a9635890658d2352c60b0d4a0c4ab3bc5d52bd9575e20b850e8f6b0bf43da80a8a1ef1dfc87b95d72bbb0d6c54d55d7abae577431890f70efe2a6cad98ab0acaf1e343d655d7acae5774367863121ee0cf43a388c722d60c3c3bf837515364d9c10f82570cae575ab2bd5dd0efe43dc19e86cf0c621d1c45f8ac72222475410f8a9aa55f13bc37b9312a1ef43dc3bf8adca1ef43dc95755ed8df21b74181872ca817166c1d450f786ae1dfcb2b91b502d615ec87b95ed0df209fc80a940aace30134016566f98fa0d7c5f25657abba1dfc28e8b28a55f1dfc56e96570ae657743bf96712cf2151c31886cf02d64abc3a388c7119622143ce8bfb07120bdcb3d967717962efc32a883d2cde463ab3dcb8116a620f4aaf966f8baa4f0635893c0a55f0cdc1a4966f255e48cc4a890e2acf357743bf86cf0a3a59e2931c27924c54abe19b92af2cdd59e65cb8be52cef195cab05675882659ce3588510ace3149caee566f868e59b61a48b62904b086c9f547b5904a1ed26f8cdf11d9159ae5d185d71749092e02280410495599e35986bb0e59595eaee877f0d9e149c28e96572cd62f92b2bd6670cae095c3189657231159ae5dd965b177d59a617c8388acaf0cdc1a4965716e9599e32b82570c62599c8c4d1890e8d599e1a48b96accb475c94247f9809a013c2e941d583aa1fe43e85663acc629f25f0cb93049e2f82b31c24f152d59860d182f0acbf068c0f2565d869a4a629e8d28523524f42b2dc16b283d59660b593faacaf05acb0a5201a40206523d7c08b01961ebab2ac64b22154bde97b8118aca703a4084543b81d204e4a1d56518c9616c29e8c34927a1593e37192bc917b073c45e56358b1258d2b26c7fb0f29592e0ac9649882e151c287521f805200ac90f48838da618cc4419138a22f1cec13892170de2445a965c6dd2595591e38582aeac8b0d6c10f8316ac87003c3e8564189121b22b1fc545280158f6141802cac7719349b1563987020e1c80153c7a78e19e2b1bc75b04713bb619d8eed2b614aa632b916b110a227c954918eac6b1bb44585633a2d6221412386752553073c9545631843e095c77683128fe31fc43ca562f8cd61bec2e7562d81e20452b15c3fb076d5796af2816cac4b4e4cb1285aeac5315f483b562788ce0eeab12c3fd076d588e014816cac434d5c0b6561f95b60cec53f51318c8e44c2b0ec07f00f2097ab0dc0db0169586607b9540ac2f420c24b9078ac2b143428786c70c520cca1d9c6e307653e5624f8f94ac271ae42895611967e2b140e98a98885f10bc21b862aac1f41bc27e8fc4ac1b162437781d31029582e44286789fe3423482a83851fe1220e4418674ac130fec1dd5555aaaa0ccab03c6570ce9581637a85ceac07063406d923e8767192c88583b30b5d58060e0802cabff097454055ebabbe57ac1db55fd87260edaaf8c377065d2fee5fd95f1175157763c295dcabf7054408a5547868a551aafcc61f0a25434e1e390d2abef18bc2eb93f711064b6aafac14b024d57ce109826897f709741278bfa91832304314850eabe3095c5a955ef86a2)) (q (ReplayFast.packedGroup 6 0x9bc1c3837d2e6248d2bfcc6b70d5e1ca2bfbd0f71a8d5fd62c785952f315fce13786d5043a06dc91a880505295fc600295aca93703dca4d57efa1ee50d271bce951cf60e1c71b57eda1ee1e2abf5c66d07ae565abf4c3ff08f95f9e27792e8afcb18643108694a5831b74b6492c0afc715343b857e181be47ea8fbc3ff23ed3f667ec8f0704563fb2befc36304ae41cabeecc2f1a862e346a395f71a7d5f6e1b1959eafb310e466957d7849e09744ba57d585520c32883d63d220d5f4e2fa85f7010954063089500aaef013c02584892aed5eb620b97acafa319bc2088454938f01bc03584f89387271c29189c2a37b095c8de9688af9f17b4ac757818c7e5e02a79c03d29e55f1e1fa8055097e00a41ec5211840e45928efc21b23bd423e3758361242121b656c886d2f8e596484757cd8096013c26d508f968a2cbc29c908f15f95f1e4368b452f8e5f2e58c8537165d5f1e4368ad902d65f1abe4d5ab25c55f1e5a296492f872c642a08afca29b1aec8a6525da4ba02e28e4c70505021b22436cad92f8614b454b836d06622c3448a891323922b0c5a186cf02d6498c556886d14f95f160b59648af872b6429691b49f87129c2558fc2af8304dc3ec57bf870a0dfc85557bd85920762958c0ef256154be027952eaceb59d48f756f789125bdabddc14925c95ee646890fb2f6f0d74ad857b5a98e1e7cae257b390ca13aa40ac26d0dae0be440a43658cba0d92bd8c343043a0da4bd7c661105120c63748830af5b19bc22a57ab87e60f72bd4c69d0e8d170637685c0acf71b743a08623083a59eab40c7412d02144abd3c4830dd24fb23b0c6e70ec15e9635c85070ed95e8e0588438a333161c31b919910353bc67788318a63708741a1835d105320a4bd1869d26355e8e8be869710515e861a195a2af3f18c43a3579d8c8a5ba21b2c365206a074c9078246af371b749169165040e0ad2bccc20f038d0a161428221066921b617c92a28c0f439c43684870a7a181c911465b8456368a2e0c65b0b815e5e2eb9214a54b1d249528674ae0b0d7cacf5641812600b2acdc66106c61d82353c7412c811a8619d83128d371a9c350869b067a56661ae95992e0a566c3a353658dba00f401d82b899d733fc67551d78ad20e2a8ded365071542b68eb97248f031e048de4f8f9f1e127c85651c9865250728d4d28523524722bcac3f707b55e2e2c3978aaf271a540718476af2341f42cd902699330cf41ae927e97b314e464c4bc397b215045e156cb86c25b2abc7c36315195e3611d80cd0469095612a91c28f331e645c5578b8c764382bc4c36315215e1e329866117a55e163308363235d5e0e8bb91aeaf03086c44d577fa3422b5abb7c7812edd1ed606581910f69489e913902ca5b314fc8d648958e6e197c2038895105e235496c83128c130d74304577d8ca646babbdc251049147468e880e308f15de62eb8672aeef18bc19e881b2eeb231cbb9c8852d115b762aa96dcaee31bacadf52a3a5464a12b6ec4170a25229e45396dcaedf199c9f1576d8cbe14fc3ac576b84e21afa5e5c6550cae2f2abb4c8c7110a557a8f2c6db0cce1bcc8f2576787ea0f72bb2c4170aaa142abb1c6f70e59479632185ef29fa48dc2d691e50e51588604f9620aec302640b6548f8802523abafc78524e15d6e322975aa1d71bcc3bb90eaaebb14dc37491c0aeb71b643c1874caeb306b4144575787f24ec2baac1a905e14fe637593f8aea70be4acf57518de61dd29bfc7cf0fee4dfaba7c089016d5d3609581250dee4e92ba5c6d90e995d261bf909aa53704f4074929aad3b5a74456574781d612548ad5745910a20baba1c0e70f4d5996b329216ae5f45e4a6b85ce8fd307bc3f4540b87da502a898c74122615c4e3749712ad2b11acb4a52c78da64b1a957c545255d44e63699138a5b718ec96d48ad86a205ac19986b32e5e22b29c7c2f7271d553e027954ea8d7101ca3552198c764b6c0db9218ae83191c34a573f82721e9ab9ec61f0a15494e35586b924a55a3e1ff84768df71becb47573b86de1dc2b9cc43f15e95cb6040972ca8d71954a3546e186a61b82b9bc77b24e15cd632496249f37125c7cd57338a5a142ab98c79f06255cbe30b8754ae5b01e423c46738ca219cab95c08f0fb11e5643a8794ae531e04b9452f582624bd2b94c54d27d14bd607392f4ae4f43ecb92c21f06255c563809714ae4734b42998d36ae430ce414a571f87220ee2b8ec6330cf15c6e3298672a8cf04dca3347f1806a1fc4a5457198fd62242370c6e10ea1590e09b9642988f18ec62357178a7246b2418c83311b220c443884870a7a1d84303c6070a054a6e94d810c8fd3067c3f481bcae2b0f5c26d52518a1a143c3589250ae27197c2a08760979319845e455bf84e20d9cadf57118c2e187c34a4bc98cbe2f22b87c0b303195c3607895faa6bb16249ae85beae17194c32f8afcae130514094570789124a2ab68d6d12d35580632186e38dc65802b82d59924fd593e13c964eac27155420b96132d49072608a807f03915c0e35897018c2e1442acec6532b392dbe5b790f918215a5622c9694adff08448a343d387a60e72b7ec21d22dd4a06203867325021102b7dc14902515be610e83432dba475c189433186a20cc2b7bc70107ae4ffca5784da88f711ec91156f58dc20d3c96056f38ca6) (q (ReplayFast.packedGroup 6 0x6072abec303060a053c06e94ed022906460c88a530532163c18283072af906465298039053206444c9861b0c26600c6fd8ed726121a54391878901ba3ba424d8a1b1a76411c2349496b0070a644c985f50e4a1c8414c8a530072037482391fb14355cce19e834916e951466dc8e571d7608bc5d5833d16e947eea288dfc94a7064414c91fb29320c0c529835517564bf4b994a5386aa294c1a497339d761c8476051fb8532189436291fb00e201a4a4c8a812aca0ccc0718dbb05320c0ca4c81910b1e1c84b998e5704563a1abffcd8d19da149c69d51fb95020a648fd81911326163ca4c8303060e600c4be897f17ea2ebcbe997feb0070a6418383050322264c2c7824f30063a1c2fa91f8b0070a6418181911326184c90a824f133e3a1c9dac3070e424ed2bd1cda31c5e08ac71556878b2a164c038968692a31b14312833312a2253cab24e1f9c3a387c1c38e1aae670cdcb9997a31b2a48545fe57a3a1f21b4446396371cb64b6c5fa57339896314c5d786cd2c6d510ea4e803b03023abca218bab303e2e5c28f846b1701510e76f8cc50cb61a34743465b870e196c7154a538b1e2eac5298c52a083037c12f4f61816a062a750c20903c93a6603f819a9aeb03849da4cc59cea392c1158daa94a73314bd198028533264c3cd8299119315fc9e5479b8d6e1abc396868d0e550a664c981910f361adc35782990e521a4c7b1479b9c820a66348868d1dbd06464c986b70c461b0c2c886af0baa410414c872d0e5213743c48ea10d263d840c88a531b0e4f2c7188e2f0702206c464879b0ade5ccc6ba4a5393261abc2ea86b70e5a1ca43c4819107fe1adc362858f0b2a071c8a0807b00fe0bc4c03819b288506462c78595039606c435b85d50d5e1cb41ff89930e521a4c36686370f121b14c1082b7066e206c4638e5b0b4600dc1f689930ce21adc362858f0b2216540e3914103da0bc4c038e9914a617946c38877032606440324e999d320e1c74085bb1cb93a6672f85bb1d3160860c782b12939607e5cf8519172d3d867b086b70baa0a64357872d1eba264c394878927913d864c986b70d5e175414c87290d263a8439693fd1ec251741c3981b9c92166c73e5813869258dac03c5910b2612fc1ee4e479c8e166c73454978a46149466a4ea1a0820a64a4b858f13261adc35785d50e521e246c1cea11b0557fe2c885951bbd3a862c78a452bfd0a662ea86131326186cc0386950e460c0ca4c904130361b3431b82f73026231c4628e5b10223a844ce8347129e28640db8e550b46126c14c58138d9a4a1440d834716c53a86c0f85d50c26264c30d98070d2a1e2418182f72082604c823846f1d41604ec09897f049e2542c0fc5d50c26264c30d98070d2a1e24820806f303b11a4750ceaf1d41606e2ea86131326186cc0386952082163c3c48d830a4634fac0bc3f92895601e12682f72082264c30983033026601c0f187891476148c50c58138d6e1b142c7899f148e40541a383572443488440d580793261a4cc03580da50a56dcae25809aaca0ccac03cc4901c6411a820c5d512cf264c35b861b0c261abc5328a63300e1a5482087291892038c4b3580793261e24c0353238b2216546ef9322a8bb517471558079b1a298c5328eaf1af614546a45803867e393abd1cd95036e2eaaaffc5191d5e35c2750d5ff0a323a82affcd6b0a4a3392addc6230c265e8a6bacd870a3235d2757c5950b2660224c9c58f0b22264c75792650e4a1c8418183fd1dd63b642c78591092e5f72a24c6130d5e1d32757c993060651245a286b70d5e57fc75787270f0a43dc2c88d49185e350c9b488c7110a56ec5eb4eaf8e463abc77755ff860a1adc36286bd0b1e16443578d911a7e43dc777923d09ea13bc9238ee30b7643b4738544993260c0c5a2858f0b2260344c994490e421c8caff80e104c22d14c019812abff2d144c994490e420c1413495ff300e3a1ac01d803302e59aac0ccde9093639f2c0bc25d0ada38bac09cee930263a0ac0ac6130d5e05fc3aa581384ba59aaa24c9930b1e1644a24980f88024992c06cd831b0e310cafb8b9eafff06dc72b544993262d1477783052cd60974ab78e8a9d5f526472c859b27fa3b624c9c6b70d5e3abc4c998112ffe1cac201980d033651226ddce591d1608ac6dd580d8d6e1abc39584030afe5122bffceaf2ffe60343c286130d5e1d5438f8993168a604caff980eb027163c2c88b9f1b06361cafb8353188560462c7859100fa01ec2fc580f9d0615b49e48e2eb01b3abc3c598050b22163c2ea8b4521ee2e3469f8d430d9a602e3289408b00b43dc6a457958b22164cbca57ff8b22163c7578213237e01f41344eaf8d6e1abc3948b451d5e5ffca4b86b70b1e16542c986af0e5a1e14c02943527fa59ac12e82611c9239f42cd8a451b0614546b89809899e465ac03c58f0b222cec2eb8b40acd7163c2c8966ab00b0984c01cbfb1d0d60061a88ad6afff1adc35787290e5a15f43c548838bae220a757c58f0b2a3abc0e556718e521cb4277878a9d5f163c2ca81c70d8a59c435b82031d5d5276a4e8e351c620e0471757fd8b1e1654ad45671869a189436286af06664a7cb38816f1d823a7c1c18e42ace31abc94f86c50c4a0ccc078803d0d6e184c2ca85930e5a1d543c584ef2b56059cb389322aff706dc5d45731843a) (ReplayFast.packedGroup 6 0xa641b88e6703a602b474a82f9189e29441a98d9694a316440c8859503d60a641b88e670b1e074c6c895c3148d0a666c18a512ffa0a640e985910b1e36443628625066602b41a68c4f174a202e17c81b71c950a66362862514a20ccc19b8d83049a16442ca819103d602b42c78e5f05f20d441a68b63189e312c629821b0cba091c14c880a94a316442ca819103d6357c0c8859114c2074c52895649b0702b40c88d831b0e0ddc71b8e7b284a09046e84d878322189436283770669360e2c88595032207ac6afc3771ccd333670582c91cc52956bfe8e86948f2b5c0e98bba94770204041830c92a337d46fd459d9c7638b42dd8e40815b605c05640af999a34ea056c0af015a094e1538f30815b02bc2ce82530322186c2c78613015a291c4a885e504221a543c187891b0636524a8c9510e46163c0568d3f14aa125c24f8df683af0fb41f78ed2815b25442c880ad032231c472380af1c52179451d8a530b760fa42ce86710d6e1b0c3918d4321ee39bc6c38ed309be364c6af81d709ae0a2c0a4830c8bcb053cbea41d78b22365c3668191190e31c472382531aa20bdc6a187230bca39bc44788911ca21f9c3f5819f03ae4a8c97f4e29815a06446388e471476294c2dd859104a6184c2ce861b04221a546a190f71b0e1e0c2918d9698e316442ca943294ab37cc24c8ed2947716744a8878912a216746c9804f14aa334c7578a3b292e298a52ac5910b260fcc22c83da94a73b442cd8e5292a3094c309859d0c361a54bfe80e30422064435b92750b1e48f40ab8e6d23f102be12986b70d5e02bc39380ad0b3a1e0c52a947b14a638a452a947b14a616743c180ad0ce2094c0c885910b2a0a2c18481e71aa231c46a4834912a131c67548e4f1cc60fb42cd94a92e32179a529c0af18e2294c24b8eb294a731c452a859d0f0602bc056869312a2294c771822d045e3922529c6250d8a163c0ba833314a6166c24b8e549dc7163c6d289510b360d246ca4c718b3a1e0c3498c709ce3465c6694c719d52394473e822912a129562ce8783015e02b4362858f0d5e295415d8e2918e239c47378e511be60a4cb368c529cdf166c7374e719b2a0d1c6254e6f9caa126c6f24e298b1e352469f8c2f068e52047544a558b1e165498b42559b6236d424d8d9c815f1c8c0ab80ad0b3a094c0c886b70c36184c2c885950b261abc34a874f24ea084407181e729da0ab40f1802d2a5e295473885bb1dc502b61298eef0e46094c76b81910b22165477480ad03ce02bc73780811c525f5412a4e2984a63bbc2ce8191015a02bc0408789061a01dc037935b0d8a163c2ca81c7225204448c68eaf14cb56ec669495192a22eaa056c253032216441068211040e395c7438e6f015a3aec1148b67174a074c5a940ad84a6081c737804504223a1c1068e5703da3b5c77483eb006e163c0568dfb093634fc5c681b704b608ac94d8db902f238a2056c2071cde01141088e87041a395c0f683eb0552459c0be81811c2e39046dc8137019e08ac21380ac815f4d6c1298191276a053cbea830d1d7600ec2ca858f038e02bc042895114c902be01d806907720444b4380af28a14ed612985950b2206440f38e6f1dd23b5c12acdfb093609545eb535b84a63bbc6c9c7830b3929864de8a5503a625fa2cec5950b1e4c5c30986af1b264d6c2ce97ef0eaa1e2a2ced35b0c261abc3aa82531b262984391859ca6b7364c530825326b61e2c39197ef0b3b163c2c88e571dae3ba424b8d3f1a8635242ce865128122e329adcd9304a6163c2c883532fba1c8c9ad8ed7092e3ba29adcd9306a61c8c2c785912fba2984b35825d23f63a0c24b8e7ca3f70844ab74ba3a89e378a530cd9304a6163c8fd878b14c2395c5d1881894c347ec6c58a6114ba50d428a8eaf1af147eebfb8d929cdb3bbc76c859b1cb1364e6c985910322165410881e704a6163c7778ed91cb239c42cd8d911906074c5fa4de7a8ba39026c9c2530b1e3bbc76c8e591d16166c6c9825717e9254619b834912a25cca129c58f0b22094cc074c719d663aa424d8dee97df60647414a27a8da387240ccd932ff631421dcc6250d8a6022129cbb504a509566a181d318e1094e2fa88190aca1c8439285910322165410a81e70b1e164c235846108e60ee4bca8a27228e094c12a8bef03a64ed25f7c58f0b2617d4390881908d60ee410a84730b2206442ca81e70e4a1184bca8a27228e47ec6a142558b1e164c2fa8721103211ac1dc821508e616440c8859503ce1c942309795144e451cb754253a8fa39b472e8e691cd6379c1f58047027a126c5eb84eb04a609544334a278322164402589bd14aa25fca2b81d3144e39b470284ab1cd52ed62c78591080251c240cc81903220dda40cc819176a1c840c8862525864d6c7664bb590321c840c88625176a4b0c5dd83591d9920662c9858f2a261c8439285910322165410a81e70baa1adc357830d010246cc0a7881928ae39c4abe8bef2dd747ec5eb557d8e4a1c842c9858f2a2606449dad1fb18e12fbe2c881d31a86357c1af84df1d9120666218d8717de206463f4993a5b65bacad841918322264c35787830c261d325d1c61326c5294e5d1833b1981259e71782291c690a663cb881a832306445328a530532264c309896701ba4ed24b3c9670323294c14c8993032255f4037803908e2))))) (q (q (q (ReplayFast.packedGroup 6 0x3a5c2c785950522072c72842b784523a5c4de8e39056e0a3c0b98ea8856f08a408186230d8a184c2ca85930d5e2d9c6d882b71ca20ae44cf8ea9045e24a449384cf08722d6c5ac851b16ad0ade2c78595039608a436281030d5e0adc4cfc9bd133d2d9e4de81711c7126f61148e970d1f0e1c76c8a471cf90b0e2b8850a84533b644de8e7d045238e40678139058600cc3908ed703fe1a3c7078b672386219c3918ed3093215b42754bb588760f22347c68f0f824d4c24c8bba845326f473e82290d1e3af431186c30c261abc0b981711d5236c421c8755045a033405380891ba656242858cd3174b160c76c499f82e638e2114c68f1d7a38941148db1174a39f45da899e974b03345d29486976b38941148db10d1e3af4a448ba51cfa26f610880e304d21a4c76c42299c4a03a4161868f0f8208a471c813902120a2c7988e51137a317c0fb81fb1cfa2ed476b49bd8b22164c1f1805d137a1c9476b8b6707d2313c76887d107b61ef421d844b261e374a4dec0dd00723b4c0eb859f07ce3b5c0a48ed1042a44aa161c045058631c4734422998c639f411489bd01d21a3c3e0810905160a4c7988e508453054c06e80390d1e1fac09e81311da6383c1ff9135174239a41068e5102fe3aa4114948c98c700e4074868f0f8208446318109027a04c47698e0f07fe2e82631c5950b1e56a472882931379317e62f93091cf9317e71c81391c4a00cc06787a50f76317c6e994a10482090c7348ec505ae31c262fc0331c7204e406787a50fc2513476a81950ad63b4c3918ed8974b163c2ca822b1749267ebf08e38903b081c876468f8f9a20743478c70903b267c70780e7103a1f341ff83f318be3b4a40ec99f1c1e1f3407386b70d8a1af42c886af103a3b4ca2b924718bf5304768481d933e383c3e681571152129440e8ed518a715c427c4c4f9c1e16442c983e30b3e1c9476b83e91da20f74602c4a51151167e1f186b70d8a1af42c886af1da60f9ca2b859e97fb0314ba7499f9db239a44cf8e7d03e2052402280330e423b5c5b38bfd0f42030c0678e390b06066a5fec13d17771c8c769499f9db20844734804500661c844cf8ed70e4607d4769813d0f42030c5d7c69304cd2e9698b8e5094ab3944bfe8e7c903b12942c88593095212b476997671da11a3e16e82bf2922383a161c045008639a416e8e0e81bf037c34782bf05920b0c7078ec5028e066c09583772e520982347d7fd0d1e3b5c728819f03e60bdc35b85910b261abc82080830e5a295417e881d0f961f9c0ec85bb1da20f74c0384a5023e383a347c0df04263b643478266933f163c2c883e316ce267c76b4b6787c6075c1f498071da12d4e3f3881d05f9295614593191ca20a4452a4ac78b763b5a52ac28d1be605f47544a478d2609824dec17f1d51267e109868f0bf1202e63881e71d2e0e1c73e459fa48e3b420f5c0c7019e372a0c8ce0701de37a2056c191015a0d7c54d419183222b1a056c6130d5e167c3a681910b1e07ac6418c8b148e267c2cf880b0baa1b340568edf0b22321c4de86b70d5e1cac0aa8ba51912602c5b34a478b3e06440f589bb137a184c35783370e9e2eec645499f8b3e3b042cf81910b1e07ac64197fd1d9a39645a983708b3f06442c781eb19062954645859f0baa291c19b881b118e396cae981b10d9a164464389bd015a1b143578b67133e602c96d8c89180a0ae40be944294ab291c0c8859f03d6163c641859516ce5e644cf8a55189e392252ac1eb03222d9c12e87831911267e347899e948f167c0c881eb137a163c64180ad0d8a16543578b672f320ad46028a4720a1167e0c881eb0b22321c2c78c830b3e175c644878319161e2463f8191137626f45d7459f832207ac2c78c831d96167c6458b6714aa2ff472b8c4f836e0d4c6024bfd8b1e16540e5834f06e129560568e9d032207ac4de86c50d5e3aec523838114aa0ad22cfc19103d6163c64186370d9a2ff419b881b118e396cae9859f0362313c0c8858f190602b436286af287239146024c4f873e06443118613030236e421c842718c52d4e1a68b5297fb06440f589bb137a3aec5ddc33d0772317a5d7c5191d5e31f25d2c6131ae92d4e5b381b71809079e2c88595040a079a528ca511c612986366966492ff4d944ce480b815a5fe214cc03b0b2a164c04c80f1005907ae0f5829912fe0d345a9858f17ea02b42ca81cb10162eba4bfc1eb12fe2ff42c78bf50d9a2eecb328b5292ff0a641a981eb015a163c2ca81cb12fe392c5308bf5036e2d4a530c97f015a29843c18e9e94c3163c0568c4b16c616446278c510bae097474e8e75133f6044af9497f853216444bf82f9189d25fe30986af0e9a163c17c8351133d0a664bf8ea5053206441b8499f98322d8c62592170f0620bc628888527ed0a664bf80ad1d26267c0c8829905f226741dc42998d8a3a4c2c886af056a0adc8908298933f012c0268ccc92ff02b42c7897f14c2006c0359017133e04546f54a6192fe291e523899d16c60cec1dc8c18948f0d1419c894f07722dd24bfc1eb12fe1b140f58625148e0ccc530833d1775298635786130eaa07ac5fe4a478d5e184c523875517f92946a1f8e2c948f02b43629365067a55945dd4299a56233320f5c1910b2216540f5829906e2399c0e98a4714a23a9419d8ba494a316442ca819103d6) (ReplayFast.packedGroup 6 0x37c50a8ddb0b36017406186c50d5e375c7338e691b9208145d280851b9a05149c78dbe9cd3037c1c7859b29a6213c3f5884329520eac145849b22ce36fa733c19108be569c0c88e63942a358a72fc43b018e375406f8191142a376c2cd86b70d86163c2c885951b82397c1ff8dd709ae12ac6ad85bb1bbe372272fc0c71b82037c1c78191142a376c2cd805d0186163c2c88e5f1bae515c25583c91ab6288442785bb108637241d581e7040a126c9918085029e36fa72fc0c71b82037c2cd819100b6030c2c785911b863724a6985bb10a628fc3fd91f5265a37326e1c04d03ce47d4991419380b201740c94d2981be064450a80c7190e376c2ca858f2b52371c2cd80c3099e0fcc6f984471bb2013c06f858f2206397c11498071b86375c27e84971a51397e01c86b70d86163c6e084d523ea4c8c6e681e71b920b2455f4e59889637ce2c885932ab1321e04880c3017528562008c868327064c08d41eb871e0f220eac1d50231064e3e888450791064606781eb1be60644024803901224634072805901be064c24f8de9142a387472c843b089e112c7428e810ad213f42569303023539666f981eb018651da0c9c1eb1be6064c58393251ca3115c6b241918d6e1b0c36286af1c0e08a4a268e1d2d023a140c88e4b89fa2c120c8c049007202448c68191093e037a71bc1ed03fe07ec71b4e479d7a1f04bf880a89c8b03a48ad4e3987d2470a71bc58f0b2a071c7244e2983da163c2ca81c71aa1389677481fb1ca93856a9f87a09c2337445d294589beb163c2c88df49c1f07fc0fb81fd1cae51ec74e4c17842a305a6fac79b0bf136ae6d2947b1b55317e0258c5e81bf605c06f4df3819e032c6d44dd3828204cc7094dd1808e01147354dcba40252826d8c2c52681365e07694669b2b0a2c8b34d93842a451a6c8c44b22c1361e2ba937a9b0718ec1a18ee49aeb10ec29c96b49ac71adc357872c9abf04c4ba14cfd89fa12b43ec4ce38d6e163c2c886af0b0611ac2bf92650e55321e2c785910d2246fa5d2c2dd18e1202e31b86cd23451a3e6718cfc8b3f38542cf84a7095238422cfcedd095a384a15bc14725c908a602580f70451037e06f880b0afa3b6206fc80b0aca3b4c5d28e3902820adc71280df1c1e167c0768c8702361f4c43584e881bf037c6f98d63101600ec02580ef231a02446e98d5f174a38e406382b71c4a202c2b28ed3028206543ee87b7261e10ec76a955b087e1a3a6b1c0df1be62e9415b86c31c7236c40658d631c1e459c3118613087214449b18c889ac70adc7128ba51c723b4c4058565190e540a15bced3174a38e40a0880b0aca037c6f9829902ee05d46e98ea91b62031c15b808928c1357e2bb8ed8991332246668b0f0a3e2c12666c51b0a4e2c9a644caef15ca14745704ba5974a202a643c4a509561a3a405c0df1be6321c07781451912202c52a803b1d5e358a643cc8910162eee35b86c309ae2b1e1f9945694ab1adc361804b009e135a405cbbb0b225114768880b009a39a452a8ed70b76244252ac71f1db1267e0b7851114a9202e06f8df31776321c52a8e391aea511476886230c2616444058d3519a62b1c21c8e970302267a405c0df1be632245dd84bd1c1e321c52a8e391abe35d4666880a94ab188c30986af14a9358e01d8613231a0454add936319a5357e6ba8c89177612f47078c87288a3b4406f8df302a200ec311858f0c2616442ca85930d5e357c75487551a6a334cadd843907fe00b406e80e5022202140e58d63158f31c43928ac71cd135d63098c89177612f470786af057e357c3aa8ea9190e037c6f981510076188c2c785950b26334cadd843907fe00b406e80e5022202140e590471ac707b47288e97051a4e6a6afcc89094a037c6f9817d02ee060471c8e251b6204cc06580ed01160464a5a952d0fb134d669a8d851a8214546b94ccd8c261abc391874c9913322406f8df31917054463f4c8981be37ccad58e0f00763b4c6448eaf232e013c0b78ed11c7212ac2b68b149913037c6f986230c261abc6448a551c71322606f8df32b56383c7698bbb0b2215b458a84ab11663b42643c0df1be600ec7574a5582f605f421c8a549907012495a480b9d2e0b244058e6898ff0ffc27c4c638d264e2262fc0ef2319313e07794ba97773b545dd8e2509fa188c361850b01be37cc2c786130b2a1abc62793630eaa072c0be8e511c7215a462f4c4f8c46184c62784390d86142c6694c5f9ac630e40db8b8e989f3b545dd8e2509fa188c361850b01be37cc31286c50c261abc0bd81811c723aa419987550ad232bc19e8d689777037c6f98bbb02ea36c25ddc0df1be6188c361850b0c261abc052843902ee29563aa8cd2937b15a49eb499f87063aa214cc04905311a3e76884cf8b22164cbd542b7845e08b452a42298b2a164c01c964081bf08a474b813b02061b1435782b71c4a03a406f828b05720424bfe87bf1cfa1edc2678dd30b1e55fc8a08e68899f08a408186c50d5e037c15c97fd1cfa3a5c2c7859501ae0e1c71c8ed90b06066c03f81c681bf08a474b80df0d1e38e206fc2291d2e04ec2c88595099e037c6ef8e68899f2d9c72882b71c4a03a41148e970276133c08487c50f6639f44de8db10456267a4dece7d04523a5c0bf89bc96cf163c2ca81ca937b0e04754499f8116033405344cf8452)) (q (ReplayFast.packedGroup 6 0x28c15d817b0b2a163c26a95a91c5605d470d80ed0d8a18940c083331c6a184c357875500a2037c1cf8591142a379c4a88dc5011e263471d838f133e390c0f38e2d0b3a067c56b83410fe1079e34981e723f64c8a4cfc58f0b2216546c78ddf0b3926360c88059099e37cc22384a5267a38fa4a8c5950b1e56a406f839f02f628546f386c502ea18940c083331c6a184c35787550b2257fc5f78e590b3a044456b8c450682363a26ac0a3057605d40c8817b0d8a18940c083330d86188c28886130d5e1d5406f858f0b2a38bc0648dc517de396408884d5092e38f40e586130d5e1d547158967172a15f472144d59c6a1354715896716b22e2c1a08b6a89ab1adc362858f0b2251ec8af945305e229442ce8c6e8577028c0c8805900ba037c26a817102f2378c073849f02161efc42682bb1c5e03246e28e592b1238ec71f9325071e12b45da42bb832238d46f180df073e1b142c785950d5e56a471582bb158d135626a80a30322037c1cf86c30d8a163c2ca810117de25446e280c91c5e0ffcad48a151bce030c05180391b8606446f180df0b1e127c507934123ea29424a8c6c30d8a040426a80a30072016406186230b1e1654357815502fe6054288899f019215fc1ff84f9094a294cad48a151b86448c06f839f0b2234d466984212b7646340278951009e037c073849f26ee263475682931ca5294e06f8e1d1bd203b424f9336933f037c0aa8bef1b7e127c2bf83ff09f2129499c44d58d8a028c26a8c2902fe1abc2ca858f2b52448c06f8a15133e3ba46fb8e551d66166c1499454933f16542c795a901be2eec2678a15133e3794a378dfb092e54f24cfc0df073e163c24d899f1dc23ab47298a532909267e073899e9853064402c80df1c7a378c24d80e702161efc5dd84cf0f96530471d4ac7852630a450a8de689ab064426a8e2f1c7a378c06480e71b8a396471d899f89562b1a26ac0a30c461b0c3628171302a14440808bef09aa320c6eb84ab133d320e25280c91d06133c2558e8089ab0174641899f01922eec26a499f933e3752641c6c300ba1adc1e084d709aa03246df80e7158e375a5f7c0390b2a164c6414ac780ba037c24d84e689ab037c1cf8e831bd22fbc0738edb1a46146468c40a38146033426a8bbb099e2b1c7408e071d0612ac06f839f0c46184c21c82549903126c9a04ac7958e13540618a15247a2ebe1088bae958f28546b184d5818613549bd83ff09aa028c06680c50322030c6e28e2f158e113c23e86931c852b1e72c8191142a57fc2ce8e411c76380406f839f0d6e1b0c2c785911c7e136c2568d5b2ffa517226ac0a3019a03140c880df073e188c309859109aa2b1c2bf84cf0ae238047178e3b1c7e2854aff84ad084e167421c8cd8958f1adc361857f0ae2371472c84da89ab1adc3618ac709ae13542a58df2958f028c066819101be133c6648d1519022b1c7004d1581be164471e8e830af22854aff859f261a109c66c4cc981be0e7c643c6230c2610e2640c565019a064402c805d01be163c2c88c811c5e38ec50a95ff071e12ac2ce83cd19b2356c42683a510c21392640c0df158f15e42cf8255884e125c66440a38322368c0518db304aa15fc4cf4a3f892e2b824cfcac7099d09560c88da301be0e7c31186c3133e028c6d984cf01be0e7c0518db3147e36dca2282551b3a367c25280e700b24cda51fc0a31b66367c0c88da300ba030c35b86c30a5a28fc9bd84d4947f367407380df073e1adc36286bd0b221abc92383f504aa36d43c0c4a909cd028e6cf80df0d6e1b0c1e0838f0146367407387810a5a12b426d8a3f1902321c6cd843f0325321e25680df071e030c92a843b03253206256852d01be0e3c35b86c30d8a1abcb408193162a14c45894a3f895a367406f81911b460e7c2bf825526711e066db81911b461e046cd80a300b201740618579147e10849bd8d9f1b3a039c06f839f04aa4dda51fc44f1b3e367407380df073e539c12a8db50956139a3c0c0a31b3a037c1c78d9f00ba03246d48a151b721e042cd97fd1b491e0606f849f0756212c3e493528147367c0c88da3014612b42558db71b6a15d40c88da3029a030c0cd40a38322368c01d80df071e367c02c805d0f02366c0648da9142a36e40b78da101da046c3e687d10fa6210c422886b079a16ec6d3804d03ce081405193232a2e0bdc6da8dab09d2166ca05852107551e060c88da301be0e3c1e08d9f01861adc36186c50d5e0a646d080ed032610ec3c08db709b65a0406f839f0c46184c21c94e709fa36d424b8d188f03012401d80df073e1adc31186c30af2529c75783ff09ae156a0c8c781019606440638d9b2bfe369c50a8db91cb236cc2dd80df2ffa36942cd858f0b222cd23c0c0c7190e1e040c88a150186358c1088baf1bb91e060638c871a52375406f8191142a376c2ca858f2b52371c2cd8039018616441ff87811b82370c6e485bb147e47d49918dcd059232023c0c3ff1cbe037c0638c871a5237541c78191142a376c2ca858f2b52371c2cd803900ba030c35b85910096052c04282051b9216ec68a8e671092502c2108f5f08f253743c088531bb202b42a083cc9ccf017402d88750bc5397e0638c871a5206442ca858f2b52371c01c861b0c46115472f94dd0072321c2ca81910b1e56a40638dc71a52397c025843b1baa) (q (ReplayFast.packedGroup 6 0x408420287490f0a439c41d84230872279c8eb977c92cb01c403a802f04ce092c52887590cc21cdc01c803d007e29044b289cf1a2a265c4a38345043618ec90a81b72fae5e447849021203a30a43a48423080a10e44f64965849629440178a410eb225944cb97b5128d259601787590cc247cc4a389b312c30cecb7e48f18c5e0d8c33091cb230e4682125c8f1005e01c401e807512c2099c125902692c3005c0178a5704ae1d62478c017005e295c3ac82570496005c4b0899911e2252a4b0c07100ea00bc1338759002e295cbef875723e626041b848f18496005c0178a570eb2198439b8071007200fc03a821b0c6a06dc1318a4320fa3c7c74486db113a370445189f10846226a44ec03d007e58942d9862d2ba9092e00b802f14ae1d643ab807100ea099c3c582570496284c01f803b1efa15f424b8f808497005c0178a570eb2095c3ab878b00e201d41338017142615f424c824a8fdb28ac0ca424b807e127c83b423184de4c72017c0170eb222741b188f10436198412789612d8223548b5824712ca092c8ef89e1007600e4017803d007e1d3c3c18337204e3e1483e8f1f1d1222dc0fc8231018a022409d90f1084602a43d887c30fda1e9408783a3295125960e789990c1e47cc52681d3136d258644e80170dd6258490e89b692c31b9c375889d0c8a1e0c918899523e626c244ec8f10eb2093c1b18661002e227437389610c8a29444f0803d0f0648c481381b7147925863388a4d1b66183cae281cf0ffe2024767489d8eb223c41a283630ce2005cb6088d511a21d6c87d95c5113a320c6d9894386a21d3a478c8f1002e252c3a7c6450db21d3a478c01711e2252a487c2911f0923c61a989270c8a0cdc3ac83630f0648c44a191a111a243ec44e8351125d1d6600b897911e21d64487893b8c8a1b743a7c7830e9d243e00b897906a623c23acc8f1121e005c4bc89750ca6248c49d834f12b25bf43ac493b91e2248c4ba8653121e1b7401d803d141e44344aa96fd12b1243e36e803b007a0cdc88689590676248a478c95311e20d1449148f191e225d400b897914a225bc01f890f12c21e0c85783a524122572487c01712f20d444a9801712f229444b78923036e18ec47889750daa2564137896124525edcbd3911112ca1b643c186f70e6123c64b0867112a6005c4bc8a5112de01c401d803d007e01d41338923036e0974810849f1ee5005e478890f002e194cab088dc925700f401f9650921f1b2c36786cd1b82282a47cc923234e24aa478c8f10a4e23e247ac52712c1233619e836911e91d668f9895480cf1ba43ac4017927600fc502890f12c2243c49a8017121e275c505834904361984466890f0e6e206c8cc88c71cb658dc21190f51311005e4668421121e00444c08961126a282c6c189c08023019c0098011002e58024edd1f31341275e3688988931f1994be748cd919a243c49a48f5843e5eba466c90f119a23d2414c3431051233636e89d71b82282c36689610692093c1b188cd2442270417b827926c923d631f890f127625844c486610da20d2c1278363250a341c93f88bf13521ba487388f5140124ee4878a108eb314dc3ac490f922624ec367890f12aa0d8c3308075002a459401f8a050c1e26bc4d886370dce202c64c834724362682487d1f3131e22fc873890f11c1263e293803f140a1b3c3a292851bba078c3c4898f068e206c2918a34931f148c4c7490f8cc21d5c47a83632d8246bc37489fd0a4e276a47ac8f50dce5b0247ac661121e0d8c30785ed23ba46bc47a853f0a7224044838789255e13bc16e872e927724ec4ba866106d61bac36796b1128d24ee49d86cf00ea005415f91650c1e25c432c86eb06c25ac4491493b92761b3c01f91a711a21e5c2938de5140a37ec6df89869bf7104cb4a4dbf8dba00ec01e89eb1b7e206c4df8337221937968d388d3102e19841b58075002a0afc8b286eb1bca18dc4b481d3211d37963678ddf868e49fa6eec647126525a601f8a050c1e28f249dc6eb0d9e0d8428e89690cc25ac449d4ddb887e4c9a6ecc6db0b65375e5208a2513d9375632381e29b9b252c52889409b930bdc9104dc78f065e726e1c36104ba43a4a0c4dc1807a00fc32585b49b7f1bac19e95be9b7343a48d746758ca619d26dbc653231d36ce01f8a43140a295a6afc0431abd36ae37a85ed0e4d16c632185b09b4f194c318941093070d444c14da5ac5241f26d0c04324b134a669484389b3f161c9024d9d8c5a18dc31896251481366e7ea82931fdd363e1aa818c9ab709bc93c4d29882211f268ac34f246525fe4ce827712fd336629a90d299931bf49894c83939229444e84c6f935e29444db4c458c6e18fc4a04c298b0e22643ff9234944b192c6144a1fa5b60cfcb7749fd944a11644fe853908d6287a614c6db2c492ed63c2974a958f1c1436e82770d4d294e1d290f494a31b7cb9a4a0f8dba09dcb64499f8f0a5f9a4c6c04d00961b1c35c82f492a323f42a088f68fe323dc29f89048b3b035c2ce46ef87e25c7a2cec3f3089611e226ac031008251920dcc1b9047b4cbc11e42bb8dfe47b2051c6ef26b901460c880df0d861b142c785950d5e028c0288e0102f605c40bf8de10202382c24f8bef1b82032415d8e071c2e56a470191230b36521215dc0510192285470341e79d0203246ea40518322) (ReplayFast.packedGroup 6 0x190c2f7934c802f04f425484e9115e22a200ac011009628b2009c4bf00aa00a41ee40118b62004c36e803d007e00444ac803b12aa00544b793930b66190c211892312ea485c2f4882f12e22214328889c802b16c400889590076255401c86cd2cca248a008c015002216c400991f300ed005600a842306b600e419e821f00261b746ce807310361d1c34e86cf2e4a20bc4428a111416195c44e4015802a16c449740158b62004c00a835b06be276a00ac017049e00e41a480110b62004c00a807500e22724366922105ee4d9413b91650b7e273c32b94090baa58bc34345bf80260bdc9b28277002216c403bc36f101901c600b821b049e00e41a48013002a01d40388073103629048f99165135e0d944b44073802622fc46591110f3a0c4c1c4826b05ee4d92038c21b00720d2431f801300e24f443a382f7117e4d94888826b062501c600b80390d9e1b34505401780e20d6c00b4071807a00fc00986dd0b6617549c986431b82086c1278039069218fc2d88735139e26fc32b889d2812228c34c880127ce5e0200bc03d007e004c9c98643049e00e41a4863f002e01c4b3287471366232c13b879d28824d92038c03d007e004c36e85b30baa4e4c321869d2e4a20bc8f985e923c226cc2df8a48802f00f401f80130dba16cc2ea824f00720d2403940118b6200e400986dd002e00f401f897d13aa0cf41ad80710842253c1278759148a00442d98a5d0baa01ce32b889d2812228c34e972680e3005c4be80130dba01cc038807500ee27dc6e091f90eb2093c4a74759802e25f42d889d506b600e419e801305161d646e4897e8eb300e42d8801713aa25f4ae189ba8b6326040094423afae23744a3403ba3e6004a01cc0391231004e01c89190b62004c01d89ed12ba18c421188e480271d642ea803b11ca24ac6228013128e248c211d77526d1004e47286d10076004c211897512be1954ab0442391ca108c32b86d12ac11d6601d85b111ca1d644748947242a375a474c7590b62239401c88e113e2252c90a8a2514852386bb493688eb300ec00988e5007225e44ba895f0da21954a0489228d0f272c2eb89c88b6301c403b803b0026108423c40138026005c01d8a5d0072298c4be88e526d2231c442955f0baa00f401f85b11bb229122d8c01712fa00e45319369118e1d6cae2894e802716c4009803b11b916c6009803b2fae251a009c039123219bc47283470de6108c9b488cb0f3a16c41c482f705f24da446388850c62005403a88e111d256ccaaf88ed0baa1d6400986fb03c916c60f186f306ae5b1448385191201108e01d891283c71bcc3bf91ec807716c401c803b13321cd44a98017133a00fc502877d0bda26440f189950d9a191c343865d130e249c10d824f069258dc8cc842320f916c601d85b112a6005c4ce877d13c2249c127908a8b63005c01d899d12a600f401f85d50b6226443be89e1124e093cbc8401380e6004c1b690dd04fe550c17745b1807a00fc2d847598dfe0db4518403b8072005c01f8a050076298c4bc8a43101a1b544a597b52b8a06dc1a289d110060db44089315136d00ee01f8a05002e01cc038807500ee1d644be91f90076253a3acc03f140a242c3ac88f5101a24cc293893492670d1c36897b52b8a06dc29389c110060db4408931513511d6601c877d03c6191c40686d1007e28146ee895d13d60d1cbda95c5036e26fc401836d10224c5401c8017137626943be8dd48e6356c40db91110e61092e30785ed0df21df440682d70e5100ee368980c807301c403a80391266099a01cc03b12665f5c1258759007200f449dd0671e3e08bc81349338eb21d3a01dc75900761d3c4a3403b8eb200f449187451b9a092c01d803f04ae18bc8338f85204e5e44b468293114a249c43c963b126644e449a424b8eee092a3acc3530eb12376beb825712450d9610f83648eb30d444728a5111da238446e97b51215098e36a92c88497005c1258a51148a01c403b894f0eb2098c0db899d2c7624ec23f4759802e253c5288a4512fa0d4c1a8899d2f6a2752131c01712fa253c12789e1007a407419d834513aa34544ce424b8f0a092c322974a8497005c3ac897d14ba195c4c495a513ee18e412587850db201c401c803f00ea1d4419b894f04c6086c1288f171cfe109461486e113391d6603b87850de601c4ad291ed08f1092e00b89f7074a2862017c63b1851005e3ac898312ca005c01791f304963734493862f11f3531cbb9882e84971d644c189650cc218d492588a12d1100be4c1830f0eb2259412b836300e201d401782670496294433080170eae00f401f8371203e41a447c88a1134225044b08c6e934318bc2cd968c91f3260c3ac866121ce492c47c49838eb2259412b836300e201d401782670496198400b8757007a00fc4c18d1523e6320c49783711342407c83491a70b3646424c1c98311b9265e36c89b09307092c36c802f13060cdcb76899713631e143a8499780e201dc23f498392ca18d43ac821b04ae01c403a802f04ce092c3308737007200f401f8983203a3c4c82f8e77132e06dc2cd95db080a108c4c3864d0871265e125898994a2242a4c1c24b002e260c4c483511905260e4c1824a9313259431a87590436095c1b1807100ea00bc133824b0cc21cdc01c803d007e4854ae281b718525e443ff875b1e12)))) (q (q (ReplayFast.packedGroup 6 0x2049504e81841e085415c46738c6619ca73fc26f1b3d39f629b85331a9d39ee29b853d1ad139d615381c49cdf144407a8114962f00c406691c2955704dc1f384ab09d12756319960a8c070d0430149cb891243fc2a889d51395241e3bb8d0c913303b40b047bb809a068c61441b58b1e1b6c36441b384fe1ba437386e512222c5c4838e6f167e06cc1a3833715561b7451a41b38dce39bc59f8907152a19843748b1712221eec375869f0d2e1cdc6418a7b155618fc942821b2352093cc0988c7117e2264065808d0eb645ac87382351d9e477c8d781b50366076421e87f728fd39be37389070dd22c5c488827f0dca1b641a88a34920f1b9c0b58b23161639bc59f8351120d39be3738bf78a3a2c2a483c6d92dda146c57547bb8dce0d8c54a41d584ee0ad205bc0330272033c3c9400783e24dfc3dd80b7000a001c0ea48d782a2542a42dc76110b60f1c48347618a66235c3b091ae97b71bd42f48bc98db61ca23b0c53311ae5df428c87610cc22a5a3b0c7612eb614cc46b8bc88ec339bc3b0975b11ae14cc9738bda8ec35d6c29988d70ec247745fb8e6f8a66235c96a4bc9979246ba3b0c6590ec139ae10e865304ba5b4caf34e698c221db2729c69d2f3d2bee29685311ca62bec9438e690eee146457f4e698a5a14bc20c851921d62c6a57dc52d1ca614c457d851921d62cfa729ce530a662d0272fc2032cbd394e72985330a622c0272cc6450f0648c2729c52d0a661064723c52f1639286604a80b493cf100423f44198e0619b43fc97eb07ae4b740f0820913aa28c420c84550802035c905808493ab4b74bf5820903c20f5c381866d0ff21344b8a8123029628646e684548b8b171489049958daa06dc4f389d5132a0dfcb61880e9c3b0944b034e178e12377270ac0dd08f1380e1fc84789bf708341864a0b869a282a6fac6f32edd37961ad96309bbb4554afd4dd985ee1cba507c36b141d375e37b963e9bab0a5c402823a892b090c4df40eb81d612540854c5f85924bda008c01118bd373600891f69b970044a4d4dc9802255921dcc011077137060088eae9b7f0044be94db3802259ea6cec0112a5d360e00891069aeb00448f24d3f80225a7268ac0112c9d341e008963c99d70044ae74ce380225bd2664c0112489320e008967e98df0044b2e43b380220eca631c0112c053116008911c98530044ae84bcb8022481a5d0c01117412dc6008958c94c70044ab84a5d802247d252bc0112a9d29460089298949b0044a0e4a498022446a522c0112819290e00893c2948300448c94a3d8022465251ac011257928c6008920c945b004491f4a2b8022411a399c0110e6528960088b708d83004436048cf8022233a50fc01121c5286600891a4942700448c648bb802222ea508c011226900b6008802c810b00440424a0f83a6170220fcf25045640c2050c0a1083d282e00883b91361222639f96d48b83170444497128d7f161c36a826d0d7d2806bc1979e93fb19ac0f249f780220ffc8f149f188665352055c1f7015527b60658e46937b032c4de49eb84f24b024f3c33b2e612786363914c93b7159467549998c762662457d3fd115d275e2008df493ab0cfcbf949d18eae35d24e7c40119c527362ca91c893971544b7b4991867e26424e4c6dd224925d6098897483d70f940f5401387ea004a4e0c553199126fe06394a089171bf4bf143d389160f4a4ddc5552f5926de3298bca85070a0cb1343018dba0c024d9c6dd253d26c636e9290935f1b749e249a98dba4f5215ac6dd0569269636e934e93431ab435786b10d560aba3f2c6e70fc926761a696ce93330ce4ae0499584de5c824c8c6d528bd262631a93ea930f1e24ada49838c4656824c0c03729c525fe36e93f092fb0e449ac49798022100c1098b7092eb039c0844971872a544a4b7c5c7248d16a636e85a892d30b7493449658262039c25683c928e52586b0f895f867a0d24535495da00a0df484a46038f2e43ec13793bd0c060c4a4acc6e92b312556008816b281a57824a9c9350309253e36c918092971b643aa49478e021fe24a0c9410a3227324a0ca070a4628ca49ac069003202d2499d75b122924be24f80e702624dda495c9090a4623ea491c04f0096122449149278c924d8a491c6f709ad2466035806903350b8e482851511f506e617186c8833f067c0dc42b98dba0ae2489c1410ada0652485c14929624d24092812b099a4e92483c65f0a721034220400387d6125c0014901887635d4b5a8531165123d6008948e837712b4a8140ab845602ac00381ba91db00c470a4845818e372a1e4c7bd108a02e400483c891d3083415593ef2729239601880c50f2523760a881150dba4e541fd87250e2254cc1ca82ae915f05441fd84f90e3a1c44392952b055e4e5424595328aeb05542ba84f90e2254ac25982ae913b00c43d287930f622134a9b83c908420e341db48598c321854309861107f244da412c6f90e590bbe00886b90e4e557410a928c85d70bac96782ee8eb315045894699870e0df4835468787fe318a2dfc0cb2a1116c632a888510b24a02211c63510490f7669f97b517ad01d636a833f043a287c90c837b132501ce039900b06f63fda039c3872e9101c601a92ee80ab04dc08d403f8db217542eb87270dea2b5a01dc011007500f600880e30077446c8fa87288073) (ReplayFast.packedGroup 6 0x10ba919c6711ea34454bf441c186de4884757827703823d42918c093016948a61b7822505025d52910c34d243f0dbc75782772de148369bd8184a41709ec84c8433257548162918af293db09745ca42b393da54a213dd13f04f60aca8ffc6c50d86482a89cc0ef2e11406e19e8c0a9ef33de4149828f203542669bd818c9e5f010c797509387f60e54a995065ab9a41ea82cc14b2271414e1ec802b22c940ae902902b203607ec82c4b358bb6177c59a47658eca1b1430d968106425d423b2c73f0d921d9419195f92ea12b0633793b0957f2b042eb8abe9ecf4194849838520b13ce67b38f38a03b0fd41ef4fdd9fba0dec1c390089fbb41bc1be8fe8997f3f7437d42ada9da0ab40b64b73a5fa0ce465f954716e53de680e905305223de283fc36d25e1408e12e825716913f7625c938c834f069ca7581b493032d3c5a68519174d23b6535834114fd0ebe47683af1302408a7bbd07f1eed3cf6023804500823cf27b7c02324193bf6019803700623bf27b2c1c526a247fa797c0471e5d366e0618d9b1de93ce679c8f65026a3dba6d8cfdd1fc23e846d88f6ca0e341c41bf8387213148760f681e9206d481681592049df300cc01a80311df141ee01296229f5f41ec7d78f1ca4370ffc69452199bce5e8c53c4e7981be36a473c8e871e263922909ca9315522cc4adc8a76a41b009c0b642eb8dfe0baa905c1011425481e2c9921e9b37113c23e489782f205d46cd88969fe33ea41c3837f1fe141fe1c3837f1f0d3d9e09c8f668ecb1cfc3b2831d0d9140ae0ff81f703fa47e48154fc7806e1e943d8842729d200249394fafab023d3278bceff1f5e560479648ed9e2e23b47e35075a0ea41ec1f2907ea0eb0fb41f49074a40b47e481241a7834e072c8ffc5950d9147e60f6942f206d40960fc820120494196b1c838320c947de065842711d90ebe01a859b07da0eba8fac3e9225547ce3f581bc9ed7013410280849b37366c14782911fad225e44b8f6f051a3daa8f6c6b929913e8e9728fc89e8f19bcb104f39827604e40988fa285e71efc3e287b729fe3cb47a68f431e723d1c1f682f29e1f40dc026808494c329dc5988ad31656298455e4efb9fda419c1c1905a98bf3bec78f8eff1e1e1c8c62f8f10a3cb3d3c9938f1ea3c726a4b9d51e19dfe3c6c78c84ad208d472e79993271e013bd677a8f33018a3c027bbd1cb1eed14a627e85289da71be476951df8ad2421a8ebd4cf1b3a5f4423e5071a0b20df48384fa99f520df47d651cb86fa3dea7b3c13f02663d9a8e4c20b04220ae27bfcf831e5210fc7bf514d87f2453277ac0cb018e3bd26edcf831df63ca46ed8f7ea37f3ddcaf18f7aa34b5cec8d2855a8cfb416c7c2903f18be3eca33dc197033202122fdc67d0bf619ea8d4d05b1fda0df48394b4d84ba095c5a6514d81ba45326ffc6310c6a2532694cd2908fd1b3640d86cd1bfd469633792e0a3470934921838507023fda8ccc04f07e202128cac0ed28d1464e0a482dd025146461158a789e5f0104797518f8bae29ea779c0c9019a3bca8c6c25d14f146061f6912a924b097412b8924a29b0ab4a9d4e39808e38e289cc0f7025144dea8c8126a26b037423f510b899604b261bc6db221530c66188c36a257010c0198793180b1f2c60284f8a24b00dc9395123811e0582822cff31fd20e0480041b9a2ce1b740dc503d8dba0a943645037a07a40dc0ff81f1208940de81e903703ea416281ec1f3040207f481e512185b25bea814c28f052640a288ed3610169332613f8cc886d72ad41b58a88800f090400341b9896e06e24b2c43f12c9446e181926a947f109c51f510d82a64f225fcc76f0c221d3249dc49f1abd107e49d8bf9083d441e39d821f0cae5764b44479f843a0cec90b879f131143c635d86b30e5217c42f98084a1db0d0c10e863f2f520c4a875c25d169535d63be8d74a1d31b742c8870327a5438e2c290dd82a6038447a4829843a20a2869c6dd2c29423e28b9536a11b18fcbd84dcd809237320d2c1a5038941de100803302764db2835c0dd07f25432834c14123fd417e0718691080211e2828c5ab2281411e073945aa0834e94a0750218956039c273501782aa13e24acc26f06721b444ac4fef836e48d490992c69fab19047b94c758dd61b9c3748c749e63391c7988b329f0316ac9f04dd98cda37627bec04d04120212051c26d0145069e0d381ca9ee709bc398c33f0e6127462b289d0978b195c32a86511789118e231845d01093cee30b86110092013c22a4c319e7614cc29b8c309e7730e429e8c32986f310c61e852f186d312e36986d718953cc6b708b1e910f098c44390f49e2708bc2cd8a7887bb30bc5c683dd1951391e7898e4716513c4e29b853316253c2e01b803500623c2a167c6eb059d264e2eb89929bb31bd42f4972e99ff17546ec49db9e7614e429b8af48fe31fc429d468f99fe1a3a4e8c9d10a662bda347c68f13b635aa784c351132d3bbe36e8279069e5552772c64d129d3b8e36883412ee13b6e816908d05223e2a76cd36722823aba76bc6d92dd909ee13d81c69dab12244444ed38dba0c0c394492186da24826d9c41b1b653b461b6880c9d971b643bb924c9d8b01e41864eaf84ee0c0c15c407584de01d2756c6330cf93aa6b0588d49d3f194c12e8e9da4963a5e45086789d2b1b5c13797a69d27)) (q (ReplayFast.packedGroup 6 0x15fc9c341c18e4a3bea003c26703d21cfc379924f0c42186c7d386dd000e4b8cb9d89b104f20ccc9ab81c126ea0e5424941c18de63e9c36e826703d2493c30d873f000e4b8c0e0973b0c4209e41999357245e26c418487250c220a7495c802b092705ac249429d8e4a0fec944968b053a4d320e0c26703d23e9c00392e313660dbc95b40078de6099c0f4924f0c363e9c36e91890e7e45149ba80070606463c757400783821bcc13381e9249e186c7d386dd2312451423684f726ea0fec39f86770e523df400346778dba1c9418482a721261d8a003c6f304ce07a495b924f0c363e9c36e9189228a19c487990e904c207040c2925f1de6056423684f70aca0d349339375073e108419b828b250e2f1480e83570e7e1ca479c85d5231e0ae41358007032a1f743ef87cb1d7a1f0433b90f11bfe2e9c8c686310d9937fe6ed91e112ea54dc796467791de37fc49283152e8a19da8c7d0d3072a2f220e0c1e904ce3e9c1a686f3256e493c30d86dd231245149ba83fb250e4e0c27c81570381462639f814b29f545167d381e904ce0d3495b914506060dba8a2cfa703d2099c36e86f30e52100c8a240079e7219c41308006a28b0d3436e924f0c36184495b86f3250e478c91081c1251250a289ec63123112f26b04934717913e9e13381e91f4e19c487990e903193e9e13381e9249e1844ba592b721e619c48748ef59f4e0612779cef31de93d767ae83e91fc943a62bf8f50a1332a64544852715193e9e19083549f132c245468acd2eee2c3a7aecfe91fca3ccc7b689651f4132de09c813f1f11314e907930084cf314c1334b9994f2175c5cc42a5854a083c9a8493b834a18aa133c57104cd224e49d8e008bf31844ba58c888b6b1b741aa426787fe099c194c15709f1099e133889303d219c41ff93870aaa1bcc337876f226a10d4a1b873f196e0ca438c85b51eba16449c185f8865319c40f4826707fe4e1c0b886f30cde1dbc0bc9135086a5d2c39f87290d5e4e0427c83291f4d32de37983ff270e19bc3b7873f196e1ca4bfa8f5da26a10d49c083292c4132de1ff86af0dba4e049c181a491271bcc0f48671222a5fa4337876f0aaa224c1ff84f904ce1cfc84c836f1eba499c1ff9383196e451438c93572c423f6c89e90e906a945167698354a1331bcc3b78321196d3fde83e91e5084e3c7a65bd56d213130468c78a7897732b5c65b8c112f2e2ee25f4c32322892f9e5f485d717cd3f6e28395e49f4f436c4b09242800f3fb479b8ff71f4e001c7ed516d960e2cc42938ae6a28b0a6c1aa42678ae2099a7fbcff71f4e0b247ed513b91f6241428e891c96470e54249401f8e3a54ac1578ddd09260c2400f873293271b6c325934d22aa4e54394489794ea2a9c5688b2113262c8a0d3c1a72a65099e44b81e90ce2271c88a86f307fe5374bf484f9202e584c337815702a2099c33896e50e7e02c40c391ff27020c7c914426783d219c488a97e9089e225c9c1842104ce10ec89d4343955e29a41a18a9ca2774dcc8f2511b9a6a27b47f8cff1211540de1be905a9b37366c779c0cf1de5408e1aa81869fe340fc2dd90809f971ca48aa82ae9f5729d453b851514e13de636c87509df7468c77d403b81b600ea629c15107fe314a7b3c1512c560efc9448029036a0a8c08a4f478dba0aa43944db18db20d4c6ee48978ae2225a62fc51b14d92afe7c2849f20f926062a48c88912f19c488a889387fe11fa42cd1c502c11d8e3648729053645b22d7c3871f9510beba58cd2869f0d3c88d921e85e7187c06d8a1885430a8493e41e983d2054491f41e985e6317c93685af0cde07a42be82f3085e5d4433883ff18be11fc20887090eee1c7c80b90650e7e115426797672a7244ec8a293810c9645041b78eaf1b1d10be2be83ff05e607a42d7866f0e7e19c462f901708fe5d442088321065249b422a84cf27020632179c57d18be4dec17980d103090bce2d781e90cde19c42be975107fe13e40a58c5f0e1211fc9bd87230e7e5f4426782f3085e10d49c08095245111162918515164d10be62f920c85e7133c39f8671030a4e0418f818683d316bc22784470a9e1c5462f93830eee4914a6887630ed21554217867107fe11fc38f86fb04d24dec39181e90c264ff490d8179293907a639182eb03d241ec210871f08761cfc9ab8f4702da10d442c864b00460bca217c6710b5e153c3bb871f088e1bec1ff8c5f08fe1c549c1826926f61c8c4e3924529a21d8c3b485550cde1cfc6e4907f03d211149059099285650dc21781c5112640dc3388f671fe23ddc59a8abf112e033c5a78ba70a46357a44bcf791f562e541a48aae9127225c81191bf1b62127c7f144458ed216bc2278c5f0ce2153c9c182690cde1ddc38f84470df61c8c92294d10ec641fc0f48163138e37241ff847f0842111438a937b0aaa10ec39f817906460c94364862b1126124c325802b05e726040e3867120e22afc1798b4f174e097479442f385e60be478b49818ce226048e552458b5e153c2aa866f0e7e19c43bb8c5f138e1c7c9bd844729ba0ffc23f86fb0ce206140c380a501620cdc8ff9381043227b45ca8d350c6a579c32893c69e53148c5384f179e224c9c7a14c5f8efe4452179cef518be3c5c179932712ea3ca291fc3ff0afa13e2919d57b0c5516be3bf9232885f192c2d79655034a) (q (ReplayFast.packedGroup 6 0x1c7c33884f1023a4e1c96e9103226a1c54a1b9655016210d40bc842d01ba02949e483370e7a0d4c1a8877703be13cc278826723fe284c25e828308d9099e036826683bf4b7488183d309e64f2422681de8bb713cc7b641df8dee13cc278826700da11b41418d831a0e00b425b81df05e111b61b994951326225cb078b4f04ba14cc540444da29611349194267923e02144778e6b11bd0476338811d27fa321c23a910319a6047427993c90ce213c430993fd1a52321c23a9103018601ec30d86230b2a1c7c1a981c51afa11b49d884bf27fa163c90c858f0b223d8c1338c1088db13cc9e4871f09e212f49fe858f24323eac133ccc51e72163c2c88f630cb62cd46f4912b1c0d047627993c9030a19c438a86f709e204743c5826708ea440ca8385570642260c56084b506470d544d4836e84cf19c408e878b0e7e13cc9e481850e2a1c7c37b84212d52099c191832112ca452ca838cbf096e12d4734907f243a3bcc7978f3926e6264c7808ddb0ad234d483880330bb5099e21084f32792061433887150dee04743c5873f26ae1c7c27882670876440c22d85570cde41ec15697612fa2588477984bf096a3d0c3258f390d922f3c13b8a6113da472c2b48ef684cf19c408e84f3279206140ac8715066e099c682846d179a2e5432b86350cf2228c87d964515b61776566852315a5176e2ed951a88db095c175ca93151a145454842678ce24dc437b878b0e7e1c7c2a984b9097a1da43b386fb2c420bac3258a61088a3e2208ec4f32792061433887150e3e1bdc39e874906a60d443bb811d08ea440cb108449089a13c4338847f01ae01ec279871f08ea4b749e4818506a2440c7b781e51e7a1ddc1ba83530e2a41ec1db8d7d038a3be43a495eb0876030c19b93730bba3ebc83a94af05da264c13581a708da15a413341a795ca2bc42998ae6823b13cc9e481850dee1cf49ab84f10ce2129434c84892206341435384131cd212e425e8d9b0872069c4e686711cd24f241ba842126e6047477f469988421bdc9ab84f3279213c433884a513063dbc83d816d2c4210e404c9533038a535c0f693710876112422683751e7a3bcc9b98f011bb63c5c838837d0d3204e478a8f4507d222727b6c04b2e9a12dc6c14f2d8e7e13ccba684b7135137fe259883d0abd2f3e7968354979b37fc5e78bd50a322f32682d1032e0e11d265bc9ed1fda32dc6824f5d8c225d2a0d3d207034d3d6ea24873d1b6122261fd944b0e3e1c5470b82b105462f9c84988889e431c6479046278c3a189c22a4dbda2ce12dc36e82b105461b246de8b949e431c341518ddc842f085c0e781e91a6a2e544f686510cf2228c45087971012227c6ff8f2110362f5230ac6150c4e10e27a8c73d0dee36c47a6d3fd190d3d2636d85f30e513c866ff8bd09e371bdc78d87290be625c47904f43a85a54cc0e18354945325045048a390a3a28a279bc3551e670a2c4f68f0e9e5b0ffc23f864d1a513c86a1684da9bcb10ec210807323c9335e7908e191bca335a790c42119a53c762f993de9e371bdc3588f0d09b53c66844938b23c938668448fb31e3e3e147f690471c3226f2162d0731f660b1482d4f1180e646a2787cfb325ea3e1277ec0731e0240dc8394e6981ae5fa26bed1f9205525963a192be8e1305e469445dd8e3e4b7438484f309b605e4338843b1cd23cbc79c83ff1de625949448efd24ae41d477b8faf0ad2546c2ee85e11af9259621d842108b63c3c4b24eff9e723fd47f58fa11eda47d47f2411d9f523ddc08e87b11dfe0df478895371e853c1e5cb851517193c067998fe91fca10fc8e54eff9e2a54dc7a24ef7a0ae3ec48438f8320f208048c04e699fd63db47d080e71fd23f947ae84ad1de6064ca1b838f1fc5226604788989bff37fc28a852317c537fe5ee851d17d925967978ddb006625947a58f491e9a15a41f4951a92cb4c9c78d8eff1e3a3c641f489648bf3499c1aa45af9bca17e42d7808f261e1ee412e83871d7a029c7904de5a87a0e1c9938f209b4b070466b4d059f923e1484094c520f9335e79b93271e0d2f9e1a9878a978b592491d850e9773427c9d79088973339f46bd49939fba415c84b837f1fe524be8bf91870ce924866768cdb0a7a335a3b1c16b0ab909ee1938372839b082c0e6426797ce546c5cc813f1bca2ee20f4c62f0c6a29e20e6c27b0399001e0f4826721e6001a2fccf5b084e3bda249c0d724d911b67f184271e0107067838427201d007e3a887530d5639a2003c67104c21cfc00386f304ce07a4927861b038206040bd861f0ce205d406e850f1ea2007c77d41c1800e099c0f4924f0c361cfc249846d01e205dc0e0937511ba3bea0e0c00708da07a4133849302ee07040788151022a493c308974b256e3b4c1b7816b191111b624980072b56099c0f4924f0c36187c37981510e7e19c428781890bf24dd47a883ff08da007c3b187191efa3774151834d05e25cea3b1cf47132657ec01483ba8bf3099c0f4924f0c3e143c2fc44938ce243a214ec41f290d049e070857f2fd1001e249814b000e07a4133873f0ce21bcc879924f024e5344308861b274a5d2c36e829d254e248481146779aca341405a4493a6de19c40f4826721e6001c06e83ff08fa11e42199287203a4c9426e842121e64dcc2498abf15e5124e7bf8da5210224bc7d9429d87fe) (ReplayFast.packedGroup 6 0x343c61f8b9b0d3f0d7434f49d19a8e33d42908d8a939b2cbc5a1852515d9239637b8027066e239438a871f0f162f9c1a8890f22065c1c9db86a70a5a05641358b4515b2267e1ae910f062a20cc46c91ad178d243e013890f12c9264e59789838a2a2c924b2cd472e4632945c48c2b06ba5edc41988d9234246b459e92dd19f1243e0138337121e259465c8d67173630fc1ae848504de1b5cbdb93ed10661b9c46c8b3d25ba343c48091ac92cb009c28a8cb1172630ec1ae97b7106623648d08b3d25ba34243b791ac921f362c28a8d7891cb009c933890f27722392487d267004e0cdc4879707276e14b40ac8b43168a20ac56c490fa4ce009c472c8e5121e1d6469b490f8a3a148c6b34901920214cc29f8d0e9203362c2988d168edf35e43b78d6691cb36243b38d4491bb1484577489dae82225e2378dbe912b18dc53c48898c763dca43fc5390d3d1dd60d8934c8d3f197c320821d2b622254419869f24911dbe29c8d088ecf14546bb47598a3234b2150c20b05410bce2af81851bfe0bccaa84749aa6e4ca45fe46fb82aa21fa366c6fd0ee1009e3388261004d1ab67ac823f04863d0234cc38f07ca0f32343c84d079919f6a7f8f4e8cb722a41e487d08c2b1f743ef87cb1d7a4cec08d460981da516a1b2c25706c9176e06f839f270e321c23a45cd92025ad44e88b008b6b370466945af8ca628022abd3fd11b9136e31b86cc896b18d470e446d8c663a7a020c04111c9113629f8758889307bc9964435867a1822218c1ef2b2110b62778dd687a7083473a43af8afa1a1a192c6f7133d0ac60248dca8547031444e42838cae58ca13ec6df254900f61ff803c84cf00cc94d40738e86295a013c073004e19c42788267270e440c89a871d0e4a50dcb2a80dd09e628a40428309034e484c595426780e6009c38e86f70ce2099c244910308ea3d3441e8be90d4d099e0398217834e072e5988b1f0a3a2c1a0d3c445160a1464587411da20611d2039c6f7004e1c74391926724e2441427886710239009e338807302ee009c2449103107a11d2013c6f700e6069c33880270d5e184c9fe87293022060490d402780e606040d38671042e3434734937108ea108401391b9250e4dd48b093731e31009e37b80730e7e069c7ad84b309723c8437d8f472bf6009c0e542178dee01cc0d38f5b191201cc0be81a70dee3d6c0bb82671b7a09f422d843b09e613c451480851e923c6c30a821708962e5426d86b10d8e1ca46ee8f7d041e0d341788fd906e629842b48bb884fb4894b5a8901088a2bca133c07302fa069c0bb86f70966157c21d844f1a263c843948f470db657ec0149609042f3bcc7fb85af1b49069e338821708ea440c27886f700e61c7c0be913508fe01ec669873d1b621ddc3a48f670b2a163c95c921904ce069c06f8569084e2d3c6d44267815a163c7d58cc506fa194c0f4977d070e3aa210bc07303021084039817d0ce21c54279871f02ee1bdc19b8f511e9a1e2c39f96a91c2e222415882a31e5a59549ba86c922961dd425a83570b9a099cbe882171b99099e3388e691e5e07a47798f0b172a34d412e86511e0219e483a88ab0f3a0e2409f90252a36477c22283ae83bf4b7cba641cb9a6a27b40f28ff0813b0d7c1ad8ab280e71bdc27984f10ce24f2404e81df00e650dc89a842d270e05e421a84212206099c35686af0d621b7436d9023064a072c25f8cb68397129414184db03961124110862a84cf077c04e867109e201cc9c38d0d226a1084216943707a602c421a817901ba029427993c90dee1ca4133834d04fa4f84068874307a612942188283097e176c30d845485074dcc1414431a2060c9625c8cb684fb290c00e95de84cf0cdc1aa8267010a298c740407383be19c4039847504f7440c669407389e64f240c2809d00e6116c13d86dd0bf2059c19080bb1bc909ee0ef809d00e6116c881843b1e9a13cc9e481850dee13c4252827b02ce259425b84b30176335a13dc45b0e523df433882ad20f6083c7a49609179e0a2c15c8277295e1132039cf4d03be027427993c90ce209f49dc8d05097a16d40c29549277212243a086f7094a1a9c1aa8ac721a609ec0398283a04e3c3c487905a84fb19c4734842109e64f240c281df013a1bdc252827d0dba0d5419283210862187c14144318ce239a421084f327921bdc252843126ea0a0e3b7855f050612fc9b98e1888631b6c33893710e321ab47348f4d084213cc9e48f0d08625824315802b050647a44fe911a8507157c77e427d8ce239a427993c9030a077c04e86f70506260c13e42839e9a10840c286f712ca12cc25a8b9504ba3c6213ec6f7013a1ca47a681df094a0a0c39f827d26ea1dbc1aa93b31e6509f627993c9030a3dbc278867120f61bdc04e872926e2077ca89827d17b612f40f28355051611364f6867c850713cc9e481851ede1bdc04e872909e219c423e806903be12942af827d14865e641aa8eaf295e3cda13ed07b0dee1ca4a89934717b60f6c1aa82b91d5e09f44f041df813a13c4338927124ce5a2c08ed13508fe11d406b843b26e63fda04ec6f709e219c408e80dd286e44d4216938702f210d405883d303be1e2c2ab809d0d865f348ff84bf01a25f4204ec78b0cde155ca83873f0e2a13cc9e486f709e2027431591d708aa0c7c03684b52046298c36441df89e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d862b690608d1f15b4a4a90a4876b2bbc2908b0e87671a24119c0dd1431072e0e583b304661e2c130906713da2faa119ccd31e62072c1d98233076a1d846a58d6b171e1ba4347863f0d9e5afca08476187660ed4119851d03960ecc3b28d1b0d1f1a3c22c85588d1f19c480090b702821a4c346906321760dfc0ff83ef236e13ac46888690f2e21d440d85e68467334c0e583b31b1a35a48e68232876b11642ac90bc8467355c243853d173a1164688840d23162354468875b10de140c0ac8189014a2fb4127978b13a208ca1d9c68f07661e2c0e58d571ad236346c48653244623544428cd31b1a2e74b5b8db70dba1754397872706120c2c37a8d850bae360432583b5269a0214155970e87670ecc347c34917290ece0e58cd31aae36343748e7b1ad2121c8e696b7173a1164688840d2eda2354468886f0a0605640c4818701620444089889717da0eccbc58d808397072c398878b11ca1a3c2ac88dc8397072c1a485230a322e120e5c87f03961d843c58d7717c6095c42d4761913a1d8466981cb113a34bc26f84590ab240441c286932105072e0e5878b174e216e1308fed0ada42123b0c901202615b486c41cb8a2a352466981cb113a14543b08c2d068a2e523b0c5152f1e09e424385150ec221c422c8cfb081a216c2818d4102b2183c2f6939d2bda5e6a44ece7d11b635823b3c6f9246d072e3b381cb113a3994659489d8396227448789658ace15a47ff490f83962274398878b11ba24062ac88e588b2334a46ed0010ada42da46dc52f1731227619d8b9490ff353c28a8d228ecf072c37dc5190a46328429185191a62148c28c8d190a6e1bea398d0b90d3715b480241cb815e072a2fec0c724024c3a057cb31015e1cc43b38d4b0d36349c66986cf0bfa31e4af692cd0602225c3c546fb86ba1bea3b3c51d1a360d7429e86fba36e234487d879721da2e520e5c70d03961cc465d41cb8396355c6208d691b1a1ba4243826f06ba4fb436b8d3883971bec28e8765039614f468d41cb9a360d7437481ca8df71bec61c47658a3a34ea398ccaf0a3a328a386d6ab197632bc28e833d19451bee6a589591ad518e64ac8c268c071a04344862a8543037488e41cb8eba234487d879703960a8430190ed16b90a8662095b11739072e5b78cba823b037c1f683e51dc1009e27886f7023a1b0ca2582a12f9a072c0134551941228dc1d289e8854304746e0802785420474013835106a65124bad871f0eee264c4b2434f8a2a148467043238e4a3b7a150c4f1023a512c31182172286072e2a891971b8205e40348c8708ed047608e975b0395047608e8b07023a0a840e5832314024ee4bff834f166223948bb8638869f0a84abb834e8c7314b425c91cf131e2cb21a7c2a103960c8c50093b9220605ac24487410dee13c452091430d4e1c3430b861f069d0c8e2a9956685e720ccaa942a19202072a0f0c1e10059047608e83510541047637b82a1042e12244d881cb0e86047427893b902d6440c37d83230aa6554430b861f05e63774790834f8e2a5e4a191c2a102d6455a150c11d0c72072c46e873f2ace1b648a5877d0cce5a6c37b84bd054200e4135873f0db236c43be904306ae0d3c9338323159a29c45518ae110fe2c22191c6d90efa410c1ab84f30a2a0c8a31cc1cb2eb627f2279c52115910c8e5728b2114ea3f54553431d95b20da454b41cb84c2047637b811d0e7e18e419187310cce1df482195672d360c748a586d903950c8e31c811d09e61cc4333877d2d360c8c5838b1f0cce242444e87598a362b9a191c11d06461cc631c8027165d18e631c83510c72047439f86f70e62199c3be90432ace5a6c18e84b30e1a5d0466947318c72047401387650e621d646a247658dee12242a996d70e2a1d92398c0270ecd18e608e873f09e61bdc46e87770db2243c4c186672086236c1ab914b04d62b34a7e86450db223ec584889d15c25ba431c8aa30e6229c24c1c90f004e2c32487c11d11ba1ddcaa488dd2eb6009c4c148dd823a009c46e83231619237608e88dd0647559c259877d0dee0c8c82148dd8a46009c5a147678a461d9a08ec11d2eb623744878a01160e4ee45878a138a4a2b82500c8dd160e27f6487910311ba2c445668b0f15e60d7429c91ad11a243ec3cb90ed14e1237608e975b11b927861ae8363150d239619b8527260a2dea46ec8dd11ca45b24e8c1b100723602472c90f2772274408e88dd121e12243a086f7066e5c1c29684b9131e2b4c5988b2d06ba1a6c367858910162394595826b0369274659988dd93a2148c46e49d193a2243c08e84592772148c56d8aff06ba14e48d688d121f64edc0ac929514fd27462918b46939b0d8c545490f823a2406bad821691cb1cdc373926f239d22763c1889c90ff18e439847e599be0e946b6476f86b65c9234fc3090109047601388e5023a0d444e6411d91ca009c19b811d0e3e2f9c4879103168a2cbc56c835d15da2ab453e887f15f904764728027139a0474013869f1a6e334428b8d2c8d3f009c1a989d10db21bdc34f87e5196233845c98c3b06ba1904bdb826f0e6220cc6b788d923421dba3f2c6d906a6121428a8cb919d230fc5cd835d081209bc36b8641043a1cc43f28d7f0edf376459e469f804e0cdc4808cb119c22e4c61d8d090ede1a7a480c027066e240428a8cb919d2) (ReplayFast.packedGroup 6 0x113c05f4c7381c244b23a6d6730e991aae35586b92e021d32620c3e507d63b720e2d17924ae071401583b6950b5a845424c3f83ea38e2619c6f709de4b42613c6f70db21d4c013872a98371bdcaae84d698333dec82a8291203d30462e38ea097db1d0cb4c4beb927611e2500d5a7140245c25f4c5e9186d0a368148f75051a3e1a5f3d0b709563eea49dc07b1d8910169f0820f0c9624ea1b4c1b70c7608ea017c405005d0bce1b482f32e492f3e39b86610436466a339c8a50ce52f0e25384ad1f7111ee243847a97832f0429f853d1a012f0668485411a992ec65e1853d0a7e2f0232ec3632d7645a476743d586c60d845d841e18e0659f4a7083d503c10d7e1af865d25592f36374927e978f19143c3874c97730d7474a4b9d8f0e5fda5cdc21f06d24c825c7c6dd171d2e663748c76971f1a7c3954b8782924e9a5c2d0b3216212a47db4b8383620ad25bac2f92e092dbe336960496bb1aec3954b3dad9a571259ad0b91f7a12a485e45b18c6616c257cccff2c192b0637a86db27b12ace1ae9163235d25764ae90aa92cb25948224a8588265292530c629035d090e12182452075295e30d84cf08a9290e35d872894831ac435c872893fb27f482e496592ca42441c390628c0f159c303409d813a2a1c1ac8a84947f2c345388b0b154657dc5844a37948a144207fc0ff1fb5285e1c894da9427020403c847c941355bc8fd8a0184261cb24fed227205a464479149ed87f24a224f4c3f92bf922765089538868722741a14995932a285c4ca852113e5279e322875293a31be431c43fd87fa3df24cac5230a4a27624c9c137027a3da21dad2712d25072e0e583b493074d54012952692cb0e141c190569243038c34889e68e1f1c6c38786c891db1c2c38b814929f50de6bdf906706f241ca472c899282a4c3a44ec8ed067e0d2c56d48958ada3b9a438cad316662cc453b908d152520c67c7849709323e323b1c3bf077a020ca5c47558da209bc77847139f2a4302386c49f1f3d181e841856d1fd113ce30384f28e0f1c4c38386c88df70a0437c81b48c731b749e946078ace15a4803455981ba48c21cec3f907e60e720dfc1bf0569128e31f889485430ad49e686c71b6614420e5c523142502be0e583b909460a840e586af0c261d5405680df0e1a3acc05784971a7218e465142a183960ee40e586af0c261d5430384a304aa0a8406f839f0df61d8c3b0889d08b21a4c2ac9617070a38fa3b1c1cb0d5e184c3aa84a319a5181e3c58254894737040e542a19d6615b471a42559dd615b472141cb83960954150894b0c9a21c4251874f1296193431686190b92181c8a9885d06ed181e41885c90e7a239412e8607251e0ccc0c383570d761b1c13f8287055e599c2ea892f0dd21bac639460782b21d8c7988b2f0ca6097458f86071aa630cc1a281b720c6476c8174607890e181c91187ff11a221bc281860d0812339c60d83452469128e4a5874f0c9a128c438cd6b1a76146c67644a3906221c419d84a302b223940c480a51cd523966b38ce90a3634da438ccaf1922146c6514831971e2e1c28d8b7a8ddf1ba4bdc875c89470d7494a883311b2128c23689212ef9128e6aa88311acd11ee329847b0a050a8652882550396252c326874f15a62cbc5998ae708da29da12ac1cb0946239412a894b0c9a186430b86110b921cf42ae868d10e21bbc77781671c8e0a844c1856d12c91bbe3779756930740441c28383210647ec84e49658ace403451f8f0490e33a4c4388189031a058c08a4871854244d4010887091cb294425148dd970611b4690468f8e7639fa251c1cb0b92252c32684a30d1d21fe56e833b15011a3e2ae868d1c8e21fc42e89650d1d21fe43f833b068a2a7243fca750a2e29b2347c37309e740242b690c68947072c12a84a3163a252c3268acf16322b8c2368a728947172425184f310ba2b74540896506761a3a42ed7c911b513ce1ee84df09e62b7459d8ab1132a2a02279c8e511ba3ffa251c5370dd2252c32686170b9221fc4b2875d09e6234c0ac885d030e144448781032b56120446d868f06762b3456a890109be1b4c251468f86e61a3c7fc496586ae525476c95ab277d13ce29b86e90eba234487d890f252a13cc566490f94e2148453648db84ee0c0c96586f92de121fe29b86e91296193430b85c910fe05640c38e931cdd21fe46d890106ba4a0c43f4901959a2b541d28ac891cb330460c8b75198606dc1a2825d1fae476c7ef48dd86720cec5b148db91b6470418e875c91b723544688e5b21f621fc54e8ad521ea29aa43fc35d252a4bac534487180fa020442dc115145909563a781cb8396294412a43b38d9e5e7a12ac3b304aa2ccc5988ad3165e29dc3b2c6310ca64c6a1d9c1cb14a209543c583b28ec32e2c19d8ca684ab072c52882548c7318e468d425584aa2b4c3b08255039629dc5998b310c7e0d7498d865f15f2575c0ac88a7160d1d8612a8ad30a5a09545988a7716662c541ae91b711a243ec3cb90ec8d3f0c2c34f47318d621ae439342558396294412a89610d1b259446e446988de11a4042425584aa0ece4b0873085471a041d9425583961d042b0843b0cd22584344845908be1194223844f04661a4c3468741145a0624ad580f10a0e3cbcb2387611ffe3e948018ffd1e6a3c0c7fa813707de12ac15182551ff5)) (q (ReplayFast.packedGroup 6 0xa6630981e70302252c06e9197029e02b435b86af0e4e28a447a422981be163c66141e781be335c1e985e70e42079c71e8de3174639041f5829904522e941588da31c5a3714a3c81f5018a3f1a14cc0df1c7a0fac5dd8e01099e408471d41e78bce0f4c66b80ad03ce06342f387210532179c06e8baf015a0f4c2f38cd703ce08a45dd86c5224e133c620872116c21af4196861312961d82196c6230c4a1b140b583b9065a157403780490efa1da452b85da8d7b184c4a596b683cf064439080df006e0e7c311861302f210e435e975b0eee47ec65c9363129e37040f387a703ae38dc2ae8bbb2c322e94158947912021e846d78df129dd1576798855d1129079e06f839f0c46184c21c81e68d7b05e406f839f0c46184c21c86bd132a16d235ec0df0b1e1af23d3c56d1dd1179e1e980ad04aa1e9c12a83d3015a06342c786b70d5e1c9c309974b0b2a08a42f397990d8a449cb5b47a78c265d2c06f839f0c46163c0bc84390d7b15442da45e79bde34240738e0a8bcb179474543d3830e134412a872119ae037c1cf858f0b2a179c3c183d323f61af471e8de31c362e8c7208e2f1bce0fac0748fd3141a29e412d87a68d7b037c1cf858f032215b47128df71c4e3ba472a849f01d2075c2cd86bc8bcf134412a8721232e02b406f839f0b2a219c3f28e3d1bc6386c7208e2f07d64c2c63887c5172a0f4c428825d1bce179a433c6b70d5e1a4c50081848fcb13448cb8cd7015a037c1cf8593128215a4669856d084256ec6fb8e271dce53148ff93431db91af6506973e8bcb0e1476044d1815a06142f294490f061abc35b8a0109a117968cb82168b7b125c901451381c62eba268d6bd144e037a14cc0df073e184c2ca820d2571079e2c78591165e2cac5968a3f15ce19445a78882815b1b1405681e71ac6275c03f820f053258b40bb82b48533079c6b189d700da1abc35b872b0f0a02b43628e811b920a641148d8e8533079c6b189d7041207b42b28051177632ec2678c410a25079e35b86af03ce285491e87891411079e0f3814f015a58b418191851776133c6208cbf053216442ca943328f251ec2b281751de613443908d5110cd13460f380ad0c2605dc0ba80df073e188c21c8591029e58b418191851776133c4a583090d6e163c3578727189216149328bcb020232240b5854906e252547648e0d09563b1a0f3c1e70f1247ec268451399ae219a268c1e70e421e1466b80df073e02b42b2858f0b221654268818d0a260d541858303054e50cc90c8d51230a037c01b80511776133c708811d2a3513460f387210aee1e1466b80ad0aca037c01b86b70d861af42c785910b2a1abc11480511776133c708811d0b3e13441068f6529320a2ca198e290f42548c3e08df712ea384a268c0ad04522eec267859f023a05e45b0876111fa0ee20f3c6b70d5e1c9c268818d042a31242c7859124ca11cc2c29449015a144c1aa830b0606079c156451399f23402268c6b70d5e1c9c624858f0b22499423585590159079e0b5854906e25254766410181be163c4ee8a03074a2882056c56501be0e7c35b86230d86184c3578101015a1cac6b189d70f0a15dc107851303ce060421c8c8883cf1b1415a81e6815b343c08080ad03120aa48b38bbb099e1c8408e8e11197e01443c2856506aa13440f6886689a3189436283351a1e1c8408080ad03120aa48b38bbb099e0474708947b0aca179416b8d511a1902b668785770efe1e1408085650c4a1b140c08333015a079c181948306e2258475241e78c4a1b1419980df22ce0d0c7598e231c163adc1f58497232904062b286b70d8a1abc080872b1ac6275c3cd87850efe15dc2ea8a151d0202b426884572ab61b0c31185131c3e079c5d8844d178247c427e88e11841134635786b702021cac0c385650d86188c2bb85130efe02b46b189d70d8a3a0450a85d50f0a037c312858f0b22387c0f384fd09a20f041aa833506ae16f43f28d2a89a31abc35b81010e5615dc6b186c308021e6c4eb807b08f2061430d859109a219da0f3c0df1dce51b46fc4101830a159406f839f01ba343c3908101099e37cc1f984a51776115c00a8ba503da079c0eb83eb1dd1079e66b8ce71c7a378ca598e1a8203343c35b87210aee1e1406e86c30c3616442688d1100420404060845d08ae19da080cd0f0e421b0c36280df0f0a1e242bb85651a2204045d28e2901ca008435b811d1c221abc5008cd71a261084433819103ce530c6f14d1381ba02d2688c11d1c221b0c31185130aca037c1cf85950b263224add802d009601347148d0c9a1f1adc2c785910d5e1c9c624926508d62dcea248b729883310406f4d0d80a232fc4334b73a32e32225b0c05101be0e7c75d8def1c9e382c41881fb1abd1d8636291270b1e4bf45b0876116e60e145d14d0981be3acc81c8dee944f3a0c5138de8997f374c65f486781be00dca8d91c31c7a219c682c4971ab134061a68dc900da01ac1864cf98d6e1b146e483212029339e0c880df006e3594a3c951a99af522ca494901815a037c2c7835d12012e8e06f839f1745331610782b4998738ac71a8da31e263902660c5830e4e438c3954cbf9c7a04dc7004cbb808a010c7024c71a8ea07fc0fb8c712932395a65cc06f00d211fa65bce6d1b7629e2659d3732cc5328e3a091328abf157c9db85609943) (q (ReplayFast.packedGroup 6 0x558a35ec01122611ade00895688d5f00444d8409580220252343c01126ad19de008951885b7004416d42af80220aba32ec0112a5518ae00895448c4b0044a11462380224e9230dc01112fd184e00889a88c0f004496f45e780224eb22f2c0112765176e00891548b7b00448a545b5802218aa2cfc0110d91166e1c783cc8b2b17543ba459390a254822c8c0250056106c45d458fad824fe45d94573802231ac5638c228abb2c6c29e8b268aa309dc178439f873e2d1a289c35d15a1134630f841d16e2173a267c541154911ee87b8d24885f29cc2a08a6e87a71b3cb5c43b98d662d721cfcaff16362a645628a0f167d0cb6578832d16210e1687b8b10866731d48be432d8a4e2d1a191c0110e36242a179c53d08f50bbe1a08754857319845cd42b18cc20bca14cc6610cb9099e26e860684ab28dc460425383ae309a114c77b173907ee19e882a83cf0cec73541d78f0a30ca0e5c42b13d106460a087ec82ff1ac4177411d839645b2080c63f1051037e1f39020815b1a1c3c9405181c60ffc52e40118022014405680df0b02246206fc0110c46014406f839f015a15fc080861308725d2c08e4101815a00442bf86132e9601440b8817e815b01440088101015a05c4c0a817fa32e28a2056c0df073e0404056805100d201bc3118613087234a43c1811c820302b42c18010815b014400880df073e1adc31286c50c261abc395974b015a0474643817f02f605c408040ad80221abc35b872700a22954027804b0af2273c056410186661b14028806d0b2a163c0e3912700d6012c06f912906860afc7598def1902382a056c59f020101460f38dc1002215fc0c886131296037c1cf862300a205ecbec405183ce075c38f819100a2184c4a586c5227e0ee406f858f16ce37ac1a180ad28aa37ba0ebc1910772014400881e702aa03841ff80850c26252c35b86c50d5e1ca410781d680a300440f380e107fe0644309894b0e461a7c02841e7802203840f381fb1ac63a644eb41fb83ce443400841e780221adc3578579198101461dc805083af0ad40284191802206440aa80270afe31fa0c8c0110d6e1abc0c8872d247a067e0a985832791064600880e101be0e7c35b86130d5e100486e872b0f36160c0bf8d28815b037c727859b1d7500460568a47002102b600886b70d5e02b450a8728823b037c2c789950aa102b68fe801080a30d0c7604011802202b40288723293902b602885e51c85014606f839f00a207ec0288011015a067c0138191222a4e0c08e419f8022067c31186c30f0a15cc2858c88833f01440bb8b7280a302b4008802701be0e7c35b86af00a2321c0718a15033e1ca4349857d2709067e1ff832908d6569a028c011004e02b402891152706271c2da811daeb609a2028c0ad00a21e2413040518022009c0cf85910b2600440139767015a08a4bfe80df0d6e1abc2b284f503ae047439480e3103a084400a8d5100a2079c4498de283cf014406f80372a3604e40998de083af2854056c011004e02b41ff93bb03ae00441ff80ad004e271c27c814b04a61e0c0f385b484a7004401380ad07fe13e40a589c7222a075c0f394ce83f7060464341d783ae004401380ad1915075e00883ff015a009c4e384f90296075c0f3c0df073e321c0bc95bb23fd075e0088027015a067e4e386132e9616d20c8c1771ce102b600886b70d5e06442be819f0e520604a3d80ac833f00442be8322832300442be80110b26009c06f839f0c461b0c2c786130ae2142c0cf8457223256ec0bc861b249e15942c9859503ae012c01680e51c86037c0c895831bf9075e8ff88df0fe2238c1278e84833f067c35b86af0e52094c05685910022009c0cf84f50c26186c34a857101ba19dc70a419f86460042013c4ef004d02b606f839f0b1e32da008c01103f6067c00880ad1ac6037c1cf861313ae1e6c200807b0e11067e0088d63142a527405680111ac6275c3cd80df073e184c03d84011a5209540c080111ac6275c107820903da285406f86c50572075c71e8de31c3638c47958e2b1c5e38b41f5819f04b6079a0ebcd63142a15b40eb425581be0e7c30980ad00221e6c6b189d700f61004694818109a108a6aff8dd083f752740088e6283cf38f46f18e1b1746262c13341d79d360e1c7414011815a163c0f3947b002205dc0ba81d7247a08a41588513070a39e20ebc1e7029e0044b168303230a2eec06f839f0c46184c0ba843902ee02b435b86c30b1e1c8412a85511b82282c8d280ae802300440c480df073e00440f3947b0b1e0aa48b38bbb197e133c7088c4103ae1c84289921903f61e9c2b68e371c4e47dc6da41fb83ce0aa40eb80df28f6459c5dd84cf1c221c842898c41197e014401b82991c923a0c74381fb0b790a660f382a903ae1c848b38bbb099e38446208e0f1a19075e06f839f0c46184c0088439232e02b4217401183ce51ec06f839f0b1e060414c87210a2600447158de712ce29e2008c5910b2a079c0c086250d8a0ccc14c80ad0c26252c390832d060650cc0888bef28f6354414582b10a26465c06f839f07a61e9c0eb8a650021075e06f839f03ae0644a3c8037197e1e841c287eb1c923974c0d94a887a7037c2c783851c923a0c743859b092e34ca196c0ad03ce51ec39082b10c26252c1a142b181be163c71a8eb31c9e3aec24b856d293d) (ReplayFast.packedGroup 6 0x6547e487dd0fc256243db88651e9e53fc21d927b15564202214c1410ada032c0ca87df0cfa41f43e087dd0f964c2c7c289231f6603b4a8194c1094a4204212c44724f50fc695880ef028a56ac26284cd16c90a0e78f81410ada032c0ca87df0cfa41f43f088650fba1edc2968e8d1d120fc47e487af28c61084214842507f255ac7a7884529fe198c10d889b10ae11041f38aab03220a0c7d943f182ee0fc47d98923a56256ac38284c5124519f61f5849729dd0fc60a08f1f019606543f08865155642043ee87b707e20e4450b84a524f652b421d867c942f050478f80cb032a1f844328aab21021f7c75e87dd0f96064430a805507de1084002908b142e2d9a5b0d0850ada05040c790890b0a2d847d984a9162a26c42698f8502ee05d478f80cb137a06443ee87df0c2a0fbc1f587cb1d7a1084845907d28b6285c0028b67883e029a5b0d0850ada3a3c07b8b611f0a05d495895ab028a3c7c38284a5019606441f39081098e2d9631c811496c3063c2c29085167b15b459e4b5d9f6612a44d84b4d980a1f7259ec499160d2be606580c71e3e51347a749239d1e4ac4446c63922cd219e1f583e720fa42041c893428ef3030c22780bc85ab3a3c0a0813f026604e4842905b1f663e1495880ef2b560b8416a89a1096e167a348d61906f1190e74780dd08660fe43b086432b2910562b496d884271084109841520fa109c6b28f1e882b108478e4283894a56aa128c21b04a20a0a1cbc6450ef25ba2191c46b0e8a3222050c4ef0f12028419180a1072e1514192846b19110e5e27787890b090c8e39797e109de1e24050872f02a65f94238846108e615e450886cd0c1e28ac44640a1aeb617dc49185f50cf60e5cb9484ef08d61e242308af908e6028434885f70bea28b48a38efa814317d437b8b8f06aa19fc34286910bea17dc04285ed0d6a1d84050888310ce0c7c0c291471e21028637b8b8f088602841919167024206149498f1081431bdc60d84151b2602840c24af98f1213bc23085f50bee17b42c28ba123610e5e2fa85ed085a11841cb9148924713bc235892311e623ec28d890495cf036c9fa4ac7804e5d8a532c49909c9295e02e819494ab552410b466f8cde584cbd29764948f188c8ac4a3f89de001a51bd1b30fd9289e073849f0215277631f89dd2b6e08d2366c04b24551aee36386bb0d661cfc3bb91b90d9a5cec30882db04a528561ad8c530edd27be58383310eee1bcc56989ef06a62aa453b96970db222249388b2a93df1ddc7bc43318eee0cc49338759163d20161a295c5100a098a4e8c1511cbe3aba4c5c1c30071157e2af941e8a071bdc35343118622140a1d9c33d0765208631a825d04fb1d6c442827c8baf0d2410e86cf2f3e231c3ad8989117e444445389d127a256c409f85bf03f21ec441082fc84cb09941a889970bad0786b3e804f03c1175e57385d70a2a2b822ccc5991161175e1328ae30bae262c45685370dd245fc469885f11aa2214af7894f19ba18445bc8db727ee175466f958f0782444c66548ad915a18644a745d784ca0d443a789ef1a7e33847848ce90a2a3342132ca1504ca175a50cc5a103624b2a2ebcae30bae120c50c83530e7a4d8c493864519de2dfc2c386d3222e31841808b7f15c6120c67786d30b0e445c44a8c608baf28641a9874f19a1099650a898b15c61ba48bf88d5110a09942eb8a2116ed175e50c898b15c6175c374917f11aa22145138a318f0a1b82513ca2116f5175e57186e9131645fc469885f11aa221450c853722260f0451085d526c6249c3088a792b1e175c5be426595c61ba44c5917f11a2234c42f88d5110a285450c83530e6e36dc5bb8483132e2dec29b8265022e249c46d8a7916ca161c369976a94332864571898b2eb63074374917f11aa22145ab8a218ca645ea50cc98b15c60ce474a86e904622ef250ac98b15c62edc3748a15180e0d4c4cb874f191a324464a84830a6e5d74469885f04ca045c1a98c8d0e6e249c6498b6911b6161c36982992d22315250ac6d90dd22854648975f178e324c64a8b69167a45fa50ac6e90a6e566c46a88852eb62da464a86352d11262e1b18a88825b04b407c898a941b194c505c25d141318d474e4a01a1f61e5c729876e93d30d7467246ad8d5a41ca4eec63f0e8d1c0e38194e093af2e4c0038b9684fb26240d8827c93a30d24942825d2355273e10b883d023926c609b80e72a4926a6ad58182912b1be436e87ed11b514ee1bb8f10889b14ec44a853b089a14f457a4995868e406a4c5d2b1280644fa4b3c0cb20d1223635a86f72d5e259c0a4872f111a110c441497f8272546a4b3d17307e655648dd96ae814709b457c80a292331b44551490b8dee28c43574901969a2f8247ac35d06723a52476c25721d522ee5c28bc317cd22562268af6912714fc57f40118022328a441c011272d1016008840490cf00445f6485180222e1a387c0110e1d20ae00888ec9053004481e481d80222742383c0110e0d08ce00882328c0700443014639802218e23f8c011284d0a8e00882a283bf00440ef47ed802253ea3f2c0111f9506e600881b88f4f004489b479b802241023bac0111da91d860088a188eab00446ee472d8022242a38dc011269115d600885748e13004456346a780221a9a364c0112e991b1600892fa813f004404f46c38022)))) (q (q (ReplayFast.packedGroup 6 0x15b424c915a85070f240598f85051e2be41da856d093253dc3488fb281670a3c00480b308523f22059c28f15f20ed426e82d500120564141856d122624243f08f7910ca341483e811d139e02cc21b86b92aba1cc44b885ad1b2510a60ba828287930ed40c78efa876b0a3c1e483b5018e3d3c0488778876b10a41e483b51f9206047c2856d1c8910a61e4818109323e121e4c3b5051e063c004828303090ed60048177167a3e12147d0890ad60b5414784a5094e42041da81950fbe1f042548fb32b563e1426e8b6126163f221dac0c713063d3a147c4dd211215ac004828f16290a7e3e987cb10d61f7452b84e8851f42240048b6122ae54147e4422fa7221822109c2c903cb04cc9884193833a07920bec00920d650dc3348642802f05b47d980ed01ce005c7e4416d828e003600493c880170f54b37400980123ecc005816d210a04f47c280ef0286416c0a08fed001a04bc08a817d0dc20a7caa09067065e25820b6c00b00123ecc747857f1fda04fc09c905b1f0a03bc0b6800b0afe3fb409f905b00123ecc09c8f8501de44848b382a906f100360c9800d1fd9064e16a800a82db1304095c4b7055d0036005816f1f0a04f4095400b80123ecc0059085001a3f24a6f908902da3fb42b284931e9e5b643ee87f30f6e21343f180c701ee052c972939f094a420421f83c929fe07ac2a183e91e3e41f427d908b02f210cc64485a50ea50036005908500123ecc0a5856502da3fb42b89089045e17f47a78dcd03da035c27e81591d1e064c5e28457089623fc4818ae52102084c84583e9001a546a117c00b210a15c484484fd02b205b47f680091f661594747843b03263d3c04796d9087e1f7484087d5273e03940b041938296035c99280bd004257d48ac9151030a12dc446416d801604ae2bf9084801700247d9800b1f0a56ac0048fb300163e1426e816c821f10047be400b89ba00247d985650932043c0a4800b1fda161457c886722b652f407481928017043c24c84dd00123ecc02585650af24224871908b07de04ac25294b314ca3f24434886301ee58643fd87c124d225a483982bf207e07d4085800b2756130a095d08b07de03840048fb30aca0adc7e494b3094e42041f98149281e04ac01482e11139043e24c905b045e4c2c7e483b5021e0a3c0b99066876b126426e80091f6615947f6858515f2219c0ca97b30fc108be26e85650f821f7c1178fed0b0a2be40ca422fa0b608bc78f84990aca1f24435883f21161f143f780091f66051c06c83b508022e847be81ed041e40fc8138045052252a4a51859720fa10ccaca43b5a0b608bc78f80091f6612642b287c910d621cc3df87d500ba299425282b71f9203a42b28579211213f429484211aca448c7a7422f893215943e4886b107e1f043ef88730f8a1fbc3d9822f00ba032c0628a651fda3d3c2528579130642242539080845f422c20080a500123ecc2b281951fda051c2bc80e117420ed47be9089041e3f2481f84fd204e14a4a43852b052252a4213822f09b50ed6200814701c22e847be820f207e409c14892ff02e6107a0c9c4a51f45003606580c71e3e35947a74009801a0022039c08303da0f641c69124802f05bc7c2400d8aca15e42bf9089210a04dc254801720fa125c1f591951f92519c00685cb084e05c478f40178af242242bf90850952005c4d88f84802f005c1c8857f210a15e484480e10aca05348cc807302de3644a938fc9076a46541f7942d0bd6422a039c579211215fc84284a9026e3d3c0b795351f91005e2bc90890afe42142b2908107ce005c7c2816f0af242242bf9085022e134c2548fc909fa072c2878b1280133fb400485710326421483e8073084a11048408f85095626c20c9c0091fda04cc2b28571210a125c0c98f4f018e06543f088651ab1064e0048571210a3fb4ac4844f1f9210a49928f1e80133fb484485850012064c261c4931e9d026604c935483770e44a9341938266031c20a87dd0fbe1edc75e81931e3e0224a9b94ff29d2108421f907d2a1e42020c9c133082a1f743e580c702ea3e14ad788a9157e12b4ab99080818303447a740099f9203b47f68571211213f40048f1f137a022c42c40099f9215c484484fd1fda0304004941f08d6115c5928007089900267f68fc90ae2422427e80c101ba0ffc09985650012118405a8025010e53e467e9080801313f470a843b001206ec472908108963d3a004c0ed0266031c7a7859d210212b467e8009032503062b89089026615942528609238e1f643e98f4f010e20d42a1843b01810ed62529085092e41f40b68fb3076a42242c284d302de55cc7e48f1f07e313f404597c0876b01cc842416d9d1e03bc0a291670dba05b495882770c5505b68b386e10dba0514077804b0b0a05bc94e817d22a209dc8338a3512c1027e1dd81c303a901ce2a58545094a159474785791fda0ed402e83ef07ce219c84590811f660e4426484c31362540c2e193991f0a3f2404f80f100e605b21dac5791fda0ed478f932507e23d3c7c280c729790ed62bc8fed02821594065842912ce06547e487df2b123af47a7953708420ed466643f18aca3a3c0ba93251f923d3c063950307e23eca220c3f90ada110478f843302ea3f24212908107ce12ac6cb8ae30a4e146c94495fd2d2614449388d4e888315b40a080cb0852) (ReplayFast.packedGroup 6 0x499c4a08a388cfb24acbad891c8cd724ac48e866980d201bcbad847c816704d405946638cc601a403682690c65198e034806d04d225240048643849e25da0e9c97b149e074c4dc4633924a0022313c96d0a46258a264c04d009613222fecc13146517962938ae28baf23cc29388fa8b972284b8e45ad80d601a4036806f123d13363bf84cc8b4b19b4959459d83662b5a2a9d24b114236da2a8c91d0a3a23ea2a1c98f149d14a6027804b2b0d136e0fd88ee89a314744fd44cda1ee286a264c3030aa1130e32a86788983134422144bb8de61ddc96844a78de61ddc97444a189121d0437b81b488b70624b86818c84a713bc96e919f0412094cb8a814b08321c646e686270371094e96e8403233e0824380866d0ff2272c25080850e3e1c9422d8dcd2a02094c66944a1896e412a220d2dd233e0824366812108c510de1308bfb0011099e13390830ad23f9a1acc3591dd910a62ea8ac6882b1b74531859e837f008c531869f037d0f862049106879318cc47c43c5809e16441f043b58dae58d21d9c5490a1e143430f86b927c50df634788d286cb020416a43318dd230d2193c99b067a2612190c5a90b3d0c5616d872a81eb1b749318cc9069a0c043a1889506060d349718743103a03d496586f906021b7413f92631a2a186411187ed0dc60bc41ca8be91cbd0bce12e815e85ab061c0c582c581b2066a141c6d92d4e1dd4b688553064e1aea128c21b104106e652384c1254d0676856874682570674095975b165d04ae0ce812b13de2cca095c65302562b4c53b8b4f141106765838b3102562b4c549821f033a06e45968251067a0a0c3be8b2f0c62095c1d983650a4e231c3ad8a770bae08e2141c12b15a62a4c0ce81b9165a09441418aa9051e05b4597428f8dba1bcc39f880d2ace0dbc18182771da64b342fa85e50b7a0bc44e884f885072cc4583826f25ae20b4419967911962c549b48b2f0efa2952128ca9302560d6c56941b9952604ac569835b166204ac56981b9105e231c8768a7683732a4c0ce81b915521b745838b3102562b4c53b866b0de618fcb7c825104e22cbc1258abc83732c1c598812b15a609bcb7c8a76833b04ac438418188120bca0bec24f04362772095cb0702fa0cc4095417d92122ccc0c08b2f02fa34fc58f8b0706a21b64b7687588303250c095c12b16622c1c3678337069a29dc0c08b3302fa2cbc98288c7118a22fc3ad881121ce29dc554819d00722cacae28a92833b2aa40d894d7262a183c55e81b32d822a4a0c0c34d15522cc44848217023a05ac50f8413283e09543b5835706da1af45498abd2ea62cba095c909025505f633887570f162a4c0b6c25702bf0984004412b94a2085a08bc0f72539040e2d58971105103ae07781292b2604aa060cba7001102e61c08008816707cc1648da081630aaca6b4017868a0d1c53f400d808a4982004c0b11fda003484280c1211203ac0048fc902e202ca004c0b11fda05b47d9800d210a04dc00b80b91f0a126408587bf0faa03ac2559081094a03048448009088e156c27d81611132021cb6d8f4e81d702e47c280b11fda0034842816d13623eca060c0b91f0a003484280b11fda05b45ae40b9801202c47f6814d279102ce0588fed01c205b47d98009094a12ac84083f3088e109422894a6801b02c47f68155001902c6059908507fe03042b49089001232847a781031f0a02e478f808901623f24a6f8fb301960b547468e89022e02a499387490f6210ec3e187cf01d64d4c4ba949111521284291826d0de2129435484f90ab620cc509816b06365d6c56d411781723c7c059908500121084213811d20fa49c4b45410381623f240599085031e0024747817701e23bec4d08329097612cc39287e4818302c47e480b3210a0ffc05c8f1f01960b540048e8f032a03047c2815102ee0de40818fb3022e4d2c30a411781623f240bb800908423de408e410382a252bca6892770371030605c80b11f9202cc84283ff031e040c0c680c11f66009ca6840c1866e02e478f80cb2e8e0b540ca87df0f821f743e580b11f9202cc84280091d1a3a2408b80e729ee2d3408c945b12ea12840ab86f104da416c16286a906fa0c84419831515a502e606880c1017210ec0588fc902f2419c0599085001205ac1ff8f5f2412258205cc0b11f9205d47c28f4f018e0b540af9089082a15a43ee87b7017200148ad817d157d057e0588fc902f205d4059908529be3ecc060816b02fa3e1455f9341057e0dbc1bc40c181623f240bc80091ef2085a058c0c102be0564059908505aa063c0048e8f01623c7c0c2818903ca3ecc076818120fa009c46b4181811653a421387ad0f5e1f5428a81608163057c0599085016249c4933968b157e06047bc40b181a23d3c04780010182057c0ac80b3210a0b540048217023a273c27d93b70162124424795f5138e00b47d9819d01da5cac472889908761f6c3eb94f90fbe42040ca83c50a46245c007415f82be030606580c701823c7a0afc159016642140af8151016642140048b070ad242241ff84f90966009c7bc89ce83cb0544ad592b101de459c8a884b70c71057e7c280e922b6025c3df87b70f961f540599085001215a48448ca11e9e023c05c89bf02be058421d835b061e13ec839836f0ab60afc25e81e51f6502ce1478af901663e141418fc901d2)) (q (ReplayFast.packedGroup 6 0xcf44519688867b0cf450046018d3a1a5c19d93da88830f5c2a586010882134a300c54b04a5047e0998e73023d094e1eb82528bfb052c29445d7836226222dec02702961e9a158c26f06720ac2179c67105e516ee2ed968485071ddc933828315c2105628b8b048033006420a41bf803206fa07ac01901e916b600c890a8b2300642c84051803201422d2c01921b9095600c82548b070064b7f457d80321a7a057c019015d11a600c846885430064150403b803200ea2adc0190cf5154600c90e288c70064231454f8032305a0bfc01902fd150e00c89548a5300644fb44db803225e201ec0190079134600c8d92899300646df447f803235d223cc0191a0d11be00c8cea86e3006467143278032320a171c01918dd0b0e00c8c448577006461442ad80322f2a134c0192af1091e00c8a5c844b0064528421f803229320e9c0191491060600c8a44820300644f54085803228aa037c0190e6501b600c8a2480d7006436040698032233a027c019143d013600c9146805b0064016404b8032021200fc77d069a006413c86dd0e7e012c00f93e90dfa16f4b0e88970e4d012e333864708d61a5422c840108de006413c86dd0e7e1bccab386af171e16f451e855a803f006423586f32ace1abc51e956708b2156a00eca410585006e31797788033006c47e8019003a04049fd913a8033007400f80190afa15dc366401f803623f200cc01d2e96193432280190af2136a00dc01f0036462c4688797003a012c2bb85790876129408087570ac6013448e96750031013647d86cf250a237a025c01d0202012c348891d2276507c2eb404b8036007408088fb087601a4037804b08f2507c3c2913a80971e1c235891d0a4e23ca024d0d91f86435a00dc8f7003a115c230804b020201ac00d804909a204544a9801d0b061a42024c0492275012e024801d0aee15e4025845719120066080806b0036006437081151a260612025c4a50092007c3ab856280930074080964911ed0076035801d055a006c08a810100d20064024835103163b5c05a40498096012400f875706e5012e080801d251e23bc027801d02020124026804b126e007c156804b127e24a428a83391d2a19a449e90ff1271012e00f8757242e0cecb7e88330c9e196446c91e70a5a012c79889471221013e00e8101251e012400f89a32eb626d4506892c809b007c1ab836106ba4a3c4d1404b80d201bca0f95d708ed01260958101003a01ac9e4804905c6007c32c875700d6013400d804b055a04540c38185066e24d4a0f855f107a14b422c86c70d722634178835705ee0aec6dc40498092244200ec91d00da007c027801d0da20d1c47586eb06c2567448a898f12221964b5888de803b0074473406d803a239c1a3801f0df2012403689110dce007c026804b11de09fc17888e305ee22dc46f406d809200741878327003e239c368826f12221b9cacc404980d2013c026806f2b2e263c336847c803b13240c0801d2906007a00ec01d030201a403681d300921a0c13440498c3e187400f8757009e0134024821f110619943408371218a413c86786ad0b7625ca10fc01f0eae1e2c31941d3803a060400f81d313a6268c4ad91a711a211fc49841d3844a1bac13881d30c4e25ea0e9c21f263a0cf40e94225937226b44ab8519119a26ac318863d136a1af44d341d3a906013c02689d312f626e413886eb234e4c7446a88d322d6205c11292b303a50896330824707020b3a00ec18100320074112447f803e43ecbd08528830304041a6801f0eae09e426495f08203060408088ee8303150c0c0806900de253cbad864d08fd150e0c0854302d628a22a1c101030214a64e189d285772494321894882030aec00f835d03020564034804f009a01bc2d6883311b2040423e91a10b4a292c506894482035d6c08042bb83020404156c6e12c764d8c3448cb88203007c0ac82ad06ba013c02688df0202193c32c92b312210ab61ae804f129a4a54506883314b223648d0854283030ab40c087850575136e034806f1e76193423c44d180d201bcb1d867d26c50aee15d806900de16140b9875313ce482433e42bb8afa1a420c0c2ad009e012c0c082bb2b0e288a15dc2bb0a3a14a450142bb8576013c025958702b2007c50e816b12a2154215dc45709a20aec26d85271406440c50344db8a522b8a268ca2313e6440c2fe418182b2007c26d816b09a2118422b854f146629640c089f289a3136c0b584a502b2007c3ab844d123a180426889fe8c03007c8c588d511a22214437860128362412300c601081a101c4f2846b145e5a244b544db8cc62474252801f12a2056426d466388ae175c48e45ada5d64a544944551938a07ec51142ad8af215dc035806900da01bc2d682ad120a1544035806900360d4437096a310b516b62968159003e05ac477835d03f624742d6883311b25df449945ada52a237a00fc01f0b591336b7388a2803f007c266877d00d201bc23e804f009226ec3bb8a28899b133400fc66b0b5a007c33146338c662452193c3270d520ce44e946bba0920b2484a46a9868e0c9a00fcdf508d6007c48e854f920a0aee28f851d13b1007ebad806900de007c9338478803f153ca7882bb24b6007a264c6f909911a46034806f2eb65d2cad2867d9e7611e2335c5ad00d2013c024806f125619ac4dd867d08fe) (q (ReplayFast.packedGroup 6 0x4c9492f8182810f0afc2c6858901ee39840ec87fd10aa162c04384a5097a12fc75a8eab079e10ec21f8205817e373a043c2bf0b1a162407b8e6103b21fd402280571bda00cc2c582b71c4203a43c78087011e4e846e740f785ba0b9c7488ea302960dec07b405f893e017a0edc37b1ced0716102806c827712fc7558047001e01841f4951e825f033c07bce77040a14a2069cd9903e608040fc8e611d72393417282e9064102c69a28e2080c3162c2c484a5097e3aac1f483cc80bf052c2c5858707560eb41f183ed08423ae42bf80e1099255d202bd16700ae014c74882bf001e16342c4828b00be39845a981d880bf36641748639096e56aa02bc0531d22052c0f681fd0a5239da029c2d905ba4d9c8b3400f8b1a162402f800f1c6604e409f81331bda3a447048053057e0b748b38e61266202c2029c00f1c6604cc70481391bda04fc74881411d6204bc6cc80ea801f003c02981171c1204c40b78dec80a7003c0298e91027604d46f692b11c11014e71080d31bda04c4704813d1d6203a402b805300be16342c580f71b5a0364030888f0fce1e340478dcf03b608d473040618e4a3ae4030805f028716242c385e281ef38840698ded027a3ac43928eb901d2015c029806100be16342c585890b0e022c3c788910bc5034e007805900ae014c6cc858d0b1605ec6d6808b2562382409b80ed1d621e343d694e91d4e15fc45740b18b1a161c069400f80b2017c2c68589057e003c758813d026e050c6f68e091d2205bc07782dd05c2388473081d90fea3af405840d385160aac07b40b19b3205ec6d6808b015253a42108ea713da0aba007c2bf00ae014c02f858d0b1616240698e09026237b40078e6103b21fd40b7823a801f034c70481351d2204c46f6805900ae014c6cc858d0b16161c16f820702de05ec7108dad01da022c3c6800f0f5a1f6ca7480a902c23a9c210851f0a3602c41fd8557161e2c2430d8725038908ee71080ed0f1e022c0bd8dac81ef06f472640d3857e015c029805f0b1a162c2c480d31b9e08ec07280f701de38846f6808f02761e3c74887f505ba0764730423b857e018402f812f1b3216342c58589281e4e7c8a884a5096e3aac31c83cd10a61fec0ec823a81a7018402f812f1b32162c2c480d32a62503c9cf9151094a12dc7558639079a214c3fd82350477398416e8e9122ce04ec6f642358b1a16240ec82bf017600848ac41db85ba4e8c90841b78baa22f20cec48928021cb426b415d8dee59c20adc49926a5041e1ae821d06765b1a082c1a1020a11ac0be81050a3a1454bad8d8c820b041c0ce810502fa068477285151979041e0d095a502fa1474c028436820b06840be8105020e2d8c0ad8c4321ee0bca0adc51502f9041e0d0817d0a3a041c5d595a50a2a2e7a083c33904de06840be81050b2e312c0db8107133104162cb8c4b084231445d4881914be296c13783390c7608740828235020f200c43c881102ba43d2082c0752f6a087419c826f090a161c39c825904b608ec443826307460e84409880f020a1d6c88887ab020e0da490b83190bbe1aa40ad87b10fee076c3c8423b84b6096403a863b06f60becad88105105e0e8caa6419d8f1610da0bec59709f608a40be8ca9185e1b5431b834104de2f5c1ad819c82fb30bc27d86271a922e341a581b70daa05f45eb4229864635220edc1db0f51068611486ad0daa165c2c387390d820f7424286cd13f227d45c08c970c7606dc137833f043a17640d092352f1a08ec0ff81050d5202a408387b1052e26443fb8813101e056c72d91110f56168cad883a10f221ea4166823f03b5068619f826f036e18ec36a880310f220442d1815d893e0a5a082c21d067e09bc0db863b090a1b543d287930f621f9c2ef81050dae08ec40187ff10f220443479111052a0c64ad8815d058e5ed40ed85a303420e843c641db8b72076a36bc6a90151177e10e833f04de06dc31d86d5132237540ae80a88bb317642ef8cf319ea147472c8cf68d530cfc04586a88d9b165c360851b07b91b0657884fb0a36189c366422984521ab45df9215170108a628d82290d5a13ec2cb83231a9223845eb422984522b8436086cd8a3e3522360c2290b2e13ec191c62707b908a6360851b19ea1ab427d8229064633da114ccf50c8a08a4b4f8b8100ea325a360c51b0a2a33b2356cc1f0a3630ba1d2c21d04de0e945298fef110e22041bd96c28d5308741378991063220bc72d849f21e91a7e1ba8f108c4f189c4a18b0c8cd71ddc32146278c4e2c14af78a790db20bcc3c28b070cd61a7c570466b8aca19aa34ac66b15c11a4651d8bea8c4f19c434887770c4d1a465828691171a09745eb865704361a5466a963b171a195c61795c5100e22ac8bd46958c5e161c39c84092bb25c72348cb050d2a1a4234fc3512dd91a5634a88d506a2194c44286d911da5c74b768ae08d2b14ccbc28a8c8d233c24583467d8a6604aa33dc4892dc60062335c5170a362c1a334c52d08323cc21f0c3e117ad0f261e48be48cc7145c570465984ee1b74ad587ed05c244fa327c7050c71191e1328cf48c8719c43134633828e4f22313c8ed02bd187641088d484a30cdc128454d8a9a1bf43bd8f5d0ed917ce4c786f50bda1b746d5872909724e0c88a830b1b39154e3298552838717cc0e1934c8497092c147433d8c62) (ReplayFast.packedGroup 6 0x45c6f6815100ca033c09780bb1cee3984710805104263a42032c0371096021c75880151c12010c0078065027603dc73b413b802a3824021800f109600dc03281ed010e3ac408b8ded02a214a208bc84b0f920054704800f144d03de0fe81ff01ed034625586988177032c0ba8dac810f017c719884310c6003c24b856d1ab1017e420803700be021c758849b00ae37b2043c15510921fec04b8841109a21d400a8e090b12161c07083ff0afe012c80b81ed094a178c34c8eb91d5616947be8086812f0054704858907d60fb41f28eb11d723aac0aa80e1021e1694043d4f300ff398474884491c99017e42587c9002a382402f93531bd9017e420803700af005470480430b1a162c0bd816f1b5a388404580ed0f19005602b81bb00ae01fc08b8e2101d20054753800f0b124be4252805f109e1a6475584bf1d62126c9be825a80bf01fc00a8ea71086096c02f8eb080ff38cc02b92b100fe3ac4a57818680ff01fc02b92b11bda0054753800f07d6126c06888431096218c3e484e5012e12940ea407f80ae4ac46f680151d4e162403f8eb107d615ac24d80d11d6a2104425884d0f92025cad68e2101ca136488584a50b363aaa03fc0571b3204ec8ac401580ae0054758807f1c66045c8ac92b1005254740c5407f802a3ac402b818f295e456495880292a3a060a00ac3f9002a39dc0e68e3300fe02ec0a48086815b162c2c483e7015902ee02b92b10096461406e8182816f0e442e193992a2a171c0d484430b69021e1c38e9080ff07b403f807b039a38cc1fc80151cee015c2c6858b230a04949588e21004203946f6808700663a442a78a111d7239841f78045017602dc6e7808f0f1907361fc80151cee015c007858d0b16051c5d0811701c207b4710929d256200840728ded0066021c748854f14223ae473083ef008a02ec6e780c9011e222a043cded004216242c380871d72083c0878e4d1cc20a443f482410176373a043cded1c42034c44880618f824c2a00ac05707f2005474880871c66051c5d081d303da082c75c8e4d00c23ac406988910fd606f40ddd2b11bd901860a380571b320184094813b8cee3afa043c0151d22015c09d91391bda06ec75885fd20b207b41058e21010e39320ddc057027644e46f6800f0ada12640dd8421086636b406582b2837700547488057027644e46f6856d0932038c75f86931c0610ec0ec887501a63ae40e681ba83b3015c89c8ded0f8e4c2c0eac4d91c4107366f68e910b1a161c0e693351c9906ee007858b0b1213ac4308865109a1f841e596d91d5606ec6e7413b802a3a440308eb10ada04ea030c14b0bfa074c0f6820b1d72018472640158422005209dc3f9027612940ea81ef07de076475c41ef801e13a20ecc2f71bda003c6cc806307ce3aac1c885c32732073472681bd0fd61f7cb6c86c31b9d07362d581cc83ab21a443a80d326be3ae209dc4a501c6003c0a2858303a6012c7488eb903da082c72680611d6203561f7859301a502c68288e60810f08f40de4061806a16242c380610276399c4294057810e39840ea814900ae07d40f88eb903a639da02bc0b11d4e075402b820d01aa39dc00ac3f901c6005206ac1d500ae08340588ea705b23a8c1fc8ba106fe38ca02bc2bf0b1a16240438e6103b21fd43f580b11d4e07540a480571d62161c726843101aa0fbc75c81d3042a39dc8a6822b1b5902ae3f58ebd0b0e55cca878dad084202aa06ac2bf0b1a16240438e6103b2161c0ea80d50ffa21dc3fd8ded006602c47538149008a003c3d180c30a9e07762f18eb881ab07540438e61057e16342c4858701de459c9ca828b1c9a07bc99940b183aa021c73080b11bda03bc11d81ef272a3932058c0571d620fac0ea82d91d46021c73082bf001e16342c4849b01a2212442587fb0f9207640ee81f1048a39dc6e780d524da02c20eac0871cc2015c75882bf0b1a162474881f303b21fd442181d51bda0964753825b87d6034212cce91010e39840f982bf0b1a16240ec87f50fd607546f681bd1c9a4b4c02b8eb10ffa21dc0698f811d7106f62c68587052206f20eac0571d623a4415f858d0b12021c73081f303b21ff443b80d31d72366411d8ea722ce040e0ea86f9020508ee15f858d0b12021c73081d90fea210c02b8eb10b16161c0edc3eb092e0eaa069c5890b0e08041f785e2810f0b7474882e500ae3ac415f800f0b12161c0438eb904020fbc2f18877104e0bf414591671bda0a442ff8e4c81a3162c2c3849b0755021e1738ea305ba3a440ed80870242074a043c08705ba3a4417482e5057e003c6cc858d0b0e03442cf86390b52459c7268ded052206f43f5881f05f9034617482e51b321ac406880d31d560fdc4b740d1841210045d08e330196031c6d680d11b9d034e02b8eb107ce011c04382dd1d22003c2c6858701a63a9c82881d51c9a459c01a8ded0f420a448f940d380ae3ac41f38047057e003c2c58587006e528c032882310960eac24d82fd1b2a37b2043c2dd1d2207e472681fd1cee0b942ff814503a5015e02b80870476398416e8e9125a6034c10081f90d623ae4726915f034641442d38be9233908ee04381f303ea03de74887251d71021e07b808700ae08d6a68818681ef021c15f858d0b1203dc73081d90ffa215402b858b094a12f425f8eb51d560f3c21d843f1b9e))))) (q (q (q (ReplayFast.packedGroup 6 0x26c80280a5008e42d404897bb260e3f3c85580a900c23d5405581391f22014c89c40ab832a21143ee82450f6e412498782dd08765f1a054d00501360244bdd8fcf260e42ac02390b5014a42e40a081950fba1edc0548f55011e1254a6c90672092084416e9407232502a622993251351024602390b50136260c02390b5015642e404890050136029400095ab015102ae8029095027e011c85a809b014a537c7e781950fba1edc0308f55261e10eca7c8029273d01861fa94ad005252ea023d4dd013656ac85c83e7200a0504023809b014a3e4405497bb1f9e065403087de81533e4485c80a92d6602ac036d09503f201b2055d0b91f2200cc80281412a3502a68028033212a0e1c8338141240642540f981f9209240c40d1915d12b901b603690308137026c7c884bd2172132c85a83e7200a1294a5e80a58196031c792944d1ea9026e0a280ef098a3b0c09280998c9e459a048c04d2685021e0638f550122030c05e8569089e42f203fd005212a04fc01987a10f821e4c3e5814b1f7a039c4ba8fbd200a425409f82f9023101b684a81f30402412482890be806b04d402181f9006a06c40b7817b1f9e3c94076806501661e848248ebd038a0a72032c0c500bf32847aa4057894a42f40b78fcf02f603b48ab8f791e4a13f4669808b02c21f6421094ca809b0f9c1f590b5072242ba020c041160a149c6b940418a36147c6a04031841601b2012c6210ec100561ff857f202d003e00a8e0900ae37b4073800f1d62013402a87cd002a382402b8ded0f82003c0ad8eb0801f00940078204804b003c6e7805f1d56005470480571bda162c2c4843b089e3ad425683cf10aa1f4c454400f8b16163400a8e0900ae37b40738031008600946d680890f1e1f343dc878d00be3aac0078065115252445fe83c3057e01040e88e61245a393407b81f91cee01447484065802a382402b8ded01ce00c4021802500ca36b202fc0251b5a005470480571bda039c018805f1d4e010c2c6858b072201fca7c84a5010e373c0448cce810f026402f8ea7072200946d694e51d6a01fca7c84a52a1e10840434099804a36b402f8ea700fe366406580cd018a543c7198e771b9e10ac093809b0c49021e02b8ded002a382400788a90c2a1f344de8ebd1c665424aa58e2080ff005470480571bda039c01880430876112c6e78065818a0224067402580be3a9ca8e802500be54ec753405780be3a9c1fc808702a2015c6d6843301ba5354025405780fe017402f8ea7010e00c400a8e0900ca3ae41f48eab0722543ca7284211d6a02643d68ebd00ae1f7c4de8e32813302a4a9b808b1b9e0264710406580ca021a03fc0a5010e00c400a8e090086003c05587e700fe39dc06687a310ea02b40328eb8815b02940a1407f810e054402f8ea707f20054704858900a2038c2948f6b041601fa055c0a5010e00c400a8e090086003c2c48587111e1e4c06580cd1c6639dc26d81dc814b017c753808702a207b42948e7703fa07fc0fb8e911d7239342d588e8810f3ac404380a51b59021e026805f1d4e0054704957302f605d47558e331c420f9c1178086814b017c75380a501563934058820d015902c605280ab1c9a02c402f8ea7002a38246cc858d0b123a4405b80d11d724d1c2d5802b072a0e4415281c9134a3aac2cf810307ce021c2e288531cc21fecbde40d1809a00c400780d501a615b444780571c6502de018805f1d4e005470480430b1a162c01480e501e24d1c7108eb901161e5406940b180be3a9c0f680ad1d2208040f980b11d7102b60a7939501e254440c440ab80be3a9c1fc80ab03ee07e473b8e9101c6160a055c0ab0ada38cc0b780d11c4102ae026800f01563ae41f780d51d225484018805f1d4e0fe400a8e090086003c8e18b170186160c73b40ab8062017c75380151c12010c2c6858b0b1202ac74880ad1c6603840a6816f07fa388473080ed0116593422440ad809a00c402f8ea7002a3824021800f1b32032c056811f1d560afc16480b71cc102ae026803100be3a9c1fc80151c12010c007814f0b4a13440e98e33018639dc05681951d5602ac3ef40d1809a00c400a8e09008616342c580ed0116590a026c4a500be3a9c00a8e09095212ac75a84251d5500c602f8ea7006637b40188dad01a203742198589121a0fe44f883bf009a2b02068c0dd07f205444f8804a819f16342c5925c810f162c2c484ab0799017e0438eb10b0e162c02f81da812f53049c880d0810f017c2c58587010e37b499f83ff019e38cc0aa80e1009607b40438ded07da0f9404b8eb91d561fd42d294f30fd63a440de8e4c819f045c74887231d7d021e01b80651d720fb40438e33025e3a4400a8e090086003c2c4858700a239dc0ff80cf288d04be0438e33022f162c2c3805f00ca3ae41f683a908420e1c73b83af1d7d02ee37b84f8810f161c2c5805f00ca3ae41f683a902f6109c6d640658e3e3afa02fc8491082212c3fd87b70f92017c1f1806307d60fb41f28eb11d723aac0328e77010e37b405d80d701ba373c6d68bfd29fe090421d8e612b1600ac60840878f96021a05dc0151c1216342c4815109a23df474897bd1cc1021e00a8e09292225d417c87251d21019602f83ed1d720fac758884b0f920054704800f03a605445138dec80bf017c71988410f96005470480871d62) (ReplayFast.packedGroup 6 0x58427e90bd0062000c0bd8f25084e0384006814d00023ef4021813729820fac24b90b507e6111c025806500e500d6213800d00023ef4a74953700b203347aa811920ce00d485c94c1130642d201ac00300023ef41ff8051038a1aea009c00d0006004c018c0152171004e3e687d700263d540008fbd01da000c0bd8f250116058427e8ca12179004e0018013018a026a009c08f00023ef409b87d10f9a03b400180e1029a010c009906703a642fca5b90310416012c1fc83f3215e42d401b838f012e30fc3c785b703264122009c0011f7a04dc3de800301c20534abf9049021e42fc1f781ff09aa026a006c00302de004c857800d21720fac0008fbd1f9e00d485e804700624652023c00d217200d4022c567217900d60008fbd1f9e03b40068013215e1294001817b1e4a022c85c80011f7a01543e68ebd00ca53a2018c00d2172004cb56402989465042006c4f1000605bc7e78013215e00dc25280011f7a010c761817b1e4a109c01490bd0aea00340329095006a542409a90310f621e9401881fd001100a604580ed09fa5332009c003002615fc761800300260fec0b7814d00023ef445780bb1ef2015c0bd84b3008a00a41c995fb0a221b7441487e509b6107c5ca404587f658245e486db1e9209a4a9940138006026c0008013217a42e425280031f7a05bc1f88fce8027000c2bc80131e4a42e42528003025600840008fbd026e03b402a87cd1d7a32847aa908f2e5500860b78fce802705ec001400d87d60f9485c84b92169001621290ae8007000c0008fbd200a04cc00290b9001a3f3c00985650122540c0ca84a509561f8485a8865084a34148574013a00a00140068fcf00023ef485c81330ada2c1c24b90af00260a7c3044013a17200047de84a5095602dc85a400d800a42e4802800d0ada04aa006d0050122159400290b9000600047de81332b123d540ca87df0fc23af443281751e4a54dc2108427215e543c55590b4800b000c2b88f7902a2000c76183ff09f202ec259800d000a57ec07889ce800b0544002400d8cba0aba002c6dd007a3bea001d005217a15a409590050122000c0a880011f7a42f409981950fba1f7c3e58ebd001a129425690b5002652d408c8fcf000a05d479294e90041004e001800d094a42f40008fbd095a42d40239005026602440ca87e300860114a8d80011f7a010c7618013217e08040389095206219749ca404782a200dc010404582a2004c85f83ed004325f48574013857e00047de8725225e1aea006c0011f7a40140998091032a1f7c75e87dd0f96000c7619503023e516c7e782bf01ca00140ba8f2529d2185485784212d16155c84a8bdb0592412488f8efa800716140008b352172401485e80011f7a04cc14f80550c1200147e781751e4a26f406587df0c2a064475e8421084e0fbc02680a7215e42fca6d8921083d000604f8003254e004c006800109ea2c1a000c013000600048028ec300420b7439280850e3a0c0c82490bf0186014c8b3804503ea42d47c883e9006625fa010c6f9002600340018001200a42541c3906700421b748b38b071f2202448ad80e929a23f3a010c14b0079004e0009005008e15a485e400d8002401402390bd0ad2000c05990b9029631fc05990b9015202cc85c8001200a024400680131da6459c7c88139032a1f7c3e08021273d02ae24f90ae804300048028f9102723b4c37c83f500063b0c01480e501f203eca9c8109036a02b405540138296000c00090051d8644e482c81292f8e004c7c88fcf0052008407c80fb0bce19b437a8b6f287606d49d480190157457c113400da16a00048028091016642e405490bf07d2003409c80ab1f223b4c8b340a9829600040589004801b02cc85c8003000240140ca87e1001a44e482c80a8801b052c0009005016242fc76991671f2200cc83b800d212a0b7482440b389ba000c05980bd89323e4205bd27b1ee23c34995943116dd02ce89c92cd22cd000e0009005008e42f42b4800281631c940e99240810f032c0438f24815b1c7438d81b8800704ac00080470b0a129425f84ed216a00048028ec303ca3e4409c814b012215940018195031a1f7406e884d009607ac4f890ae8157052c00090051d8604fc09c909501d63e42048c0cb018e02447928e511ea9000e001809f8002027c02385848007000c055843b008e42f425f90b5087e3d54992925f031502ae04f8001008e16140018001046902a60008186813f00048028047217a02662b4812a8123032c0638f25264a3d52001cec32b5610ec02390bd017e3d5421f90b5098e0182000c6330132129446490b9028e011c0488fcf02de49dc7c88171006604f424c8f2500022b8421390af07f24f92000c56508420b0c22b846703da552c0008f552a6e03143d88003035642bc1f783e7009a0eec85f90b50bd60f6a048c047013205648ab90bd09fa232485c80911f22027c58288c921723b0c24b90af07f24a24030409f808e42f446490b9013202447c8815922ae13f40a38ec30586119c8b38b05092e018495890af072a0bfc04f409b82f63c92048c15922ae024204cc8c92172011c85e82b71f9e503cad580fb1f221434048c4991c950186ad580992561011e02385790c65011e802804700c215b485c4061989e537c0c3405387ea1c94388885105ba1c6c1cc9538808f)) (q (ReplayFast.packedGroup 6 0x1045208045003a142c7b5820b14c10106239806f0ae20144039403b805211ac570851f160a1184050847107be11cc2ea8df50f121cbc39880850afa018ca018b1116062bcc5858407078e4c7c7ce8fc121aa039c1f784e6805300a42bf802900ca00ea00ec7892e22007201dc03b00521e2477d84f50f121ad4235847300da28b201dc02909ea13dc038975b0f121ad42358061191237d4020857f18c6079403c80db02ea586c57382470542107401d4079991208944b083752d16116c46d94951ea64284791849d084e56045788aef156a00dc536406180ca00a201dc5111cde1ac435c803b0309010687295852c9100a60208029060a0c1c1564049a14a12647c540298f1211ac397807f08c2417c788846b08c20124bad80a1005226042b1402986ae1e24397807f014201242f6846b08c21a1433f847300821be439586cb2aba0ee429692cd00e25d6c35a8df50116018417881cf06ea0cb403c85e50dd2089419b909900f21984014408b84663bd4516408989323e6a03fc78900fd01263c480410b0a11cc23880850091021e293851d06922de2031c14f0b0658b4031407996362bfc19685c1167d0106238847300f215f43c480410b0a01c423584612eb60284043808915c62b7c5748af1153e2bbc32f86d30c6e0dac3748dde81135d6c2938b39073e2c6c5a38ac5155e161c30795e909061ba439b81cf1029021ebad846b008d01e63c4872f08c211ac82f80410b0a5d6c023853a808311c43c48041009301e439740418af2559c23984710f1205fc230975b08d602842a88153142201ac307971107be142c0208ae3089a500c024407f8e5e17d403cc5f70ab501c623984610f1217bc03c872f010e11ac50284710afa028403f852715c6120c36787350c3e1cc43b380712a1e263c23f975b0ac614440448a9f15d642640518ab4811305aca4a40878072083450287890d6a53f40718471039618942be81a480ff1184050847f0f1201e43b3846b140a543c4c7975b073d01e62b8807188d6281401c85ef0f1201c41d880790afe01a44c589f100ca116a020c51b0a4e01046a78d7b17c6342c5078c7a80f31614397820d0ab501c61fc83b680cb13dc3c4846b08e60ab42b884c900ca01c4039c4f709921e24bf2971109ea142c3638a41041a28440d782ba80e311acbad8c8880db1c442be871d0ea90196bad8051008a2904644850d02ee47240b5835480c75c44288405f8cb204b202eca8114ea14f4539405b84c2030202cc3550686000202bc5d32b7a173a02ac0e1119205fa029caaf153e149c551404da09a41bc1208f56808f32242a4811c808b1acc52140438e82067201bc6eb2d9500d63a0867a806719a42e64031805606fa012c6190049008612993fe80274b748cf820907ae094c26982e70cda11548b2870122e601e4a55400d8e86077a002c28d1db5000e2998bd8800300047de80031f2204c4073800d217200140099005010e029459a829f28b5004e006800100262cd402f800d217200047de8013095642d459a84a5000a017402d80031f2204c406490670af210942238c73116642bc42386710b6e289ca1090be800b001400690b9008a001400690b90d3600142b28021006200cc85a83f3001a42e40008fbd00063e44073813100863b0c0708c7308ee108400984a509c249ec1ec88b308a242bc1c6866500e644941d3804b1096054c3e49095021a08041458227080a42fa019c00d217200047de84ab0027004c018c00d2172000c05e402180423d5400690b900023ef40018f91087600c401990b50956196a019c005001a42e422380448063001400690b900063e4400080311f79008600690b9000a328485e80d70ad640140008b351f7a000c7c880e7026200cc02180550f9a1f443e0803523860084b59810a80430fe40104035801a42e40008fbd00063e44073813109c6042a018c4e109c64ce2010c1ed00da054c0254005801a42e40018f91000a1264009c0011f7a000c99c8f90800b003485c80011f7a000c7c880e70262010c2528b35095642d4009810b0f8a0084a518004804300047de80031f22039c098801302161f24435800d2172018c2754013801a42e40008fbd095642d42528003016e5aca006c00d00264014048856500023ef40018f9101ce04c40ca87dd0f9622a42b884a5217a12b4ac190b5215e543c22b927a802715fc006c00d000623240c3400d802605c47928f79001a12940008fbd00063e4407381310042108408d87cd1d7a54dc7aa95892e0e085a010c27b29cd004e00684a500063e440008fbd200a4ce400980211e4a10cc0554021884200047de80031f22039c098811b0f961f743e68ebd2a6e00c2009c00d094a00047de80031f22039c098811b0f961f743e887bd0f9a3af48028f7907fe008479280cb002600c67aa9589137a42f2010c27b1ebd004e04494ff17fa029c21d824f2d1e038c833400d801a004c0708d8680270ffc27c8329002642fc9af8efa8027425480280a500063e440008fbd00860804009807f215e0fa401b4013a12a000c7c880011f7a010c1f6820100fd003685e801501324012001c003004200047de80ed0026003401890ae801b003400180011f7a00d485c805529822cd401bc425216900d62bf88d68063000c0bd8f250116004c0008fbd01da003401a87ad0faa) (q (ReplayFast.packedGroup 6 0x98406888f106c6097431a865301b600fc2ea8675242a24bc45286970dd221e450c8c34807f1c0c01f40db839e450414c92cb2a8e0cc201fc36315ae35743a1917d11aa1d6cae28c4d0dba236caf6814b007d034606b80db167219c43ab826106c6034412e834920ba0dd406882251642037e28e8b0881b7035c0688bf30eca2a1c1128bdf0a3a2f4206bc6531416035c56a88ad0c4e146c59040d781a21b64b768ae881a70d7406940d181ae034459c40d7866e0974329913d0d9e2c2206ac0a92831034e1a88a8681a30d4453c8a0d15a901d60488075019e01d431a88f917e9033e067809b843a0974a638657013620ba067cbd70a2a2f92048d2710121033632895570b950246130800904ba0242063c2f906b101d606280752eb61ddc06340c98eee0bca063ca87049e057a03ac777068a01d2062c77705160c3c06285f91d9503163bb975b24e22cdcbad8777002a09748e9800881871924061950f17d1030e2f485d129ae45e2060c3672b4643f443e40bb8c4e32a205bc265192d02461278bf08113098402bccb30011005600a854d00ae001c3c286e1002a5cdc36c95a50de65d6c7848bf906ae02247bc8337016d015e3c2974b0c22005436c86f317f25d6c2a681e32b4a5cdc370873d0976129c200869124ca024416b80570732174a044cc1d192a33bc4448b7e80eb0d44000403d81121c348684015ab4a28c401e975f0176005406180752eb63c241328a7919de030464940c3ab4a5d6c784826516ae307460380c1864a02f62ea855280eb3c24baf95a5007a28c405d801504ca0c942ea8a6d00ea2b2205dca31007a13ecbaf87850e8a004428d8627045202ec05e86e9090e14f40608643194903060608c2b1a7a2e24347882d2f6d03061ae846d2efa29e41be8b58817f2c34566846d14e102ee01e84fb0a36189c05d40bd91ba327a05bc0b7155902ee566832503ae13bc518975f007a13ec3a282290f0a15442a58a71020e2bca01ed5a5007a5d7c3c286e1132e3c2419b8b05154e29d45688ae5074a2c8201fd2a70df21fb201ed75b007a15e43c2925102e622d201ec03d007d02de5868a7d166e0e9456c403fac9202fc0c287850176494435595a5297e38542b8874d08021d2c393403d816e5d7cad28785007a1514132803f2d2615640e0403faebe02dcad280bd115a02fc01e8547018214b40ac857123a21e1400481e904ba0dfc53c977d11aa234444290fb2e364bac01f40c18a5a05642ac818d066e2b64137899e807b22b43c28585007a436c0ab869e807b059401e84930f0a16141ff95cd24a622b41ba89e104c24334788872501822ed427786110c2e5f0ca9c84548183081c4b48463255e5f0a01ec785116a0cdc2c29253115a02f43c286d9007a002412e8a7114d613bc5dc8a72817f1e1405f925102ee22d205fc7850dc2569439e85472e5a58b408a86ab0db2176a05ec8ad0f0a1b8454e87850dc25d6c5da8617229256941328a6908da2ab205dc7512e061d4a05bc7851ef20cdc05d80b70f0a1b84456975f07ba2a0456e83a5156102eebaf8b3a816f569457840b3af6a2f92058c26112020022056d0f70efe2c42055c65301532354053c88522f502969fd854500f6018a051c35d0ca6476474b409f915a189a04dc635066e09f204cc7771879025e5938893168d024637c8314811f0d5c8da408b8ada41b203fc70900f101ee363828101fa11ba03cd2af01424fcc88193fb2e5a4612031c7050d4d0136031804c808f278402340738dba0a6c2cf407181e20aba037c7090cb101b620e802c80d3020c03d8e8100961344662406582de2724106913e80c7090c79f823f1e95018618581131365015610382030569014e7cc82932065011eaee8adc808b134c45d8f5321465ce4853404182a637ea01dc0e70f0100c60a7962c80535f2c5a2401d8aba2d1a00ac1a119e10046014878908d62b84008860f0bda005428f8b0500621cbc27b84f5003a11cc7b540318022183c103898f01420fcc2398461010a414a012d75b005200946a480a11a4614f4bad80a10052348c0128d490dd2004430781cf0f322f52012d75b08d60092008c0292eb611ac008803108c25d6c014801119f65d6c05080290022348c2a0846b15c2101c39b8d410dda16245ea8b8b2b36190487088d480633524012c0472acd0056014975b161d0046014846b15c2147c5828015008211c423987890d6a004402a87310b0a13442828507110600940c240118142011400a9403005211ac570851f160a37d4230803b08e211cc2be804107be1e2435a803100a61a1433f84d10e1e16942c2801104660612008c16502d65d640084053ae22018c288816b06e6316486490c31f7e037c7cb403188e211cc2be802908d62b8428f8b051bea5d6c82f806b0b0600c42888051a97e0612018c16b06ea31644ca8355215100562388473005211ac570851f160a11843c480a100a2417c520872f09ee15c4034801500ca0aec28680312c5a318a028c47100a20114014846b15c2147c5828df50f1214ea028c55b0bee261a022c03b005211ac570851f160a5d6c3c480450bee17bc03492cd00a62a345389215161101162388473010a1e2435a846b01423b4c397801d002a019434586830466116a01dc5d5005211ac570851f160a1e242398471007613dc2b8806f0576) (ReplayFast.packedGroup 6 0x2a425280d30a2e0994b1d96ed2eb60cdc06d86530cc22eb206dc35d0dd214dc3ae88d121f621bc24386050e6e234c06d88b101ca0c5c07384ff0d49039e0f48c4716bd0396306831081b71a74300876f1691034e36c84a50036036c3c191ef01a5036e06384a5003630ecb1d80d384ca032e2908b04818f1ba429b835d0eba235444284a500362c142908265144258ec5ad40b781521ba429b87370036031c05b833904de0d74305875d11a243ecbdb8a791b3e121c58240b78152031c05b801b082902de05484a504ca02dc0638ee52eb632940f496f311aa2214b448a86818f129447a852104ca145405bc64d00361d14772975b12962db4658803f803a00fa054c015025500a637a80c28037006ca02801500525d6c23a40a7843a0cec39d865504ba45ec31a88a3115643ec40086a50f3a4a5418995e7080e102c207838b04ea09ccb2b85be8037006c1a988ad014e00a4bad80a9016e03065658afd141a29ba05bc015025600a405388ad00360d4c05483370a7246b446890fb016e29f456c8aad04de4f3a05bc0a7005222b400d8353015200540958539235a2354442970b066e45ec5358a6904de2acc0638159091220f448740a996022a0456e8b4515621954266917a803722b400a812b0db21d3c4a596ed0c2e006c28584890182005409580d304c9006e01480151296185caa881590c5a184436c96ed0e9e172445680a70a5a158405486f704d602dcb8591af11aa234444290fb019629bc5368a7d14f216c400d8a7a819745ec94a8ad8816f2c045408add10fe2d14578821d001e51aa054c6d90a05029e05383570db21ddc3798bf8814f22b40234029815200a445680a7153a00a48818015025622b4b1d80b70a422b32014c8ad005202a40659363002a04ac322963b150229b4069c521017d032e01480a714d100a6054975b014e00540148a0d156258ec09580c1962214845784029814e440c19d8015155a2d14014892706a6030442e8ac2814f005405388ad22065d6c0548ad9168a00a458c8a7d063a1bba063c35d067229cc74a8a70814f029c88188ad0876005405480c7141a04ac5398a670a6e0ac2063c67104c22fec1ba95dd067241745408eed018e18d4ad8821d05ee0bec41791110eb645ac41b898904720e2c0d880cb183256ac0bb8fad1f8a4424bbd8a9a81531ddc33740a7915a029c4568a8704ae19c413080090eee2b72053ca870cae095c338826105161d143ab836306ea00245358345003a41741288dd911aa5dfa051c6f90e821b743848a37277d023636e824a80070d443a2808d2bde000a046c653115a02a4bbe8533152100fe068833706a2034c543802f84ba18d4329821d03ce154c236883927ba45bcae4808d0bc20e243da838a803b000c00e833706c618d405591bd0ad25df200ec00301a2007401780a301d100be06888f1141a600200ec0d1000603ac37486eb0d46036c10d88f106c60074017882f11aa1a84bbe852d007d00be32980a6803b039c07580e905e61d5c338878b00060cdc06880db11e2097432986a30dd2007407281e7264e285200ec0d105e619c437c87570f16036c1b1802f1a0619b495488d5003a5df2051c337043623c412e863501d6028c2ce40eb86c6194c054917c81d3000c19b80d111e2194c0748c852b8e5bf4626834d15ad03a619b80db06c6194c37a80e901d619b495488d527f22e648bf40eb81b60d8c2c3825d0c6a194c39b8c6b2b8e506437596fd1b86308c46a88d3125e0a6464e82c10d5e1d6c2408599084503a619b836304ba18d40748c6b2b8e1bac6e18c23125e0bdc36e842881cf000c06880db11e20d8c12e865308da275446a93f922fe5df4374852d007e039c6428c6b18ee03a68cf81b725b9039e33882f30eae034447880db000611b4329825d13aa23549fc836322fe1ba4bbe852d007e1e2c07281b301a223c406d846d06c6194c12e800313aa23548bf86e927f25df4296803f05e61d5c338878b01ca00bc681801daf8a0072017c2f30eae19c43c580db088200ba072cc9d15ae1104656403f802a0d4456b8c5d1936106465540038ca600fc001917a80670ddc1b840038eae005436c80d101b623c41b186350ca6229445188a110f220048738809249657148bf977d113e1a5c374852d039e0394001859d08321c0c2ea85a103624b2c61888ad1819000e36c80150066000c2ce4033802a276a001c7570066326c6048709000500ce362803281cb0d8c4508809113e073c873917f0dd21a5cbbe865327f2034445188012b8a492c452887905e6036c31a80e701ca315c6348bff18ca14cc13c850318cd039e1b188a121ce45fc372865327f2034445188012b8a492c478875706662b5c6018377020103965b7919f0baa1c846008c5b0b4209e45c1403f81a2036c47883630c6a194c506803f2d122284873880927f2163c44f8c8518d61ba40e7919f18ed036e10d83630b0e18d432987372d12228c450889b21ce2024bbe843d2ef500fe01f82f30ce21be43ab878b04c203441b1825d0ca632743a1827f005e036c68186e922fa23543ad80e52b8a1c8c27b8c230cb20bc2017c2bf0ce20bcc3ab878b04360d8c12e86530e6e13bc07288d52efa025c2b99149068a00ba072c75b110a57146db9677184500fe33882f30eae1e2c06888f1007e110459f403f8ce2)))) (q (q (ReplayFast.packedGroup 6 0x1d042ed93948107000c3c5857b030d01b6385872122ae143428795d7283e1b1c248806d0c2e187c20e93950346173c86f8083012230dc944807d1ec1024600180630f16083411283430e821c2c3918763106202444158095800622ec17a847b1a46309464f8ee318d902460018357057a22ec23d8d231a3a202c68f40838a1e1c842868491272a185ca0f877f282e30dc1b29288810349f43f8404387a2010a031c7890e46018c3be910d015d018e041893b0d121d0434080630b6a02043c4877d09f61c2c38b8723094a140c02181ad0132024404a935501360cac9db82a28137525414483731ea6429407980fd01f2264c7e6972b1f69026600183430136027a048d10d035a24ec04c8091013f11dc19590fe8137000c2449297068502660d68489252e024614480f301fa060a041c00301021a4c3be87410e161c5c3918721060a021406e84650106140c02184890d8a0b4c16883430c1e45840238a051eca27f2041c081010a03843c4877d0e4602ba031c0810f121df438b8723082e104c20d841d08ee038449d847900c602ba040c7170e161e243be872307e6010c040845f0ac10206001878b07f22814a0b877d0f121c8c38b870b00fa02041f980430106066c057408380060204041830d0e821c5c1aa91b502d609fc303821f05ae180c0d7806c80eb0dd48a7406d8736124403640718502598202dc0031685016637f976e807f06240c680ff00e100ce0019610805f1dfc0b583b28053000c02c401b85ce049200ac6232be9003e0018b468017000c3c5805a8007002c0018a708017002c00a89ef0006006c28a8a748017000c5388003003629d4005800318be005433e963b1dca29a453582b114cd002e00a8003173e006c78340038006002c017802900660d4cb1d801b160a2b8419d800f007e371c6a3403f8c820f82014c0290006002c0178033043a1cec00d80150e8a34945838b05045205f461786df0dee5d6c0488d470c6a097401f80cf2dd900fe00d8b0515c2030c20480cd1a8500ce00d80ba805f000c014801b0c4e00bc64f86d90eee1bcc3358d2108fe20341cb8d1d06ae2224612402f800600541418b068017000c0058033005e00fc00d8b0500ea20cc46c875f2eb65e1a03ad7b72eb630aa01fc01b0c4e5d6c652402f8006002cb1d835315c21d3c320801b160a10243138ca506760ae45e9400b800600cc00d8015001658ec34a8b048017002c017809f181500be01f833b06ba00bc06b403f843a194c19d924b0aa61ffc2ea809a8017194c1a2800b043a492c1ae85532b921ffc2ea809b01a1002e04f803f00362c1429992710016172201fc745007d00ce0018015160d002e5438653066e1d1410d801d0c3a5e12001c00324ce000c00a812b1dca58ec3c18777003614540198c3d001602ca019c01b15a22834592400b80ea02da001d75b00060264005803300360d3a019c0990006002c01480330a42006c5718c8f120e087419d8ce513d2194c2a9924b005e17543ff8cdd0137175c8bc40338132000c005801b0a42277c4f18c8f198e029c06489e88017006c00a8cdb195e359c23689ef1ad5000e04c89430006006c3bb80b0800700a404c809b128602a400d80150006352c6b38c790dee571c0198c388007026404d89430152006c592801b0016000a054c01b002a35ac2908ce48137026400d809b1652250c00a801b0e8a02a46b38bdd2bde0072054c94300362c9400d97890005026e37c86d906da1ddc5fc4099802a1454095403f803a2a1a014d75b015200fc04c80c501360a2c01481051675026e01486df018e032c04d96ed01a614546a340d38036145405d80cf1719026e06380cb0052129400d86470136325c28a8626813717245c0809b177d032e36f859723de02445c040c78a2e00a2062c0a9007e00a428a85170db21ddc8f78ae0813302a401f80290a2a02a401f80290cc658ec01f9405185e02a401f85150053006c01480992c7602cca028c3c8167006c77292670eee2e5c6b880b31969026604c801b0eee032c6724099aeb6006c05840298036165c063809900ea034c0148b972eb60242014c01b018e026403a80d3160a09bc145873b0dbe165c25280c52eb61bcc01489d717222e4c5bc8727076a175433940d38eee006c6728783079235e203ac6df0b2e006cb7691ef0eee2e5c3c180751af1026636f801b01a658ec04c91ee81a7129406380d300361cf43c187771af22e5c6728c3d04ba087419d835301b631f497192cb103a04440d88b231312495c40385d511563ab206dc33b043a09748ea879f105e06c444291790baa3ab2069c64900365ba45ad975b05e630ea063d5ef003632d43bb847f016102de36f801b23de57bc3bb8cb4807f02a400d803f0dbe02dc06380db2dda47bcaf78b6d2eb6034c65840db818e006c58284a50a420992063c6df018e5bb48f795ef2eb614546528b6b01a7194cbae88d504a22a1a063c4a50a2e099205bc0b7007e02a425280c70a2e099428a86df2dda0cdc374853706ba1d7446890fb01a608c4bdb8b4a81a72d64bad8a0d1855031e00d8b05015202dc00d88f5018e5d6c61d40b7924e00fe054803f094a3b94132801b01b500fe05b80a901a6129400d803f2c76099406dc517019500fe36c84a500361d145aa8c0f0a2e0994b76975b007e3052069c6d9016e) (q (ReplayFast.packedGroup 6 0x29d2026c05514da18f402680191e5204acb2c807f27f601cc5358a6902b21b2c1ae8d5a80ab0134794812b27e60152026c05500b229b4794812b009a115c217404d9e5204ac02e8a6905c629ac02c8a6d14e607ec0ac964900990176794812b00b229b4539895914d65f14026ca6f0cbe013202cc52714e1013600c804d14ea3ca409586e908d629f43188a710d9e504464c96b90a5a023c535405594ea013628e8a70805f29d4794804d005e04aa026c12b0efe0164533816d14f9012e3be8ed1011900b603087430df20c0c97192cb259a3b4c0f2840300e213e419381670b59006600c80af06923eaa00cc0190022022a00cc0af068e0d2400c8b5b0a3a2d6200cc33712be018413c86dd015e1d0c016804d00ba012c93180190c56059c37c830325960bc40388e5f00aa16b42b181e10bd2071a02ec1632b95012e4af801104c20cdc057802d00960c242bb8efa8097257c11182210b5a02bc2318562805b09e40cc819700ba4b1400c816702c627240328619044200b402581c70be20ec461b405d8e86207418192e3135e05bc0bd926301ea0c9c30c8629164610e2026c01104c2257c13c80af06920cdc03492c500320ddc0b382212f3616b402e8493009a299a034c95f04f21b7400880af06920cdc180830312ca017406c80690586021c53840af92be0cdc112406f8e820c0403740a7aace17cc147405980ae01641b740a58aaa47b4b6e409d814e01b204bc0910127145404a4057901a015c04b80931649025e02b805b0a3a2c3202bc0570efe122c00380e326f1024e3bf85490ee21dcc35c973c80af1dfc02b404586da025c049808b0256011406240978126022c095816b0189024e045809302d62c1c58285190121024e659836d04fe4bb49558335066e086430c8b0d14e22a3455180912b72238436889dd0b2a2c22045c77f011101ce052807880a31b6c2f7882480870254298809e807f09fc197403ba706097a011c0b702bd00661bb92c2801b008c0cf800d06061c2c38b872301161df401f80192b9a0b8c01a80af054e00e4021817906e6525454284f3077a00ec583404380a2143a00cc7230e2e1c2c006819f0046022c3be8019007f1d0415485db055e122405740198e461c5c385800d033e008c045877d06120c2c3a0801900e6122401f846905450066185874105aa02bc0c685070126006402180dd0af9022e3918023001a02c43a0830b06061c5c385819f0d92270418482e3012e1da401f917102560274659808b1fc1025e1718303012e02fe1b796c4812f04ac9b58cb304cd008e04b87230e2e1c2c00683030f121dfc184830b0e4215dc16180db01c215dcae6877f0e820aec171802306e6525400c89ed00762b8405f838481c31d0415485db05560abc4f682bb05c616cc0118373292a344c4fe40db85c6030a04bc00d0f120c24ab7403f8e825a0c01f82a900e6141c0c240038006025a06cc00302b9035e00197ec802f000c00b40d38006273a068c0030685033e0018216819b000c5a840cb8006069a064c0030239031e0018c88818b000c22240c38006258205dc0032bd102de0018ba6816b000c48d40b38006245a058c0030f1502a60018b1a813f000c57f409b80062a6204cc003158902560018b268123000c587408580062b6a041c003167d0206001835480fb000c557407b80062bba036c00314fd01ae0018b3880c7000c61640318006329a006c003006200341aa403b8e26125c24c8f92801b1d0438b803b10560524244800c807705ac0018031066e00ec5468a990d9e018c0358789009101ae0018a9b15321e2c54b92af2c9201144db8631151e0d5c5e64063800600ec54c8a8d0efe0126291812a8077000c187803105ee00ec095877f0f120e1495783632c92012443692392b3e133c550404986c6198419b8cb31b710116027828504aa0cd420d841d050e00b201dc0030aca00ec24489ce8077159401887170076011403188c10302181c0244063800615943c5836d009324ec51d847c808b1594391872105ee1df42b088c106ee40641e2804516222c745808b4109be3362022c565066e06cc45b855f121d00ee00185650076116408e403b8006105c3c585550a1d00c6018877f221a000c01d80310efe08941a18723012100ee38b80310e82155438585bb0efe018c04c81690a0e14243f891eb031a4e1c1ce8479147500c600187170e161d042dd80630f1600c40c5818701b215ec287941f083a02d2018c00300c61e2c11283430e821c5c3918031007628ec15f80a51056011428382db008e3e2c7da80492681011603e845d07e60dd4023926d008900ee00180630f1601b411283430e2e1c8401d857b20ca05c40cc806b2a6602142d9949506e627f201dc031031a000c036822506861d0438587170e461c840ba807b0fe21a9c2478507105654cc41880dd010a52541b990a521523e2c8538fb507de00ea03dc00300c61e2c3639101010201ec9458bea8103000c03185770f1501b6106927d000601b403180810f161c2c3a087170d0e08941a187230e421fc4353848f0a0e4e5441587bb01060dd44614083947652541b99539214a3e2c24c8094810301b43a0820d0106141c040408380061c8c11283430efe020c048c68d0255020e3bf910c80db018c385871700da024404185490133061c0a982d48123) (ReplayFast.packedGroup 6 0x24a03cc06500c201ec0098071012201de003851b133a0252038c091006601ac009809900fa01a42408485012a596409592970a4201ea034c00f0dd61cdc35f88d1009500ce019806580da003c32980d5013100ce0368039001e0264375809b245a00cc14c404b801e0d8437596bb0135004e00780990dd60d84009917f11aa2214510801e802702640428271001e1bac009931d0135004e04c808504e2001c1b9800f06c2019412683810096004c167803f102e04ac469971710fa468401b8537010601540544065810a026400783610dd6026c33096df11aa45ac8ba81cf0065012e0e780cd0067012c019403d8ce200f2018c6710061002e338800a805f029c017405180a200ba008c011005d018e33880d680c311ac017405d814200ba01cc039005d016e4c7802e80b31af401740578d6e00ba02ad1dd005d014e91b802e809b2034017404b8c1e00ba022c6710161010e3be802e807f1e24017403b8cce00ba013c459005d00260008009004e00ea01ec03d007e00ac04d403f80622a6a01ec031153600c401e8a9b0a7a2a3a01eca91151e14dc2a0812b2f8a00da018c031007a1d5c0458042806300fc20980312cb61da4044403f811600fa021c12b001e1494544403f85d600f601e877f007e010617180ce807f011401e877f000e04ac017852315462dd455c403d82da00ba016c34d005900d61a68060805f2c3402d85230256016c367851d0a4e2c9457693f308262c6401a808b00625f145a283572e1600bc37496b0806b016c28e8b25006a152402a403595b2016c28e8b250a4e2bb49f98b190d9e2d14374831d005e5ac4453964b2e1500c60b582548043203404440138012004c793822d003201b2009c035066e0de48058153058a004c145833706f2402c01a80190042432c0bd8f9902e204f47e8965309321f24439803d0af24332009c035066e0de4805802121960064009817b1f3212640314013806a0cdc1bc900b0042432c00c833902f6004c7cc8171008200fc24c8030807b159c27e852a806b02e484d402586c6026a011c0d100010086bf093cb0b0200240088cb2801f001c007401f805e01b200dc01700f9004e0298000800f004c00f80b7000e221402d809b0cae5c7403d864b22d61d6c0368635043612d426185d5269a06c421182370186011499380bb0491004e00f80b7000e221402d809b0cae01ac3178678800f001c095877f003e008a003c83b003e00940038045016e00d4009809505c6012c03e4013813214b400f805b0136195c2978531015200dc009808300da45ec8c1835e8027159401083d7233e094c009848d09a6006c2088e92806b1bcc29691b52992010a003c025105e001c04a852f0a6202a401b950706de001c04a852f015214c401b950706ae021400f805b01362bec2c4806d0c6a4a542809106800f0214296801f00b6026c32b873f006a1bfc01e80a9000e14d401b96c52d4a0d5c05b94c7001a01f436e82772bda17542fd88a1101245d40e782f10f364d7c133403d81361c2401e4035810a14b404d8099206a0c6c0ac85910de6013401b8535015200d4068404d8de602fa025c099002e02ecb344025804a02142b2801f019e0174064965b0a861da40114025804a032a01ed4c700f90096012801f00b600dc04d80b3016a0d6c04e402590f620bc04d801f00b61554881866f2bae02a4003800d0122056426f96450ade0e0c84e401f807a009400f808508fe012c035807d01365ed4036403d80ee007e026807d003e00f2026c47f1da201ac04d809905f209b4402806c807b01ec04880250a4204aa012cdf5004a025201bc09f006e4814095403795e600dc55b809f0032004457e86cf2f3e22fc873941901162c0201bc037009a2c044e68011006e0134580809f00322bf4015803c809b0db402b4037813e004457e803716021dfc179802e807b2bd437483d315e500de00880c0805701640158079007a00dc0328ab906c22bcc02692d880cb01640158079007a147401bcabb160a2bdc367803714e901360508b0d0156013201ec059005601e422b80c680570164015803d088201945fb403d805601945fb802b00b213bc0508069007a2bf42f48ac12bda0bdc55097db151501a629f851d151a2c3402680ab2f09019601586e70b121474026863f00ca2bcc29f840d179e2a32032c02b09f6031c22b8058807b00ac06f803d06ba00644058068807b00f4032406980b201942208b0b0a3a00aa032c02b01be00ac00c881b117e439c032851d2f1e4b62032c0191036231c442863700b22a2c050968915f900f601580df00b2110400c881b117e439c01e8ad713c2468201ec0590882006440d88c7117e439c44281b32d8201340508a9527ee2a5a015c06500b24fcc216950f255e048403f9167024613bc244874100d201c429687050576452401582810df64fec0ac8087007a1c1c2604087959a10d4584407180b201c49f993fb02b207ec5668527159101c602c8019160a144c36785af01422c92034c0592cb2019602c8b050d9e2a44050866100322c9412b913c80b3033c02c848900bb05ac06940598256016446890fb0f2e148c566835d0a3222e458281590912034a02cc0cf025627848d097170a462c2c4e58af28077445401d4055aace022a017ca71009a2a0428e802e809b0154536804d0a3e))) (q (ReplayFast.packedGroup 5 0x2a8a009c00706c600f2003c003000a001c54e9369118e22143189689000e2a1a002c007000a005c00d8add003a184c181801302561dfc51f955c8027000c0028012803b001c002801b15ba000c00e877f0bb90076003800500362b741b780208037001c002800d159e1ba43ab80170006006456686cf008e5ae200bc005002b000c008812b0027001c2918acc800b01040018019069a0004056800500260b8c3a1803500be00545828b130d9e1ba4b5c8357277e0f5200ac00300320d340008013006a0104056800505c6005440d851d1612031c32581c3058500563298003117e439c911851d1605004e0088040801f0bcc00f400d8056000a005c02b151d00263678918800f007c0048003000e04ac0058b11211a2a32004c00d0012000c0038a8d061e0cf4021802e801b000c00380488013001c09580091546002e291800280130c3c00180070052087431f90f905de231c45f8159110a4444ad88357008609742618037014a033a003c00300221d9405682f2800b000c01580ac8007002418780050102001400480030e82004c0078709060601b400580a3277e4d9ca7a85bd228257b405e8050800b0024187800300261be4003800500fa0c0c0378074800b0024007828b001a0d74002400d80120c3c001800d00450016005828b00120c3c0018013001e034400a941305da02448b38e95000a02a4250915e802b0024187828b01a2000400786b3002a00fc095809b056208c429b85390dce02a401b80550105005600380090006003c0228073015223d4048400b80120c3c00383748013001c042801b0016004c13f80030e821be4004800d05c6005c03580390db6128402894d7002a0bc200bc01300060b8c03e800d001e026c330801b025601b413f86f92b8a005c3ff871521ce1a9c03380a8802f01b4001816b0136086c1278091002e48547f785d500f64f0441e4009802601b404d824f001e009400d86f9005a01f400b800900a601ac90a8cff25e5006e008800302d601b4009827f0006003c04d801d0942592405480370156462a001c0270006017404b812a8007025400d807b0812003c04d83630005006e00780250066000e036863504ba003c3298027000e004c04d800b0436007427790ef01061104560800305ee0c0c00d8db88067001c04a840d006e115c00540278152025400780c7019e018432996f311aa22148bd806c80270264009803300d6161c03280910da601c4054802700f6120c034807700f9009e241800f06c21bac39b804b11a6217c45880610256137c29b84af09620f04165805b01061704013803680e3024400980710dba09e403c812b0a06) (q (ReplayFast.packedGroup 2 0x322004c0070022033a003c009000e00c45888063001d00260018019001a00241b180130da2369c374800a802700241b180051505002600680050006006400485ae801b001400680130036005c3748aa48037000c31880190da24da4b5c88c70dd22214b448a8e802f194c0018631000a0064009927f0d9e) (ReplayFast.packedGroup 1 0x1c00a80090002001c00880c902d61d042af804f00ad00060038005008600a40018019000e010c000804d0076004418f800900b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35739 : (runProg 6 (evenMask 217) (s35739,get4 s35739 0) p35739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h78 h79 h86 h87 h96 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35739 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3528,Z7450,(R u1 Z9 1)⟩,⟨(R u4 Z990 4),(R Z4554 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5318,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2724 53),Z6174,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3775,(R Z7672 u64 64),(R u68 Z172 68)⟩,⟨(R u121 Z1276 121),(R (R (R Z4920 u15 15) u79 79) u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,Z5494,Z2083,Z2083⟩,⟨(R u104 Z2893 104),Z6466,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z436,(R (R Z4090 u15 15) u79 79),Z436,Z436⟩,⟨Z1423,(R (R Z5011 u15 15) u79 79),Z1423,Z1423⟩,⟨Z2310,Z5721,Z2310,Z2310⟩,⟨(R u121 Z3039 121),Z6781,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4254,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1617 32),(R Z5137 u86 86),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2499,Z5841,Z2499,Z2499⟩,⟨Z3298,Z7113,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3583,Z7504,(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),Z4600,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,Z5365,Z1924,Z1924⟩,⟨(R u117 Z2745 117),Z6253,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3826,Z7733,(R u65 Z219 65)⟩,⟨Z1319,(R (R Z4941 u15 15) u79 79),Z1319,Z1319⟩,⟨(R u46 Z2155 46),(R Z5543 u106 106),(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R u57 Z2921 57),(R Z6532 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z529,(R (R Z4120 u15 15) u79 79),Z529,Z529⟩,⟨Z1476,(R (R Z5030 u15 15) u79 79),Z1476,Z1476⟩,⟨(R u46 Z2359 46),(R Z5757 u106 106),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u124 Z3096 124),(R Z6838 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z833,Z4314,Z833,Z833⟩,⟨Z1720,(R Z5181 u86 86),Z1720,Z1720⟩,⟨Z2582,Z5966,Z2582,Z2582⟩,⟨Z3351,Z7190,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3632,Z7579,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1135,Z4678,Z1135,Z1135⟩,⟨(R Z1998 u40 40),Z5401,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u53 Z2763 53),Z6342,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z3874,Z7771,(R (R Z333 u79 79) u87 87)⟩,⟨Z1343,(R (R Z4961 u15 15) u79 79),Z1343,Z1343⟩,⟨Z2225,Z5576,Z2225,Z2225⟩,⟨(R u121 Z2941 121),(R Z6566 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4166 u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1507,(R (R Z5050 u15 15) u79 79),Z1507,Z1507⟩,⟨Z2418,(R Z5781 u106 106),Z2418,Z2418⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6970 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z899,(R Z4382 u106 106),Z899,Z899⟩,⟨Z1765,(R Z5259 u87 87),Z1765,Z1765⟩,⟨Z2639,Z6034,Z2639,Z2639⟩,⟨Z3413,(R Z7277 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3725,Z7647,(R u4 Z156 4)⟩,⟨(R (R (R Z1230 u86 86) u87 87) u96 96),Z4720,(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z1230 u86 86) u87 87) u96 96)⟩,⟨(R u104 Z2064 104),Z5450,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u53 Z2821 53),Z6409,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R (R (R Z4054 u15 15) u79 79) u87 87),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1377,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1377,Z1377⟩,⟨Z2247,Z5683,Z2247,Z2247⟩,⟨(R u121 Z2979 121),Z6646,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4214 u87 87) u106 106),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1560 32),(R Z5086 u86 86),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2452 u79 79),Z5816,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3237,(R Z7035 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z958,Z4482,Z958,Z958⟩,⟨Z1817,(R Z5288 u87 87),Z1817,Z1817⟩,⟨Z2679,Z6102,Z2679,Z2679⟩,⟨Z3471,Z7425,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3536,Z7458,(R u1 Z14 1)⟩,⟨(R u68 Z1006 68),(R Z4564 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1879 53),Z5329,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2729 53),Z6193,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3787,(R Z7686 u64 64),(R u1 Z176 1)⟩,⟨Z1282,(R (R (R Z4925 u15 15) u79 79) u87 87),Z1282,Z1282⟩,⟨(R u121 Z2121 121),Z5505,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u104 Z2899 104),(R Z6489 u64 64),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4096 u15 15) u79 79),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u124 Z1435 124),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2336,Z5728,Z2336,Z2336⟩,⟨(R u124 Z3084 124),Z6794,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4274 u106 106),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5153 u86 86) u106 106),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5848,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u124 Z3307 124),(R Z7127 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,Z7513,(R u65 Z32 65)⟩,⟨Z1087,Z4624,Z1087,Z1087⟩,⟨(R u46 Z1944 46),(R Z5376 u106 106),(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R u117 Z2751 117),Z6286,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3830,Z7739,(R Z250 u14 14)⟩,⟨Z1326,(R (R Z4945 u15 15) u79 79),Z1326,Z1326⟩,⟨Z2196,(R Z5550 u106 106),Z2196,Z2196⟩,⟨(R u57 Z2929 57),Z6538,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z543,(R Z4128 u86 86),Z543,Z543⟩,⟨Z1487,(R (R Z5035 u15 15) u79 79),Z1487,Z1487⟩,⟨(R u46 (R Z2370 u14 14) 46),(R Z5762 u106 106),(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨(R u124 Z3100 124),Z6889,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4330 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1735,(R Z5189 u86 86),Z1735,Z1735⟩,⟨Z2601,Z5982,Z2601,Z2601⟩,⟨Z3357,Z7227,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3639,(R Z7596 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1153,Z4694,Z1153,Z1153⟩,⟨(R u104 Z2009 104),Z5406,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u117 Z2784 117),Z6354,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3878,Z7789,(R u4 Z340 4)⟩,⟨Z1349,(R (R Z4967 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2232,(R Z5663 u106 106),Z2232,Z2232⟩,⟨(R u121 Z2945 121),Z6582,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4176 u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1515 32),(R (R Z5057 u86 86) u87 87),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2430,(R Z5788 u106 106),Z2430,Z2430⟩,⟨Z3199,Z6975,Z3199,Z3199⟩⟩,⟨⟨Z914,Z4398,Z914,Z914⟩,⟨Z1787,(R Z5266 u87 87),Z1787,Z1787⟩,⟨Z2658,Z6050,Z2658,Z2658⟩,⟨Z3420,(R Z7342 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3730,Z7652,(R u68 Z160 68)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R (R Z4905 u15 15) u79 79) u86 86),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u104 Z2068 104),Z5457,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u117 Z2835 117),Z6418,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4062 u15 15) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1387,(R (R Z4996 u15 15) u79 79),Z1387,Z1387⟩,⟨(R Z2267 u60 60),Z5689,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 Z3011 57),Z6682,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4222 u87 87),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1568,(R Z5103 u86 86),Z1568,Z1568⟩,⟨(R u46 Z2458 46),Z5821,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3247,Z7044,Z3247,Z3247⟩⟩,⟨⟨(R Z968 u87 87),Z4488,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u4 Z1828 4),(R Z5293 u87 87),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2694 124),Z6122,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3488,Z7431,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,Z7480,(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),(R Z4574 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1900 117),Z5333,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2737 117),Z6206,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3794,Z7694,(R u65 Z202 65)⟩,⟨Z1302,(R (R (R Z4929 u15 15) u79 79) u87 87),Z1302,Z1302⟩,⟨(R u121 Z2128 121),Z5525,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u104 Z2904 104),Z6493,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4104 u15 15) u79 79),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1464,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1464,Z1464⟩,⟨(R Z2346 u110 110),Z5736,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u124 Z3088 124),Z6818,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u32 Z777 32),Z4290,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u65 Z1689 65),(R Z5167 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5856,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3321,(R Z7136 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3595,(R Z7530 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1095,Z4642,Z1095,Z1095⟩,⟨(R u104 Z1962 104),Z5382,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u53 Z2755 53),Z6306,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3837,Z7749,(R u78 Z263 78)⟩,⟨Z1331,(R (R Z4951 u15 15) u79 79),Z1331,Z1331⟩,⟨Z2212,Z5562,Z2212,Z2212⟩,⟨(R u121 Z2933 121),Z6549,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4136 u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1497,(R (R Z5040 u15 15) u79 79),Z1497,Z1497⟩,⟨Z2403,(R Z5767 u106 106),Z2403,Z2403⟩,⟨(R u124 Z3104 124),(R Z6916 u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z864,Z4350,Z864,Z864⟩,⟨Z1741,(R Z5214 u87 87),Z1741,Z1741⟩,⟨Z2609,Z5998,Z2609,Z2609⟩,⟨Z3375,Z7235,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3647,(R Z7611 u64 64),(R u4 Z144 4)⟩,⟨Z1186,Z4706,Z1186,Z1186⟩,⟨Z2014,Z5414,Z2014,Z2014⟩,⟨(R u53 Z2807 53),Z6370,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3882,(R Z7811 u64 64),(R u68 Z361 68)⟩,⟨Z1368,(R (R Z4971 u15 15) u79 79),Z1368,Z1368⟩,⟨Z2236,(R Z5668 u106 106),Z2236,Z2236⟩,⟨(R u57 Z2953 57),Z6602,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4188 u86 86),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u78 Z1536 78),(R (R Z5071 u86 86) u87 87),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2438,Z5795,Z2438,Z2438⟩,⟨(R Z3207 u110 110),(R Z6991 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z922,Z4414,Z922,Z922⟩,⟨Z1793,(R (R Z5271 u87 87) u106 106),Z1793,Z1793⟩,⟨Z2663,Z6066,Z2663,Z2663⟩,⟨Z3427,(R Z7369 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3739,Z7658,(R u68 Z164 68)⟩,⟨(R u57 Z1248 57),(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 Z2073 104),(R Z5472 u106 106),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2859,(R Z6446 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4074 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,(R (R Z5001 u15 15) u79 79),Z1391,Z1391⟩,⟨(R u124 Z2276 124),Z5697,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 Z3015 57),(R Z6712 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4234 u87 87),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5109 u86 86),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u104 Z2485 104),Z5827,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3260,Z7072,Z3260,Z3260⟩⟩,⟨⟨(R u4 Z976 4),Z4506,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),(R Z5299 u87 87),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 Z2706 124),Z6134,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3495,Z7435,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3577,(R Z7500 u64 64),(R u65 Z24 65)⟩,⟨Z1023,(R Z4586 u106 106),Z1023,Z1023⟩,⟨(R u117 Z1913 117),Z5339,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2741 117),(R Z6232 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3801,Z7703,(R u65 Z212 65)⟩,⟨Z1314,(R (R (R Z4935 u15 15) u79 79) u87 87),Z1314,Z1314⟩,⟨(R u46 Z2149 46),Z5534,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z2916 57),Z6506,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4114 u15 15) u79 79),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1472,(R (R Z5025 u15 15) u79 79),Z1472,Z1472⟩,⟨(R u46 Z2351 46),(R Z5753 u106 106),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u124 Z3092 124),Z6822,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 Z799 78),Z4306,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1700 65),(R Z5173 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2575,Z5914,Z2575,Z2575⟩,⟨Z3335,(R Z7144 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3615,Z7568,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1100,Z4668,Z1100,Z1100⟩,⟨(R Z1975 u110 110),Z5390,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2759 53),Z6318,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3861,(R Z7762 u64 64),(R Z303 u15 15)⟩,⟨Z1338,(R (R (R Z4956 u15 15) u79 79) u106 106),Z1338,Z1338⟩,⟨Z2220,Z5568,Z2220,Z2220⟩,⟨(R u121 Z2937 121),Z6561,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4156 u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1501 32),(R (R Z5045 u15 15) u79 79),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2409,(R Z5772 u106 106),Z2409,Z2409⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6947,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z885,Z4364,Z885,Z885⟩,⟨Z1761,(R Z5228 u87 87),Z1761,Z1761⟩,⟨Z2622,Z6022,Z2622,Z2622⟩,⟨Z3384,Z7252,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3684,Z7641,(R u4 Z152 4)⟩,⟨(R u32 Z1193 32),Z4716,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u104 Z2059 104),(R Z5421 u106 106),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u53 Z2817 53),(R Z6398 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3886,(R Z7847 u64 64),(R u68 Z371 68)⟩,⟨Z1373,(R (R Z4975 u15 15) u79 79),Z1373,Z1373⟩,⟨Z2240,Z5675,Z2240,Z2240⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6626 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z599,(R Z4198 u87 87),Z599,Z599⟩,⟨(R u32 Z1554 32),(R (R Z5078 u86 86) u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2448,Z5801,Z2448,Z2448⟩,⟨(R Z3232 u64 64),(R Z7008 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z941,(R Z4476 u106 106),Z941,Z941⟩,⟨Z1813,(R Z5277 u87 87),Z1813,Z1813⟩,⟨Z2669,Z6090,Z2669,Z2669⟩,⟨Z3445,(R Z7410 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3757,Z7664,(R u68 Z168 68)⟩,⟨(R u121 Z1268 121),(R (R (R Z4915 u15 15) u79 79) u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u104 Z2079 104),Z5481,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R (R Z2883 u40 40) u64 64),Z6454,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1395 32),(R (R Z5005 u15 15) u79 79),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2290 u106 106),(R Z5713 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6734,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4246 u87 87),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1609 32),(R Z5130 u86 86),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u104 Z2489 104),Z5834,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3292,Z7108,Z3292,Z3292⟩⟩,⟨⟨(R u4 Z984 4),Z4511,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z5308 u87 87),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2715,Z6158,Z2715,Z2715⟩,⟨Z3503,Z7444,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3530,Z7451,(R u1 Z11 1)⟩,⟨(R u68 Z999 68),(R Z4556 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),Z5322,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2725 53),Z6178,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3776,Z7679,(R u68 Z173 68)⟩,⟨(R u121 Z1277 121),(R (R (R Z4921 u15 15) u79 79) u87 87),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2086 57),Z5498,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u104 Z2895 104),Z6474,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z440,(R (R Z4091 u15 15) u79 79),Z440,Z440⟩,⟨(R u124 Z1424 124),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2321,Z5723,Z2321,Z2321⟩,⟨(R u121 Z3040 121),Z6783,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4258,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1618 32),(R (R Z5148 u86 86) u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u104 Z2500 104),Z5842,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u124 Z3301 124),Z7115,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3585,Z7505,(R u65 Z29 65)⟩,⟨(R u117 Z1069 117),Z4616,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1931,Z5371,Z1931,Z1931⟩,⟨(R u117 Z2747 117),Z6254,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z225,Z3827,Z7734,Z225⟩,⟨Z1320,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1320,Z1320⟩,⟨Z2160,(R Z5544 u106 106),Z2160,Z2160⟩,⟨(R u57 Z2922 57),Z6533,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z535,(R (R Z4122 u86 86) u87 87),Z535,Z535⟩,⟨Z1479,(R (R Z5031 u15 15) u79 79),Z1479,Z1479⟩,⟨(R u46 Z2360 46),(R Z5759 u106 106),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u124 Z3097 124),Z6839,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u65 Z840 65),Z4316,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1726,(R Z5182 u86 86),Z1726,Z1726⟩,⟨Z2585,Z5970,Z2585,Z2585⟩,⟨Z3352,Z7191,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3633,Z7580,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1137,Z4686,Z1137,Z1137⟩,⟨(R u104 Z2004 104),Z5402,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u117 Z2780 117),(R Z6346 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z334,Z3875,Z7780,Z334⟩,⟨Z1346,(R (R Z4962 u15 15) u79 79),Z1346,Z1346⟩,⟨Z2226,Z5583,Z2226,Z2226⟩,⟨(R u121 Z2942 121),(R Z6568 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4170 u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1509,(R (R Z5052 u15 15) u79 79),Z1509,Z1509⟩,⟨(R Z2423 u15 15),(R Z5782 u106 106),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6971,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z905,(R Z4384 u106 106),Z905,Z905⟩,⟨Z1770,(R Z5260 u87 87),Z1770,Z1770⟩,⟨Z2645,Z6038,Z2645,Z2645⟩,⟨Z3415,(R Z7291 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3726,Z7649,(R u4 Z157 4)⟩,⟨(R (R Z1231 u86 86) u87 87),Z4730,(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨(R u104 Z2065 104),Z5453,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u53 Z2822 53),Z6410,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R (R (R Z4056 u15 15) u79 79) u87 87),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1379,(R (R Z4993 u15 15) u79 79),Z1379,Z1379⟩,⟨Z2253,Z5685,Z2253,Z2253⟩,⟨(R u121 Z2981 121),(R Z6650 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4216 u87 87) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1562 32),(R Z5087 u86 86),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2453 u79 79),Z5817,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3243,(R Z7036 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R Z964 u87 87),Z4483,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1818,(R Z5290 u87 87),Z1818,Z1818⟩,⟨(R Z2690 u60 60),Z6110,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3472,Z7426,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3538,(R Z7460 u64 64),(R u1 Z15 1)⟩,⟨(R u68 Z1008 68),(R Z4566 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1883 53),(R Z5330 u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2732 53),Z6194,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3789,(R Z7687 u64 64),(R u1 Z180 1)⟩,⟨Z1288,(R (R (R Z4926 u15 15) u79 79) u87 87),Z1288,Z1288⟩,⟨(R u121 Z2123 121),Z5508,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u104 Z2901 104),(R Z6490 u64 64),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4098 u15 15) u79 79),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u124 Z1436 124),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2342 u110 110),Z5730,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u124 Z3085 124),Z6798,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4275 u106 106),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5155 u86 86) u106 106),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5849,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R Z3314 u96 96),Z7128,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3591,Z7520,(R u65 Z33 65)⟩,⟨Z1088,Z4626,Z1088,Z1088⟩,⟨(R u104 Z1951 104),(R Z5378 u106 106),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u117 Z2752 117),Z6294,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z251,Z3832,(R Z7740 u64 64),Z251⟩,⟨Z1328,(R (R Z4947 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2198,Z5552,Z2198,Z2198⟩,⟨(R u121 Z2930 121),Z6541,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4130 u86 86),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1490,(R (R Z5036 u15 15) u79 79),Z1490,Z1490⟩,⟨(R u46 (R Z2371 u14 14) 46),(R Z5763 u106 106),(R u46 (R Z2371 u14 14) 46),(R u46 (R Z2371 u14 14) 46)⟩,⟨(R u124 Z3101 124),(R Z6900 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u65 Z851 65),Z4340,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1736,(R Z5192 u86 86),Z1736,Z1736⟩,⟨Z2602,Z5986,Z2602,Z2602⟩,⟨Z3359,Z7228,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3641,Z7597,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1154,Z4696,Z1154,Z1154⟩,⟨(R u104 Z2010 104),Z5407,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u117 Z2785 117),Z6358,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3879,(R Z7790 u64 64),(R u4 Z345 4)⟩,⟨Z1355,(R (R Z4968 u15 15) u79 79),Z1355,Z1355⟩,⟨Z2233,(R Z5664 u106 106),Z2233,Z2233⟩,⟨Z2946,Z6594,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z581 68),(R Z4182 u86 86),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1518,(R (R (R Z5063 u86 86) u87 87) u106 106),Z1518,Z1518⟩,⟨Z2432,Z5789,Z2432,Z2432⟩,⟨Z3202,Z6979,Z3202,Z3202⟩⟩,⟨⟨(R Z915 u86 86),Z4402,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1788,(R Z5267 u87 87),Z1788,Z1788⟩,⟨Z2659,Z6054,Z2659,Z2659⟩,⟨Z3422,(R Z7352 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3732,Z7653,(R u68 Z161 68)⟩,⟨Z1235,(R (R (R Z4907 u15 15) u79 79) u86 86),Z1235,Z1235⟩,⟨(R u104 Z2070 104),Z5462,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u117 Z2843 117),Z6422,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4064 u15 15) u79 79),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1388,(R (R Z4997 u15 15) u79 79),Z1388,Z1388⟩,⟨(R Z2268 u60 60),Z5691,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u57 Z3012 57),(R Z6686 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4224 u87 87),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1571,(R (R Z5105 u86 86) u106 106),Z1571,Z1571⟩,⟨Z2461,Z5822,Z2461,Z2461⟩,⟨Z3257,Z7068,Z3257,Z3257⟩⟩,⟨⟨(R Z969 u87 87),Z4490,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u4 Z1833 4),(R Z5294 u87 87),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2696,Z6126,Z2696,Z2696⟩,⟨Z3489,Z7432,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3568,(R Z7487 u64 64),(R u65 Z21 65)⟩,⟨(R u68 Z1015 68),(R Z4582 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1905 117),Z5334,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2738 117),Z6214,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3797,Z7695,(R u65 Z206 65)⟩,⟨Z1305,(R (R (R Z4930 u15 15) u79 79) u87 87),Z1305,Z1305⟩,⟨(R Z2131 u106 106),Z5526,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u104 Z2905 104),Z6494,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4106 u15 15) u79 79),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1469,(R (R Z5021 u15 15) u79 79),Z1469,Z1469⟩,⟨Z2347,Z5737,Z2347,Z2347⟩,⟨(R u124 Z3089 124),Z6819,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u32 Z778 32),Z4291,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u65 Z1692 65),(R Z5168 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5859,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3323,Z7137,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3596,(R Z7538 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1097,Z4644,Z1097,Z1097⟩,⟨(R u104 Z1963 104),Z5383,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u53 Z2756 53),Z6309,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3839,Z7751,(R u78 Z269 78)⟩,⟨Z1335,(R (R Z4952 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2216,Z5564,Z2216,Z2216⟩,⟨(R u121 Z2934 121),Z6550,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4142 u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1498,(R (R Z5041 u15 15) u79 79),Z1498,Z1498⟩,⟨Z2404,(R Z5768 u106 106),Z2404,Z2404⟩,⟨Z3105,Z6934,Z3105,Z3105⟩⟩,⟨⟨Z869,Z4354,Z869,Z869⟩,⟨Z1744,(R Z5220 u87 87),Z1744,Z1744⟩,⟨Z2610,Z6002,Z2610,Z2610⟩,⟨Z3376,(R Z7237 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3649,Z7633,(R u4 Z145 4)⟩,⟨(R u32 Z1187 32),Z4707,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2021,Z5417,Z2021,Z2021⟩,⟨(R u53 Z2808 53),Z6374,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3883,Z7824,(R u68 Z365 68)⟩,⟨Z1369,(R (R Z4972 u15 15) u79 79),Z1369,Z1369⟩,⟨Z2237,(R Z5670 u106 106),Z2237,Z2237⟩,⟨(R u57 Z2954 57),Z6610,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4190 u87 87),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u78 Z1545 78),(R (R Z5072 u86 86) u87 87),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2439,Z5796,Z2439,Z2439⟩,⟨(R Z3208 u110 110),Z6992,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z935,Z4416,Z935,Z935⟩,⟨Z1802,(R (R Z5273 u87 87) u106 106),Z1802,Z1802⟩,⟨Z2665,Z6070,Z2665,Z2665⟩,⟨Z3430,Z7399,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3749,(R Z7659 u64 64),(R u68 Z165 68)⟩,⟨(R u57 Z1253 57),(R (R (R Z4912 u15 15) u79 79) u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u104 Z2076 104),Z5474,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z6448 u64 64),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4076 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1392,Z1392⟩,⟨(R u124 Z2278 124),Z5701,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6716,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4236 u87 87),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5113 u86 86),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2486,Z5830,Z2486,Z2486⟩,⟨Z3261,Z7083,Z3261,Z3261⟩⟩,⟨⟨(R u4 Z978 4),Z4508,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z5301 u87 87),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u124 Z2707 124),Z6138,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3498,Z7441,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,Z7501,(R u65 Z25 65)⟩,⟨(R u53 Z1027 53),(R Z4588 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1914 117),Z5356,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2742 117),Z6234,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3803,(R Z7704 u64 64),(R u65 Z213 65)⟩,⟨Z1315,(R (R (R Z4936 u15 15) u79 79) u87 87),Z1315,Z1315⟩,⟨Z2151,Z5535,Z2151,Z2151⟩,⟨(R u57 Z2917 57),Z6514,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4115 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1473,(R (R Z5027 u15 15) u79 79),Z1473,Z1473⟩,⟨(R u46 Z2353 46),(R Z5754 u106 106),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u124 Z3093 124),Z6826,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4308,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1703 65),(R Z5174 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z5954,Z2576,Z2576⟩,⟨Z3337,(R Z7151 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3617,Z7575,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1101,Z4670,Z1101,Z1101⟩,⟨Z1977,Z5393,Z1977,Z1977⟩,⟨(R u53 Z2760 53),Z6322,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3866,Z7766,(R (R Z328 u79 79) u87 87)⟩,⟨Z1339,(R (R Z4958 u15 15) u79 79),Z1339,Z1339⟩,⟨Z2221,Z5570,Z2221,Z2221⟩,⟨(R u121 Z2938 121),Z6562,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4158 u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1502 32),(R (R Z5046 u15 15) u79 79),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2412,(R Z5773 u106 106),Z2412,Z2412⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6958 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z887,Z4366,Z887,Z887⟩,⟨(R Z1762 u106 106),(R Z5234 u87 87),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2623,(R Z6026 u64 64),Z2623,Z2623⟩,⟨Z3385,Z7254,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3686,(R Z7642 u64 64),(R u4 Z153 4)⟩,⟨(R u32 Z1196 32),Z4717,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u104 Z2060 104),Z5422,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u53 Z2818 53),(R Z6400 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3935 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1374,(R (R Z4977 u15 15) u79 79),Z1374,Z1374⟩,⟨Z2241,Z5680,Z2241,Z2241⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6628 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z618,(R Z4200 u87 87),Z618,Z618⟩,⟨(R u32 Z1555 32),(R Z5080 u86 86),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2449 u79 79),Z5802,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨(R Z3233 u64 64),(R Z7015 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z942,Z4478,Z942,Z942⟩,⟨Z1814,(R Z5283 u87 87),Z1814,Z1814⟩,⟨Z2672,Z6094,Z2672,Z2672⟩,⟨Z3446,(R Z7422 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3761,Z7665,(R u68 Z169 68)⟩,⟨(R u121 Z1270 121),(R (R (R Z4916 u15 15) u79 79) u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u104 Z2080 104),Z5486,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R (R Z2884 u40 40) u64 64),Z6458,(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1406 32),(R (R Z5007 u15 15) u79 79),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2295,(R Z5715 u106 106),Z2295,Z2295⟩,⟨(R u121 Z3036 121),Z6736,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4248 u87 87),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1611 32),(R Z5131 u86 86),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2490,Z5837,Z2490,Z2490⟩,⟨Z3293,Z7109,Z3293,Z3293⟩⟩,⟨⟨(R u4 Z986 4),(R Z4516 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),(R Z5309 u87 87),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2721 53),Z6162,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3505,Z7445,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3531,(R Z7452 u64 64),(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),(R Z4558 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,Z5326,Z1871,Z1871⟩,⟨(R u53 Z2726 53),Z6182,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3778,(R Z7681 u64 64),(R u68 Z174 68)⟩,⟨(R u121 Z1279 121),(R (R (R Z4922 u15 15) u79 79) u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),Z5501,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u104 Z2897 104),Z6482,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z450,(R (R Z4092 u15 15) u79 79),Z450,Z450⟩,⟨(R u124 Z1429 124),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2332,Z5724,Z2332,Z2332⟩,⟨(R u121 Z3041 121),Z6790,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4260,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u32 Z1620 32),(R (R Z5149 u86 86) u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R Z2503 u110 110),Z5845,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u124 Z3302 124),(R Z7117 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3586,Z7510,(R u65 Z30 65)⟩,⟨(R (R Z1070 u86 86) u87 87),Z4618,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u46 Z1933 46),(R Z5373 u106 106),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u117 Z2748 117),Z6262,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z228,Z3828,Z7736,Z228⟩,⟨Z1322,(R (R Z4943 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2189,(R Z5547 u106 106),Z2189,Z2189⟩,⟨(R u57 Z2927 57),Z6534,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4124 u86 86) u87 87),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1481,(R (R Z5032 u15 15) u79 79),Z1481,Z1481⟩,⟨(R u46 Z2362 46),(R Z5760 u106 106),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u124 Z3098 124),(R Z6847 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u65 Z843 65),Z4322,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1729,(R Z5186 u86 86),Z1729,Z1729⟩,⟨Z2598,Z5974,Z2598,Z2598⟩,⟨Z3353,Z7192,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3635,Z7586,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1146,Z4690,Z1146,Z1146⟩,⟨(R u104 Z2005 104),Z5403,(R u104 Z2005 104),(R u104 Z2005 104)⟩,⟨(R u117 Z2781 117),(R Z6348 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3876,(R Z7781 u64 64),(R u4 Z335 4)⟩,⟨Z1347,(R (R Z4964 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2228,Z5586,Z2228,Z2228⟩,⟨(R u121 Z2943 121),Z6570,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4172 u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1511 32),(R (R Z5053 u15 15) u79 79),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2428,(R Z5784 u106 106),Z2428,Z2428⟩,⟨Z3158,Z6973,Z3158,Z3158⟩⟩,⟨⟨(R Z911 u86 86),Z4388,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1776,(R Z5263 u87 87),Z1776,Z1776⟩,⟨Z2648,Z6042,Z2648,Z2648⟩,⟨Z3417,Z7334,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3727,Z7650,(R u4 Z158 4)⟩,⟨(R (R (R Z1232 u86 86) u87 87) u96 96),Z4732,(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z1232 u86 86) u87 87) u96 96)⟩,⟨(R u104 Z2066 104),Z5455,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u117 Z2833 117),Z6412,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z387,(R (R Z4058 u15 15) u79 79),Z387,Z387⟩,⟨Z1381,(R (R Z4994 u15 15) u79 79),Z1381,Z1381⟩,⟨Z2264,Z5686,Z2264,Z2264⟩,⟨Z2999,(R Z6652 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z632 78),(R Z4218 u87 87),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1564,(R Z5090 u86 86),Z1564,Z1564⟩,⟨Z2454,Z5818,Z2454,Z2454⟩,⟨Z3244,Z7038,Z3244,Z3244⟩⟩,⟨⟨(R Z966 u87 87),Z4484,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u4 Z1822 4),(R Z5291 u87 87),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2691 u60 60),Z6114,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3477,Z7427,Z3477,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3540,Z7465,(R u1 Z16 1)⟩,⟨(R u68 Z1010 68),(R Z4567 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1885 53),Z5331,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2735 53),Z6198,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3792,Z7688,(R u1 Z182 1)⟩,⟨Z1299,(R (R (R (R Z4927 u15 15) u79 79) u87 87) u106 106),Z1299,Z1299⟩,⟨(R u121 Z2125 121),(R Z5522 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u104 Z2902 104),(R Z6491 u64 64),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z464,(R (R Z4101 u15 15) u79 79),Z464,Z464⟩,⟨(R Z1441 u96 96),(R (R (R Z5017 u15 15) u79 79) u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2344 u110 110),Z5731,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u124 Z3086 124),(R Z6805 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4276 u106 106),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1659,(R (R Z5156 u86 86) u106 106),Z1659,Z1659⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5852,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3317,Z7129,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,Z7522,(R u65 Z34 65)⟩,⟨Z1090,Z4628,Z1090,Z1090⟩,⟨(R u104 Z1954 104),(R Z5380 u106 106),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2753,Z6298,Z2753,Z2753⟩⟩,⟨⟨(R Z254 u14 14),Z3833,Z7743,(R Z254 u14 14)⟩,⟨Z1329,(R (R Z4948 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2207,Z5557,Z2207,Z2207⟩,⟨(R u121 Z2931 121),Z6542,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4132 u86 86),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1495,(R (R Z5037 u15 15) u79 79),Z1495,Z1495⟩,⟨Z2401,(R Z5764 u106 106),Z2401,Z2401⟩,⟨(R u124 Z3102 124),Z6905,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u65 Z854 65),Z4344,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1737,(R Z5204 u87 87),Z1737,Z1737⟩,⟨Z2607,Z5989,Z2607,Z2607⟩,⟨Z3372,Z7229,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3642,Z7602,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1182,Z4702,Z1182,Z1182⟩,⟨(R u104 Z2011 104),Z5410,(R u104 Z2011 104),(R u104 Z2011 104)⟩,⟨(R u117 Z2787 117),Z6361,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3880,(R Z7795 u64 64),(R u4 Z346 4)⟩,⟨Z1359,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1359,Z1359⟩,⟨Z2234,(R Z5665 u106 106),Z2234,Z2234⟩,⟨(R u57 Z2951 57),(R Z6598 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4184 u86 86),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u78 Z1532 78),(R (R Z5065 u86 86) u87 87),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2433,Z5792,Z2433,Z2433⟩,⟨(R Z3205 u110 110),Z6980,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R Z916 u86 86),Z4404,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1789,(R (R Z5269 u87 87) u106 106),Z1789,Z1789⟩,⟨Z2660,Z6058,Z2660,Z2660⟩,⟨Z3424,Z7353,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3733,Z7655,(R u68 Z162 68)⟩,⟨(R u57 Z1239 57),(R (R (R Z4909 u15 15) u79 79) u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 Z2071 104),(R Z5464 u106 106),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u117 Z2844 117),Z6430,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4066 u15 15) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,(R (R Z4998 u15 15) u79 79),Z1389,Z1389⟩,⟨Z2273,Z5692,Z2273,Z2273⟩,⟨(R u57 Z3013 57),(R Z6688 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4228 u87 87),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1592,(R Z5107 u86 86),Z1592,Z1592⟩,⟨(R u46 Z2467 46),Z5823,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3258,Z7070,Z3258,Z3258⟩⟩,⟨⟨Z970,Z4498,Z970,Z970⟩,⟨(R u4 Z1834 4),(R Z5296 u87 87),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2697 124),Z6129,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3491,(R Z7433 u64 64),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,Z7490,(R u65 Z22 65)⟩,⟨(R u68 Z1016 68),(R Z4583 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1909 117),Z5336,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2739 117),Z6222,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3799,(R Z7696 u64 64),(R u65 Z207 65)⟩,⟨Z1310,(R (R (R Z4932 u15 15) u79 79) u87 87),Z1310,Z1310⟩,⟨(R u46 Z2143 46),Z5528,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z2907,Z6498,Z2907,Z2907⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4108 u15 15) u79 79),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1470,(R (R Z5022 u15 15) u79 79),Z1470,Z1470⟩,⟨(R u46 Z2349 46),Z5738,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u124 Z3090 124),Z6820,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4294,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u65 Z1694 65),(R Z5170 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5862,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3325,Z7140,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3613,(R Z7545 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1098,Z4650,Z1098,Z1098⟩,⟨(R u104 Z1966 104),Z5388,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u53 Z2757 53),Z6310,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3841,(R Z7753 u64 64),(R Z277 u86 86)⟩,⟨Z1336,(R (R Z4954 u15 15) u79 79),Z1336,Z1336⟩,⟨Z2217,Z5565,Z2217,Z2217⟩,⟨(R u121 Z2935 121),Z6557,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4150 u86 86) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1499,(R (R Z5042 u15 15) u79 79),Z1499,Z1499⟩,⟨Z2406,(R Z5769 u106 106),Z2406,Z2406⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6936,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z875,Z4356,Z875,Z875⟩,⟨Z1750,(R Z5221 u87 87),Z1750,Z1750⟩,⟨Z2611,Z6010,Z2611,Z2611⟩,⟨Z3378,Z7248,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3651,Z7634,(R u4 Z147 4)⟩,⟨(R u32 Z1190 32),Z4708,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2029,Z5419,Z2029,Z2029⟩,⟨(R u53 Z2809 53),Z6382,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3884,(R Z7826 u64 64),(R u68 Z366 68)⟩,⟨Z1370,(R (R Z4973 u15 15) u79 79),Z1370,Z1370⟩,⟨Z2238,(R Z5671 u106 106),Z2238,Z2238⟩,⟨(R u57 Z2955 57),Z6618,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4194 u87 87),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5074 u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2441,Z5798,Z2441,Z2441⟩,⟨(R Z3209 u110 110),(R Z7000 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z938,Z4418,Z938,Z938⟩,⟨Z1803,(R (R Z5275 u87 87) u106 106),Z1803,Z1803⟩,⟨Z2666,Z6074,Z2666,Z2666⟩,⟨Z3441,Z7400,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3750,Z7660,(R u68 Z166 68)⟩,⟨(R u57 Z1254 57),(R (R (R Z4913 u15 15) u79 79) u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u104 Z2077 104),Z5476,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R Z2881 u64 64),Z6450,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4078 u15 15) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,(R (R Z5003 u15 15) u79 79),Z1393,Z1393⟩,⟨(R u124 Z2285 124),Z5704,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6719,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4238 u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z5114 u86 86),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2487,Z5831,Z2487,Z2487⟩,⟨Z3263,Z7086,Z3263,Z3263⟩⟩,⟨⟨(R u4 Z980 4),Z4509,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),(R Z5302 u87 87),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 Z2709 124),Z6142,(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3500,Z7442,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3581,Z7502,(R u65 Z26 65)⟩,⟨(R u53 Z1032 53),Z4592,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1917 117),Z5359,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2743 117),Z6246,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3806,Z7724,(R u65 Z214 65)⟩,⟨Z1316,(R (R Z4938 u15 15) u79 79),Z1316,Z1316⟩,⟨(R u46 Z2153 46),Z5540,(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨(R u57 Z2918 57),Z6526,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z517,(R (R Z4116 u15 15) u79 79),Z517,Z517⟩,⟨Z1474,(R (R Z5028 u15 15) u79 79),Z1474,Z1474⟩,⟨(R u46 Z2354 46),(R Z5755 u106 106),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u124 Z3094 124),Z6827,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z811,Z4310,Z811,Z811⟩,⟨Z1706,(R Z5176 u86 86),Z1706,Z1706⟩,⟨Z2580,Z5958,Z2580,Z2580⟩,⟨Z3339,(R Z7157 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3619,Z7576,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1102,Z4674,Z1102,Z1102⟩,⟨Z1992,Z5396,Z1992,Z1992⟩,⟨(R u53 Z2761 53),Z6330,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3868,(R Z7767 u64 64),(R Z329 u79 79)⟩,⟨Z1340,(R (R Z4959 u15 15) u79 79),Z1340,Z1340⟩,⟨Z2222,Z5571,Z2222,Z2222⟩,⟨(R u121 Z2939 121),Z6564,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4160 u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1504 32),(R (R Z5047 u15 15) u79 79),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2413,(R Z5775 u106 106),Z2413,Z2413⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6964,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z888,Z4368,Z888,Z888⟩,⟨(R Z1763 u106 106),(R (R Z5248 u87 87) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2634,(R Z6028 u64 64),Z2634,Z2634⟩,⟨Z3386,(R Z7256 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3710,Z7643,(R u4 Z154 4)⟩,⟨(R u32 Z1197 32),Z4718,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u104 Z2061 104),Z5424,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u53 Z2819 53),Z6402,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R (R (R Z4050 u15 15) u79 79) u86 86),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1375,(R (R Z4978 u15 15) u79 79),Z1375,Z1375⟩,⟨Z2242,Z5681,Z2242,Z2242⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6634,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z619,(R Z4206 u87 87),Z619,Z619⟩,⟨(R u32 Z1557 32),(R Z5081 u86 86),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2450 u79 79),Z5809,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R Z3234 u64 64),(R Z7021 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z943,Z4480,Z943,Z943⟩,⟨Z1815,(R Z5285 u87 87),Z1815,Z1815⟩,⟨Z2673,(R Z6098 u64 64),Z2673,Z2673⟩,⟨Z3469,Z7423,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3762,(R Z7666 u64 64),(R u68 Z170 68)⟩,⟨(R u121 Z1271 121),(R (R (R Z4917 u15 15) u79 79) u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u104 Z2081 104),Z5487,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R (R Z2885 u40 40) u64 64),Z6462,(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4088 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1418 u60 60),(R (R Z5008 u15 15) u79 79),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u46 Z2299 46),Z5717,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 Z3037 121),Z6740,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4250 u87 87),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1612 32),(R Z5133 u86 86),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u104 Z2497 104),Z5838,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u124 Z3295 124),Z7110,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u4 Z987 4),Z4518,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),(R Z5312 u87 87),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2722 53),(R Z6166 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3506,Z7446,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3534,Z7456,(R u1 Z13 1)⟩,⟨(R u68 Z1004 68),(R Z4560 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1874 53),Z5328,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2728 53),Z6186,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z175,Z3780,Z7685,Z175⟩,⟨(R u121 Z1280 121),(R (R (R Z4923 u15 15) u79 79) u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),Z5502,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2898,Z6486,Z2898,Z2898⟩⟩,⟨⟨Z456,(R (R Z4094 u15 15) u79 79),Z456,Z456⟩,⟨(R u124 Z1430 124),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2334,Z5725,Z2334,Z2334⟩,⟨(R u124 Z3083 124),(R Z6792 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4266,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u32 Z1623 32),(R (R Z5150 u86 86) u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5846,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3304,Z7119,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3587,(R Z7511 u64 64),(R u65 Z31 65)⟩,⟨Z1079,Z4620,Z1079,Z1079⟩,⟨(R u46 Z1942 46),(R Z5375 u106 106),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2749 117),Z6274,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3829,Z7738,(R Z249 u14 14)⟩,⟨Z1325,(R (R Z4944 u15 15) u79 79),Z1325,Z1325⟩,⟨Z2194,(R Z5549 u106 106),Z2194,Z2194⟩,⟨(R u57 Z2928 57),Z6537,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4126 u86 86),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1485,(R (R Z5034 u15 15) u79 79),Z1485,Z1485⟩,⟨(R u46 Z2365 46),(R Z5761 u106 106),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u124 Z3099 124),(R Z6855 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u65 Z845 65),Z4324,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1734,(R Z5188 u86 86),Z1734,Z1734⟩,⟨Z2599,Z5978,Z2599,Z2599⟩,⟨Z3355,(R Z7201 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3637,(R Z7587 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1151,Z4692,Z1151,Z1151⟩,⟨(R u104 Z2008 104),Z5404,(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u117 Z2782 117),Z6350,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3877,Z7788,(R u4 Z339 4)⟩,⟨Z1348,(R (R Z4965 u15 15) u79 79),Z1348,Z1348⟩,⟨Z2230,Z5655,Z2230,Z2230⟩,⟨(R u121 Z2944 121),Z6574,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4174 u86 86),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1513 32),(R (R Z5056 u15 15) u79 79),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2429,(R Z5785 u106 106),Z2429,Z2429⟩,⟨(R Z3180 u64 64),Z6974,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z913 u86 86),Z4396,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1782,(R Z5264 u87 87),Z1782,Z1782⟩,⟨Z2649,Z6046,Z2649,Z2649⟩,⟨Z3418,Z7335,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3729,(R Z7651 u64 64),(R u68 Z159 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R (R (R Z4904 u15 15) u79 79) u86 86) u87 87),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u104 Z2067 104),Z5456,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u117 Z2834 117),Z6414,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4060 u15 15) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,(R (R Z4995 u15 15) u79 79),Z1384,Z1384⟩,⟨(R Z2266 u60 60),Z5687,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 Z3010 57),Z6678,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4220 u87 87),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1566,(R Z5101 u86 86),Z1566,Z1566⟩,⟨(R u46 Z2455 46),Z5819,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3245,Z7042,Z3245,Z3245⟩⟩,⟨⟨Z967,Z4486,Z967,Z967⟩,⟨(R u4 Z1827 4),(R Z5292 u87 87),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2692 u60 60),Z6118,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3481,Z7429,Z3481,Z3481⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,(R Z7467 u64 64),(R u1 Z18 1)⟩,⟨(R u68 Z1012 68),(R Z4568 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1887 53),Z5332,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2736 53),Z6202,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3793,Z7692,(R u1 Z186 1)⟩,⟨Z1300,(R (R (R Z4928 u15 15) u79 79) u87 87),Z1300,Z1300⟩,⟨(R u121 Z2126 121),Z5524,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2903,(R Z6492 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4102 u15 15) u79 79),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1447,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1447,Z1447⟩,⟨(R Z2345 u110 110),Z5734,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u124 Z3087 124),Z6806,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z758,Z4286,Z758,Z758⟩,⟨(R u1 Z1663 1),(R Z5165 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5855,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3319,Z7132,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3594,Z7528,Z35⟩,⟨Z1093,Z4636,Z1093,Z1093⟩,⟨Z1957,(R Z5381 u106 106),Z1957,Z1957⟩,⟨(R u53 Z2754 53),Z6302,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z256 78),Z3835,(R Z7747 u64 64),(R u78 Z256 78)⟩,⟨Z1330,(R (R Z4950 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2210,Z5559,Z2210,Z2210⟩,⟨(R u121 Z2932 121),Z6544,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z546,(R Z4134 u86 86),Z546,Z546⟩,⟨Z1496,(R (R Z5038 u15 15) u79 79),Z1496,Z1496⟩,⟨Z2402,(R Z5766 u106 106),Z2402,Z2402⟩,⟨(R u124 Z3103 124),Z6910,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z859,Z4346,Z859,Z859⟩,⟨Z1738,(R Z5207 u87 87),Z1738,Z1738⟩,⟨Z2608,Z5994,Z2608,Z2608⟩,⟨Z3373,Z7230,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3644,(R Z7604 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1184 32),Z4704,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u104 Z2012 104),Z5411,(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨Z2806,Z6362,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z351 4),Z3881,(R Z7796 u64 64),(R u4 Z351 4)⟩,⟨Z1363,(R (R Z4970 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2235,(R Z5666 u106 106),Z2235,Z2235⟩,⟨(R u57 Z2952 57),(R Z6600 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4186 u86 86),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1533,(R (R Z5066 u86 86) u87 87),Z1533,Z1533⟩,⟨Z2435,Z5794,Z2435,Z2435⟩,⟨Z3206,(R Z6981 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z917,Z4406,Z917,Z917⟩,⟨Z1791,(R (R Z5270 u87 87) u106 106),Z1791,Z1791⟩,⟨Z2661,Z6061,Z2661,Z2661⟩,⟨Z3425,(R Z7361 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3735,Z7657,(R u68 Z163 68)⟩,⟨(R u57 Z1242 57),(R (R (R Z4910 u15 15) u79 79) u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 Z2072 104),(R Z5468 u106 106),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u117 Z2846 117),Z6442,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4068 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,(R (R Z5000 u15 15) u79 79),Z1390,Z1390⟩,⟨(R u124 Z2274 124),Z5694,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 Z3014 57),(R Z6710 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4230 u87 87),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z5108 u86 86),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R (R Z2479 u40 40) u64 64),Z5824,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3259,Z7071,Z3259,Z3259⟩⟩,⟨⟨(R u4 Z973 4),Z4500,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),(R Z5297 u87 87),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u124 Z2703 124),Z6130,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3493,Z7434,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,Z7492,(R u65 Z23 65)⟩,⟨Z1018,(R Z4584 u106 106),Z1018,Z1018⟩,⟨(R u117 Z1911 117),Z5338,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2740 117),Z6226,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3800,Z7702,(R u65 Z208 65)⟩,⟨Z1313,(R (R (R Z4933 u15 15) u79 79) u87 87),Z1313,Z1313⟩,⟨(R u46 Z2147 46),Z5531,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z2914 57),Z6502,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z493,(R (R Z4113 u15 15) u79 79),Z493,Z493⟩,⟨Z1471,(R (R Z5024 u15 15) u79 79),Z1471,Z1471⟩,⟨(R u46 Z2350 46),Z5749,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u124 Z3091 124),Z6821,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u78 Z797 78),Z4298,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1698 65),(R Z5171 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z5868,Z2560,Z2560⟩,⟨Z3331,Z7143,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3614,Z7567,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1099,Z4652,Z1099,Z1099⟩,⟨Z1969,Z5389,Z1969,Z1969⟩,⟨(R u53 Z2758 53),Z6314,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3854,Z7760,(R Z302 u15 15)⟩,⟨Z1337,(R (R Z4955 u15 15) u79 79),Z1337,Z1337⟩,⟨Z2219,Z5566,Z2219,Z2219⟩,⟨(R u121 Z2936 121),Z6558,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4152 u86 86) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1500,(R (R Z5043 u15 15) u79 79),Z1500,Z1500⟩,⟨Z2407,(R Z5770 u106 106),Z2407,Z2407⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6945 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z882,Z4362,Z882,Z882⟩,⟨(R Z1760 u106 106),(R Z5223 u87 87),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2613,Z6018,Z2613,Z2613⟩,⟨Z3382,Z7250,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3682,Z7640,(R u4 Z149 4)⟩,⟨(R u32 Z1191 32),Z4714,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u104 Z2058 104),Z5420,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u53 Z2810 53),Z6394,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3885,(R Z7831 u64 64),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1372,(R (R Z4974 u15 15) u79 79),Z1372,Z1372⟩,⟨Z2239,Z5673,Z2239,Z2239⟩,⟨(R u57 Z2956 57),Z6622,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4196 u87 87),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1553,(R Z5076 u86 86),Z1553,Z1553⟩,⟨Z2444,Z5800,Z2444,Z2444⟩,⟨Z3211,Z7006,Z3211,Z3211⟩⟩,⟨⟨Z940,(R Z4474 u106 106),Z940,Z940⟩,⟨Z1808,(R (R Z5276 u87 87) u106 106),Z1808,Z1808⟩,⟨Z2667,Z6082,Z2667,Z2667⟩,⟨Z3443,Z7401,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3756,Z7662,(R u68 Z167 68)⟩,⟨(R u121 Z1265 121),(R (R (R Z4914 u15 15) u79 79) u86 86),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u104 Z2078 104),Z5479,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R Z2882 u40 40),Z6453,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4080 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1394,(R (R Z5004 u15 15) u79 79),Z1394,Z1394⟩,⟨(R u124 Z2287 124),Z5707,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6730 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4240 u87 87),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R Z5128 u86 86) u106 106),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R u104 Z2488 104),Z5833,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨(R u124 Z3291 124),Z7107,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u4 Z982 4),Z4510,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),(R Z5305 u87 87),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 Z2710 124),Z6150,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3501,(R Z7443 u64 64),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3582,Z7503,(R u65 Z27 65)⟩,⟨(R u53 Z1038 53),Z4594,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1919,Z5362,Z1919,Z1919⟩,⟨(R u117 Z2744 117),Z6250,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3823,(R Z7731 u64 64),(R u65 Z218 65)⟩,⟨Z1317,(R (R Z4940 u15 15) u79 79),Z1317,Z1317⟩,⟨(R u46 Z2154 46),(R Z5542 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z2920 57),(R Z6530 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4118 u15 15) u79 79),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1475,(R (R Z5029 u15 15) u79 79),Z1475,Z1475⟩,⟨(R u46 Z2356 46),(R Z5756 u106 106),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u124 Z3095 124),(R Z6828 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u1 Z814 1),Z4312,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R Z5177 u86 86),Z1712,Z1712⟩,⟨Z2581,Z5962,Z2581,Z2581⟩,⟨Z3341,(R Z7166 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3620,(R Z7577 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1134,Z4676,Z1134,Z1134⟩,⟨Z1995,Z5399,Z1995,Z1995⟩,⟨(R u53 Z2762 53),Z6338,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z3873,(R Z7768 u64 64),(R (R Z332 u79 79) u87 87)⟩,⟨Z1341,(R (R Z4960 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2224,Z5575,Z2224,Z2224⟩,⟨(R u121 Z2940 121),(R Z6565 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4164 u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1505,(R (R Z5049 u15 15) u79 79),Z1505,Z1505⟩,⟨Z2415,(R Z5778 u106 106),Z2415,Z2415⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6968,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z892,Z4374,Z892,Z892⟩,⟨(R Z1764 u106 106),(R Z5257 u87 87),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2635,Z6030,Z2635,Z2635⟩,⟨Z3412,Z7263,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3719,Z7644,(R u4 Z155 4)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),Z4719,(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨(R u104 Z2062 104),Z5430,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u53 Z2820 53),Z6406,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4052 u15 15) u79 79) u86 86),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1376,(R (R Z4991 u15 15) u79 79),Z1376,Z1376⟩,⟨Z2243,Z5682,Z2243,Z2243⟩,⟨(R u121 Z2977 121),Z6642,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4210 u87 87),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1558 32),(R Z5084 u86 86),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2451 u79 79),Z5810,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨(R Z3235 u64 64),(R Z7030 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z945,Z4481,Z945,Z945⟩,⟨Z1816,(R Z5286 u87 87),Z1816,Z1816⟩,⟨Z2678,(R Z6100 u64 64),Z2678,Z2678⟩,⟨Z3470,Z7424,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3763,Z7671,(R u68 Z171 68)⟩,⟨(R u121 Z1274 121),(R (R (R Z4919 u15 15) u79 79) u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u104 Z2082 104),Z5493,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u104 Z2891 104),Z6463,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4089 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1422,(R (R Z5010 u15 15) u79 79),Z1422,Z1422⟩,⟨(R u46 Z2304 46),Z5718,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u121 Z3038 121),Z6752,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4252 u87 87),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1614 32),(R Z5134 u86 86),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u104 Z2498 104),Z5839,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u124 Z3296 124),Z7111,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u4 Z989 4),Z4524,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5316,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2723 53),(R Z6168 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3527,Z7448,Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35739 ok35739)
