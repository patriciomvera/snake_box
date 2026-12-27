import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s29880 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408255) (lf 1153035866970128452) (lf 90117)) (node (lf 8486285992611741450374) (lf 12214255668) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027415695) (lf 140752723378208) (lf 14027415695) (lf 14027415695)) (node (lf 9445818464106941382832) (lf 1153022669609173012) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1646725) (lf 126452763508788) (lf 1646725) (lf 1646725)) (node (lf 62125695672361) (lf 1144014369366966326) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106587207) (lf 1022438074980466758) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775456473) (lf 8117423158830949711894) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403111059) (lf 1117012563281772634) (lf 10403111059) (lf 10403111059)) (node (lf 16711622809) (lf 17046683748) (lf 16711622809) (lf 16711622809)) (node (lf 6376087639) (lf 1153018271025725452) (lf 6376087639) (lf 6376087639)) (node (lf 3326221) (lf 7674584212968361459744) (lf 3326221) (lf 3326221))) (node (node (lf 1319053) (lf 475180) (lf 1319053) (lf 1319053)) (node (lf 15503777987) (lf 1022399588717477908) (lf 15503777987) (lf 15503777987)) (node (lf 811083) (lf 1153011674090078222) (lf 811083) (lf 811083)) (node (lf 3342663) (lf 7674728330355460833316) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1138823) (lf 112159246352428) (lf 1153049062854688862) (lf 1138823)) (node (lf 11879653543) (lf 16107044916) (lf 11879653543) (lf 11879653543)) (node (lf 1071978771065159822) (lf 1022418281623388198) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2056439) (lf 7674539171474529533974) (lf 2056439) (lf 2056439))) (node (node (lf 10403045515) (lf 1035927978913873974) (lf 10403045515) (lf 10403045515)) (node (lf 12282388643) (lf 136347495727162) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631447) (lf 1022439175968505948) (lf 122609976631447) (lf 122609976631447)) (node (lf 1040507) (lf 8191345243114743496726) (lf 1040507) (lf 1040507))) (node (node (lf 84023517546404981246148614) (lf 1106044) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8523341871) (lf 136347764326500) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076771388835266596) (lf 5534689832924518449166) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522847) (lf 1153018272367902752) (lf 3522847) (lf 3522847))) (node (node (lf 6375858209) (lf 17046683692) (lf 6375858209) (lf 6375858209)) (node (lf 14027399367) (lf 1022401787874983958) (lf 14027399367) (lf 14027399367)) (node (lf 2056363) (lf 7969849201842958352398) (lf 2056363) (lf 2056363)) (node (lf 3440987) (lf 7231952435987167510576) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1220741) (lf 139646903238700) (lf 1220741) (lf 1220741)) (node (lf 95668988559498) (lf 1144050653250650164) (lf 95668988559498) (lf 95668988559498)) (node (lf 1728595) (lf 1022438073504071728) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 1153009475603660822) (lf 8389566517) (lf 8389566517))) (node (node (lf 96216999387275) (lf 131950321729594) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015777091763) (lf 139651667968076) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711885015) (lf 6493920523659648335884) (lf 16711885015) (lf 16711885015)) (node (lf 141304358953151) (lf 1153011674895384602) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 3825475609) (lf 126452159528965) (lf 3825475609) (lf 3825475609)) (node (lf 1515697) (lf 1022413881831981068) (lf 1515697) (lf 1515697)) (node (lf 62129454243941) (lf 7969669057857863204878) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457325) (lf 8560172043696106668064) (lf 3457325) (lf 3457325))) (node (node (lf 1335331) (lf 100067235512366) (lf 1335331) (lf 1335331)) (node (lf 1794251) (lf 1022405086678351898) (lf 1794251) (lf 1794251)) (node (lf 8523751535) (lf 6493929535256949604372) (lf 8523751535) (lf 8523751535)) (node (lf 3228009) (lf 8117504237917893689392) (lf 3228009) (lf 3228009)))) (node (node (node (lf 598021) (lf 1080959577006932014) (lf 598021) (lf 598021)) (node (lf 131403519221903) (lf 9150548930943806783542) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832836805) (lf 1022431477373730878) (lf 14832836805) (lf 14832836805)) (node (lf 16712130775) (lf 7231916392896497319958) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805715087) (lf 1144026464464650316) (lf 10805715087) (lf 10805715087)) (node (lf 9076626847213796245654) (lf 1035945568885309526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 7010483400919983849484) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162371) (lf 8560145018799807512602) (lf 3162371) (lf 3162371))) (node (node (lf 14698111123) (lf 1144009971319816236) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 1022405085873045518) (lf 1613893) (lf 1613893)) (node (lf 136904835915977) (lf 6493974567954688507918) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391803) (lf 1153043561135718432) (lf 3391803) (lf 3391803))) (node (node (lf 11275640964) (lf 11677761582) (lf 11275640964) (lf 11275640964)) (node (lf 121509793849485) (lf 140752723329050) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129722695729) (lf 8191075026037589147668) (lf 62129722695729) (lf 62129722695729)) (node (lf 3252619) (lf 8560289150480558047288) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286727) (lf 95666437472263) (lf 8560226107782356140102) (lf 286727)) (node (lf 1384489) (lf 119852807700532) (lf 1384489) (lf 1384489)) (node (lf 16040845521) (lf 1022418281489170468) (lf 16040845521) (lf 16040845521)) (node (lf 958515) (lf 1153025968144105492) (lf 958515) (lf 958515))) (node (node (lf 1384601) (lf 8926494772) (lf 1384601) (lf 1384601)) (node (lf 11216124826914795094032) (lf 117654455763002) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232775720983) (lf 140754334302278) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905641107641) (lf 7305793441184017317910) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14161240211) (lf 819205) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957843482) (lf 139653412798566) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 17114587355) (lf 7231979437793722482700) (lf 17114587355) (lf 17114587355)) (node (lf 3293455) (lf 6789149504627947126816) (lf 3293455) (lf 3293455))) (node (node (lf 1810581) (lf 13690830892) (lf 1810581) (lf 1810581)) (node (lf 1646665) (lf 1022408384810631188) (lf 1646665) (lf 1646665)) (node (lf 1958125) (lf 7010555459613533536270) (lf 1958125) (lf 1958125)) (node (lf 3293521) (lf 1153043561404153892) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1335435) (lf 1105964) (lf 1335435) (lf 1335435)) (node (lf 12416524453) (lf 126450683117620) (lf 12416524453) (lf 12416524453)) (node (lf 1513271052884082760) (lf 1022431475763118118) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 2056419) (lf 1153006177068728342) (lf 2056419) (lf 2056419))) (node (node (lf 13624369291) (lf 100064484622390) (lf 13624369291) (lf 13624369291)) (node (lf 64325255864341) (lf 1144046255204073530) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116066455) (lf 140752723886174) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056411) (lf 1153049058022850582) (lf 2056411) (lf 2056411))) (node (node (lf 963853893275631750) (lf 126450683117573) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 140200551833775) (lf 1117019159747559526) (lf 140200551833775) (lf 140200551833775)) (node (lf 108203214782563847118798886) (lf 7010429358823966933006) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326241) (lf 8191183119025716002848) (lf 3326241) (lf 3326241))) (node (node (lf 4228079631) (lf 126452159529004) (lf 4228079631) (lf 4228079631)) (node (lf 14564270277) (lf 1022413882503069718) (lf 14564270277) (lf 14564270277)) (node (lf 7584194661) (lf 1153025967741452302) (lf 7584194661) (lf 7584194661)) (node (lf 3342685) (lf 1153022671488221232) (lf 3342685) (lf 3342685)))) (node (node (node (lf 122887) (lf 819750798618968110) (lf 122887) (lf 122887)) (node (lf 1433647) (lf 981884780365168694) (lf 1433647) (lf 1433647)) (node (lf 1794259) (lf 140754334122032) (lf 1794259) (lf 1794259)) (node (lf 8523817079) (lf 8117306065240637866006) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187857) (lf 9060712506) (lf 1187857) (lf 1187857)) (node (lf 135802505339063) (lf 112158508351564) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711884953) (lf 6789077436038792790028) (lf 16711884953) (lf 16711884953)) (node (lf 140204310257855) (lf 7231916395095520575514) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10805780631) (lf 1144040757645852679) (lf 10805780631) (lf 10805780631)) (node (lf 2105521) (lf 1022425976460066828) (lf 2105521) (lf 2105521)) (node (lf 62129454243913) (lf 1153003977508569102) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260721) (lf 8560181050895361425440) (lf 3260721) (lf 3260721))) (node (node (lf 12013838499) (lf 11677417518) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 1022413882771505178) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 8191029990041315360788) (lf 8523735087) (lf 8523735087)) (node (lf 3539307) (lf 1153042462697816112) (lf 3539307) (lf 3539307)))) (node (node (node (lf 335897) (lf 1144009971790233646) (lf 335897) (lf 335897)) (node (lf 105015105872015) (lf 981884782647132214) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564237461) (lf 140752723623998) (lf 14564237461) (lf 14564237461)) (node (lf 17114783927) (lf 1153018271696814102) (lf 17114783927) (lf 17114783927))) (node (node (lf 11879456909) (lf 14362402902) (lf 11879456909) (lf 11879456909)) (node (lf 31339772813353) (lf 9150621006130030886998) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224362949183415074970) (lf 8191075021639542636556) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3383707) (lf 7969930273233320935450) (lf 3383707) (lf 3383707))) (node (node (lf 10805797005) (lf 117653515960364) (lf 10805797005) (lf 10805797005)) (node (lf 97926681079912863791333380) (lf 1022413881966198798) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117024664621465800) (lf 7305631307199385174030) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3522875) (lf 6789194542823244169252) (lf 3522875) (lf 3522875))) (node (node (lf 88859811084653856798556166) (lf 139649654702126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301325) (lf 1022413883174158368) (lf 121510062301325) (lf 121510062301325)) (node (lf 13577312605488510795824) (lf 7674584206371291693076) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3449251) (lf 7674737351848366751806) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548875) (lf 136348368306183) (lf 1153049061244076102) (lf 548875)) (node (lf 7046766631) (lf 8321974324) (lf 7046766631) (lf 7046766631)) (node (lf 13624729743) (lf 1022431475628900388) (lf 13624729743) (lf 13624729743)) (node (lf 811059) (lf 8560226080294565445652) (lf 811059) (lf 811059))) (node (node (lf 1138699) (lf 918834388467810358) (lf 1138699) (lf 1138699)) (node (lf 16174686383) (lf 119855089664058) (lf 16174686383) (lf 16174686383)) (node (lf 122610110882003) (lf 1044959922079203408) (lf 122610110882003) (lf 122610110882003)) (node (lf 136904835801273) (lf 1153029266813255702) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10182836929063844724740) (lf 15436128358) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638576148527) (lf 139654620758136) (lf 34638576148527) (lf 34638576148527)) (node (lf 827491) (lf 8191237151226128269324) (lf 827491) (lf 827491)) (node (lf 3277077) (lf 1153012774809681952) (lf 3277077) (lf 3277077))) (node (node (lf 2214813711) (lf 1144026463994478636) (lf 2214813711) (lf 2214813711)) (node (lf 7047028807) (lf 1022424877485293588) (lf 7047028807) (lf 7047028807)) (node (lf 1941675) (lf 7010591488410552565774) (lf 1941675) (lf 1941675)) (node (lf 3490135) (lf 1153018272770555942) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597603) (lf 126452763508780) (lf 1597603) (lf 1597603)) (node (lf 15637881001) (lf 1080990361923141684) (lf 15637881001) (lf 15637881001)) (node (lf 1513271052884049936) (lf 140752723427366) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 1859763) (lf 6789122477532624715798) (lf 1859763) (lf 1859763))) (node (node (lf 81000834017446539126980612) (lf 112159112134714) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1499191) (lf 119860458373196) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 5682236762817187397644) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020088513050675347548) (lf 7231844337501482516506) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1253401) (lf 131948912345095) (lf 1253401) (lf 1253401)) (node (lf 1564833) (lf 1144050653250683000) (lf 1564833) (lf 1564833)) (node (lf 128108608413863) (lf 5903633721598635327502) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309861) (lf 7305766425083811184672) (lf 3309861) (lf 3309861))) (node (node (lf 6375530511) (lf 1144050653250650156) (lf 6375530511) (lf 6375530511)) (node (lf 15638143177) (lf 1022431474689376278) (lf 15638143177) (lf 15638143177)) (node (lf 8389501029) (lf 1153040261392826382) (lf 8389501029) (lf 8389501029)) (node (lf 3391845) (lf 1153025970023153712) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1171591) (lf 963865986695086126) (lf 1171591) (lf 1171591)) (node (lf 34637770711055) (lf 100063880101942) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134467) (lf 1022431476971077688) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 6494001593950499291158) (lf 8523800679) (lf 8523800679))) (node (node (lf 5435957263) (lf 13690830855) (lf 5435957263) (lf 5435957263)) (node (lf 105015642841239) (lf 119861129461846) (lf 105015642841239) (lf 105015642841239)) (node (lf 51133398278171) (lf 8559964867118130970636) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445881521099733975230) (lf 1153018271965249562) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12416393365) (lf 136348368339064) (lf 12416393365) (lf 12416393365)) (node (lf 17248493729) (lf 1022439170599796748) (lf 17248493729) (lf 17248493729)) (node (lf 62129454227529) (lf 7010456380421731205134) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473717) (lf 8191291205416773091360) (lf 3473717) (lf 3473717))) (node (node (lf 8338730055520019054755) (lf 918829988206706734) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 51132458688525) (lf 1022424877887946778) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194287) (lf 6493947549655459119124) (lf 16175194287) (lf 16175194287)) (node (lf 3441009) (lf 7969849224932702535736) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1106053) (lf 112159112134708) (lf 1106053) (lf 1106053)) (node (lf 8781442908838841073806) (lf 136351656640566) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1098999269854691524) (lf 1022435875822960708) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2039929) (lf 8117396137233185439766) (lf 2039929) (lf 2039929))) (node (node (lf 14027202705) (lf 1117010364258517078) (lf 14027202705) (lf 14027202705)) (node (lf 94300641405253634983526424) (lf 136354072559706) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 191321265094732) (lf 7231862344203410636812) (lf 191321265094732) (lf 191321265094732)) (node (lf 3260681) (lf 8560262112390119358490) (lf 3260681) (lf 3260681))) (node (node (lf 1269909) (lf 126450682724396) (lf 1269909) (lf 1269909)) (node (lf 13758963909) (lf 1022431474152505358) (lf 13758963909) (lf 13758963909)) (node (lf 9150666052579047833768) (lf 8191075022739054264334) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3195205) (lf 1153018272636338212) (lf 3195205) (lf 3195205))) (node (node (lf 100617059377319) (lf 1144009971320258606) (lf 100617059377319) (lf 100617059377319)) (node (lf 130306960629901) (lf 1022424878290599968) (lf 130306960629901) (lf 130306960629901)) (node (lf 141303419314385) (lf 6789194534027151147028) (lf 141303419314385) (lf 141303419314385)) (node (lf 3391869) (lf 8560226103384309628990) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138821) (lf 100064484048940) (lf 1153043564893814872) (lf 1138821)) (node (lf 3825606697) (lf 14630469684) (lf 3825606697) (lf 3825606697)) (node (lf 16040845455) (lf 1044959919126413348) (lf 16040845455) (lf 16040845455)) (node (lf 2056437) (lf 5903651740395191353366) (lf 2056437) (lf 2056437))) (node (node (lf 9597722763) (lf 12214255623) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 16643981370) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 1022439175700070488) (lf 122610110881943) (lf 122610110881943)) (node (lf 9187586568371679461560) (lf 8191291199919214952470) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1220755) (lf 16107044871) (lf 1220755) (lf 1220755)) (node (lf 69823216705583) (lf 126452159529060) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859747) (lf 1153035863212032012) (lf 1859747) (lf 1859747)) (node (lf 3211543) (lf 7674638256163890004000) (lf 3211543) (lf 3211543))) (node (node (lf 4228128791) (lf 819244) (lf 4228128791) (lf 4228128791)) (node (lf 5973352521) (lf 1022439171136667668) (lf 5973352521) (lf 5973352521)) (node (lf 1958059) (lf 1153022669206519822) (lf 1958059) (lf 1958059)) (node (lf 3277145) (lf 8560145025396877279270) (lf 3277145) (lf 3277145)))) (node (node (node (lf 172037) (lf 136348368306220) (lf 172037) (lf 172037)) (node (lf 3959791659) (lf 1117024657037197364) (lf 3959791659) (lf 3959791659)) (node (lf 16174948553) (lf 1022424879364341808) (lf 16174948553) (lf 16174948553)) (node (lf 8389599349) (lf 7969714098252183502870) (lf 8389599349) (lf 8389599349))) (node (node (lf 13758505101) (lf 475143) (lf 13758505101) (lf 13758505101)) (node (lf 34638307581975) (lf 13691027532) (lf 34638307581975) (lf 34638307581975)) (node (lf 1549287205854838808) (lf 7674485122781442850828) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 14093884496544902398014) (lf 8560009910810986151962) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5972893719) (lf 139646903238756) (lf 5972893719) (lf 5972893719)) (node (lf 17248542905) (lf 1022401787203895308) (lf 17248542905) (lf 17248542905)) (node (lf 9076870068535266394278) (lf 7010438366023221690382) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260711) (lf 8191210140623480274976) (lf 3260711) (lf 3260711))) (node (node (lf 1318945) (lf 95665833541678) (lf 1318945) (lf 1318945)) (node (lf 13758980291) (lf 1130525562327777302) (lf 13758980291) (lf 13758980291)) (node (lf 8389500973) (lf 1153043559927758862) (lf 8389500973) (lf 8389500973)) (node (lf 3359079) (lf 8560172052492199690288) (lf 3359079) (lf 3359079)))) (node (node (node (lf 139271) (lf 11678048302) (lf 139271) (lf 139271)) (node (lf 97318524510351) (lf 918834387863830582) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832836819) (lf 140752723574840) (lf 14832836819) (lf 14832836819)) (node (lf 7986798647) (lf 8560036930209727168534) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288604689) (lf 1080976068271767559) (lf 3288604689) (lf 3288604689)) (node (lf 135801968320663) (lf 131955757547606) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584816600607743361050) (lf 1153006176397639692) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17249067257) (lf 1153022670011826202) (lf 17249067257) (lf 17249067257))) (node (node (lf 14564139161) (lf 981880382318559276) (lf 14564139161) (lf 14564139161)) (node (lf 13356277955) (lf 1022398488803180558) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642281) (lf 8191048001141289992206) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211577) (lf 1153040262600785952) (lf 3211577) (lf 3211577))) (node (node (lf 88255274414891845003001860) (lf 963865986091106350) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 51132458639373) (lf 1022438072027676698) (lf 51132458639373) (lf 51132458639373)) (node (lf 2089199) (lf 6493974571253223391252) (lf 2089199) (lf 2089199)) (node (lf 3391859) (lf 7674728341350577111096) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1646727) (lf 425991) (lf 1646727) (lf 1646727)) (node (lf 1450033) (lf 9150620988537844842550) (lf 1450033) (lf 1450033)) (node (lf 1098999269451923604) (lf 140752723673156) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 13872496543863466164312) (lf 7231979443291280621590) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1812111379) (lf 14630469639) (lf 1812111379) (lf 1812111379)) (node (lf 16711622839) (lf 15435874404) (lf 16711622839) (lf 16711622839)) (node (lf 14832853197) (lf 7231916387398939181068) (lf 14832853197) (lf 14832853197)) (node (lf 3195149) (lf 1153049058291286042) (lf 3195149) (lf 3195149))) (node (node (lf 1810587) (lf 12214255660) (lf 1810587) (lf 1810587)) (node (lf 12027736542807803314182) (lf 1130525561790906382) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 892971) (lf 6789140487533087719438) (lf 892971) (lf 892971)) (node (lf 3211591) (lf 1153022670682914852) (lf 3211591) (lf 3211591))) (node (node (lf 127005338427555) (lf 9372026949020989390894) (lf 127005338427555) (lf 127005338427555)) (node (lf 8707854109071898132620) (lf 1022438072430329888) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9445818464107210014928) (lf 8560081965106489327636) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3506557) (lf 1153043563148984382) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 548869) (lf 3441023) (lf 1153042464039993412) (lf 548869)) (node (lf 8486322021408760414342) (lf 100063880069172) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14966988999) (lf 140754333990944) (lf 14966988999) (lf 14966988999)) (node (lf 9445818463007429755056) (lf 7674701299961603538964) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1253521) (lf 131950321729588) (lf 1253521) (lf 1253521)) (node (lf 62125695672337) (lf 13690830906) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106587159) (lf 1022439174492110918) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775325369) (lf 8191210135125922136086) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013723795) (lf 1117012563415990362) (lf 12013723795) (lf 12013723795)) (node (lf 1116994424628641944) (lf 131956831289446) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 8523604059) (lf 7010591487311040937996) (lf 8523604059) (lf 8523604059)) (node (lf 3162383) (lf 8560027928508030550048) (lf 3162383) (lf 3162383))) (node (node (lf 1810593) (lf 131948912001068) (lf 1810593) (lf 1810593)) (node (lf 127008023044291) (lf 1022401787740766228) (lf 127008023044291) (lf 127008023044291)) (node (lf 811051) (lf 6789149494732342476814) (lf 811051) (lf 811051)) (node (lf 3211601) (lf 1153030367264423972) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1204359) (lf 117656670355500) (lf 1204359) (lf 1204359)) (node (lf 12416524455) (lf 16643981364) (lf 12416524455) (lf 12416524455)) (node (lf 1071978771065127054) (lf 1022421580158320678) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2023651) (lf 7969687076654419230742) (lf 2023651) (lf 2023651))) (node (node (lf 11476787339) (lf 1080963975053443126) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 8322318394) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 1044959922884509788) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007707) (lf 1153042460952985622) (lf 1007707) (lf 1007707))) (node (node (lf 118209782161559) (lf 17046741118) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819292335) (lf 1144050653250650212) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 5682263785514463297550) (lf 1892455) (lf 1892455)) (node (lf 3211553) (lf 7010591498306157215776) (lf 3211553) (lf 3211553))) (node (node (lf 1812127759) (lf 131948912345132) (lf 1812127759) (lf 1812127759)) (node (lf 14564270279) (lf 1022405086409916438) (lf 14564270279) (lf 14564270279)) (node (lf 1663147) (lf 8117423154432903200782) (lf 1663147) (lf 1663147)) (node (lf 3490139) (lf 7674674293757002055728) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1351813) (lf 139646432804871) (lf 1351813) (lf 1351813)) (node (lf 26941055082509) (lf 139646433460276) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 1022439173015715888) (lf 6107619411) (lf 6107619411)) (node (lf 7852564533) (lf 6789140491931134230550) (lf 7852564533) (lf 7852564533))) (node (node (lf 11745239183) (lf 131948912001031) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957911) (lf 1035940071327170636) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384921) (lf 5903633720499123699724) (lf 14564384921) (lf 14564384921)) (node (lf 141304358887647) (lf 1153012774407028762) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 5972959257) (lf 126452763689062) (lf 5972959257) (lf 5972959257)) (node (lf 1515681) (lf 1022418279878557708) (lf 1515681) (lf 1515681)) (node (lf 66527500755045) (lf 8117243010447808053262) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522861) (lf 1153029267484344352) (lf 3522861) (lf 3522861))) (node (node (lf 2617548835) (lf 8486322024702932336686) (lf 2617548835) (lf 2617548835)) (node (lf 1663115) (lf 1130491477735243802) (lf 1663115) (lf 1663115)) (node (lf 7584210991) (lf 6789077440436839301140) (lf 7584210991) (lf 7584210991)) (node (lf 3309929) (lf 8560226095687728234544) (lf 3309929) (lf 3309929)))) (node (node (node (lf 204817) (lf 1080959575597105159) (lf 204817) (lf 204817)) (node (lf 105015105904807) (lf 963870384137617462) (lf 105015105904807) (lf 105015105904807)) (node (lf 16443482329) (lf 1022439173955239998) (lf 16443482329) (lf 16443482329)) (node (lf 16712130743) (lf 7674638250666331865110) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456911) (lf 981902375437156438) (lf 11879456911) (lf 11879456911)) (node (lf 9076653869361651826838) (lf 1117010363385938006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675210) (lf 7231844329804901122060) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227907) (lf 1153025968546758682) (lf 3227907) (lf 3227907))) (node (node (lf 14698111115) (lf 100059182432300) (lf 14698111115) (lf 14698111115)) (node (lf 55530236715075) (lf 1130491476929937422) (lf 55530236715075) (lf 55530236715075)) (node (lf 136904835915945) (lf 6789122473134578204686) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440955) (lf 1153049058693939232) (lf 3440955) (lf 3440955))) (node (node (lf 1368103) (lf 126455514972206) (lf 1368103) (lf 1368103)) (node (lf 121510062301381) (lf 140754333941786) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454063665) (lf 8560009907512451268628) (lf 62129454063665) (lf 62129454063665)) (node (lf 3375481) (lf 1153043562746331192) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548871) (lf 100064484048903) (lf 1153035867104346182) (lf 548871)) (node (lf 2751782949) (lf 475188) (lf 2751782949) (lf 2751782949)) (node (lf 14966988943) (lf 1022421580024102948) (lf 14966988943) (lf 14966988943)) (node (lf 974947) (lf 8191237155624174780436) (lf 974947) (lf 974947))) (node (node (lf 1646745) (lf 139646903238708) (lf 1646745) (lf 1646745)) (node (lf 11216124826914660876304) (lf 1117010363385823290) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48934106488855) (lf 1022435876628267088) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956185305) (lf 7674728322658879438870) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 7748434236364146507923) (lf 1089636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104749883086422042) (lf 16107143280) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17114587351) (lf 8191210129628363997196) (lf 17114587351) (lf 17114587351)) (node (lf 3178773) (lf 7010510433512864399392) (lf 3178773) (lf 3178773))) (node (node (lf 1810573) (lf 112156897542188) (lf 1810573) (lf 1810573)) (node (lf 4899528773) (lf 1022413882368851988) (lf 4899528773) (lf 4899528773)) (node (lf 1941731) (lf 7674638246268285353998) (lf 1941731) (lf 1941731)) (node (lf 3342673) (lf 1153049058962374692) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597579) (lf 8926298156) (lf 1597579) (lf 1597579)) (node (lf 15637749925) (lf 131948912345140) (lf 15637749925) (lf 15637749925)) (node (lf 1513254010118275088) (lf 1022435873809694758) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2056403) (lf 6051252714582900473878) (lf 2056403) (lf 2056403))) (node (node (lf 7453250302387237781643) (lf 100064618840118) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11363716797751741530148) (lf 1144050653250650170) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9076798002144061571270) (lf 140754334498910) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020088513050675347548) (lf 6493974574551758274586) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7896026202252887867526) (lf 126452763508836) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 139650796011694) (lf 9372063008604333998182) (lf 139650796011694) (lf 139650796011694)) (node (lf 108203214782563297027211302) (lf 8559955861018387841038) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195173) (lf 8560118000500578123808) (lf 3195173) (lf 3195173))) (node (node (lf 6375563279) (lf 1144040757645852716) (lf 6375563279) (lf 6375563279)) (node (lf 15638012101) (lf 1022418280549646358) (lf 15638012101) (lf 15638012101)) (node (lf 8389533805) (lf 1153029266276384782) (lf 8389533805) (lf 8389533805)) (node (lf 3318163) (lf 7969849220534656024624) (lf 3318163) (lf 3318163)))) (node (node (node (lf 188423) (lf 819750798753185838) (lf 188423) (lf 188423)) (node (lf 34637904994343) (lf 12214288438) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728707) (lf 1022421581366280248) (lf 1728707) (lf 1728707)) (node (lf 8121147495) (lf 8191093041535610290198) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140973581) (lf 139646903238714) (lf 1140973581) (lf 1140973581)) (node (lf 101717107859607) (lf 8855473095452583051340) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117012018962432152) (lf 7010438364923710062604) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 140203773386943) (lf 7674638252865355120666) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12416393367) (lf 131950321827952) (lf 12416393367) (lf 12416393367)) (node (lf 2105505) (lf 1022431474018287628) (lf 2105505) (lf 2105505)) (node (lf 62129454243881) (lf 5903651735997144842254) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309873) (lf 1153030366995988512) (lf 3309873) (lf 3309873))) (node (node (lf 11476983971) (lf 1144009971319914542) (lf 11476983971) (lf 11476983971)) (node (lf 51132727140427) (lf 1022418280818081818) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175194343) (lf 8559964871516177481748) (lf 16175194343) (lf 16175194343)) (node (lf 3285391) (lf 1153043562209460272) (lf 3285391) (lf 3285391)))) (node (node (node (lf 598041) (lf 1144009971924451374) (lf 598041) (lf 598041)) (node (lf 131404458745999) (lf 12214632502) (lf 131404458745999) (lf 131404458745999)) (node (lf 16443449493) (lf 140754334236734) (lf 16443449493) (lf 16443449493)) (node (lf 16577781975) (lf 7010591492808599076886) (lf 16577781975) (lf 16577781975))) (node (node (lf 14026940557) (lf 117656670470230) (lf 14026940557) (lf 14026940557)) (node (lf 66524279136309) (lf 9150666042126304673878) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956382669815962) (lf 8560009903114404757516) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178761) (lf 8191291202118238208026) (lf 3178761) (lf 3178761))) (node (node (lf 1319067) (lf 119852807651372) (lf 1319067) (lf 1319067)) (node (lf 11953940559313576148996) (lf 1022418280012775438) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117024664621465768) (lf 7674566188674247294990) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3350935) (lf 7010555471708161441828) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120682653817520134) (lf 1035923578652753966) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306155323533) (lf 1022418281220735008) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057856721) (lf 8191093040436098662420) (lf 132507057856721) (lf 132507057856721)) (node (lf 3187075) (lf 8191246185913173721150) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286739) (lf 95666437472300) (lf 1153042464845299792) (lf 286739)) (node (lf 3288670245) (lf 139646432919604) (lf 3288670245) (lf 3288670245)) (node (lf 14966939791) (lf 1022435873675477028) (lf 14966939791) (lf 14966939791)) (node (lf 679987) (lf 1153035863748902932) (lf 679987) (lf 679987))) (node (node (lf 1006739467) (lf 963870384741597238) (lf 1006739467) (lf 1006739467)) (node (lf 16174686377) (lf 819258) (lf 16174686377) (lf 16174686377)) (node (lf 119311441748119) (lf 140752723771472) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812360920) (lf 7674737329858134196246) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1243022085866012676) (lf 15435874311) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 4228341815) (lf 17046683772) (lf 4228341815) (lf 4228341815)) (node (lf 843875) (lf 1153029266142167052) (lf 843875) (lf 843875)) (node (lf 3293461) (lf 6789194540624220913696) (lf 3293461) (lf 3293461))) (node (node (lf 4228128795) (lf 14362001452) (lf 4228128795) (lf 4228128795)) (node (lf 5436416069) (lf 1022425976996937748) (lf 5436416069) (lf 5436416069)) (node (lf 1958115) (lf 7674674275065304383502) (lf 1958115) (lf 1958115)) (node (lf 3178841) (lf 7674674288259443916838) (lf 3178841) (lf 3178841)))) (node (node (node (lf 7158066364012550996100) (lf 126450682658823) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560118009301034123428) (lf 1117019159478976564) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12396716465226405969936) (lf 140754334040102) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1728691) (lf 7010483406417541988374) (lf 1728691) (lf 1728691))) (node (node (lf 9887797121270128132100) (lf 119855693643834) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34638441930791) (lf 981896875664425036) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061472918) (lf 5903597691702104670220) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089087) (lf 7674566195271317061658) (lf 2089087) (lf 2089087))) (node (node (lf 1677910037) (lf 136348368306276) (lf 1677910037) (lf 1677910037)) (node (lf 2105535) (lf 1022395190134030348) (lf 2105535) (lf 2105535)) (node (lf 131407143297191) (lf 6051207674188580175886) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162407) (lf 7674701306558673305632) (lf 3162407) (lf 3162407))) (node (node (lf 6375858199) (lf 139646433460268) (lf 6375858199) (lf 6375858199)) (node (lf 1663051) (lf 1022435872735952918) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 8191345238716696985614) (lf 7315693645) (lf 7315693645)) (node (lf 3424613) (lf 7674728336952530599984) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1237127) (lf 963865986829303854) (lf 1237127) (lf 1237127)) (node (lf 91277957943850287122169894) (lf 1144014369366425654) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 1022435875017654328) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 6789149499130388987926) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214731789) (lf 13691314252) (lf 2214731789) (lf 2214731789)) (node (lf 100617327796375) (lf 981902373222563926) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961290) (lf 1153003977374351372) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445881521099197104318) (lf 7010591495007622332442) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14563877013) (lf 136348502556792) (lf 14563877013) (lf 14563877013)) (node (lf 17248428193) (lf 1044959917515800588) (lf 17248428193) (lf 17248428193)) (node (lf 62129454227497) (lf 7231817309306648477710) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408183) (lf 8560226086891635212320) (lf 3408183) (lf 3408183))) (node (node (lf 55528894341157) (lf 918829989817319470) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132727140421) (lf 1022425977399590938) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114718439) (lf 7674539170375017906196) (lf 17114718439) (lf 17114718439)) (node (lf 3457393) (lf 8191210153817619808312) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1187975) (lf 117656670355508) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651726) (lf 12214829110) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 990910679371776148) (lf 1022438074846249028) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 66528440295481) (lf 8191183113528157863958) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7674638256168252850316) (lf 117656670666838) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11511308765289750265880) (lf 14630748250) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 191323345494106) (lf 7674584201973245181964) (lf 191323345494106) (lf 191323345494106)) (node (lf 3293449) (lf 1153042461221421082) (lf 3293449) (lf 3293449))) (node (node (lf 14832328853) (lf 131948911951916) (lf 14832328853) (lf 14832328853)) (node (lf 918844288368394372) (lf 1022435872199081998) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1117024664621220008) (lf 8560009904213916385294) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3227973) (lf 7010591500505180471332) (lf 3227973) (lf 3227973))) (node (node (lf 127005338443943) (lf 9150620984139798331438) (lf 127005338443943) (lf 127005338443943)) (node (lf 8707854109071898132676) (lf 1022425977802244128) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 141303419314353) (lf 7010555462912068419604) (lf 141303419314353) (lf 141303419314353)) (node (lf 3416479) (lf 1153035866567475262) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 8925954092) (lf 1153049062452035672) (lf 1204357)) (node (lf 7046832169) (lf 1144034160575987764) (lf 7046832169) (lf 7046832169)) (node (lf 1071978771065159878) (lf 140752723410980) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2007267) (lf 6493947550754970746902) (lf 2007267) (lf 2007267))) (node (node (lf 10403029131) (lf 12214919222) (lf 10403029131) (lf 10403029131)) (node (lf 3691421747) (lf 1015866) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415303) (lf 1044959922616074328) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302006923448) (lf 8560226081394077073430) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1253525) (lf 16107233392) (lf 1253525) (lf 1253525)) (node (lf 8523341883) (lf 1144040757645852772) (lf 8523341883) (lf 8523341883)) (node (lf 57731139018789) (lf 1153042460281896972) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227927) (lf 7969786161343779700768) (lf 3227927) (lf 3227927))) (node (node (lf 6375612439) (lf 16107044908) (lf 6375612439) (lf 6375612439)) (node (lf 7047094345) (lf 1044959918052671508) (lf 7047094345) (lf 7047094345)) (node (lf 1859787) (lf 7231979438893234110478) (lf 1859787) (lf 1859787)) (node (lf 3342681) (lf 1153025969352065062) (lf 3342681) (lf 3342681)))) (node (node (node (lf 303109) (lf 136347495268359) (lf 303109) (lf 303109)) (node (lf 3959808043) (lf 131949717749812) (lf 3959808043) (lf 3959808043)) (node (lf 16174948497) (lf 1022425978875985968) (lf 16174948497) (lf 16174948497)) (node (lf 8121131109) (lf 8117288050842128351254) (lf 8121131109) (lf 8121131109))) (node (node (lf 918813498284261508) (lf 1105978) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93696104730989123407855654) (lf 126457528238156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691900403601495359512) (lf 1152999579327774732) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14093884496544365527102) (lf 1153009475872096282) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2214797333) (lf 139647037456484) (lf 2214797333) (lf 2214797333)) (node (lf 12819243169) (lf 1022405085738827788) (lf 12819243169) (lf 12819243169)) (node (lf 9076843046387410583718) (lf 7231799294908138962958) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309863) (lf 8560145022098342395936) (lf 3309863) (lf 3309863))) (node (node (lf 158331889188880) (lf 1144009971319865390) (lf 158331889188880) (lf 158331889188880)) (node (lf 14698520779) (lf 1044959918186889238) (lf 14698520779) (lf 14698520779)) (node (lf 16175177933) (lf 1153049057485979662) (lf 16175177933) (lf 16175177933)) (node (lf 3424615) (lf 1153029268558086192) (lf 3424615) (lf 3424615)))) (node (node (node (lf 204807) (lf 95666437914670) (lf 204807) (lf 204807)) (node (lf 105015240155303) (lf 8043744286519220420662) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564352197) (lf 140754334187576) (lf 14564352197) (lf 14564352197)) (node (lf 7986667575) (lf 1153012774138593302) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436088337) (lf 1117004866700378188) (lf 5436088337) (lf 5436088337)) (node (lf 7010591510958326464662) (lf 136353804124246) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825607806998102042) (lf 6051252709085342334988) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249067249) (lf 7674701303260138422298) (lf 17249067249) (lf 17249067249))) (node (node (lf 7969822190145161576596) (lf 11677319212) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13624713411) (lf 1022399588314824718) (lf 13624713411) (lf 13624713411)) (node (lf 108807751488355205487591464) (lf 1153006176531857422) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3277113) (lf 8191345248612301635616) (lf 3277113) (lf 3277113))) (node (node (lf 92370051022980) (lf 119858445107246) (lf 92370051022980) (lf 92370051022980)) (node (lf 114912724082885) (lf 1022439171539320858) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718383) (lf 6789122476433113088020) (lf 17114718383) (lf 17114718383)) (node (lf 3424627) (lf 8191237175415384080440) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1187973) (lf 1105972) (lf 1187973) (lf 1187973)) (node (lf 26941189365777) (lf 1035927978175676470) (lf 26941189365777) (lf 26941189365777)) (node (lf 1098999269854576788) (lf 140754334285892) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 13872496543863466164280) (lf 7305766419586253045782) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1812127763) (lf 14630838362) (lf 1812127763) (lf 1812127763)) (node (lf 136901614297257) (lf 16107044964) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810637) (lf 7674638245168773726220) (lf 1810637) (lf 1810637)) (node (lf 3244301) (lf 6493992592248802672672) (lf 3244301) (lf 3244301))) (node (node (lf 10805747853) (lf 100063880069164) (lf 10805747853) (lf 10805747853)) (node (lf 98531217821732469624815622) (lf 1044959917650018318) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909411) (lf 7010501416418004992014) (lf 909411) (lf 909411)) (node (lf 3227975) (lf 7674701308757696561188) (lf 3227975) (lf 3227975))) (node (node (lf 127005875298467) (lf 9372062977818008420398) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854107422429315212) (lf 1022439171941974048) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9445818464107210014896) (lf 1153018271562596372) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3539325) (lf 1153049060707205182) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 90119) (lf 3473791) (lf 1153043563551637572) (lf 90119)) (node (lf 8486322024707362447494) (lf 1144014369366392884) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 16040730823) (lf 1022408385884373028) (lf 16040730823) (lf 16040730823)) (node (lf 974965) (lf 8191210134026410508308) (lf 974965) (lf 974965))) (node (node (lf 1384593) (lf 136348368306228) (lf 1384593) (lf 1384593)) (node (lf 11215841098488869093392) (lf 112156897542202) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232775721031) (lf 1044959921408114758) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956283609) (lf 8560145016600784257046) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14161207443) (lf 119855693922394) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909034) (lf 136354877866086) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8523604055) (lf 7674674273965792755724) (lf 8523604055) (lf 8523604055)) (node (lf 3211535) (lf 1153011675298037792) (lf 3211535) (lf 3211535))) (node (node (lf 1220749) (lf 8321974316) (lf 1220749) (lf 1220749)) (node (lf 15503909063) (lf 1022405086275698708) (lf 15503909063) (lf 15503909063)) (node (lf 614443) (lf 1153012773601722382) (lf 614443) (lf 614443)) (node (lf 3244369) (lf 8560226089090658467876) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335431) (lf 119855693643820) (lf 1335431) (lf 1335431)) (node (lf 15637749927) (lf 1015860) (lf 15637749927) (lf 15637749927)) (node (lf 1071978770662473870) (lf 1022424878693253158) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2023635) (lf 8191048005539336503318) (lf 2023635) (lf 2023635))) (node (node (lf 13624270987) (lf 1080963973643681799) (lf 13624270987) (lf 13624270987)) (node (lf 100067571941522) (lf 139646433263674) (lf 100067571941522) (lf 100067571941522)) (node (lf 122609976533143) (lf 140752723869788) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007675) (lf 8560289131788860375062) (lf 1007675) (lf 1007675))) (node (node (lf 118209782145171) (lf 17046683655) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325175) (lf 139646433460324) (lf 17114325175) (lf 17114325175)) (node (lf 57731273252903) (lf 5903624714399380570126) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244321) (lf 7674674284960909033504) (lf 3244321) (lf 3244321))) (node (node (lf 4228079639) (lf 139646433263660) (lf 4228079639) (lf 4228079639)) (node (lf 15638012103) (lf 1022407285433204758) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023323630321834) (lf 8191210130727875624974) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3539291) (lf 8191183127821809025072) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1613957) (lf 139647037456428) (lf 1613957) (lf 1613957)) (node (lf 11068532859376786292772) (lf 918834384642457654) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5839151123) (lf 1044959919931719728) (lf 5839151123) (lf 5839151123)) (node (lf 2040053) (lf 7010501420816051503126) (lf 2040053) (lf 2040053))) (node (node (lf 11745222795) (lf 136348368306234) (lf 11745222795) (lf 11745222795)) (node (lf 105015777091751) (lf 1080976068271964236) (lf 105015777091751) (lf 105015777091751)) (node (lf 136903762043033) (lf 6051207673089068548108) (lf 136903762043033) (lf 136903762043033)) (node (lf 141304358887615) (lf 6789194537325686030362) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 5973155865) (lf 1144040757645852677) (lf 5973155865) (lf 5973155865)) (node (lf 2105529) (lf 1022421578413490188) (lf 2105529) (lf 2105529)) (node (lf 57731273498697) (lf 8191029986742780477454) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457327) (lf 7674737335355692335136) (lf 3457327) (lf 3457327))) (node (node (lf 11208532131) (lf 819750798014988334) (lf 11208532131) (lf 11208532131)) (node (lf 14698504387) (lf 1022407285701640218) (lf 14698504387) (lf 14698504387)) (node (lf 8523735143) (lf 7010438369321756573716) (lf 8523735143) (lf 8523735143)) (node (lf 3359083) (lf 1153035865627951152) (lf 3359083) (lf 3359083)))) (node (node (node (lf 335889) (lf 1116988374025961518) (lf 335889) (lf 335889)) (node (lf 96218744414351) (lf 119858981978166) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832836757) (lf 1130525565012131902) (lf 14832836757) (lf 14832836757)) (node (lf 17114783975) (lf 8191147084731138834454) (lf 17114783975) (lf 17114783975))) (node (node (lf 14026940559) (lf 981902375571374166) (lf 14026940559) (lf 14026940559)) (node (lf 9076653868811560468630) (lf 117656066490454) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 7305631306099873546252) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3416479) (lf 8560172040397571784730) (lf 3416479) (lf 3416479))) (node (node (lf 119857170497674) (lf 3892740140) (lf 119857170497674) (lf 119857170497674)) (node (lf 55530505183301) (lf 1022407284896333838) (lf 55530505183301) (lf 55530505183301)) (node (lf 136905372803273) (lf 7010483402019495477262) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473723) (lf 8560036937906308562980) (lf 3473723) (lf 3473723))) (node (node (lf 56628540203047) (lf 136351119769646) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306155323589) (lf 1022407286104293408) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312605488510992464) (lf 1153009475469443092) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3408249) (lf 1153049060304551992) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 155659) (lf 9060515845) (lf 1153040265150922822) (lf 155659)) (node (lf 3288670247) (lf 6711361588) (lf 3288670247) (lf 3288670247)) (node (lf 16040730767) (lf 1022424878559035428) (lf 16040730767) (lf 16040730767)) (node (lf 974931) (lf 8560172037099036901396) (lf 974931) (lf 974931))) (node (node (lf 1646761) (lf 139646432870407) (lf 1646761) (lf 1646761)) (node (lf 11879702697) (lf 14630469690) (lf 11879702697) (lf 11879702697)) (node (lf 52232641372183) (lf 1022438075651555408) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956185273) (lf 8191237156723686408214) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1220629) (lf 819207) (lf 1220629) (lf 1220629)) (node (lf 94905178124557991190806554) (lf 139654083887216) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139652943790294) (lf 1153025967607234572) (lf 139652943790294) (lf 139652943790294)) (node (lf 3195157) (lf 7674593220167616217120) (lf 3195157) (lf 3195157))) (node (node (lf 990879889287708812) (lf 1117004865827602476) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 5436416071) (lf 1022418280415428628) (lf 5436416071) (lf 5436416071)) (node (lf 2056429) (lf 8191147080333092323342) (lf 2056429) (lf 2056429)) (node (lf 3408215) (lf 6789194543922755797030) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1335443) (lf 6711246855) (lf 1335443) (lf 1335443)) (node (lf 12416589993) (lf 136347495727156) (lf 12416589993) (lf 12416589993)) (node (lf 12396716465226405969936) (lf 1022438072832983078) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056371) (lf 6125039690877872898070) (lf 2056371) (lf 2056371))) (node (node (lf 9887652990688889487364) (lf 1144014369836744758) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11363716797751741530132) (lf 139646433460282) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8191327264458147414166) (lf 140753059471464) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711436586065756268) (lf 6789122479731647971354) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 963870386017198214) (lf 126452897726564) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1564857) (lf 1144040757646032998) (lf 1564857) (lf 1564857)) (node (lf 131407277777063) (lf 1153002877996924942) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227941) (lf 1153022670414479392) (lf 3227941) (lf 3227941))) (node (node (lf 6375858203) (lf 131949717749804) (lf 6375858203) (lf 6375858203)) (node (lf 14564335817) (lf 1022424877619511318) (lf 14564335817) (lf 14564335817)) (node (lf 7584194637) (lf 1153030365788028942) (lf 7584194637) (lf 7584194637)) (node (lf 3514795) (lf 8191210149419573297200) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 95666437570606) (lf 319495) (lf 319495)) (node (lf 26941189316623) (lf 100062269489206) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728659) (lf 1022424879901212728) (lf 1728659) (lf 1728659)) (node (lf 8121147479) (lf 8560027923010472411158) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731791) (lf 139647037456442) (lf 2214731791) (lf 2214731791)) (node (lf 135802102669463) (lf 9150621000632472748108) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 7674521151578461880332) (lf 1794139) (lf 1794139)) (node (lf 9445881521099734106334) (lf 7969786158045244817434) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14563877015) (lf 1144046255673950320) (lf 14563877015) (lf 14563877015)) (node (lf 12416589985) (lf 1022435872064864268) (lf 12416589985) (lf 12416589985)) (node (lf 66527500754985) (lf 6493947546356924235790) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375413) (lf 7969930276531855818784) (lf 3375413) (lf 3375413))) (node (node (lf 12013854883) (lf 8043699246124900122670) (lf 12013854883) (lf 12013854883)) (node (lf 51132458688581) (lf 1022421579353014298) (lf 51132458688581) (lf 51132458688581)) (node (lf 17114734831) (lf 1153003977911222292) (lf 17114734831) (lf 17114734831)) (node (lf 3375473) (lf 1153049059767681072) (lf 3375473) (lf 3375473)))) (node (node (node (lf 598057) (lf 100064484048948) (lf 598057) (lf 598057)) (node (lf 7010555477762724118670) (lf 126456051843126) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832672917) (lf 1022425980218163268) (lf 14832672917) (lf 14832672917)) (node (lf 16577781943) (lf 7674674279463350894614) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879587985) (lf 1080981567239487574) (lf 11879587985) (lf 11879587985)) (node (lf 66524279119897) (lf 14630551642) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810525) (lf 1153009474932572172) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 8560226083593100328986) (lf 3211529) (lf 3211529))) (node (node (lf 14832378011) (lf 426028) (lf 14832378011) (lf 14832378011)) (node (lf 11953940561512800755716) (lf 1022424877082640398) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1080992019110232232) (lf 7969714093854136991758) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3547567) (lf 8191147092427720228900) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120685952419553286) (lf 1116988373153382446) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121509793800333) (lf 1022421579755667488) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057856689) (lf 8560027921910960783380) (lf 132507057856689) (lf 132507057856689)) (node (lf 3219847) (lf 7969930293024530235454) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548883) (lf 8925904940) (lf 1153043564356943952) (lf 548883)) (node (lf 3825541157) (lf 13690830900) (lf 3825541157) (lf 3825541157)) (node (lf 14966907023) (lf 1022438072698765348) (lf 14966907023) (lf 14966907023)) (node (lf 111830139851395718072385586) (lf 1153043560330412052) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812045835) (lf 981884783251111990) (lf 1812045835) (lf 1812045835)) (node (lf 16174686353) (lf 15435874362) (lf 16174686353) (lf 16174686353)) (node (lf 122610110881991) (lf 140754334384208) (lf 122610110881991) (lf 122610110881991)) (node (lf 9445854497302812360888) (lf 8191246163922941165590) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1243022086067363844) (lf 15436144742) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 69823216705591) (lf 1080990361923141732) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892579) (lf 1153030365653811212) (lf 1892579) (lf 1892579)) (node (lf 3326229) (lf 7010555469509138186272) (lf 3326229) (lf 3326229))) (node (node (lf 6375612443) (lf 14630469676) (lf 6375612443) (lf 6375612443)) (node (lf 5973286981) (lf 1022431474555158548) (lf 5973286981) (lf 5973286981)) (node (lf 2056431) (lf 8191183109130111352846) (lf 2056431) (lf 2056431)) (node (lf 3211609) (lf 8560118003799113007142) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1089541) (lf 131950321729580) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 126452159529012) (lf 1400875) (lf 1400875)) (node (lf 16174948557) (lf 1022418282294476848) (lf 16174948557) (lf 16174948557)) (node (lf 9224480056518695862450) (lf 7231844335302459260950) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9887797121270329483268) (lf 475141) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 34638441930775) (lf 8486484170782192386124) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798001593970114710) (lf 6493893502061884063756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884496544902529118) (lf 7969714100451206758426) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2214797335) (lf 136347495727111) (lf 2214797335) (lf 2214797335)) (node (lf 12819308721) (lf 1022398488668962828) (lf 12819308721) (lf 12819308721)) (node (lf 135805189808295) (lf 6493929531958414721038) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211559) (lf 7969849211738563002400) (lf 3211559) (lf 3211559))) (node (node (lf 6375858191) (lf 819750793317351470) (lf 6375858191) (lf 6375858191)) (node (lf 6107537483) (lf 1022438071759241238) (lf 6107537483) (lf 6107537483)) (node (lf 7315693613) (lf 1153042460416114702) (lf 7315693613) (lf 7315693613)) (node (lf 3457381) (lf 8117450194722365145136) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1368199) (lf 981880385204600878) (lf 1368199) (lf 1368199)) (node (lf 91277957943850287122169870) (lf 8043699250522946633782) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698569923) (lf 1022438074040942648) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 7305658333195195957270) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288473613) (lf 112156897542151) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 981902374833176662) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357961242) (lf 6493947545257412608012) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9408965512754617893054) (lf 7674674281662374150170) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12416458905) (lf 139646903238780) (lf 12416458905) (lf 12416458905)) (node (lf 1153025970560958624) (lf 140752723214348) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 66527500738601) (lf 7305604285601620901902) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424567) (lf 1153035864554209312) (lf 3424567) (lf 3424567))) (node (node (lf 88253503491431971867082756) (lf 8043744282121173909550) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388872717) (lf 1022431474957811738) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958119) (lf 8559982885914686996500) (lf 1958119) (lf 1958119)) (node (lf 3482023) (lf 8560145035292481929272) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1253511) (lf 119855693643828) (lf 1253511) (lf 1253511)) (node (lf 8781505959783715618958) (lf 139650191573046) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1098999269854691476) (lf 1022439174357893188) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 66528305946681) (lf 8560117995003019984918) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1204243) (lf 14630469637) (lf 1204243) (lf 1204243)) (node (lf 11511308765289616048152) (lf 139652607492186) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14832853197) (lf 8191093036038052151308) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 8560289133987883630618) (lf 3326217) (lf 3326217))) (node (node (lf 1269901) (lf 8321925164) (lf 1269901) (lf 1269901)) (node (lf 1630279) (lf 1022438071222370318) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 1153009475066789902) (lf 909421) (lf 909421)) (node (lf 3342661) (lf 7674674287159932289060) (lf 3342661) (lf 3342661))) (node (node (lf 127005875314855) (lf 1035923580129165358) (lf 127005875314855) (lf 127005875314855)) (node (lf 8117504253868195217548) (lf 1022431475360464928) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789224625) (lf 7231916391796985692180) (lf 132506789224625) (lf 132506789224625)) (node (lf 3441021) (lf 1153040264614051902) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1335429) (lf 112159112134700) (lf 1153043565162250332) (lf 1335429)) (node (lf 7046897705) (lf 819252) (lf 7046897705) (lf 7046897705)) (node (lf 999913480043151502) (lf 140754334023716) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2007251) (lf 7010456384819777716246) (lf 2007251) (lf 2007251))) (node (node (lf 11476770955) (lf 100064484425782) (lf 11476770955) (lf 11476770955)) (node (lf 3959857203) (lf 17046683706) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 140752723837016) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854496202495295672) (lf 1153035863883120662) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1237015) (lf 1015813) (lf 1237015) (lf 1237015)) (node (lf 4228309039) (lf 131949717749860) (lf 4228309039) (lf 4228309039)) (node (lf 107598678076773038304280644) (lf 1153043559793541132) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326231) (lf 8191147090228696973344) (lf 3326231) (lf 3326231))) (node (node (lf 4228128783) (lf 16643981356) (lf 4228128783) (lf 4228128783)) (node (lf 7047159881) (lf 140752723279892) (lf 7047159881) (lf 7047159881)) (node (lf 1859755) (lf 7305766415188206534670) (lf 1859755) (lf 1859755)) (node (lf 3359067) (lf 1153040263003439142) (lf 3359067) (lf 3359067)))) (node (node (node (lf 565253) (lf 8926494764) (lf 565253) (lf 565253)) (node (lf 11745452195) (lf 1144046255204073524) (lf 11745452195) (lf 11745452195)) (node (lf 132505178579089) (lf 1022431476434206768) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121131061) (lf 8191075027137100775446) (lf 8121131061) (lf 8121131061))) (node (node (lf 1171471) (lf 8926298170) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 131955086458956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549304248486395928) (lf 5903624713299868942348) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 115457101795695841518534718) (lf 7674584209669826576410) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3825410069) (lf 1117019159478976517) (lf 3825410069) (lf 3825410069)) (node (lf 17248542897) (lf 1022407284762116108) (lf 17248542897) (lf 17248542897)) (node (lf 9076870067985174806694) (lf 7305586271203111387150) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375405) (lf 1153025968949411872) (lf 3375405) (lf 3375405))) (node (node (lf 1319065) (lf 819750793585803310) (lf 1319065) (lf 1319065)) (node (lf 13758980235) (lf 140752723296278) (lf 13758980235) (lf 13758980235)) (node (lf 16108069068) (lf 5682272796012252938260) (lf 16108069068) (lf 16108069068)) (node (lf 3457383) (lf 8560181059691454447664) (lf 3457383) (lf 3457383)))) (node (node (node (lf 335879) (lf 1035923580733145134) (lf 335879) (lf 335879)) (node (lf 97318524477583) (lf 117659958689846) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564352149) (lf 1022424880303865918) (lf 14564352149) (lf 14564352149)) (node (lf 17114800375) (lf 6789194535126662774806) (lf 17114800375) (lf 17114800375))) (node (node (lf 5436219409) (lf 1117004866834595916) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925158) (lf 14362312790) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350171) (lf 6493974566855176880140) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249018097) (lf 7969849208440028119066) (lf 17249018097) (lf 17249018097))) (node (node (lf 1269787) (lf 1035923578652311596) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 1022401787338113038) (lf 14161600707) (lf 14161600707)) (node (lf 108807751488355205353373736) (lf 6051252710184853962766) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3309881) (lf 1153042461624074272) (lf 3309881) (lf 3309881))) (node (node (lf 92370051022980) (lf 981880382990008366) (lf 92370051022980) (lf 92370051022980)) (node (lf 114912724082829) (lf 1130525562596212762) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958063) (lf 7010483405318030360596) (lf 1958063) (lf 1958063)) (node (lf 3506547) (lf 8191291218610912624696) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1253509) (lf 8926298164) (lf 1253509) (lf 1253509)) (node (lf 62125695688749) (lf 9372026953419035902006) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 1022431477910601798) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466033208) (lf 7674701301061115166742) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10134659219) (lf 119855693725786) (lf 10134659219) (lf 10134659219)) (node (lf 136901614297241) (lf 16643981412) (lf 136901614297241) (lf 136901614297241)) (node (lf 1826911) (lf 8117360102938608271372) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 6789140497428692369440) (lf 3260685) (lf 3260685))) (node (node (lf 1319061) (lf 1144014369366392876) (lf 1319061) (lf 1319061)) (node (lf 12027736550504451858438) (lf 140752723230734) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 909387) (lf 8191093037137563779086) (lf 909387) (lf 909387)) (node (lf 3260743) (lf 8560145024297365651492) (lf 3260743) (lf 3260743))) (node (node (lf 127005875364007) (lf 1144009971320455214) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854109071898083468) (lf 1130525562998865952) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8892402629997261095088) (lf 7674674278363839266836) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 3359103) (lf 8560181070686570725444) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 155655) (lf 3539327) (lf 1153049061109858372) (lf 155655)) (node (lf 8486322024707295297670) (lf 112155286782004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027382927) (lf 1022413883442593828) (lf 14027382927) (lf 14027382927)) (node (lf 958547) (lf 8560145015501272629268) (lf 958547) (lf 958547))) (node (node (lf 1646737) (lf 136347495333895) (lf 1646737) (lf 1646737)) (node (lf 91882494582086001678942224) (lf 14362001466) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 65427317923927) (lf 140752723689542) (lf 65427317923927) (lf 65427317923927)) (node (lf 136905641238745) (lf 1153025968278323222) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013756563) (lf 1144034161046044762) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 15436054630) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14967070935) (lf 1153022669072302092) (lf 14967070935) (lf 14967070935)) (node (lf 3244303) (lf 6494001599448057430048) (lf 3244303) (lf 3244303))) (node (node (lf 14832279693) (lf 139646432919596) (lf 14832279693) (lf 14832279693)) (node (lf 8486466154191170060422) (lf 1022407285298987028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133264657432618) (lf 6789194530728616263694) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3260753) (lf 1153035864822644772) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1204363) (lf 1089580) (lf 1204363) (lf 1204363)) (node (lf 11879653541) (lf 17046683700) (lf 11879653541) (lf 11879653541)) (node (lf 1712209) (lf 1022425978204897318) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 8559982887014198624278) (lf 2023603) (lf 2023603))) (node (node (lf 11476885643) (lf 100063880069125) (lf 11476885643) (lf 11476885643)) (node (lf 31339638464533) (lf 131949717749818) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068439) (lf 1044959923018727518) (lf 135804653068439) (lf 135804653068439)) (node (lf 2089211) (lf 1153043560464629782) (lf 2089211) (lf 2089211))) (node (node (lf 819738705199775878) (lf 17046757502) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 17114325167) (lf 9372026979807314968678) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563847118798918) (lf 6493920524759159963662) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277089) (lf 7969822190140798730272) (lf 3277089) (lf 3277089))) (node (node (lf 6375563287) (lf 1080990361923141676) (lf 6375563287) (lf 6375563287)) (node (lf 14027399365) (lf 1022408384944848918) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 8560145012202737745934) (lf 1941613) (lf 1941613)) (node (lf 3195229) (lf 8560118009296671146032) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1105927) (lf 95666437521454) (lf 1105927) (lf 1105927)) (node (lf 11068532857727317475340) (lf 963870381587251254) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1761491) (lf 140752723509296) (lf 1761491) (lf 1761491)) (node (lf 2023543) (lf 7674584207470803320854) (lf 2023543) (lf 2023543))) (node (node (lf 783705509597364358) (lf 8926494778) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015777091735) (lf 1117004865827799116) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885001) (lf 6493929530858903093260) (lf 16711885001) (lf 16711885001)) (node (lf 141304358756543) (lf 7010555466210603302938) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10268893333) (lf 1144040758115811430) (lf 10268893333) (lf 10268893333)) (node (lf 1450145) (lf 1022424876948422668) (lf 1450145) (lf 1450145)) (node (lf 66528037642343) (lf 8559964868217642598414) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211569) (lf 7969885240535582031904) (lf 3211569) (lf 3211569))) (node (node (lf 11476967587) (lf 9371765740242601426990) (lf 11476967587) (lf 11476967587)) (node (lf 14698504331) (lf 1022408385213284378) (lf 14698504331) (lf 14698504331)) (node (lf 7449927727) (lf 7674521155976508391444) (lf 7449927727) (lf 7449927727)) (node (lf 3457387) (lf 1153040263674527792) (lf 3457387) (lf 3457387)))) (node (node (node (lf 598033) (lf 95666438111278) (lf 598033) (lf 598033)) (node (lf 105015105904783) (lf 981884781036519478) (lf 105015105904783) (lf 105015105904783)) (node (lf 16443449541) (lf 1044959920871243838) (lf 16443449541) (lf 16443449541)) (node (lf 17114783959) (lf 8560081966206000955414) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805715085) (lf 14362386518) (lf 10805715085) (lf 10805715085)) (node (lf 1515577) (lf 8855473100950141190230) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 7674566187574735667212) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3514795) (lf 8560181047596826542106) (lf 3514795) (lf 3514795))) (node (node (lf 10805797013) (lf 112155286732844) (lf 10805797013) (lf 10805797013)) (node (lf 11953832472922519257092) (lf 1022408384407977998) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136905372803241) (lf 7231844330904412749838) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506491) (lf 1153012775078117412) (lf 3506491) (lf 3506491))) (node (node (lf 88858040197222780681601030) (lf 11677958190) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724033677) (lf 1022408385615937568) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510992432) (lf 6789140490831622602772) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3424633) (lf 7674728344649111994430) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286731) (lf 126452897726469) (lf 1153043563685855302) (lf 286731)) (node (lf 3825541159) (lf 131948912001076) (lf 3825541159) (lf 3825541159)) (node (lf 14966939847) (lf 1022425978070679588) (lf 14966939847) (lf 14966939847)) (node (lf 974899) (lf 8560181044298291658772) (lf 974899) (lf 974899))) (node (node (lf 7379454317793767374980) (lf 100064484081718) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879702673) (lf 1117012562409111610) (lf 11879702673) (lf 11879702673)) (node (lf 103367511432038939215151126) (lf 1022439175163199568) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956054201) (lf 8560172038198548529174) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1243006692703223812) (lf 1106020) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1564735) (lf 16644014200) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 7674728317161321299980) (lf 1859683) (lf 1859683)) (node (lf 3227925) (lf 8560036935707285307424) (lf 3227925) (lf 3227925))) (node (node (lf 2214813719) (lf 112158508154924) (lf 2214813719) (lf 2214813719)) (node (lf 5973286983) (lf 1022421578950361108) (lf 5973286983) (lf 5973286983)) (node (lf 1941707) (lf 1153018271159943182) (lf 1941707) (lf 1941707)) (node (lf 3424599) (lf 8560081975002093977638) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597587) (lf 126450682658821) (lf 1597587) (lf 1597587)) (node (lf 15637815465) (lf 139646433263668) (lf 15637815465) (lf 15637815465)) (node (lf 1513271052884082704) (lf 1044959919260631078) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 1859795) (lf 6493974572352735019030) (lf 1859795) (lf 1859795))) (node (node (lf 9887797105876965343236) (lf 1144014369970962486) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11363716796102272647188) (lf 117661435084876) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9076798002144061571222) (lf 5534662810227242549260) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711436586065690716) (lf 7010483408616565243930) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 963870385950048390) (lf 131950321729636) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564849) (lf 1144046255204171888) (lf 1564849) (lf 1564849)) (node (lf 135805324288199) (lf 5682272792713718054926) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260709) (lf 7231979448788838760480) (lf 3260709) (lf 3260709))) (node (node (lf 4228046863) (lf 1144046255204073516) (lf 4228046863) (lf 4228046863)) (node (lf 15638077641) (lf 1022425977131155478) (lf 15638077641) (lf 15638077641)) (node (lf 7584194605) (lf 1153035863346249742) (lf 7584194605) (lf 7584194605)) (node (lf 3375461) (lf 8560145030894435418160) (lf 3375461) (lf 3375461)))) (node (node (node (lf 581639) (lf 918829990421299246) (lf 581639) (lf 581639)) (node (lf 34637904994319) (lf 1080963973643714614) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698602707) (lf 1022425979412856888) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 1153011674626949142) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473615) (lf 13691297868) (lf 3288473615) (lf 3288473615)) (node (lf 105015642841255) (lf 9372026965513663807564) (lf 105015642841255) (lf 105015642841255)) (node (lf 52233044189211) (lf 8191029985643268849676) (lf 52233044189211) (lf 52233044189211)) (node (lf 9445881521099734106302) (lf 8560081968405024210970) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10805780629) (lf 1144046255204073479) (lf 10805780629) (lf 10805780629)) (node (lf 17248493745) (lf 1022438071088152588) (lf 17248493745) (lf 17248493745)) (node (lf 66528037642341) (lf 6789095451536813932558) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424565) (lf 8117504229121800667168) (lf 3424565) (lf 3424565))) (node (node (lf 12013887651) (lf 112161863598126) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 1130507970409906202) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974511) (lf 5903651739295679725588) (lf 1974511) (lf 1974511)) (node (lf 3408241) (lf 7674701319752812838968) (lf 3408241) (lf 3408241)))) (node (node (node (lf 79791760605869320014184452) (lf 8925954100) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781505959783715651750) (lf 131953610063926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16443285653) (lf 1022431477776384068) (lf 16443285653) (lf 16443285653)) (node (lf 16577650871) (lf 7969822184643240591382) (lf 16577650871) (lf 16577650871))) (node (node (lf 14027071633) (lf 1080981565829988359) (lf 14027071633) (lf 14027071633)) (node (lf 11511025036863824265240) (lf 126458467762266) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725718605901) (lf 7010501415318493364236) (lf 68725718605901) (lf 68725718605901)) (node (lf 3227913) (lf 1153035864151556122) (lf 3227913) (lf 3227913))) (node (node (lf 10403094669) (lf 6711312428) (lf 10403094669) (lf 10403094669)) (node (lf 13758931139) (lf 1022425976594284558) (lf 13758931139) (lf 13758931139)) (node (lf 1117020816129196200) (lf 8117288046444081840142) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3178821) (lf 8560081973902582349860) (lf 3178821) (lf 3178821))) (node (node (lf 96218610196643) (lf 95665833934894) (lf 96218610196643) (lf 96218610196643)) (node (lf 130305886822541) (lf 1130507970812559392) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057660081) (lf 1153012774004375572) (lf 132507057660081) (lf 132507057660081)) (node (lf 3375485) (lf 8191291221909447508030) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490021383) (lf 1153049061915164752) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 14362001460) (lf 7046766629) (lf 7046766629)) (node (lf 16040648847) (lf 1022439172210409508) (lf 16040648847) (lf 16040648847)) (node (lf 2023669) (lf 1153049057888632852) (lf 2023669) (lf 2023669))) (node (node (lf 1812062219) (lf 12214902838) (lf 1812062219) (lf 1812062219)) (node (lf 1080961229026295952) (lf 16107044922) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804653084887) (lf 1022438076188426328) (lf 135804653084887) (lf 135804653084887)) (node (lf 9445854497302812229816) (lf 1153030366324899862) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10268876947) (lf 16107217008) (lf 10268876947) (lf 10268876947)) (node (lf 4228341807) (lf 1117019159478976612) (lf 4228341807) (lf 4228341807)) (node (lf 1859779) (lf 8560226075896518934540) (lf 1859779) (lf 1859779)) (node (lf 3162391) (lf 7231916398394055458848) (lf 3162391) (lf 3162391))) (node (node (lf 2214780943) (lf 1035947767908483116) (lf 2214780943) (lf 2214780943)) (node (lf 7047028805) (lf 1022435872601735188) (lf 7047028805) (lf 7047028805)) (node (lf 1958091) (lf 8560117990604973473806) (lf 1958091) (lf 1958091)) (node (lf 3227993) (lf 1153022670817132582) (lf 3227993) (lf 3227993)))) (node (node (node (lf 106501) (lf 131948911886343) (lf 106501) (lf 106501)) (node (lf 3154485291) (lf 1144040757645852724) (lf 3154485291) (lf 3154485291)) (node (lf 14027432081) (lf 1022421580829409328) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 7674566193072293806102) (lf 2007157) (lf 2007157))) (node (node (lf 13758472331) (lf 1089594) (lf 13758472331) (lf 13758472331)) (node (lf 31339772698647) (lf 981896877275037772) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 7010402336126691033100) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529086) (lf 8191075029336124031002) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3825410071) (lf 8926494820) (lf 3825410071) (lf 3825410071)) (node (lf 12819308705) (lf 1022399588180606988) (lf 12819308705) (lf 12819308705)) (node (lf 9076870068535266394310) (lf 6789077437138304417806) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227943) (lf 8117423164328507850784) (lf 3227943) (lf 3227943))) (node (node (lf 10551960982613441822734) (lf 11677368366) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 1679563) (lf 1022439171270885398) (lf 1679563) (lf 1679563)) (node (lf 8389501005) (lf 8560289127390813863950) (lf 8389501005) (lf 8389501005)) (node (lf 3539301) (lf 8191237171017337569328) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1630343) (lf 11678031918) (lf 1630343) (lf 1630343)) (node (lf 91277957943849737030778894) (lf 112162400469046) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698569875) (lf 1044959920468590648) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 8191102048734865047574) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957261) (lf 1035940073407561804) (lf 5435957261) (lf 5435957261)) (node (lf 135802505322647) (lf 14362116182) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825608357357895706) (lf 8559982881516640485388) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304358969585) (lf 8560117997202043240474) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 14563942553) (lf 139646433460231) (lf 14563942553) (lf 14563942553)) (node (lf 4765294659) (lf 140754333827084) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642313) (lf 7969687072256372719630) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473719) (lf 8191327234213792120864) (lf 3473719) (lf 3473719))) (node (node (lf 88255274378863047984037892) (lf 117659421818926) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51132727140365) (lf 1022435873004388378) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911023) (lf 1153006176934510612) (lf 16040911023) (lf 16040911023)) (node (lf 3359091) (lf 1153025970560024632) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1384583) (lf 1089588) (lf 1384583) (lf 1384583)) (node (lf 8781505959233624260750) (lf 1035927976699265078) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098997070428668052) (lf 1044959921273897028) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 66527500640313) (lf 1153022669743390742) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1543675923) (lf 14630821978) (lf 1543675923) (lf 1543675923)) (node (lf 12416639129) (lf 1035947769384976474) (lf 12416639129) (lf 12416639129)) (node (lf 1810651) (lf 6789194529629104635916) (lf 1810651) (lf 1810651)) (node (lf 3178765) (lf 1153043560733065242) (lf 3178765) (lf 3178765))) (node (node (lf 14832328845) (lf 139646432870444) (lf 14832328845) (lf 14832328845)) (node (lf 12027664485213765386246) (lf 1022439170734014478) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 893003) (lf 6493992582353198022670) (lf 893003) (lf 893003)) (node (lf 3162439) (lf 8560118002699601379364) (lf 3162439) (lf 3162439))) (node (node (lf 100617059360931) (lf 9371981913024715604014) (lf 100617059360931) (lf 100617059360931)) (node (lf 8707800064226900869260) (lf 1022435873407041568) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303419117745) (lf 7674638249566820237332) (lf 141303419117745) (lf 141303419117745)) (node (lf 3473789) (lf 8560289153779092930622) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1597573) (lf 112155286667271) (lf 1153049062720471132) (lf 1597573)) (node (lf 11342766245) (lf 15435874356) (lf 11342766245) (lf 11342766245)) (node (lf 1071971074081079438) (lf 1022413883576811558) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2007219) (lf 7231817313704694988822) (lf 2007219) (lf 2007219))) (node (node (lf 13624254603) (lf 1035927978779656246) (lf 13624254603) (lf 13624254603)) (node (lf 3959873587) (lf 131948912345146) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415255) (lf 140754334449752) (lf 135804250415255) (lf 135804250415255)) (node (lf 1024123) (lf 1153040261929697302) (lf 1024123) (lf 1024123))) (node (node (lf 5838921751) (lf 1089660) (lf 5838921751) (lf 5838921751)) (node (lf 8523341879) (lf 1144046255204073572) (lf 8523341879) (lf 8523341879)) (node (lf 107598678076773038304280612) (lf 1153049057351761932) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408159) (lf 8560081971703559094304) (lf 3408159) (lf 3408159))) (node (node (lf 6375612431) (lf 1015852) (lf 6375612431) (lf 6375612431)) (node (lf 13490512069) (lf 140754333892628) (lf 13490512069) (lf 13490512069)) (node (lf 2056395) (lf 7674701296663068655630) (lf 2056395) (lf 2056395)) (node (lf 3391835) (lf 7010591507102250238000) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1155205) (lf 139646432804869) (lf 1155205) (lf 1155205)) (node (lf 11745452171) (lf 136347764326452) (lf 11745452171) (lf 11745452171)) (node (lf 1080978823225868432) (lf 1022435874480783408) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8389566565) (lf 8560009908611962896406) (lf 8389566565) (lf 8389566565))) (node (node (lf 9961448974183116652550) (lf 126452763508794) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93696104730988573316399126) (lf 13691224140) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384969) (lf 6051198665889813790732) (lf 14564384969) (lf 14564384969)) (node (lf 141304358953183) (lf 8560027925209495666714) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 5972893717) (lf 1117019160485757030) (lf 5972893717) (lf 5972893717)) (node (lf 17248542881) (lf 1022408384273760268) (lf 17248542881) (lf 17248542881)) (node (lf 1908841) (lf 7674521152677973508110) (lf 1908841) (lf 1908841)) (node (lf 3440941) (lf 7674728328156437577760) (lf 3440941) (lf 3440941))) (node (node (lf 1319057) (lf 7527091332868290822190) (lf 1319057) (lf 1319057)) (node (lf 1663171) (lf 140754333909014) (lf 1663171) (lf 1663171)) (node (lf 7584211047) (lf 5903633724897170210836) (lf 7584211047) (lf 7584211047)) (node (lf 3211625) (lf 1153030368069730352) (lf 3211625) (lf 3211625)))) (node (node (node (lf 598023) (lf 1035923580867362862) (lf 598023) (lf 598023)) (node (lf 105015240155279) (lf 963870382527004726) (lf 105015240155279) (lf 105015240155279)) (node (lf 14161584277) (lf 1022425979815510078) (lf 14161584277) (lf 14161584277)) (node (lf 16712130791) (lf 7010555464011580047382) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956877) (lf 112159112527948) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925142) (lf 139652339056726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066907) (lf 6789122472035066576908) (lf 122610245066907) (lf 122610245066907)) (node (lf 141304291852528) (lf 8191210137324945391642) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 6107389979) (lf 95665833492524) (lf 6107389979) (lf 6107389979)) (node (lf 8338874188302428700867) (lf 1130488178395004942) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136905372803303) (lf 6125039686479826386958) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359035) (lf 8560289137286418513952) (lf 3359035) (lf 3359035))) (node (node (lf 11074289796) (lf 981880384600621102) (lf 11074289796) (lf 11074289796)) (node (lf 112713566560397) (lf 1044959918455324698) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 7674566191972782178324) (lf 1974385) (lf 1974385)) (node (lf 3539315) (lf 8560226100085774745656) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1384581) (lf 6711312391) (lf 1384581) (lf 1384581)) (node (lf 62125695688721) (lf 9372062982216054931510) (lf 62125695688721) (lf 62125695688721)) (node (lf 52232775721043) (lf 1022435875957178438) (lf 52232775721043) (lf 52232775721043)) (node (lf 141303956299993) (lf 7969849206241004863510) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10403094675) (lf 1035947769988956250) (lf 10403094675) (lf 10403094675)) (node (lf 16711622825) (lf 1015908) (lf 16711622825) (lf 16711622825)) (node (lf 69825364451415) (lf 8191147079233580695564) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293453) (lf 7010501426313609642016) (lf 3293453) (lf 3293453))) (node (node (lf 14832378005) (lf 112155286781996) (lf 14832378005) (lf 14832378005)) (node (lf 14430036163) (lf 140754333843470) (lf 14430036163) (lf 14430036163)) (node (lf 909355) (lf 8560027918612425900046) (lf 909355) (lf 909355)) (node (lf 3293511) (lf 1153025969217847332) (lf 3293511) (lf 3293511))) (node (node (lf 6715398561535624495238) (lf 981884780365135924) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027415751) (lf 1044959918857977888) (lf 14027415751) (lf 14027415751)) (node (lf 9445818464107209818288) (lf 8560117993903508357140) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3383707) (lf 1153030369411907652) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p29880 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f543a04f7983a63de2818c23b206130ce2af865f1865421e2af85cb0bf51ade35690870d6d441e27f86b4a1eb13740b246e98dd21d7a879c2a50c6943c6352823b06220c12870c645089211e23dac23921191d4615587b50faa1d42823c1e51ecd1cfe3d987e90e7d327e8238614992b082c6174c89a21e01ba63dc06f221e02d22e6c5cd0d9d316e3ff875f060930ce2e58538983b112427b8478973f174414885fa96af0be4331869483a307448798b9f0bea209c01f804316ad2efe3ea87b496af312460e824316ad2e7e0e8803f008a167c1fb88cf007e011464a8c7b07aa2d5a429c5c50a4d1bbe3f086ef00dd10c62188797a1c201ba0e8c6190c4243c487985670b2a214c2ff90f5220e157c31686290b42177c3388c951806036c3cb869118b6050414a808f098a05340a98bbf173e012c01c8c9f19120e3414881e1186630740e8821520a60ac484050e980de43a40ea51178f661fa43fa4c9f973e00e406d838700620d6463d8393052230ce5df804b18b605041008c33056e083c8404797992a186431091071806036c3388c9f0732050c21887850fc21e5c25e425b84b60802883d0f701da1a5a38bc7eb0e2d03b60aa80ec8fb31fcc3ec861490a743cc878843b0c42186488386970bea214c18046f18de201ba429cc9f189218ac31085a10b2a014c028805500ae2efc5bf8c3304e23224258824d0916214a88ac7950e1b1fb4386511389de2b02888c06f015a443e87c86eca21b1e5c3f0910b8e4a06ea883c43b0d2217d42b384c9220e023a884c4ef11a5441e2ca80510b42015413880530c4218b41708c5b18922efc5bf8c33056e212e126884aa0f7053409346f9a0f61be2882c3870849440e14e829f14051d563f48754a203190c87fc7e90fb6185287ec7e10f2d1c0e3f58702a1f7433c3b250f58b3e165487a50f98fda1be287bc15701db03b404750f580a2015c20f50f38b2a17ec30c862121bd43c631085950c3215942fc83ad0d2543be077808ea1db132434b50eb9216243c04750e98e561bb2873d0350ea51bc6378810f0f961c4283fc06f20fe1e62870d0e10ddd43961cc8143097a10cc871c79721c31f843c2472d8fc21cb249dc9391276023a86fc3410d294376072808ea1b7056404750d7852a0a4c047447b8612435c26d447388e6187423d50d98d460a7c0af903d09aa435e3b4876d0f49435635386650ba61b3a861c65b21851e3e3f4878ea1a703c404750d18eda1da23abc757219f1f543de508d8d4a0c5484647fd8d4a0a7c18983048d6f1ff43af86a10d6e183c18250cd8bbe1b7a865d0430fdd432632885c50d69431e2cd862f09d143161e085a4a187047c15f50c1894a0b9285fc435083d42f61d5808ea177064412a50b98776112427a84e8a16f41fc037475d8f561d7285ac443091d42ce2e086b4a16317442ff47c78f8e161a3f8c5cd0d991b9637287f08d571a8c1da85b70d551ba637487ef0d5942be30f863308e91e763ff879c8d771a8435d50ad870a408a855c6550d7112ce080812e8897112c2268032895b12cc31284aca1530f0c1df8032a14f423c852c6a10ca2171435b452b8a2614aa851c5150baa0e14335853ca1430ca436747c58a2a146410047a38dd21f142c346e78dce1e8a84fc7f30f3d0ee61de83b9006542763dd8802a137145c28c8032a133179c84bc7f10fe61f3a7b9c21d042e3dca84ac3b50d421aae40086e50f3e1ff437487ef09de1aac30384d2a1271a8435b5091817a107a847d0870ff91eee3f487baa11b0a7c182508b84760a7c18646b58d421ad2844c79d210f1ffc3f750858faa1d1212bc6a104760c6412b86bd0e8a1f5440250838cc60be434c508185e601bc3ad907f8f961bc283ec2a30c6a041416f41db8086087c0ed507b8fda1c8a83bc1270cde04a2811c66d2045125e31386330955124624884970c693d1e83b8f47071a3d3283cd0791e26087478f50798432086c7955077871e0e647a250758082054404750738a620e9483141db838a076a838cf3107223cea834d0691e820e4c7a9506f8b7615b2836cbf3071a2fd2835c1cb048141a61cd83971e7d418e02a9062a0cf0154111808ea0cb086417744e189c21692831c20300620e1a830c057074a023a82fcf630bc63d5282ecf1d0d8e3c8282dc5150d4e199431a5059875e1a342f885708e571fb4395505580aa415282bc21f00aa0714101505584060074047505380aa0884102400180220014000806f06ee1bac3bbc7eb0eed4146353865d2095413e34f904d09ae0c1c3ce86090dd21fbc358504d8d3e1d7c3b386e90dce1fbc3d184d509ae181c2bb86b0a097176c19386ce86030bfc180808ea0930ebc04750478fb61fa43b150458bba1092821c7ff0ebd410635083190b9208ec35d9037061140be28886430b6a40ba81fc66f0c6940f60af830ca0771aa422785070782138a81cc6a9089e141c1e084eaa06719042dc86aca05b1a8481c47618d4240cc37487ef205a1d84372880120731ae435d86050aea1ab2816c3070c1240b281bc801206b1fcc3b050338d421d7c3fe83070c1e1ae2818c29d060940be0e98520a05b0c242bc86aca0571a843ce879f0dd21b943f788010d5615d435a5029853e0c2a813c6a302be0c22812c7ff0ff9408e28a85d703fa14f22b5c6690da915a62b4808d0ad5) (ReplayFast.packedGroup 6 0x1ce2397c7cb0e5d1bf63e586fc8e931f2c3a447878f961e1a3bec7cb0ef9005e3f080168ef71f843e047738fc21dca39bc7e10e6d1c6e3f0871a8e1f1f84387476d8fc21dea3a1c76d0e851c863b687208f231eb43c847c78faa1f1a3e1c7d50fa51ece3f487e68e9f1fa43a747a98fd21eca3b5c76b0f511dd63b587748f371dac3cd478b8ed61e2a3c0c76b0f011eae3d587c28e971eac3a5473b8f561cea398c7ab0e611e9e3f687a68ee31fb43b846e18fd61b82399c7eb0e6518563ef86148deb1f7430a46f38fae18522c3c7c90b0d01be37a806e8ddb1bcc03746eb8dda01ba371c6eb00dd005e37180168ed31da43b688070d791e7e281831b02be0c1c30986a106121614307857f0d7a20043f9879f09b50c163528304861b1a9418643078d4a0c1a185c6a506151ac634f86b08d5f1a7c35746bd8d421af226bc6a309ad136e35184da89a71a8c26944d58d46135226cc6a309b1147e288851e8a431444290507b80a641ea887c6a72235173635385cc8ebf10d43af427b8b7609ea3f8c6a70fe141de02990768967014c2595073844a41ca82cc23120b1412e353904a83ff01540ff420180aa0802101c0550405081e02a8206870f015c1c346d18d4e1b42367c6a70d9d1b4e35386d28d9b1a9c36646d58d4e1b522b5c6a70ad5081602a820489cf1aa427344e58d521392275c6a909d5138e35484e289d31aa4274435f8a2e0d7a29ec5150a7904a602981288257014c095412f80a604ba096c0530259031e02880c6817700fc05d412780a6049a29dc5150a7514e628a85388a6f145429b41e1808607820eec04303b9077e02181de86e701141b950338d3e40ca440c69f110142e635490b889a3010c26850c78d52431a3e2c0550f89414636c9050a20b090c7c150ed82be413481350e18642141426246e18dc2005a853c65d210f191434a4431871a10c2052c0c7014602942d250559b76064477c50479f9a3f1c33b8fa8a0530e1c28b835d0c693ac631a810b1acd38d622884530065359e2ce859b0156426a62dc5c50a5130ce30d86230d252a46028805504e122b628a81fd1865220635186a5152121b62da81d3048913162e386510d790bf632290ec85f70bf417d41238246131240cc6610c8a202e26086968d3b00ac1e191048d371a6c30b869c8fb705340a586968ebf173c1db8420898b131425646e98c8a112431a42fb85f6023a356c6630ace0bec34a44d180ee00940ee44419ace38d40d18eb084f7173c21a85fe846b1a7c374407183a201c45cf855f20a2247c35685b9110208d445e887d113a24ac49c82390c820c54405423580f601fc03e8b9f0abe020482a82910ba214fc828881904de08d42d188b7115a1104436831504f5110631f85110b721a7c0e9829d0fb6147c88c83150f661ffc44f87e90ebe1f5c32887f506161854358815d09a2110427684e9112922b631f85110b721a7c456888b128e0a6c32c81d30a3e44643d987ff0fd21d7c3eb87f520521854358815d09a2110427684e9120d206631f85b9173e157c2e890510d3e0c3c40c88b691031ab403882910ba22e7c2af9051123e0be419183550306220462d88bd063624e262dc8b7063608e431f85b90d3e0104022888b03a60a7488c87ff0ebe0c2c0af90e1120d22fe81287ae910316e413d88bd10fa24ac49c82390c82202a13dc5b90d3e18fc13d881984721f6c44588811017171435b47db8472074c14e8c5b223109ee021827b10dd1ab60388b9f0abe247c418882b0b62205432090511082206c34f86ad0636429a3dec319062222b23a6c81910260c4440d42538a26171c32c874c80e3074448f80712236094c423887d10de222c2d8863f0e8b08ec39e425383a201c488d891f0c82094c2dc874510b622f449c82370e7b0c6439e474583a2247c038825303a6446c3a2884d10d20c6c892474583a2446c3a283170642232a3a2c04304f7074c7bf4253902644a418b881a80e3247c34f8071003a01fc187827b056207fc88e8745108e21f443788810a2208ec14f825306091d16038807f003a247c13d82b103fe4474187869f22561f6c42d88bd125608dc818851304a7079432c85c70eca1f543a287bd0b9e094c88785288fb7247c13d912b0b720a6c320807100fe007415881ff223a0c3c34f8041008a1444405884d10ba08e418286590ebe1d8c3ff87e90fde1f6c893480b923e09ec89581d3003a16e4320807100fe0ac40ff830f0d3e08dc40590310ebe1ffc2e791189017074c88e8043208e22fa3a6c1e50a5109ee187912d0b7209ec423887d10da21bc11b863f064a222c39ec5c90d6f1a7c35b427b8b720c3c34f80350ce21904843888f113a202c424823b053a40c428881d30ebe1ffc3d7873d0e9a147c290824505560abc10d839704f6448e09e9080a10f0c3c34f908710b622f4818875f0ffe1fbc81950878cc619042dc830f0d3e074c843884d053a08e4182875f0ffe1914891508783a6006403d8071018e007403f912f04020cbc843512f808636041978f67049a3dc2896c81522570c3c894c6410d3e204c40d882b206216c437451278d62185427684410c8a11e2892c0431efd448e28887af0e9a147c155853f05ce1a52890c63f0b62447e34f86aca23b1454619511b8cba173288cc5110f5e1cf428f8245221f14fc13c85fa8e83)) (q (ReplayFast.packedGroup 6 0xd8c37081c103863c2c29882010ada09242ef8286a42f090c90b800d012635940728f3301623cd4035806708d211846ee8f37021e0f5c38886fd0169485e042824301623cd48f3806b00ce2fb45f7846908b6119c9048ddd01ee02b471986fb0e1e04541538f230d220c0c90ac2cd058618d2909c2d30c69483e033806d2412004c90752118e621bfa907c1d7241b1cb4905c6fb015948260588f3500d6019c2348ddd240f02b4902d1bb021d47e68fd806700da093404991f903cd47be07c810e81630e3c7988057072a3cbc1cc8f33073a3cec8f38067080e359490283c907ce10dc67090bd01260894115822f1e163bfc78a824d048647948f780b0a40b0e3c79883951e5e480e1c4920186b20dca8ffc1ab1d5d47f6033806d049a024c0f491f9816243e439a51ed9e5e0d641c491e9886e0dca8f3c389011247a479a839d07320e3c1ca8f3b1e663cc4797835923f20dcc1f191ed028e11d432291e6a3f347e48f6ce3323d23cd41c78f31073247b479951fb880e35928fcc6250c6647a479a83951e5e0e3c798839d1e76052c25181050fe614c416e812ea3ef3ce40d88e32a3e71c3408751e9a3e647a4799839b1e7602241c484c90ae547d63988712a3e70564791814d1c66130c8f48f3307263cbc1c68f310fe60e6c79d85311e160adc2ea852307120e04233852f02a6377407b808900d601b45f68bef06e6116c1db85bb0c6a16940e781dd1dfe043c0e1870b0e6607aa8f8c2b7038607aa8f7d0f90e0947a60a68e3323d241c48f6c403080e3ce40d88d64a3d73774035806707920f9c6708093021e46ec05751e9899202241c491e78ae617c479e51e5812602fa8f1c68b1e791846318862305c1182e305861123c3424c8efd0370609426684c86b0a3bb08a40ee51db8cc60b7285ec0452179476604c80baa3af1ecc33d457789fe15da8ead1170a39474e3078304a3a3033c0668f18a39f036c0688d60885310a4033842ea39b0e64648442d841610b28e5cc7f1856149464d47ab858e04b22aec6ed0f5615723f9c39f0fe547263d98802a38f070c0ea51c589f611d28e1c149025947062ea81fb0a7946fe0d18d64a37b085c85b51bb8dfa1c428dcc6490d7146de0808128a36b0a6c15e51b3980218d2813c23b204d46463249190a363175433583850a6d46be1d88572a35b074c321851ea3570c7c3dc51a98b0a0c328d3c3210b921aea8cbc663232d1f4e33485db0fa5469632590fea3470a8410051a1862e08ec3ee519f85f220628cec669064a45fa8cdc15f061546660e982aaa32f191417c8696a32b174c29e5193884e107a369c5d90da54646358908f0d71459e2ea9166a31719048c5518f8db21974368518d813200ca8b9c5db22e5462e2dc86b0a3131b6442951878cbe14f23abc0db0375196632c81e504a61d5c15d518584721ff28c1c18f032639fa861c29f2185460632e917f8bb21b3a85ac11f0cb642d28bec29f060d45ee0a6812c8fcf110c11d87e6a2f3176436a5177810610fa8bac3c109c545ce19386d4a2e31c34375516f84720a741854797877613e4274442d8f2e10b22bbc6490c7215da8b6c11b227d45ae2d8863f0d6145a62b18694a2cf0e1420d502b8cca174c3664577a056134c2bb857d0d62423c35a516586361d828b1c6b10aea1ad28b0d08f223d457e0e481dca2bb0394139515b8b7a16928acc29d0f23447c86583068deb1e4437a51578ba6199429e8537044a15ca8aac18f1d0d030611f80c104e5454e09384b0a2a308940ff514f839a07fa83bc10120ed45363b9836ca297427c269514986ce1dd403747e38f5a1f8a8a3c4fb07e51f66350831b053a1af43ec8800a28b1b9c37a51438142031a8a0c645098e1a5a89fc0fd024d44f637287e4a27708c42b651398c76150c33d513784e609d411e8202a113422426b476986361da43cf51359ec63d6433b8f2ca2671bb43a58288a2630f04224912f89ee138a896c28f051a023a27ac3bb09ea138a895c4f5225311242715127864e176c36946af8b6e1aba892c5b70d61446e333904aa23318e4872c5b709de4364844d0890d61438624a84caa1b3110c27783b509a542ae6ba81991a914286333850b0fd9425610c9080a117089c0f0503d8202049a818c639223d4036376874b0515114e25684ab08a6049a7cec22f0ad931ee11381dc98b708bc2b848538cba1fb220ec59708391ffe7ce852520191fce1ac83868fdb176436647eb82824202218c04f08611fa601b8c7a88f71a9423d40a580a2029234ec0210d391f9e18990d88fc3036c87247df8b56425212bc5c904ad1f76352903c8faf1a8487047d58a26316a262c6a109891ba635486e88fa71a9c85047cb8d4a40c23e4c51310a5096e02a825a81db08b407647c18622422a3dcc6a121550c2635283088a3b144428e45278a26149a0ebc03b03ad076601d81d883ab00ec0ea4369807a0da21b3c03d06cd0dae01e836a816300dc05840b3806e02ca056c037015902be01b80ae816b00dc05a412180960482088c039022102fe02480be83d301340f441eb809a07aa0f3c04d03cd045601c811486db00f41b641ed809a07b2089c0390225043e01c810e86f3013c1bc437b809e0dea1bbc04f06ed0df6027837c8d731a8435c45298a2614a23d8c7f30f611bce3ff86f28f5b1ffc3dc47398f96) (ReplayFast.packedGroup 6 0x41ec112802d03fd496e1c2866b0955441e3299106a2171bbc88552598a9e19e292bc6dd0abe2d5a92ad0252191494e86888072125494610082dca49b02b49268286a49f035414280ad249b43e43a35239a47219e2925d0930afe0c12924c7b30fa1491e1d58372a48b182430286070c6e1d543c782bd091e0b9c25b8696a48708e418252418cda18d291fc1c503fd1f3e1dd83c506e51ec63d887cea3af475c401523d888e132a91dc54f0a3948e63d887e4a46f190488f514f8ac6453c29e5235a45a0534094907b09260b44178523385a241ea918c56700e2023a917c43f01ca1092916c103020a0bc634386810c6901b6035806d05e2487c088522b84a2079a914c2a703a91a260a586910d121a0c29c82cb0256489e08281030c69489611e81f92447175c1375217a42e1b8a907c14d241d0ff607b811087eb15b48c3857287e30ff42c783f487c30fc41f085a4a4430444177921f8eba1c4a3afc38b06ae043c3af836683d314940f4521d81b61e14215521b8296088c1658302a42f1ccc0f392038492031a8ffc0d3006e012c07b86f0a3fb055407090bca21b01b40348065221a12e28fdc691076215ba8fcc7810e39108e0868476883b10742114e95809e012c74a51eb8ba61b528f3c6ed0e960a1a8f1c3670eea1c028ecc57122570224265509981e210fa80dc08309951ffe3ff901a87d30fa421f42e385c610fa838c3bb225541be30b862508e93c2e2c4859707f11d7e3ba87148e63055c265471b8a822ba2370c5e320410da62a0836889371a442b8442f8b564262202c3910ddd0f7633685d703fa14e2171c3dd07d6169216dc2e30c4e0b6a1ffc13f01ee122c09041d98386018c032873b0eba1cc40f582f10a8607620ebc4cb0c8a197c31a40b188b6119c31a406180ce01ac8f380b11e6a018478a81d701e2038c0748f331aca33841c6839301263cc4797846908c2377479b86e107ae02bc37d870f021e03d407b81291c65075e0308f1523ce0e240eb8f2f072e0e2c1c98f3b1e623ccc11785f520c200fc2178405080e0ffc27d83fb0b2241bc2988277052d10be0eb8f2f072e3cec0308f1507263ccc2fa8389087d075e0308f1523ce01140eb8f33071a0e6c7988f3b045e41820ebc04500c23c540588f3523ce0e240eb822f0bea023c02980511c6635942348ddd01ee47ac21f41d7a0e2480c1e480611e2a0e2402291e700ae023c1138eff045a3c8c0eb8ce101623cd4035806708d2377415381150e221bf4057809323f501862178f31071a3ccc0308ce107163cbc1f3838906e610bc798838b1e5e0e34799806119c20f9c075802b017510be0588f3500c233840eb803f23ce0e2421782310d22418426580df0dc23592217c49b1e66018467081d701623cd479191e301623cd40eb91e70712132c23e849d070a38cc21786e11aca14be06f91d8885f02c479a83931e5e11a46ee80f700d6019c1c483c90ad215bc2ef8225085e3c2c3c282b70e36048224dc06119c2075c0588f3523ce0e242978403080a101c3af8f3d0d16132c24d86d50d161b7a297c06119c2075c8f3803f01d641841128f0b0806101c6b2824d0a5e37740b78d6523fe3ce2297c1d704623c8c1158eff01d601ac03382a7022a1c2c05d8703012202fa0ebcf3b20e20e6c1cb8f331e5e03ac1f38403080e3ce46b280bb013647fa030c0611dfe14bc01681d723ef08ac0ee51e9820e18d20ebc52f01ea00bc0eb83891e7641c41cd83971e663cbc2038d6523d60dca297c0611dfe14bc79d907107363ccc8f4821f23f63c2c79d83971e5e41c40eb8ddd23ce01ac03380930dc209343f985d50a7202fc336870702561c3c71991ed81ee043a8f4d0711e760e5c797835907363ccc02b804323ce0e248f4808e8e5b071c0ee46e181623cd424a849d23ed14be0308eff06c708ac0f041d780c23bfc02180b11e6a479c1c48bed17de11a422e846b1e5e0e5c1c583931e763cc4799822b00ae023c90c852f22be18d2030d21b1e5e0e4c799838b1e6247b412186e123fa377490b82251e16070c0588f3523ce019c030805f00da119479b83d9016a1bec39681d706c604640b88eaf012a005c07d8e33093a04ac15891f8a43747f46ee80b108d23cd290bc04101623cd48f390611e620e2c2348f2ea41b01ac033806d03aa1cc438986ff2413044400680aca3fb47b4370824323ce47f4903920d1e620e2c79790bd00a601447198d6501ee024c904520780d6019c0078013240d483637091ed23ce015c12191fd217a3cbc1c4808f003602c479a806b241a1c4408780f71c66483e24e8128a41b019c03686fd0e5e02d41b281d6a3fb01ac036822504623c2c79181c3054e04548fa81d4a3db1b84121806707123cec83883971e5e0d648f686fb016a0f241b951ed81623cd41cb8f2f08d2377402291e700d601b41c4870f0e6e043c08a80f5001a004c07b82a7241e38cc7918545093a419c0958f0b056207aa370c6e11e7641c41cd839723da3cca370d2171e5e0e4c79980e51aca024c1218067241a021490b8f2f07263ccc0728d650dc2004c1c58f31048601b41c481d706ca4864291853123fa3c2a90cc085087615b2370c09307163cc4121806700da02b437d86ff0dee1cb43a587030dc2075c0e081c31e1614c4100824923c91b861c58f3100ce018402f806d0712))) (q (q (ReplayFast.packedGroup 6 0x4d5e10e9355828a1bba9a9c1450cee12f29a8c03d0ee61bbc0058366a69f038c8a1534d8b32168c2125207a40e48329a5c2a702291be637c81baa693455c2b45049845e4122053c0a9014e16929a3c4350ad14d16078822f0bea0a5a9a1c0ef087d43be1f285a4a1cf052487742bf853e0afc87383048b9b199c2e6501b8c3a189434b4275810e406a136c2750b3209b29a0c9e914ea408c584533f900e1aea99ec5ab246d4cee31c8602a3db04cc8f653398db6173299bc14b058e049a99ac0db22154cce87c9310a66303d408751e9a5c60e1a084c10923d14cbe1eb932d81264cb2993c251264d4cb606580aea6570e8c0475329809e442a380c7010f1610aa993c52503d94c96342867f244d4c8e1d18157092a075c1c35321812a035c6449312a63f17ac2b9531d887a0dca98dc75d05e949061b5876f0eee0dda8fcc12123f20dea3cac02d03fe08041519240897712ec8f98794a63305643488302a5974b2c1b5531786ae0dda98ac3a5070d4c4e06b83d5015d4c4604a80aea61f199c2859178a61b13dc985c44909d14c269138128a60f0564833530585a20b5c31a510f8dae443a981c72303750b2607e812885830b241608634a60308ac83052f9a1f21dc497c52ff8cd21b4297ec70f02294bee1d684caa5f30f641b38011015d4bde0278404a5eb006c011808ea5e70724152521f803200840475209a1f248228f1d21f0229005600a800d07b2478c05752f187b202ba977d22725850d6e1ad8372a5db198432f8386a5d7013c1ab9148a5d308c42b752e795722bb42778afea5cb1fcc971c5d50a714b8609d91ee813f027404f85a4a5bf126496a52dd807206ec39187250e1a4b6e3778007021d4b66044808d025204b42658663244d1bc601c86f0a5af0d5c2928378a5ab05348db52d3888e12d2968c401081a1692967c3ad087d4b361c5835706ee0d9c965c7710ef14b2620e83b708363c2c208c5dd2535098620884170b49096612c82610b49484607c875ea38f02cc90891c6a58f03e41538110a58b0eac2b952c3829a126409452c1809a1bb495fc75d05dd4af602683910a4a1bb495dc73b03d5445609f810f222a12e295cc215056a0bba95bc3c109d14ad601480c6a567111c260864508ed1df63be90b700060dda824c0f120914ac601e8395216d4abe2458bbaa55b028484d52ab80a6015430852a9819a2dc2953c5e317e94a9609f8bf6945b0f5406b80b4945715045664a298a2a28a4516854714554a5e085909aa5274a4c63b83931921325694b8c9518314a8e2f98568a543050c09d8b96a53f0b2c101529d81be4a6e04c80c6a533034c575c09501592b8e28c8c7a8e371454575871b15c528e651c8a32a52f085c1088c04a52b00f401d8c0ca5270e6c1cb8c6ea1d3070c874528da51a1baa948c0d301b62d2a947c6ef0dd61bec904c70d24114a363868114a49349242f3528ba51631141068c2ea517086c1088c1ea4e30e8c93852899726122c5c05287849a2dea574cc8d0bc63102573c51515c22ba42a78ae69473150451c52858a32477264bcc550cee325a941d28315f2153c58152838a86151c57d528197962f141538b82a4ff146c5f8527d809e012c5d7527b8c4618bc2588403095d49e66568c9d0cee316293bc6230c62145428c820304020ca416f52758b0a1362939c51923ed49c628a8517092a0e1a937d0f901590f8e1f183a706e5486e15b8ba296ff01045bf521398322e6c1538c5686db01bc3ba836ca27f0e9c07583e7087d41fe28a807900ee15b21f4c0eb07d136b6062909a9b0b2fac5f282a7170932666418c9909162eda5bfc0ff0136426a49ac515110f022c044856c8d131e9486883068a6b058c0b0803285b3012c16c8d48895341fc25c44a38b12164413942d996fe2df4027804d1b5a361416c85310a6614d425484a30d261a5424e8688894701346c2921b1b32013c6d682d90a6236ec0ed8d81094636c433b8887126a074c41d487f839a0a92251c04d1b0a076c6c08b7d16fe013c6d682d90a6a12a491385311b7649c416986350162117425144a9809e36b40268d8505b214c46dd853516fe2df430f86452436076c6cc8d8124ea36c4058846b094736ac2548d2c85b301346c2804f1b5a014c5bf8b7d227e0b6416982cb1b3221fc24e84a3103236c40ed926f1b0249d46dd487f9b3201346c2804f1b5a1fcc6d592130c8a076c6c0926f1b7649d428d8db110fe11ac939526f844a49da909c04f1b5a1fcc6cc804d1b0a2dfc814808d07460e948a08db124d636ec6d5926f1b0144fe0268d85009e36b45bf8b7d227e080c01681cd24f2128c909812aa4f3013c6d6804d1b0a44fc101802d24e236c482b8d810c8a486c6cc92751b7649de1d2856ea4eb191493786771b56221c2379273854e34b2938c14d093a04aa89fc04d1b0a415c6c0804f1b5a0234044913f1b6212741c3802f025544fe0268d85044636641128dbb011212dc33b869b110e0a9c89f8d2ca4df19dc28d893489530a9c28d887e8947128c2548634a427022c044838720c60d7416c9212a4db088c101526b838a0772934c221045e14ea933c53d22a214da91dc63b247549960709142a4c7195484943bb8776138a930c47707da11d292fc66305bd180e8b086b48c03180c2c48600a4bb1b64367525b870a46c492d84b50a7a) (ReplayFast.packedGroup 6 0xec424d5217809a485a960c03b25814f2e04285728ea316d48d681d30ea143fe2a18b1e8f4b19949e545838f421e9487f90d10b060c2aa03c5b9280d50ae2849174a8533cd40cb8da0a84f0c9c987430d86260c32878c29f21e1509611d8304a82319aca0851a9a22e1ac284fd035213e46a2a11c70f23d9263e2e085e48b5b16b44c75421876e0fea9cbc02b272d507e81d84caa18b1aa486249ef84fa27baa0ec391221546a68d484daa8371aa41e090c509d2058484d541986e611e2a0bc59707f5505635285c904761f1aa09c63b053e0bac0e9924326bb50043b152598c7a4d723cfc63b24b119f61d484788c2b0d8423c448389fa44c2156c483055a2892306c79f21a2201c30644838c9e18e484642ad8c7a193c18a829f0af618543d987550e9e0bac9ae82ad0cfa0af407b839d09064452a08c3850969423614f831526ce447c8469408a81f104c2d2540d816e0ef41fc540b828e04aa8dac2eb236950269b3936ea11b1fbc2bf904321194e9611d9404861b0a7c351815f273e4e9418643ef8a120f041f793d0a80b50141825407a30a501686586b0a8071b6c85047b18a9e1ec2931c5c124c54e662e98665273150063a782aaa7ff0e0c29e50758b561ac2116c22d20e94f36041829686ff0dfc1af52758cd64f32929c23924a543ee913812e8f83151c3e090fb04a50c3693a830ca473153c91c923a8fbb16142c08c9f0fb94e7e189829f02be4e7a9fec5470a4d4fee32490b2a7f314542b48cac8e7f16a413e91ad0e7e21b29dfc66d277d4fde1909092a7eb0c6c92150b1852242c28f0c29d0c920c642e4823b23c11e1e3c3842aa7e70c2c9f8d0430f5d46860af86a523424e7c3b193a309b54fbe17b81bd06a94fb6148826c89f313e481d43c58c664ebc1e284eaa6f74de49bd84e2878f058c1e384ea8fab150c3ea53eb8a8646b2295c5c50a551cf611c85b90e792be62a78af8a7d313f48bc53e78b724db29f2c31726d94f8e1108296a7c30c9498753398cd20c9499c5027862e409a9d7c2a1275d4f7e3338634a7bb08e49bb53db8a1245e29eccf151cbe065c6c453d7818609b29eac50515a14f4e2e784350bf915ee350857a9eb317042d5936e8c2b1d8c7ac457b8af6185487f90d11eb3200c925457b8b0615ea21ec43d20cd3a7e2dd8045007e4f3a6d8cf591b62065c74f53d18a121fb279bcda31d02065c79b53cf886a0edc1fb53cd8706499a4d1c9a30a86269a9e5c5d30a6d4f2633384aaa78f01cc01953c58cda0b728d2c51323494f0e3878784a783166c31a53bf8baa14da9dec53f2779121e24390fea77b0b9c34c53bb934a15044d553b98cbe14da9dbc73703d54ed629f83dca767015402b853ca71716fc9c545298b7e151c3258528a763151c325867aa6e7144c9b950f3805e00c487953af854600ca862c5dd21894eb60fe82dca7570b1413953a98bba106a9d3c08b011215ca3d8d23b0f6217929d2c76309b24e8e2c090fea6e7195c87f52498b52153c9249372a743174c3328538a73f1a943d087a521fe43442c1830c88f7057c23d539d8dde48727afcf5f1ae606c471f539b8bb60ca42b5539983c614e29cbc02f02c94e560848164a72703a405d53919e3a3aac0d38e2ea71f040499b538d9ade38ec0d88f5a9b2b36547948e310362358a6cacd951ce6067c69b514b83ca452a9c5c5470bcd2ca62a78b2887df189427543df87be0fbc2d253898cbe14e21c1c057070600ca9c3c54116594e162ee826ea7070534094522383fa488a9c0c5471635125e24b907b0969452e32585bf0a8e14a43f1867aa20f441c22184ff229620029bfc14b02514df60fe866d07ba0b7429f82e70cf5147e14f815f0886327c8be44e78b6218fc28f4457a6f214d427284e708ae4dee1e38032a6f311541e284e2a6ef447c86587fca6d31fbc2bf93688c1b140c0af86bb0d7215fc2be860d08f54dd688f908f2355469e819908f234d4dce321854f26b942261da84ef21114dc63a187faa6df4584849536da46e432c3e55243853a490a9aec2eb0c9e19ea96ec13b25b90b8e07582e2a463159491841d78a2a075a054c59f0151498e2d59262a57f085495f5323a4e24c8a25dc13f09754bae1c592eaa38f082c8e352bd84224af23bec04f0ef9488609e9220a29f189c8a7502980ae40a2929c65524a54d5e0a2935ca6770e749ab52b9826a4ae2993c211264d1e563e28794a5f3192499d51ff81a64be28fdc13523fd476611891fa8c170ec48ec457b8af6182a3b4c5030ed14d8e3339362a6a70e749a9534b827a4d2a873c05321cd4b1e09e92c6a5af0e5c96b536b8276043a8fec23123f907a610881e8a4530854914449b8462126a89cc64b22714d860a69360a633055c97d42c9828e0b22962c22b258948fe1189318a47716a491d5233820648ca8e0c66d2381479606591e4a3a303448e851cf81ba473a3d5c14b0f551f5632887d48f9319443e4425b8442096a3e0c6a50f81104606f8410a3d7087c91f42d980920b622c6c66523d507462c681d0a4a70c54929908c8153042405481649b2b065c0cd8d94a4c745849315369a0860c129b3c5750af247829b2c66d0a794d8e2e991eb094a14f2860d02303fa430286dc22d21b54d8624f812a88bf117c2378634a6bf17748a1535d8cee0bca9adc04b02721bba9acc5dd083d)) (q (ReplayFast.packedGroup 6 0x188c31885150a320b7c12d8610a10749fc5f2494582f6059c6b341878a2a2c344a28187270e2c920c3d083030e484c4a286230c62525416e81db233e3062a4ac187066632b20c3d2132106251458686230c62061c16e832313662c9439f89fc830f420ca4c89350a2a15a4955862f0c36520c112868b217a061c23b5213928a290a8cfcb2503a626ca4a2c94521070be428a8569068a52524a2c2b12106467c4a28c57173604f49dd921318320854177d1e305dd4eee28c81de928b2c3428c931503be251298ac5152955251658693810c36467c5ab9083056219041a4834b0d6236149dd87ef208625145528949853a490c11c8193061525169c086710a2a15042a8855303a625144a48c09180e050406c9080a33f52bc8cf52c181aa4b02910c2a72441467e318862329060b7419185150ad2186c34b83b12952526449a85930b3618bc28b919f262a04a496a8027018e52d43cb850d084952d62c9859b087e107aa57c5150ad2420c31785170c361a2c23b91c5248d529e0628272a92b2c3430d8b572929420e58092ab0c4618c428a90830ad2529c345818706660b720c3d4990082046484d811b0c5e186c11287c5217a11c40b98187018a359aa53d4a90a2a15a48cf82c8a10752bc84194a6a9671be405754b180760854885508380824aac08c909b0c36420c23284690a6a328c3c89113a2262bd23c8c59b0b161e42a57cb0d0a2a1504584530184564c04a56c3b107e914d628c85170a6952ae5178541146d46a68d4851ca953188c31882df0c220c8ca4d54a78dbe4fe2a52cc7d18da0f545a4548786c2521aa51c0df011d528614e82aaa93f306c623824316a9527660d8c59054e2e72a4dc2250f89526628a9497810e02142b65495a7f24e0628a93808a6b14d486353bb8a2a4eeaa49c171023206146b35381a702153c2a08b2aa70314549c08b22a923178c623548f8c4618c412f825d05b92ba65748ca2a54f2ffc9538be8a91b305428d8c72a91718bc30d9489875211d2a17cbf1168e2f44069813b285d521e238818908ed5216006936a935f074c4d752ad82024ab2a41c6230a2a186c2b482250d2e4a1e1d8856ca433145490c4c2fa50e30baa04c5d528111cfe11b873ea9030ebc35d547f948228bc2a18a36a1bb0eb486e509d9f123f2c1218d1c8a57432484e852aa8fb3c1467682431e413e1e7e28f8704863462349c4c10d2540fe9d7903e8aef110c2bb444f8aca159c04743bb889e0eea588c3c1162151ee2ec83b7084942fe2e7805700a20edc85f54798ba619949d95055a0aa3d8aa3bc3a3075a106aa30c55f27714c060219300a8bf1b745ab542b80a6015c25a44978c4e125a9f4c2531529096612c80a495b3198c37447b195ae2b7c56e8ad90b6217043d8532b80ae4caa1bfc3b706de0dfa9eec4f720754f460a591b6a78308e418c936f8b921ada8efc5b926dd45862779124a1870c4c861509383223692588c5d908492c3e1d08386960b0a74320940495fb182488f4af1823e0afa56dc4f714471124a154607961e15d43038af1144613dca1544eb8d524f042754a71961e181c57884f714e12a6632886bc94e315d43038af1285618949e84a238c0e1124578499d8b724f72303c607161d1e4605b83fa8c0f26742dc8a990472288c14e864127d208d611a830a89b313bc2db83b528be1b9c54c815f09ae13648b086070c260c3c3c849e58476518235dc5150add15d62ba85b9133915d658894770ae915ee3fb8bbf235915d65888a99212615d435d8a71053e19542bd863f15f91aee58890930b8a2c142e489e5215a2bf456d863f0a0a1aea849cb1115321adc11c899c8d6f1adc849860923bd424e84986050d6d51de18d8a988d6316ac88f45b38b6618fc27786b0a8eb194c28286bca8bf267458787f92066288a9f4c15f15314d7614e87cb0c824d728b0d3e90cce517a35dd1610d761ae486487b90b92194c5828a7113ca42b456d5473844a0b6aa38c09b006550261c293648aeb184c303857f0aea08d41825369a6ce50249b4911ea8df408c0fe841504d951b6865942480b735b40d78e38802f1c3c00b805b022151ae9878333214151a66cc8e77032e3cb2a33c44302be136a89ec3f308060d7a7adcf5d0d8e3d6a89cc5a307e540c689e90308f93150c3e447d58fee1fd486787b30faa0acc89c546586364dba9fbc5c927ed518e12380d50489472635591aa8f3f19249fd91c90f3d423e84786baa8c30c5c18451c1a8220e148b391c1024a42a28e9c6bb0d7215fc8e9545f8a022b6aa2ec5c10d75436628090d8a7a34f44578508d8caa4232a2dc32527b5496e2ea925aa75b187c30b93aca8b3078c12b51d78c92475c9fd4b218a8e150459054578c8a1a5aa2ac5d90835514e20d945187460e1a0fbc1f7047a09baa27d1330432086c33d544d88e205fc23b544b86664c3a9cac0a7272951268dd91eca88f0404a22c0a102c94bfe19292fea88736e40cb8ea6a883194c859543f839e0a92862c23d218950f6286841aa877197436a50e9841643a2a1cc3a9008a014407190daa86f0edca1ac43507e550068c581d328021fd2a19c50121c9139e273911722d550c61b0810d08f150be6449298a85b03dc378460d863618329f5c5b527d54d5e10e93568a57194429553cf8b764f3a8d6c5b5235947f602891fc8937) (ReplayFast.packedGroup 6 0x4cc07b8121066a30e410694d918ea520c19b8b6d032e2fc2a41c33717e20364375840b18de1054a4154d988fa145428b8489091a31c4a288c6ca9a7013410886eaa547145463c868d2545533e1a98c78a98f035c0658c6f16da01448245483871a31b298ac389299e0e44927d49518d917ce11785f30ad9467e8148c6ca2e3083c15b81e69553033406c8b68928b01044a249ab8b26162c4d58aa9293617ea858c04129252aa6554858b173e42c4112948095530a44311861b0dba2a9434a94c50646467c1aa4aa585f249b24fdc6230c36520c34a49f98a86181a4fbc19716b92696a69851d831e06445ad4187830e147418789f7063a0c4c4e591710a2a2a545098aa513f2261c4d281d305d62aa44fd4aa586262a928b8c5930b3a145482b8ae304dd2cb6121924e964f179c51bd0970d61286e15c8baa934b261c55289f90a32077c4d28a1293f7302460c82b3298a30124fbc18714e914760c38a750a3a0cbc1a48c68911b145428c82210405222e4fd8bea8ff7531c60f4545822a013c1c891708a3b16742c989f7030e147413982710666536ca628cac8a3b4c544fb87fb13f2061ca6f851d189630dca6c8c0b1ee62c9c01d834b17da050406c8515146e28bc44685448a3b27dc98a94dd0b3a164c54889f9030e18bc30d94db142625dc517888b053e16e411c863f230a50143b284ed177e14d428e8a1b06c2057c23c916d1659537e0c385930b3a145482b826f0666536c4fc86230b26162c28c861b23ee1a542fd93f8a9bb4c5452154d39746068c5b0531593ee534c4fc81870c46146430d8aa503be261c0e98c0918160bac19994db15564c5434b94c5180a0adc5d2814d103204b2554caab0a822aa45934b2d81fe2f341348b2c81ff010428c8517014203fc01954db86662c9aa6cc5930b3a09bca628c66a9a727dc3fd89f90a32077ca3f8b27066630dc41f8c0b1ee606140b88b45179a090ca64c095249d51fea648b00a62b27e4a3f9314964f27e4311858b0c3614fc5cf8695164d530e11c940493ef4eec3fd896113e2164c2c589cb1376530c9f88c0b0a7e27dc19985faa98f0adc5d454c3a98627c2a62c5150a320894101531593f2188c2c5861b0d2a2e7c5558b2313622c9c9f84545a62a1514899547f85d6315a9c0c17708f1486e5d38bbb0a4a2eba596cbc717420adc5e549fba4362f9a4d2c1d318111fee4d287fb0a2a14640c38249040e4e0461849a58a2a14640c38249040e26940f294c6934b1fec28a8a948ff7269414f8515284a1d9486890cf0ff6094c58d91211659269628a8519030e092410394c51862188c30d89f90a7e531434a89a50492061c28a81e513f62c6ca09947ea98b145428c81870492081ca6294c78666308aa62c51503ca2c6c59685b126da28da4fcc34513f12aa636e8aa8a7032a540f289ca93f35314656818724da4e041968341298a49fc4fb8c31298e31a24fbc51513ee27e42a089f093f72cac53f81e513f54e062c9859d06820cb413750ffa9a62fca593d3810a2a181c87f8b26a39b47341ce839b191547368e68c9aa9af0e441c78c9a87c7145c1f154d59922149461454d397ce14945ff54cba99632b2a68d1c506e5533e1cb839d18e149b628a851924d95336636851b181d532e6188525190d2c7e6568c790a36306a51ed08317fd26be58f89af1479531619694c4a9934fc44d054c58b2653142ce8515030e14641188203068209baa62c515030e14641188203065a5312a63c24b188d53160c38515161227a453a81e518460c4454e54c383a62582a60c743048d4fc68d693f1248552fe1d89387845e1aea4d2c515270e2692287cb4707ae31ba0c3c50f297e08c40c382f92902164c2c58341068a17faa5fc50f030e49fe2c9858b068249faa5dc515046252eaa5ed26106e552ee1d5856ea227444c58954b99776063c5ef53c796762fa41218be4a063146428b807b278d19ee818867aa96f2e845ae8197178152d65e28bc904862ce2a43d1ad0f521fd4819523187621aea909c087010a1aea8cfd2ab0c4618c48cf450fa556061c31186310a1e484c1a58331233f0b7c16e8149233d484e311863113560cec16e519f8b26162c28a85ff0bf60ebc0778225246215ba287d2130a1e289c8cf90330fee2efc8d68b00a33f289c28793bb24262c948cf91ad17ca1ebc821894915592d3e6208c1504862d3aa1acc351812090c5a151e7842a086460349ab8a2a14648f3450f92ee26cc3209213030e188c31885150a32143c18782dd13560d548f3c293052208024d5c9a50b6214544d5862f0c361b7489089b10fee1fd43258bbf0f6619e428e84b7290d26460c48470907f302c62582a7171d143e320869f2426061c2cd850f0b1614544d289ab130e16c441f91e712c2171c3e5823b0eca2c145df87c709da14741b083cd286a26428f3c6230c621454191829105ba319c1aa82250dba15ba41fc843107e4eec0c385df071252d4124832305222fb46058c4b186e036410a814123cd52d64d289b312ee25844c385b126d90a2e10c80d90515484e0c3861b0a7e517c90954af9842149462754ab83e208caa54c3e706e5525628a8517093a0e1a909cb01242615d42a1851516114e1e4d8854313554c760228517074e4c7417d527f868a17ea909c1870c3614fc5928515165a150ca2f8b3084b7)))) (q (q (q (ReplayFast.packedGroup 6 0x1cd45e884cf0c5e138c28c81df0f7e303243cc17d17e11efe5768a1903a6265239ac1d5172203fc5b68c7502ce067c5f8450f98ea07545c8817302fe2f440ca8bf081ff014407f41e78a2a145c58741d583aa079c6268219042a536a0ead06503ce313409e81d5175a03dc90481110f7e03dc0258c6f03ce313409e80390a2a145c38587110e2e42dc1c49293071a31b41c3847d02420ac415b94c5184907568328c6f03ce313409e803900a631c443c87110e6a07545b680490dd643e49dd8c0d054e4b1c0888bd101ea1cac5a3932d0a1e48aa395c5190a2e00fca3841d58a324a8c43c8711240630e48328c6f0e6a31c402981e7189a04f401c82a7258e04445e8800700264ab4375803f0e562d1c12181d4a407014c0f38c4d027a2b8c60682a7258e04445e880f5255a01f49a7948f024d21e683287bf10f1467e110825d0f8921e601c906518de31c40f38c4d027a42dc0268c2503ce31340ed8c0d054e21e2638c38907320e349278c70a0cb467c5e8906517e206540c89202a0cb533c8328c0d233e2f4407c81e7189a04f490481110e221bf461c8181168e090c94d5065a33e2f4407c81e7189a04f490481110e261d7457181db1872309483282b318ba0cfc63c529b812a0354056520983ce313428c92fca33f48248cf8bf0a413482406980cd168e2db401f805108164ab463a819b175948260f38c4d2536146490492fd854e4a8e0ef8c0ca5371454104821d043231dc61c85f5075e15b2904d29b18ba4a8c37d93bb24120cf463c520983ce043430d8c0d189a04f43178c39102e4e045a348178072090c0569209102e003c90686eaa547079c626813d25f90a1e391870d2695079e14381e717e231e419c8c5d253706840ce920398ea102c5b651dd84364bda0f3c1e7233f0434317861b07fd1c6612f914283cf1c645f881e721f22f448cf8b4723ba0d3461c51dd81aa4774575519f83022fc438ccbd103ce1c34970428780721c64612804d0f7e0d0461c820d233e2fc409d9203049209345b6929d2536467c38c8c25068230e4106804d050e00e45a391dd285d4a6e1a08c390e32309401c804d03ce1efc106919f17e204ec901824d16da0144124870d0a32145c8a180a100f600cc07a936aa40731bc90182872265480e9018c78a3bb146412191dd18194a5e2cd858b03160fcc297522b82f231ca8cfc181168e079c3df90f902d6060c5e88c730a1e4c423dfcc6f0e6b035c06d8b4703022fc2143c389050d1c6693682cb175a0b1462e819917e20d4463c41e7821a18bc30d81e724da0b2c1628bad18ba06640d28bf117a20ffe0b6847883cf00e4612804d03ce2eb409992a30e6a1bac1ff87bf18dd0ffe61281e7175a04cc9518039009a1cd4375919f07fe2d1c06a80d30e31467e3bc83ad07420ebc6388c6d18ee122c292837c8f7f037406d871998720d345f843ff807e30940f38bad02664a8c01c804d0e321cd4375810d0c4618bc31886290a2a186c3df8c7124f640a463683ff0572317419a8c3901b2033c5f88b6d00a202640b492968f7f30940f38bad02664a8c01c804d0e321cd437587bf021a188c31786310c52145430d81590e8e31dc8cf847d205231b429284cb0ce211e42ad85df07d1467e07b813302420ae462e8335253630e239acbad07120a1c39a874718ee0e446368403080e31d40d88b6c8e8f08c434894808e6b0e2431186310c52145430d8c71071e49ec8cf42878a2a48ac63741eb818e009c09341e783d631740f383351871079e2c9859d04f21cd413880c303d6317494d8c25041a079c0268747007214549918bf102761bac1c49315050e531a991c1eb066e317294dc0d926451cd639a80c901aa033c5a3929b16d91cd6612820d03ce07ac62e804d0e8e00e439a94d9050e520c375428784f2052c029851507124c5463b823122761a3404785df008600fca4f8286a9b307ac62e8c25009a00e428a94830dd60e2498a94c7a5d231da39ac1eb18ba309401c8515010e1cd497494c68e6b30940f58c5d00721cd4a63cc77262a534ca41c13b26470cdc5f847358d1a31e20f3c14b03ce309402680390a2a092439a8c39041a09345b68127004e031c04380c901c203945f88c6f02761bac915c399252631c434892e88e6b07ac19a8c5c84971b1c63c41eb984a092c612874703d630e4106873518de037463c8289240714542ef85e318ee1a342b4473598f230940f58c39041a013401c851520b231dc98a92030dd6036439a520382761cd61a88bf083d70d3c63c41e7984a1cd41589483058e07ac9018c7704224c8c91581e6a6473174125cc7904960d3c61c52038b2631e42cd85150d1a416497483a5083507ae1638c5d05621cd431786310c52145428b81eb00d204ec09f8bf118e24c8c9618c6d004e480c8ec8c76a4074c9c2928b6d03da038490141eb858e3174158873500724a8ca638c7703d648ae0e19285181907ae91581eb16da149420a8c6ca98f53641638c5d02960ac4026873504624a1460681c32456079c5b682490496031c61c80190132487c5a38389298e1baa951c20d042230e49518c76a9b35364105820d29b730345718c38a9b3032404382c718ba0ac402687350a2a1bac98a8c7725d24a143488c0d18e2070c1cc922b18de03945b654838562309402687190072188c3188bad05ca) (ReplayFast.packedGroup 6 0x524c8e2424f8a2e0e7c1b985150fe6015c05e85930b3618bc30d842124e212945d1824f24c22dfc5a38bc0849f0f242cd858b16760fe4996846d0df6508c5c240bf83aa145c12783a707c621e41b983c904a22d240658093265a1bdc38180bf017a18bc30d8705175e014c5b68475128a0cc462f4705a65a1bec38781a323da2f4c0b38b9284a30e9c43c83e3017a01140b580570c4618bc31886290c36359c08c8475292a3ac2127c1d5017a093c05e85930b36094420f433f8dfa02b2128c5930b3618bc28b861b073e10841b992712389025e0ea8c4d012e3172127c17b02fe2e4204bc251012e166c1ba85932121025e31785170c360e9c1f183730792025c99686fb0dee1c3c38191e5049e1c1423a8945135630bc19d833f188d30be61b8b8f18962b8c9a58c0a928b188c2c9830f0642061c36786d9261e4c62382c24f012e145c1d3837307924cb437b870323ca188c2c98705061e0c840d481870d9e059c1a98bc88e0b093c382894513570d3419b8c36928b30d419d8c4a8e0b11a4a6b80970a2e0e9c1b983c9265a1bdc38191e5049243e437d80cb006e012402285190e0a439c3e281dd192a1bac63b813717651c1602480bd00ee08243758c77026e2ecc07e8944849f025c28b83a706e60f2499686f70e06479412486fb0e1e43e40658037009202f428a8519049e09343828c2f0402088c10f820918ae306463b934b193611a45cd47058722086c3758705027a0cc41a18c4a8e0b21e402285150a321c144d580531ace03f45c48b8f05aa081a4d5c879008a26ac23481191ace01546158139174d1c16098870502ce26ae28a851917122e041008223026e2e32382c101024e059c5c482d5171d025e43c8b530e0a2d040b580968e1304cca164097874e21e40228b39012e068c59b40979672025c10d80cf072203bc02480bd00a6439c0a48d6701ea03f459a86f1027a2d0c8338229167e2cf412681c3017e07a439d87088e0f06a419d8b448e0b21e42fac35316a909461ba83ab04a2032c067870510f231b45a042518a2e0eac1b983c906ea094437d8707265a1c1443c8c6d168226ac05f80970be926ae124824d29362cfa382c0bd18e909461ba80bd04a2024c04b8c7510f217d60b58b3884a302f41ba85f504a2145c1d583730792012405f87090e0a1d2c87c80af18ea21e45a08c790be2177c14489ab041a2cfa63cc70f075614542b6913b041208ac5a18b3d00764d2c63b8b3508d22d3263ac5930b36107a2fac3ab0b26166c636841e84a30924a4d85f5185209341288c3d067631822fac24929360eac43c8c6d0bea00dc59f824d168131b628a8c6c8beb17d4124949b0e1e012460f824f18460cdc610821918ee30ac2348b89269649cc60245f58e1e0124126825118ea17d461b8c79066e30d263cc70f0a32083c63b8c3f08d22e2c9a591f7180d31de1c7935498eb0eac31185150c3615b42b4913b1f3a08ac61b8c35180e4d2c5c58469067e1a5a62ec5150a2e2fd41d383e310f20dcc59d83c9006e024c06580af0df61bdc38180bf04923174a4d8be7049a2fa4636c5f51f393176387876d00922ffc1c88c5d17ee11a45c291ed174631b45f5813d043a1bba636cc6d18df0b2c9364c6d97fe0e441ba90ff17ce0df4128847d0f562fb262ec3910e6e0124317861b096e4cec23a8beb250a2f9410b935b174603f48b6933705620b2c5f6932717cd31361ba80bd0b26166c8c94c398a2e0eac612c4fb06e52fc631785170c362eb6a4483729723166c2c5851707f20dcc03c948b16db04644a24b47817a164c2cd85150fe6108425289a4961f32b4a488c9290f3145c1d394a8909718fc2d891a889133264425848509122eba425cc7f091a2eca395c05302021caa3dfc68b0ad1138e31785170c360eaca5e424b874652520eac1d5172206248b881d5172221e412584e309322c3c5d646118f7e181a125c4e303aa2e44311863105922eb463a918d02a6212c172861120ca092c2864611a31a31d40ea8b910592054c425861100f20be4265484b83aa2e441648bad1b5a212c863816717e1212e271927118da31d461281d517220b245d685930b36167428a8b4700a22db420f89150a4a31dc3a3907f189a17d415b8c391522212a5a3c4e30a1a49c46368c75184a07545c882c9175a14545a3923f18ee14945368c7905721b1c62e4c0d95de2aec2778b06968f138c2868c4d049607545c882c9175a31d461282b7026e010408c909b09c614349388c6d0c46164c2cd85190d9e480c0ee8c0d252a070c9048bd1099631bc20f83b1013231dc5a380d7257948260ea8b910082131c345808f18ee032495e52038c46164c367808d0db2132a63ac1d517220b245d684e30082188c2c9859d0a2a146430d805520ca14348c6815318ea080c93694c5040e223404684cb02321a5484d86c7294d46360ea8b9105922eb46d691718c5e186c2384dad83aa36b45c8506583aa2e4402085351b5b05fc5f8cb0f17e131d693880550592010431185930b36143463a8223058a1f14367868f17a2107c08c8dac98eb188c318861b05be49dc363808d044a1a542654c7380a24632638c5f721312f460a992fa961f07545c8818f032e2f4407f8b6c8f7f1454941473981fa426a39ac137056e45c417987390eb5143e2f8856889c7166c2878c7518e6)) (q (ReplayFast.packedGroup 6 0x18c42c5851505ba467c10085fd0492045c116824f02a2053c4fc898b15662a140af94b4849f188c30d8699192e181a116cb4b187a304410d8b2c82a3036c1eb8b49169a2d0c59e804f028a087433b803b2101053e28a8acb159a153c5614117993631145a98c19221a2cb2089c0450c5e162c28b861b06e611d4a0681192135044602880450c4618bc2c585150a2e186c1cf87f3082a0dcc2578475281a1ce2073cbbb07222eba059cbd717be19dc5e540978a2a28a438289f90a9e28c2036c097069601b204bc06d012e0754317861b16c202cc1d580e70226045c08883e3029e11d208bc68d2975044e28a85f282230754036809716c2039c5c28beb01660eac29f862f0c36044435d868b09c611d408984ed022e49cc5f24117854e25d4425896e82232fac5f4821917ea03745c2813d0072145c1d5837300a201142cd858b0a3208941158be717ca3614026811717ee11841fc8099006603d408887110e2642dc95f906d056e52545d14117809a2fa406e8b85007212dc1cc84e3022643a2073c51701660eac1b98051008a166c2c5851908d211b45fb80e717ea0fe41cc80df013200cc07e8117174642f49398139041208c4112822f17ca2fac5f38be900760adc0e180dd242d039e28b80b308d22fdc1d583730792145443c85f1080e41646368b3b0ada2fcc5f58be902260824027838f028a1bda059c05101ce0e9c0728151049e08b42348bf70a2a101c0a8919f21fe4eec5f28bff0c46186c5f586990cee02cc58b81d31465093e9dd80e702a2467c28a840721fe0f8c317861b08ea50e46c28a1e82a30e9c43c83e327762f94317861b278e0544127847482a321e49dd93c717fe145420383a707c62fe407280450b3618bc23480ff01662f042748beb02a2419c87f8997099e1a5a073cbff27762f9410b803b00a201142c9858b0a2a14645fa839b01ce11a45fb877b17d24a9c2fe87b101ba25ac9ad8ba301fa426c04c93c7134e268c111929e9347162c28b90ff073e11b4a06837292d7037402880450f0a11b45fc81190866426c1eb809916751dee073846917ee2ffc311861b069e1dec5f548178cee181a073cbff17ea0e6c5c280e71676035c40b896b027a04fc5f5943917ed25ae9dd8be5233e2f9c0e1804d17fe085c01d80450dd61c344b591ef178125ae8cf8be701c6014405092ad1746485c15c871917d9205e5fa80e71676035c5c28bff07364eec5f282170076014402285930b164a9c2fe93c7106e205c95687091745205e41b8b3b170a2f0457586fb031a1bbc23092a481cf2e1402880450b26162c28c851701be026401980f5102e04f409f8beb17ee0ea4a1c837317d24a9c2fe80e6902f014428b8519008a026401980f5170a2fd45ff93bb17ca18bc30d881701ba2fa48cf8be703864a74124896b13460444385873303d22fcc1cf949524c214ba4d1c34f1b0925ae317863102ea042a40bcbff27762f9410b8bf50736205c02885170a32011404c803301ea1bc45c249458c5e186c23a48178c5e145c30d804f00962fcc5d1839f292a52f23d8cbeb17fe188c30d84b70ef719dc34c86068e5f0144022859b0b16145c1d4846102b20dcca5183f88def03543f440b38a2e0e9c1b983c910f22cec1f1862f0c362fdc23a80ff1782025405986fb21fa4d4a34bc40b17f501b604b806d1801156e37e8798849f11a45c2851706e60f2459d8045049e1c4437e872f016a02cc06a800f17d248a4a1c8bea849f2e1402891ed17464ab40c6414f90f20e9c636811316762fa406a851706e60f242348747170a2fac09e80b50df61c3c08a92731b09044e28c91f7278d039e1e48bf517fe0e6c28a80dd043610cc3c2870f0ef6044c08791ed026204f45d1808f17d65254111822921fe2f9458a855b03a6268a05fd491195901b60ea8045017e0ea403680e701de053c311861b0d2a0c040288b7c829f039c43c846108d22fc402286230c5e146498c8b7d080e13e42058051096a4ab41a3834303be32a4652949f293a2f84267896a81cf01b41d4846108d22fc4022859b0b160fe407385930b3618bc31885190a2e1cc45be8051013200cc0b4810b292a126420d40e78b1611842348bf10b360fe407383a9008a188c2c985150c36130434a87f3083e0144180406d88c211a45f883a9008a164c2cd862f0b3a162c28a806d049e0fe426080e70fe6107c0288099018e506c828943c80db11842348bf10a2a4d1c3a3846108d22fc41d48c6d10f218c428a867109821fcc21a856d13f6082411586f7081601b48e1833123b501b65de8c3118b201b4643949f293a12344b4406d856e04dc5cc8b511886305c15380f700da4b0205fc1d5029e02fc34b91fd16f91a5e28b83ab06e6186c31185150d2e4d1a05fc3ab017d053e0a782508e0b145451c8a28817f166c317858b0a2e186c05f837284a3162c2c985f91866184465640bfa38a13ec05f414f83aa188c317814f16fa102c20384ab0a2a07543f9862f0c360f8c23a8c330592122430386230b261b3421387b0829f0e9c317861b07c611d40a780450b26162c2fd825116f91bde5ac8b3316d62da45b2813d26960a9c06a91bb102d094602890d6849f164c2c585150ad24e1c2ff40bf82f60fe204bc0bd03aa011431785170c36025c05f8bf300ae0e7c1b9824f08062fec0d88ba3292a) (ReplayFast.packedGroup 6 0xfb423684a9173611f4127936b029603d4094443d990a013c03681d501660f8c64880db028647342368b9b0072156a1f6c1d501660f8c8e6806d0a2e12bc274843d0aaa326c6488b5301b611b41f68b9b06e600e41cf8c85009e156e25486eb049e1c3439592e117bd15560ea80b309d210f403684af07c6473428b846d0aaa314c6288b43171a036c1f6803906e60e7c627804f09521bac245870d17564b843958bca8aab02cc0ea846d09d210f4311861b0d3201b425783e3239a155440b8c8b172e2d3406d81770de203e45eb455583aa145c317861b016611b48e28373073e188c34c804f102e31fa2a6c0f90de113a628c820909d2087410b81dd181113a6104851918ae08540ee8c18887b01b406981d501660f8c8e6843d08da4b745cd443d83aa02cc1f1843d00da034c01b84af239a13449948c4e887b188c30d869903aa02cc21e881708da2e5a21ec06d0c46186c34c84af03aa02cc1f191cd09a2205c21e8c7e89a3145c1cf8c24887b087403680d3006e146402786eb0e1a4d2c0ef8c12885b164c2ce85150a32088c100820320ce0b14078915c873b2cf49428b4286e3122c25c414f808e053c2a1854d101a01ba0a7c0470a2a24b4407855500dd044e1cc842b21c612e2059c06d03aa011431785150a2e186c05983ab06e611d408d83c924e6053c43c816f017213a408986bb0ada41840298051008e015433885df0dee045c1b88c8b182631fc615838d007610b21b8c7e117aa063c5d8414f816618bc28b81d524e6186c23a811902360eac1b9806d0b36162c1fc837118da1c6c0a7843d187e301c0a184d1298a0e741058c1e89a349cc0ea83ab0b16145c1b9859b07f231b4603855b09a2243c43d81d310510e761d58c6d187e1454a628127183e49ec5d4804d0fe60e7461d455b83aa0eac2c5851706e6166c1fc8c6d00da1c6c08c83c9008a14649558033012252ca21ec14f00da02cc0ea83ab0b16145c1b9859b07f231b438d862f0c3611d408c83c90236011428c843d00a6049c0198091015e43e439184d1095e06ea268c3ab0a2a44ec98e94ba887b075402280b30756145c1b9862f0c3611d408d92730b16166c1fc843d029e01b4636871b06e20f2428a927b0dee1fcc2688bb31826090c05a86ff0e96156c629828b050a177c0cb818f049252645b9914317ad156e28a9059193910f663685150412479c109820d0ada302421e8c0489a349f42688243174a0e7460744d18df202d20a7c06d016607541d5858b0a2e0dcc2cd83f918da1c6c317927306e2186c23a8515169a2d0459e81430426053c93d8b370fe6012c5a4839d871e09420a7c1d5075631b45a09273167a084c1b88053216201b40a181d5075631b438d840716920306027838f221502ce03681d50c4618bc30d80b310f211d4060814f073a034c2688b32873b075402280b310f218bc30d83a708ea046c08c80c1024e0ac40a785170a32014c019809106e60f24036839d00d2050c2578b73169a4a141658407015e304c61591cb0df6070c9db439d83aa011405988790c5e186c1d38475023203040a785170a32014c019809106e60f242f980ff16f62dcc59982c9073a02bc23e855b097117ce0ea804500a618bc30d847510f2188c6b384d1880e0b2420584aa829f18bc30d84750182014c05e90b0818302cc317861b08ea046408d851909a2077c03680cd0a2a075493d87f30e0a1bdc93e887906e203045a98b4d166e2d2459e848b042e12a2060c1d510f20dc403680cd0a2e0e9c1b983c9008a164c28a8519265a1bec3778209192a053c02a82030066023c07880c1032e479c1628baa89a302cc317861b08ea046408d817100da075443c862f0c3611d428a927b0fe61c1434680450d2e17cc2688d668d2f01b406980370a2a07541d3927b0fe649f428b8373079221e4022851900a20394019808f0122082434b468d96662cdc07f868c8e3703640698b408d2f1bdc34b4705a9ae31fc1ce8c848def050c09a8bb28d2f1bac87c80af166e1a360c78b388be70dc493e8b7b16e62d945998b5b16de0e740a1821701a6094624584a882a3013c0268c26816702cc1a282508167075427484e30c46186c34c8151016649e453844e9811a01dc08944e38a3207720a8c06d022e12bc8e681d502a22dec5b58b65043a00ec885804f008e2dbc1cf811282a325140368117095e4734024815109c613a45eb8bdf178a087401d90b70f324d4a274c1711289138e0248c5118aa315c5e58c09042e05bc01d86eb168643e499744af828605046294371807600dc59e4151832201b20a7c2090f8a325208bc0db2551044601c803b170d02ce059805103aa522c08940b381fe07540288113011a044403686230c62145428c811701660804101826905bd02ce28c808d03ba32541a494b90b26162c2fe86230c620b8431784b10c361a648e6814f01661c6c573854314bd02ce311861b0d3202cc303414f8c46186c34c809724fa18bc2588515029e0ccc11681410ff6054417580d9127a442a127cc9b255e3212116cc211436312a0a8d1cb2436122c15a8c5e816702cc0a88677189e122c5d54151831e2eca0a7c0970e362b9c17594ae822f03fc02885170a3207540228119006602640488113011a0dc4088853522da0b2423e8333056214640ee86230c361a648e6806d0b26))) (q (q (ReplayFast.packedGroup 6 0x4ec00681d5000611842348bf1079201a43928785085230f4074c0d9037501a62c581d5000611842348bf10b360fe40368047027601142c9870f016601a420f40b38e1e162c0ea800308c211a45f8859b07f201b4023813b008a164c938842100d30264998909a808f07540018469075201b40239271292a2e640cd8b80808f0754001846108d22fc41e4806d001a2e2c06c8b93008e2e541c680b308661e2c39487890e96162c2cd83f9037601a409a8289170209243958b8303224a745ac40b3801a07540018469171614542ef85e3173a1efc5cd404780da00340ea800308d22e2c06c846117e20f2428c8879166a011c5cd8747171a05040dd872321f202d412191f7170d011e0ea800308d200345c583a9008a164c2ce851501662e340ac842d008e2e24072852504e22d6412689e281670e4400681d5000611a45c5821b10f22cd401b806d009e03640a0910a808f0e4400681d5000611a45c5821b10f22cd40368461009e03645f883c9037201140ac804716b2014486e8229170e090c3f4818d026a4ab45c0404783aa000c23483a902b201148338b890a4a2cd4230800d17162fc41e485930b3a145405e932d049a09c437d885f0e6e023c0f4822903862e1a006c1d5000611842348bf1075201142cd858b01d20fe40788c6d001a2e6c0598b93008e08741088b8d260e2e22059c0e903aa000c234800d0b1611845f8859b07f201b420380b30835011e036800d03aa000c2348047171a05040748b3501a600dc1d4858b08c22fc42cd83f918da2e6c027941c808f01b407481d5000611a40068b3501a600dc1d4858b08c22fc42cd83f918da2e6c07883c9008a50e486d8b5900a6011c02b932d17022e4c37d8135080900360ea80030752162c230846917e2166c07483f918da01b428a800d01a603345a98b33080e467ca1c8b49167e2b8c5a18525167a0a9c50f400d801a082c036441b83aa000c1d4858b08c211a45f8859b01d20fe463685150fe6525421a84c10c222eea006c58b03aa000c230846917e2166c07483f90a2a12f4236800d1692039e3f9843509821842006c4bd08da106c036813b03aa000c1d4858b08c211a45f8859b01d20fe463683c9008a047499680af0122001400686f109a2066c0738053292a426c0808bd281cf039c2038b5a89a3000c2688b6f24e22dda268c4070816320a25ec1d500060ea42c5846108d22fc42cd80e907f231b41e4806d008a2d4c08e932d17be2dec028840b255a12be653819b177511b6027806d027600e42c581d5000611842348bf10b3603a41fc80f107920ea4022839108361c2437586f10e1a00340578b3715c6014c59e90db26962d0a20dc58b03aa000c230846917e2166c07483f901e20ea4022821d042e084420d8b43260e2cfa20dc1d500060ea42c5846108d22fc42cd80e907f231b41e4932d15c632548cf8b64841704ec37c411d81a64b84088d1bb262103a60ba80e90a3231ec0ea8879000611842348bf107920ea403680450c5e18c408880db022e32345ca8c1117aa014404c919f28724b8484d8c2918a21c4c38a810b054e1dac0a684f1011e133c1178c8f192212640ec82b1025904460ba81d5000611a4036811d170604440c88b588223146463d81d5000611a408e8b8710f22e540ba811108c22fc41e483a900da0114317863100a202648cf943921362e245c6810b009a082c0a0949517260e349ce411d82ea03a40ea887900060ea423480450b26166c3178631023a014404c94392136042c0a69495018e106ca478499025904760ba80e90a3231ec0ea887900060ea4036804508da436c08e84af03222e840ea8003075221e42c9859b292a107a257c06d0276075400183a916d62d745b88b6516b60854a4a8b6f009e0e342a6411d80da0474257446d80da014c23684af8a3a27da236c06d16b606445d0443d859647b21f6c391216d0f8e12f80c686fb0454165c70d260502ce0cb8b58800702cc0ea8c3900050b1628c928b18f63252001c003059608441f6806d06fa000c165821707da082463782c4873b4a1460342c5a4da0b1403684e3181606645d2437d86fa4a2c5d3818f178e065c0cc8b6706f2308a1becc6f250a3252165c00307da4a14165437981c61c62165c06d192a49b416282cb18ce06645dd400383aa02cc2368003087a31fc03681d501660f8c64580db19364a845cb803925ee0de2127d485015d053e99986ea80070fb40ea80b307c6473421e811300da050c173851700060f241b9846d0116093c1be814f095211f496e9289236e2e0c0c987ab171d0df60c580b2849f07541f1806d022e14bc9484003816607541f191cd07da093c21e800286f31c940dd806c829f00ec01b839c82270544637927c800701b40a181d507c60114089837d095e10ac3c2878b0e1e43f425e814f000611b45c9803925c201bc5e9804924fa4ab45b740038eda4bdc00183790a862422257c47d00da050c0ea83e318fa013c2458bb1029646dc5ea854d08da2e521bec1d507c601b40c592908227050c25c87930eee044c06d80d9022e31f461e837d233e5352089c4b90f32044c3be8c7c887b075426880b2849f01b40a181d501660f8c28a85171922036c127839f0fe60dcc23e83c90225093e036814303aa02cc1f1843d16a6324406d91cd190a013c01b86eb0e1a) (ReplayFast.packedGroup 6 0x194001820b069a2fdc5f390ff17e60d5c245837b23f21dfc00992ba841707a4036834d174507a60bf81d5022e49ec0f380e7019601b431185150c36096c34c888d03d208b41058bb317762eac90d8228845b188c30d869917d614545fb8bff21fe08a633b8a788417096c446862303aa186c34c927b03ce14541a9927914f229848e5848b0912102c5b741e984b6223444581e906a62ef415b8c3083d3096c446833b045905fe07380d501ae01b45fa8c3d06a6324a08bc0e701ae045c64980d700da2fd406a83531879045e001811701ce03540658b69080e30ec1ab8ba900ce102c621848d06ee4b343bc83d90e1a31048f684651715045e08b80e7019603240bf840706a62df20bfc34d02fe075412d888d04162dec5b7852516cd05fe0ea83ad02fe0d340f4820b83aa0eb4311862f0c36082c34a8731081612d2105c00306c2166c2c585f7259e13ec1fd41e984b6000c28a8b5b16f62d9c5b582b7114229dc44f851b21ee089c5b2417f800614548cf820b16f6010c495851b16c9045e07380d5019601b45b08be90816101c03681d5233e43fc5ff8bf31746000c1b086230c5e14545fd84b5091a03fe5708ae32105039e0738b49166e01b459d800306c218bc30d80ff02fe059c59c847124e2069c5a840ff8c5e000c1b0861b01ce2d2407f8b5124e211da07fcb3700da2cec00183610c5e186c0d383ff1671039e59b80e7166a03dc07f811703d206c459941e9891a000c1ab806d1676018c033926506ee06cc3c08b450e3a09a40908b3f056e0cdc5a14117834e2ce207fc0ff16a2045c2058b32822f039c59a800306ae2cdc03380d1019e2d2c5a081d516a6045c28d8ae31679045e001836b0eea1c548f640e781ce03fe5a580dd168201b42fa8b3a81cf01b459d80e71666033c5a081670e0e2ce2073cb3701fe2ce40d381e880db034c06680e725222ccc0368117166d07a62058b50822f102c0cd8b5080db034c073806d252207545a980cd1666467c59f84071692149408b8051255a07a208bc0030a2a010c08b892a83d3039c06980cd16664a440a3cb39081606545a841178a362cf2073c00306c2039c94b811681cf000c06680e703d22dbc1ab806d03aa2dec28c8c7b16ca146c01f8067019208a40298147075a0534047836b04421dbc5b3877725ad051e01f80e70a3201b463d80cd16ca07a4114805316de000c0ea8b7b00ce03241b0862f0c36093c12f8b670442023c0a3842316b1097e00183570a364b2c96b424f80da10e41a080cd01ce01b40ea8b7b0c46186c34c8610845303345b7800300da07545bd851b0c4618bc5ad8229075a2dcc258848b15ad08a60668b5b00060d5c03681d516f6146c033822916e6122c9204229819a2d6c001851b00da0194064851504162d9c96b85250efe24b439d90db23e22daa105c055111a436c12d41e980da033407383a1080607a41f485f716f907a600183610c5e186c0f4949508e107a65bb819b16b5039e073861b02ee000c1b0805116fe18bc23c40e7813201b40ea840b01ce07a40ca8bde83d314640368c7b0132102c20380e7019206548cf80030c46164c28a8bc7178a2f4c96b81c307c614943bf86d5179a2a5439d8187063207a2073c06d0192039c5ed41d5875e31b2073c193018e097c631406d81b21c6c55480db187a01b40cd840b188501b65d4872b08162f240ca8c4280d3086c10e8217073a30d2023c5150589003628a850e800701b4023813b007200340ea800308c211a45f883c900d221e438d820b01ce08a4391872501662d048ee8b48845301b40ea806910f2003438d822881cf082c03481d5000611842348bf10a2a039a105c06d03aa01a443c800d0e36011c09d824f04160a2498142c58be21efa144c06d03aa000c2348461001a1c6c023813b17e20f2438680b3022a2d0c15392731679082e03681d5000611a4230806910f2003438d804702762fc41e4820a849f01b40ea800308d211840348879001a1c6c023813b17e20f243a3820b96a602fe98180b3a1f21c341274069801a0754001846108d22fc42cd858b07f2082c03480bf0166324462282c50432315a059c0bf001a02cc202821d043630d2059c39b07220a2463e872500ae02ca202c20b008e4b7403640bf8b1601a410581d5000611842348bf10b360fe4202841b017e0b16214804f071a0b1220dc00d000607542c9859d0a2a1464104928b0e5e080c9d58200858b01b4023813b0a9a1c245ef872b177502fe20280bf071a013c00181590b160034034820b03aa11842348bf10b360fe4036804702760f241d480450172419c162854d0e12106c5e4872b175102fe05f85930b16003403485fd0c2210a60ea8003075201b46429271292a12ba20dc0390736178c21987850e1e4b6a202c0bf0b26162c00680690bfa184464840bf80061a3c649851503aa000c26087f30b16118434781590b26003403485fd08d22fc42cd83f90752011405f8b030172419ca654069800607540348691297501a610581d500060ea428a80690ad215b4260820904561fcc20d806d008e04ec0dd92dd0e460e3438684048837011c6288c11050e0a22034c00d03aa000c1d485930b1614542ef85ff0d1615bc03b8068880b011c607934b189d0a26105806d0453011c09d81ba8417003403680db01b230f2034c06d008e)) (q (ReplayFast.packedGroup 6 0x24da02fc07f00fa01ec040805f045a0e7486486b512861704456894a88db12bc236882a895f11b4116804500824acc890807f00fa01ec040805f073a1fbc81290c9106212bca208822895f08b4456883488db08b40228041256601fc03e807b0102017c1ce846d095e4324488446d845a01fc03e807b0102017c1ce88ad07ba14fc23684af90021b94819912110f911b6236948711065104439446d925e5104475443988da10e444e448983c6447221cc46d126e11b4415846d09122004022822d00824acc21c44898dca40cc43e448380961c22236c46d2242247a236c897045a011402092b30fde409421cc39d0872141447344298852239a21cd1ab073910a627f88f6873f0ed42779106845b0104022807f010208b44858607073e10a429f856f103a237c21c847309da139c0e9887088730e7403e8081099642b421c4429845a0e7c4858607073a192403e807b00fe0204236805f07ba235c2a190c90852237a236c22d073e181c1ce843991220ab445842ab85d60a6c1554433807e011468f900707aa405a20bc1d309cd0e7e1cf841711ed10a631d8041008a200c40087b30dca19e48b584b7084713b4239439f80fa02044858607073e132c25b863b073a192421186790fca1b948b0891e884714fc2a191b112210e7e31d839d00fa01ec020804500fe020423984ed123e44942bb87ef11ce409422384770c2e108c48890c9214a1f541cf442380fa006c1c290ad22a508b61ce86b3007e011411693cf0dbd08b611686070a7e242c2a789170b762e7a116c03f008a4f3c303804300fe02042b98f8b0082385c1ce8649045a252c49785b10846220a116c0431f16010470b839d00fa01ec022807f010210cc49b863b09f611cc25b879f00be08b42144433873a19242d5842310ed10a61ce807d00f601fc0408fe523ae017c18144238c720a9c33d441b80fa0104022808108e648f423c441789ee01f402080450102507c23944058a2244021cec39d12450ffe22186f521690f8e03e8041008a020430b83e287f301040228c1c87c7189433383a1899611da1cec39d00820114239807d010241441d0439d923e13ec27b84ed07390e86a1384ca873b23dc03e807b00fe020445b88cf20a213641ce88270c72017ca038896873f017c44b439d8c0e23dc45b891f119e057c31c85b721110dde319847886d70104022834d8c2e189423c433b89f60fc2162ceaf237e38ca144c217072e47ea130c15f0d12135212fc11f2489096e2848164849f225443a82eb120108b6454888905d62542114c5b9298505fe17c835480bf120c02f808f09fa4e6c0bf8503124505fe27e939b120e1414471939b120e42b447f85c50ca2241411489010c7222cc0bf88248453010402292b280bf13f49cd805f124d082e02a80510b46165c13b405f80ae014402984fd208a0f0402f866f25a5017e282850311c9016602680491d2a395c6a2822900be0164667824f0b76076c1168e4b1d4a096c7328243106e20b4105851b1d320f94746425b81c64f8a127ce9504b6097c74c804d1cae08a412781db1c96016466783d5103e2354121851b1cca17b4752425f809a395c114824f03b6392c02c8ccf1d2a0e842f785eb240239947528e8d0486146c416424f8092351474a824f00b2333c0268e571d2a076c1168e4b1d4a082c49888d90a36097c9008e8c845b08941d285310ad9017e02f8059199d017e11680491a8a013472b825d1cca090c0ed8e4a80b3016402f805d0302061471e92dd1b91097e1d0839f1d320f54746422d809a395c11681fd2736013c421852b106508b60268e57045a415c72580491a8a09a4741825d1cca097c1218ccf02ea060471281931c79097e12f822d009235140268e5704d208a42c48e95106620dc13088430daa50ec333883b20e6151c7524261809a013c295425f809a395c11690571c9601246a2825d1cca0924114800500b201742ef85bb0a5e333c121924c845b013472b80491a8a097473282291d2a14c4752822d0b76076c2978e4b199e090c416851b04b73a3412bc39f240108b674a804d1cae14c475280491a8a09a42c68e8304ba399411685e3049f101c74c422d914a0c7c4a742298092351411480c30092351411480e51d32037c66780e31cca02140268e571d2a08b410291eb0a6614c47258ea50bfa090c1058836845b01246a28e9517722edc13080491a8a08a4071804d1cae08b40728e99010a3a542cc81cb040214c475285fd0416218c19288c3129e0e1412b865311dd08b611680491a8a3a545dc8bb704c108b60248d450452038c74180e51d3202140268e571d2a16640e5856b040214c475285fd0416218c4a78319118508a60248d451d2a2ee45db8229082e0292105c20b0bc63992114c0491a8a013472b8e9517722edc13282608417177c0248d45009a395c0f4c0e30442097414b41e7a45247d4963417f8b72519208bc45d08d618d207fc5c10b624be2009c013030a004c0c580e780060d84317861b08f1019600183610c5e186c23b4063807e146428b8c72802701b400183610c5e186c07380d5022e004ca268be8802705fc08b927b03ce01b400183610a2a07540f48013056222341a68ba317ee2ffc87f8bf3091603fa009c1e901ce032c0368013233e0d345b0401383d205fc0ea811724f6079c036806300ce) (ReplayFast.packedGroup 6 0x131421cc7df1241108e02b8051076e107c2ea843907e60d849ac90bf124e107427e891b10b2245419084c5100a2efc03a807300ee01e4223842321d648ec303446d80ae014c33084c1088e12c221cc5890b1e107a217c19d035e38da214c0f702661d7a211c05700a6130433084b087f306740cc8d4483cf0b4431a41c38386079a1f1c419281d0f3e24c917a879b000c5a283d518c10c0600a8300829f00dc0a743b3872600f406d81410dd50e8601b80cb0dc50e7e06980db1a310d9616d91a305bd0c2e322847485d30eb463842bb87260e6c7fe4237807200dc65e40818f661d5432782eb24b20aec29f939880ff028434e407d8cc21914349407b8b5e08dc13e824480e308e414e81d30c8616d43fb87f50fde2efc3a0874f208640bc122946329420abc1858397043204f42a6405f807646f2020c23f018a02aa01ac015011e436c1178694803f0054078904921b61a5200ec03d07aa0e4c8a4401b832e32c200cc64120e9005643b8015006a00644aa894d267a00d400c8877002a253402f8869108209f4465823b0fee1d0443689388033006c020801f003221dc13e883d0b5601c42ec801d048d01c62d593e5118901162d593e48083007c00c805f00820e7c43340418bb2010400f85ab10ee18f400c805f008a01c442683cf26ed01c62d5804504fa10e2022c05f10924f9444740418cd20c94367930f05d1007e00a89168033005448b891f10ee006400d85ab003b0c3c9b688b68037017c42b4019803219741f140198bb2006402f807b018e45e427e93db06ca4c3c43b891f002a091c00d88ed11e2214444985c3249223aa00dc07d0102132c00d812b00fe017c00e81ff10ee19040228443003e21dc00a805f0c0e218445182eb00e1007e020801f010216ac1d087f70fde1f0c3ce84d3076615f421785e90a7e109c127d1e9083d011602f8855049e01c444a40418082011421143a180820114211907486cb4c3c2ec86690d9e0ba61a282e8862306740d78e2e85d319a4367801b00fa04a416f861f0c661b6403e8041008a02041d042478cba4972038c31d023e3a1c72f834f1cd5010e1538efa802b00d403e807b00fe020443b80150dba01c42dd824705624ce40218955108224ec470869f046e0d942e3864524ae251a123c01510ee191436e807107f2247c03f805f003a07fc88e85bb0b4e209c42b8881046e091c44e889f08522242123c8cf046e220417483650b8e2a5412388fe85d322f447e8247862213bc5824015921621dc00a82e92672010c4548247111d0ba600a804310ee00d44aa88cb048f16c49f24043806a017c43493391091005643b864300be007403f82b1053607fc00a886505d6010c3a88812808700d402f88690a7e150c9d0885c802b01fc03e82b1060621dc14d8643008620444a888c50b6208ec8788311160a20e43b28763079a074c5df87410e9e1484157935d048e518c1cb813d05d200543784043856200d40218955119616c43de936c8087010c4638311282620f2021c6db05d6010c7bc85b10873017c158874d26da206a219c2b51f3110a62e38364883719a419286ce87a3190c8cc43cf80be08ec11c8812879b24cc46293f110710e7e13e883c86d70f5c7d94035806a247a01fc31908d900d601a88cf09f600fa01ac0350b821acc020804506d615d432292b311ce0e7c1fc88f686d7017c42b803f09da00d4324863920ea13443f7403f806a177c359807d00f601fc040803f079210fc1b586df0ae60f44219436b807e010402280350c8a4acc23c844908520f3435588f6807f233c01a85c100fa01ec020803f008a01fc04083f1084e0dac27e907108524acc20d8637079e0f46303854f21d50f3e2d58a370bc90dae022804108e612dc1b58645006a01f403d807f0102181c3cf90ea86d7011401f83f1084e00d42d5804108364acc1e7898f0a7e0daa1e7c0350f9a40941e6d44111cd0dae022804108364acc03d80350bbe017c03f803f07e20edc1fd82970b12010c1b5847300fa006c1e6890b0aa215042a989110a6e100c2038cf51eda37ac6be80d500921c240948e4a879b0f344858035007e01142a0851b122234442018536879b00d42ef8041008a242c2a0851b122214dc2018e0b00f6017c03f8297008a40147db868f04863f6c153881486cb16dc28881d3079e40bc1e6918b0fee1d041b287c6879b0f341ec94c10b0d0f3e2db87af0f6e1ea43d187430fea091c1e8918a806b12d421c85b7006a1d1440d88bd0a2217242db86a1046e447c39e87f710de2efc3a087c703a640bc1b2c3cf048d00d621c85b700be00d440488471026216c42684af2066074c11c908d053a1fdc3fa8bbf0e821d3c3d9902f235a0914a3194a1055e0d9410e813d289e4202257c05f00820114324865310ca4acc4284439887212bc74f881c897b172ca3044af887220d2236c23b26dd10e625784bd087211b2268d02527ed10e621c90330fde409402f8e9f11b6213c32493f6887300fc0228438897b18e43208884895f12bc25ac63f0c8221f2257c46d00be1b7403885bb109e1cf4458446d80be218439e88c088734f3c438439d853610120bfc2910dba0c8c0bf422d8b82179a02fc22d073a010402284392566191423688f30ca6017c257883d100a2efc1168889235a14fc1ee89430a82517c4a544af88da))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe410d80d902761512439ce030332371a438c0d901ba3d4a420cde31082372a05ac243016921be06c8dcb1bda3834707813504261342434c0491a79219667580d510c9219e06780d51965048607b812090cb3c0c71f8ceb0426090c903848286bb0d7423c425180960942428c0d910a1218e28584ca90c33aa40cb8dba90bf024c40f485d833e065c752413f827e04cc71c484390ba210c690485d832e06746e2485b8332351a42bc197033a3a1242acdcb032e34aa428c0cf1ae9213e6e681971a590fb602783ec86fb04ec1be484d81b2035466f484b9986338c424c397090504ae080812a908f4c940944115822a120c38985572635210e0cc8d2881d703ac21f43b38e1a0eca420c1991c0d0bbe09e82ee907b16eca1b483b973e0a4425148398746127441bc14d099520d61c99320906703f441a883322d90fde2c5859b07ed20d616b936090670b4408b4211809a01246af420d9066084410d820d1f2908464198f8d04223e9a419c20f043a08647c748319f2e08347d4482f84220874784482d9e1e083c795455589421552415c141296111de30b862508ed009e013812e90533e947ee85e31fc111ee1da847a904f387475781971aa1209641281a9032606946984825858a06440c78d3883cf124c0f34823841a0864729481fa89202b240ec13d0de1206e40d881d1a360f4c689481d87aa0f5c801481ba00234641ec9012902f085410c8f70902b0e4c00e481386de00ca408c0510a5e02641dc835f0065203e11c85b915fa0c1235bc2390d6d203611c87ef2086466a038c7f7177e01c48d648098b724f0234bc0510d2d1fee1d390988fd3009c06347e580724a3a3f0c08927991f7e6a68eab032e386a3bec0290ef91f56535811f15ad00c68148031070d1f1e7318e931d16371c06c87c68f9b34f46908d3b0f8f013c1c5854c8f8b0a7414f8a048f7b3fc47bd851b1fcd1eee80d84768ef70a743bd47b781c6023a3d8ce4f1b02065c78247a39bca375c0c78dcc8f3f1434123c5d9048d1dbe3b78adf0a022bd23ccc4c9245a04a23c9c0e101c60d523c5c3b70baa107a3c4c05300aa0b6a3bfc1cf04821df601382a48ef70a6c525477980aa08940474775900a51720e4c1c903bd1a263448a1e8edf140c9ea475186361d423b6c087011a0a5a3afced11dde178c77c475194ea0c4c54e474d807a00ec01b8cf08e8f0c7418b832114a51d164e5831f13791d0e0ed81e1051a09ba39ec54127e11ce607c80f71c391cde7918eff054e3772018c02f00620a9239ace07054e3f522aec51b072e1572397ca450536281a395ca0905362922394ca530536284a200c2670802169238ec64121191c6e27b871987824c2a387c21922151c2611d831906111c1e0b68f2088e318d423883610005149e2a091ac890319343dd87b3234a149c24086788447088c0ff47058906393a111c223044a1a5237cc08b22ed1bde31f90e48deb4ecc49f4405853a101233ec67d08e9005e26086068017090c94c400981f24882003c00b0012001c002801724151af601b80d5216d0dc609c838f06e11ad606b931088af01540e284568d432a54344c5c51531027e04f80ba8be70ebc21f41238cda17549d99409070a46c40fd8225024a18ac2f983c322ce10941d780e5011e0294091931e824b46c4a04822503f60e1433685d527661a242559411024a05342f5869708491a662ec856a837b06fc0de844e885b10b44a045218b62448488b8520885b20bc2dc89290a421ea43fa842c8a4300ec01e863f0a4110b68908928802b00542164697802a437229ac0150a69113e00a844e8d270054995468d802a40fa344c015238119ee00a93fe8c2b00549d745f7802a4dea1e2c01507890e0e00a838288af005422b45f5802a41222f9c0151c6917c600a912c8bdf005475842fb802a0bea076c01501d917b600a90d68bd7005485443b9802a0ee2225c0150895179600a909a8b9700548304033802a00ca047c015011d094609c82508b8f171c1b58fc107aa3ed21b5c3d906d5171e67e8cfb07a633e22cbc20d04323e4a2c3c20d0432360a2bec62f0c2a000a2bac6a727bd156e13a92ce8aab18bc312862b0c3a43ea299d08f0d6114c600a83ad21a514ae85581af033a390200bc039002d02ce06980b28a3f083c39a44978c66125a28ec64128010ff609983fc8a1f0e2c98b404187860102228c08724310dfe228837e89d31424588405980960162273c6a50a3d138e18b91a089b319ac92d44d58c7648e2054c59b0151134e33690c089a300f4975401d87aa4d4437d80af000a004400e44c58f161ca40dd44b189623cf47b081b51ae912c62588ff9033a36e2258c1a1033e36a2172c6e5206a0a7491b85790609041617282dd020a4dfa105c05100ae1074105850d0782107c2e7891b124e082c02b8051083a14341e0841f0baa4d6425888e910b224543eb88010dca1ac449044b582e211d2258c9210c8221ea257cea31b6a065c7ae44399d46068c6da4423831e3a8a105c4232076249c0288057083a13f447d88d30416246c2e7841f0962245421c88590642131435589208873168c1488a90841740ec47d805100ae107427e85c1095e17749ac820b061e12c448a865108721af2258c66b276512be00a903b11f601540118021004a216425789150baa502493a44af8642) (ReplayFast.packedGroup 6 0x36406d8fc283b3265c1b780b707ce119c22d846103b208442c687f301724b22131c7f328f508461b080030d4e1b143608325064e0f7c3bf863483b30d8400186a709a907261a28997016e1a9c1b0800308ce116c10886bf0c6a1b0c1ef81cf04820724363836f07ce0ea436c8863039e0ea423485df011201d426185730066041c1a49079022a098c13284150a7a1f540ec4115a0f20452162c2c5104a352c0d78e188fab037448b457592aa377a108c99706de02dc1b0800308ce116c353821109ab199c2ba930f2856185436283df064e1dfa108c99708ce0ea422d846108d21b642ef84cb011205642b98210867b181c45684d50faa38fa108c08903c204c403a836f016e0f9c05c82110b1a1fcc9644115822a232c6ec4263910a22c2108c33d20f20d8400186a70bbe1b1436083df0c6a073c12082630066099c0ec821101ea255449d91cf0de127de70d81951cc9278e0c7819903363b7a460c13b1181272e7188dbf1c6638ac71682b3054e0bba4cbc6a706c2000c2ef85bd0db2176404f944b04e924c619986d4822b24c471b8ddf1ea63c947808137054e0452498c2790bc625544a58e3f1e063ae479d82b5001123b610982191df9221606e888491d7086c109821913463dda45ec8eb195d154e02480ac874341e42ef83a1026e252c79292cf01ca358c6ca81af0d8e3c8a1d0c4830096177c00e801107424b3c07280ad1a4a11946b743a19bbe11947a74011807a1bbc37d83d925e200448a440ad812600dc37783a10df609f405640c98192036406e80cf01aa32cc6718cc319ce4b3c1e4840b080e33a445e8ce4800b171c0258005198e398c73385531cc1171e4cb88ec829f05042e3814f007a4d448a486fb002224c40578cfa9263050400e893119a9053e67c814f1d9123de66e8f171c5e41a447b8f18884f109c4cb88e50906272c663498f9346263a4e5c483003a3982414c427105126f621380d7119526ae0e481df0a3218d24d3ce8f031e3b924d1c20924d608324cbc39307363ee24c7c215043a3dba4c5c393221525be1098f7692d73f647368fdf072e086c24148ef81b60e6c47784830e1a4b8470d49559bb2178c6f148299cba066c41481990d8e3e7a4a7c95102ea253a4a8cdf10bc637fa4a7c94b105e25342f18e75031e3b5a4a6c0db1cba3da47d38ec50096085c1cd854c92973c4c2f18f2a928b08544a24947a0f2377c7808945854e2232144ce6d1bfa3f7c7ec8f7505123412381c1410e05250e3be816486530ca416d436d8076146c1cb836c8e07391c6f48cf31f023e1402580f701a60e5c10e86f087431c0c1d041d9a5ca44fc7a28e371bbe3c947a98f011e1a0e448f68483054e0adc0ec87129283013c0268e548037063c00d493f842a08747814929809624a249ec3d7016524ee213906907360e349728f4880bf017c6ff82171bcd017e10a821d1bd9017602e839b127a0a9c73a81971b2d017649d805d127e017c73a82171c85017e8f68711032e365c02f8d78927f085410e893d9c9a065c6bf493b8072120c49d82a71ce234dc664932f0092322249dc483007233146998e4907ae012405986ea927336440cc8d36861b110c1864937882a3efa499cf191d96063c731493199ba063c663492f9b1e3b440d18e6892573c840c78e68918b24ac454c8a91a6a23140cc86c71b1124ae6b08e2f036241741888f1491cf40f4295c52b1b523cf40cb8e868aa70f54989801d0df6154c8a6488b91ce222a494c0491a61248e01c928c923f388c0cc8edc922f036c4568f1e922337646e0818f1ba1220e1d8868b11061b7a485d30f0995241e7a98f3f1e8a4b5c78648ad915a181a482c029005a0592480c5d9272920be09e813b026638c2416c82f105923fe90f816491fb31246238634909337dc7e18fb31f46212473148f7826e00722a5c5590aa6152c58b489d9aea33b4049889c91e7345c687884919991ede02887b691e3083c78348e59bee37e46608df111ca37d2477c0390736120ca698e5091db3f0c1cb8fb29093087442448eb833e067466786c719951c0e38191e491cf239c0c8818f1a41239e6df81a31a4923960a0821d072e0072413c825104e06740cc8d2e91c70c4c4e348e191c2405c1c8900a91c30e6c1c6901091bf343466981a519b11c061eb8701265d236e46d80d301b633ea46dccdd01ae3c62452c8a51ac2032c66e48d991b2237c46d48c7918e35aa46fc0d701a232ca46dcce7019635aa46cc0d301b6033465c48d7889611e40858812919f3aec6ba81a31c81232e78c8f1f1c5e0e6c24148c7885e3cca462c19703363632461cdaf032e3a72460c141026a370a45ec48d259922de02880df011d22ce353812d025221dc334907c909f213c6f248b1a3a2473c6c548ad8a8e2be2454c311032e397a452c0d3019a32d2273c65b09cd228e1d884ca914316ac31c8b26913f363c79081971cd122766768de5103e390244bd421087d2256890863f23a9217e7ba8d050486217a449c0c301e5217e6fe8d051b26217c73648919c0239dc683885f1b31223e10c888c90f33bbc43c8f54827f04ec09f488d827a478c17a488b9a46373c0cb8dbc9113377c6e981931c0522160678d6a910715c4a3c808e90fb16f404f4879831e3a7243bc6a702521b0491348759d3606647f8400b999a391c0058e208a8b)) (q (ReplayFast.packedGroup 6 0x41ea064c13b0a99001619980050db24c3c064808d03c10326265808903c100161a28004814f1cdc36240678332065c6cf400586721b1c36c8005128207242ef86d906720014053888308061e9427d83c906921b0c35f86c700ce213420582cb06ee0b7c05a80c91182210c1778209041a44dc10242ef8f4a0bbc0cc8197090604546d342ef8f4a0e84177811510ae351a1d0c04f10d10bbe37580b3117902d6426893b104a007449488670b461bec17780b5265a3572177c84b19790b2e27d846707ca15aa0e4c339000a0d24363840b1189053e20588a4814f142c2ad400586721b642ef8883000901761c683931d1100764178dbf026e376a003c0070326063c72f40079d8e066470d400586920ce4363806700ba001427d846502f20e8439b886f000e232c43a88eb003a1054162400790de001c42488e5084e08744a6400580ba019c3a6834906721b1c36c83f107421cdc43780a702a605c424887a50a9600140a7801d1dda063c74d401d8392269c00e8cd1031e335a0a7c5e3022a053c37786fb001606640c78eda829f013c0258e92800b21bc39b80050b8e053c4328fa2814f0d24033833900ba0fc41d0886f0e6e177c2de86c30d8e1a9c073818d014e0bbc56d816501ea001c42082898596043a003c21b0bc60a24439870311e625141538243000e155c49142ef90de1cdc42488cb084e0874414405d8692019c23484c510de1cdc230818d06721afc23386a706c2000c084845b0c6a1b1c56d944512860ac445482ef10ea215402e837c85df086c2f1885f10e60bbc15385510332391a46bc21912dd232e7d781991ccd220e1d8857326920224248456b95b61a9c073890103190ce636c856b12aa0ce42b5454b8bbe15a42a5486590de1cdc432888286b70d84001835b22b5152e475854b10e23e9a437c86f1265220e7d0801d19ed21c6475898e90df04d40a08e5d0bc639d2432c737000a053a413c5df0a2a15a4953480d8212511239bc0d911b51b1646d80dd01aa339a262c4c520f215d441285e319ce3c9471b80d5128e155c24145a38a960454377456b86661b140bc83330d8a05c445883330d8a177c36c8067101a0d240b880e7075a1634353845b261e168c13a87f30ab6132ca3d83e50262176403f92d10ad6209c39b484d807200ec01b8cbe904f177c2b488ad0a9315240d081991d491cde2ef8569104a059406380f504ca076439b48259e063cac78f8de3054e219239bc5df0ad241e408a8737139620943788ddd03663782412c0d5109a0a0c66d8cbd19c20ad415389628e6f3c5478e81b31c5d0e868348737104a178c79f8ce71c6e03541d0480d86661b140b888b106661b642c686c508b60ea498785a304ea1fcc9cb92c906e51ef66db819b1a8d1b1603386d90bbe209c27d846106921b14987855a8d8b177c2c685690f7a1b144f1880d0bc627da413c0670db206344a0858d00ce063423483f10bbe1b642b483490f7a177c2b488ad1019209683c88db11ee3c4a408c1cd059e0a92406c80d031e0654752480d9c4e066c77a47bd8e6e4e442f18eb31ea2069c71b4737a0d23c7c7a08ceb1c7e21c41d04387883a0e8c1c345a38f9e44ba2beca3d278e26622a8c82f11b21cdc02e8f7a8a933fdc0cd8e84898b41e42ba8f19137a3372033c34500cd0aee6b982bb1c7d12461d190e0857706bc79d406782ea019a0e4c38d057504562a885570a922c5a04fcdbf1bba06bc6924099833239b2033c8cb0d8e019c94e82c480cf232c36383490316061436181c90db21a9c04f80990116022409884c308161b1c29786bf030a062c1bb82df0d8624fc13785df00ce10548ab40678c0e14bc85c81db0bbe15cc2d1854f079206148318115110a019c8348825115a03a443782871c9a3df40d28ebe8133232c36383490bbe1a9c36c81c90d8606140c5809f0a5e037c35f837705be242c49f874304de026430e810b09221a4c45b838911061e9408ac52f21720f240c285a3115a04543de8eed034a3a6a248c08d03de132c24a881081330d2446586c30d8e07240c586a70db2061404f852f121624fc13787430792037c04c805106ee15f446b849103de07e426588a30d260e2445681151f8640247088eed1ea60364475804f105e153208ac7d5129e045421581410989168e50e877b1019027e1bb826d094609cc02a859d0b46027411e844b021600cc1af849504ea44f404f480d93322bfc50e8aed1526203481942c5904e0b121bbc61f06ed242e1d6890a92ab1a640ac8303011a242a4a0d30f17a124fe2c891389277177c2b4893f0a963caa499c135028239b248bc66906c9244628b90f291df1db43f084ca919707240c2818b066622c61a69178910b3ee47de8df924223b3a210c82f08411b16362818f032a3a62431cd53032e387a412c94f12d637f2217c1cd00651086378848301f238621dfcd3f085e39f21c3c5d9084210741df83868eff036c1cd910a8d8b3bac0cd8e2089ab00f406d898a83b3012c4a041c98db20ea40ec81c902b2218a0e4c997016e0d8400186a703b21b0c1ef846708b61afc31a81cf08d2090436381c906de0f9c1d486d90bbe23041a481750d8a0144132803301ea10549a4915709aa03640dd88ad0e4647cc42044d5841a2304499891111de1352362c6c7104d1356108893312223ef41c692dc8423) (ReplayFast.packedGroup 6 0x19c405c80b709f606040c2832d065e039c34a82e30ef209040e387df11160074467946901b225142c38ec08063015c3498031060245a2160c04109f6176400282c107f61f340c643fb97a20d7e23483f08583010427d83b70bb200141e486a70bbe197432284c7099245fc432846908ba046416483f107f60ee431a8403081610dc2c8835f077a0b041528025003e023c180820902fa053c2209469119e0504268884b031e3a5a432c4fb06620632431c61b0c6218bc2f7485f934a52da0a7c14f1093036443348419a3e385c7b1811d1df120b67548e690bc63a72411cf910a4a3efa3cac5e31ff51df62c494168e7f0ae415b8fd68d8b3d9c6f789451f2d165e7438e5b056639da271c1a51fe510e6469892109de23ea0e7c811054a073c1384297864e0a5a210c44309c5104e21c8ef2813b163c3af818f10f20fd42f18ea8808302741648041000a05f419782cf8d8a3aec72081a51e7901766808d1f0bc63462020c0050bbe01042ad809d02a6228c046859708ba11ac13a86a705920b3c0be805c859f027416480050bbe01042ad815311461d7c0be88490b1d07363e98916813b02740e681830082118422c8463011a177c2ad8005059e062c2ec84150826182c1978341233a07a48bd84210d8b1b1477181991c511b160c991548843076400e906919da3aec6f2882d23de108438580d70eee241a167c09d039a060c02084630bbe156c39b86c5065e0b120e6c0050082027404685df0ab6165c22c846304ea1a9c0c182cf039a176420a84130c16017602e86c90c6a4674193877d018d104e35390d50cca416c29e82690f2a2042167c09d0306177c020855b08c6023413a8005039a215213bc73f1bf502762ef800500820b3c1a3808d031a4e4c29788ef0052027419787d30bb609dc86a820284b3104c12c47cd8e620ea41a6884080bb01742c742cf80820b3c30b86250cfa1cc43648005099605641aa473f9c2e178c70943ef832236a2167c00522fe0cc40c6904b064a4a748bd885480bb1d7c00387d50326178c7f9404180ba00140c480410cba0cbc8bf404180ba010420580050bbe4b3c07782c910a9010602e82c90cba13f4002917f02fa0b3c002805d08d219741f78185103605f408c845d0c8a0b2450a885500a21f3458785e525ce14fc4c480410e7e273a3e6c3ef103613f435386350532412c8ce87c7942a2a0c55f8ab1155e273c52b86410886196c27147a3a0263f242f1901e888311044318191031e34ea2cbc5df0a2a4a1c58741cd800a4b0c0a686c525ea0ec4587405d8cba00148bf832f0cba00148bf86450ce21a9c825919d06620cb48bd86950f9a102c20a852f031a116423083f510be26ac02e949b039a088a02ec01d014e01742cb87a31ba63b544a28ebc8f47063c3e3405d8f46017476c89451d8101760ec818f01f239dc411805d1039217e32e86950d4e46cc20a85d90bbe1df48a79497018d2176115915e8f9b00148ce917b0cba45fc19888548b0f06440c785870f99215646788491097356c0cb8e28909306440c78d488fbf1f7c4248191031e34d2424cd61034638ba01ac0e300690b3e1678f5a90830cc4367442391c2120a130c44304c10fd64958ed0859f108c77942c18c6a0b0416786150d2a01dc1fa45a38ac6023a2c7d05f1e410fde2c7846308b211841fb86348b1f039c2d144c58bb21a9c1c380a5018e163c015947728a2131241fce3b035e35ba3eac7d51dc2063c742482f9e6638dc0d28eb290533c540d28eaa904f00e488547bd90ba1ef2409c09b01750ef61de80aa87e7162c2cd83f28773162c2cd83fa812f0ee4409809685a70b4c13b482581fa502a1d0c04b074104ae0a6812a8f6f21c44758f69042e3e9a181c15906051b160a686c48eb7004c93e8003216e13443db875b18be303c6278baf054e4ae2046c08d22551ede0018b93171a0504268422f845e1eda262c5d909891f560c981991c4d1cde9388c748e6b0ad4840470388924de483894188d8b1a9c094917b0cd2489a2e3c2d5040516b62a7854715850076460801c8017002c71b45a381620fc22bac3a906e509be119826f0ad7071c0ef455185b6076c2a641cd839a18d22a6c7892956023a16fc2df0c2a0dbc1bb454ba5ea23fa248c4fd14e6270424893e5148912463038a6522322972002c34b0009116e39a8f7c884f0e4440e41c988b624441b94005868a001204bc03308960d7a002c0050392126404b86d90a99025e002814d039212642d192df0d7e1b0c21386c70d4e177c36c8491099609d43d28389075a0d2416483cf0562025c23185ad0792152c45685748a971f54456854b0aa2221446b92dd243a4d447064551827615aa2a5c93b0aa1025e1e782b109320b2496f85df25de152c41385c7012e1b069408193107d171e60c8b9b17be002462b45759f0a38447ef8fc31dda084c00445518aea15444a545ad81ce21f40c645a38d16228a2b5c14112a1154678180091d7115360a684cb011a0774016812883930ccc0e444c5a45e51520e4d30f000a072408c9382839307240028463029a45e49878623116507260e488b0840b08146ef40439bb2010c78941c9800a07249878005084f1b641d48836867316ac2d785ac85df27bc4cc42cb96422ca458c42059e4a0a9c78041c986c2000c233814d0d4e1b0443b922703ce))) (q (q (ReplayFast.packedGroup 6 0x2f8c0ca8caa800300dc37786fb015e4cb404a80011aa91b367c582431a3d1b2e365819503422f3a365cc6503262f72364cefd0486337a188d3d9062234d40cc8d608d8b0c8418d87448d3b066c0cf8d428d271e547f94687833e407215dc2bb10ae216a342cf4b259a3d0a2cfd011259a401a26ecf2d1bca04f426e45958b2a167c2124437846610dc04741cba5e608ca0e3c1cb038e08ca262ce15098a3f8a33ec6390d6110a62148fba8c1713042d6c5df000a1b7a2c3c9a30f6d14f670a91ed1d4d13766f28ebb1e9648447a144d19a4e361c1538d76898b0a9c7c4411184ee1d7c02e80b923de0f5c06b8110892340543708fca88f70b6c3bc8b5688bb1c642864459a5da0d641a6445191da3bec10a8f1284cb0994835403f859611442a78541165627cc01f8a9488a311442a389eb152a00fc58d445196462a8401f89ec84c716b4131444186960632217c141026a39ca200c61527890fee06d80d91d950fde7558eb90bc63aca1f5c94b1e490f2e2d592f8870f0e8c88992e7070e14441e583a1282a0c643ba43e78d0a1b7a1f0c03922450e8654684ef15350e1e55f803f150502ee02b92e3070210ba03fc5a90b5e2662018c0bb000a00c4232902b144604641d085d9288a05941c383ad00fd0e8605d800500620e8416483c286f30de47dd43c3878604c6098818f032a3a9a1e1cebb1c82069c7b0426394562b1a05dc0bb006200141fb41c98762316a05dc0bb0062001419786d281e7067c0cd8d4881770e8413180bb000a00c435380f308224a743f686d304ce188c1f0852e81e700140bb88548177098c018800503921fb41e18031000a098c1f380f3039200c400285d9075a098c13a902b0d3a02ea0e4c0050062098c07983a12056177c30581c907cf449c94e43c387ce0d32131c3c309f600141d0826301e600c4893827507d5098e0028031078640ac2ec86cd04c60d321d0c0050062449c079902b07410fde97f917a878703cc2ef855b07850fae8a1818c878700c4002902b01e6449c3f686230bbe09d426243a18bb24c641c380e1018e00ac1e1945286db1ef47af433d9c823d840d88d74866b1004052429781ea03dc07c81651c51096e06a80d71f89093e241881d1ced080e80383d51a3d0806821830683b32124452414f872e0e447ff41319c52066c77b40f38062001442940b5875a0fc204dca9512e225749b689a880bf256c4b6899f27ca2602018c05f02e200c202fc05f02ea00c202fc09b0bbe220c07984fb006202d420580f307e20d8400186a708ce142402f86c91019017e0028031016a028404d8275018e1f4c28480f308163c2c1f8808d03c20ea4265815902621cc420a87a506c24b7c25b86cf0c8e0d5412e816501ea076442688e100be0cf205ac09b0bbe220c04d80f309f60f2401892df000a1a9c2ef8203075a4c642018275011a132c3d280e7026205642ec85090a561b24482820103ba093c14b814f041a1e941d0889f016a218412d836d09a23e0a127c3e508ce4e52101c0f307e20d84001803107523c2c35383b708ce0dbc10186c907ee0424408824e8407026c07980050062080c96f852a84071cc40b683a907e1080610187d304010bce4308f628513238496e827681e7026c13a85df0ab600c435382890d920c9c19291430a121cdc07982f308b2118c31a42f3813609d40188289064e450c2ef855b0e6e1b2435383250a1203cc0588005067213f440d8a1509220a6c3e34289806200142ec85090d9e4e5c30b862502f22eb41a6405f873e442c144805e85830d348bf42239cd206647d841c98b1e218444f85e30605026e01881750a12177c018865d0136191400282c10d220eb48bf86cb064a41449a2853f08164b7c35380f308060cd4073810901624e540b285a700520244933822306c616f42b683c90412100c19290510ce20cc400e814f039251f444f825b09a2441468a41c9803a1b144cc81c911220bcc26882b71d2d0e8e4f389db09de273a1bccfc907b2340219ac45909f60bc422885f28583191432e80050d2a0cb416042f3909a00741d0889d1122096c40b87eb05e60e2c3ac926f1a290b8e11d847a84b736ac0cb8e90813700c40ba865d00621a9c160832501360fdc28480f283931b1444a897b12be07944d440f3820e250a04dc2c1064a1b2c04d865d00621a9c2ef8687076203cc26f84dd039211e2079c68702f2039c2de939481534354a3981cc8137001432e86450d2a02a4018809b0d4e460419a8b0f0212096a054c64505c61424002865d0d2a0bfc01886a722fe176419a80a9161e203407940a98d2a02a40ac8693083e0de4a228b0f02110c0e4618f5485c70b04002865d0c8a0cdc34a42c18cba00148bf417b9e5a390415b8f10817304cc09e8e768083208c7e6403180820f2400286a70bbe17641db84fb058202dc05c8031011a46748bd830302f62f4498c8403081644fc1f580e7003a0e841a685a522fe412c120872d052e072c29e8883041a222c22087df119e415406c811506da1c120bdc041000a46748bd8031058213ec17186c9059e189430b873102f619f2171c5df006201044418005233a45ec04682c101720edc2ec917f20960a5c94e809d083e0e8c398403180820b0405c83b70bb20014353865d0c8a131c264917f20a2467494e917b0062107c2ef913f0c8a) (ReplayFast.packedGroup 6 0x17f2137c2390469093e1278199032e368a127ce81033a350a113cd49049a396a10fc0d901a633fa101c3b1075a180205ac3a9016907ee00183970716321208ec00316a22fec5cc8bdb191e0f5408e41c9855a29ca0e1c01b0d2e17fa0a7d0d1267d04c60288057083904460fd8032816f1aac86440ab8b764f4a034c29f053a27fa01acb4316722cd459e81c3167d006e0288034800300041a490a1065e0d1c1a0801b0bbe02ac028879303d2428c25f84c1098607242f88111067214bc8a1903900d20634234881b04c6407c80b8f631df206541c3406980020d2400d80ab097e014426185f106820cbc3c99143068e177c0f484c121460724088852f031211840348499016d01a603488ad04062102088c4fb22864a741af818c816f05e416740ab803600041a3832f069202ac24c852a8157107424e80f280df064c7fc40699eaa0444777403fa71a1a7475081971b65006e2618069007e006c0008349065e0d1c037840b0a5501be1d6903b01e2152c146934f01e501a601f801b0bbe00041d6909909320eec19783470692511c258403f807e0004197834706920f0c20582c4807f000424e83ad0036177c1a48347068242641e4847d007e01a4234868480d30f242ef818d227e137201fc001029a014c2988227093e127493482090bea0eb42f8801b0bbe0d24850832f068e0d0484c83c900d2061426084690e9a01fc01f8d1f1fca404480380d302824baa034c499031a4a74258401b8bbe00041d684fb2131002e0d58d64800300040bc801b00de01a41a585df0c36145400084610f7e4a9c036929306660d14001803d0c46164c31786290156126424a927d10de062c2c389ab0dde1bec3ea8007016e178c00540ab8daa130436f406f800205e4055801b0c62177c1d6800107d218bc0c4810b09f601ba055c01b0c6201a419980470bbe0eb400083e906960d1423086230b2618bc28c861b0932062436a84eb030e077c2be826f0d82140c50c406f875a166c2ce843f022a02ac81840698002006c0c1806902f22f84600818f177901a600d8131161e00040c185df075a000c01e84610b26166c23e84990496062491783c9188e32b46008b9d190e0364034814f027601ba098c00102f204c20f3c40710c504c62ef80010036145449a83b129321de42c99301093606240c58c591862306c5f08b9d293e070a093c127026206940d48d488263356c0d78e28824f36a474381a31dc501761c192d28037130402e801a822b03949674111832a1ca205cc5eb275102b60568bfd178606ac5b140ad815a2f740cf8b5e815b06440ca8b78803700040c185df024e079c8d8860b259e039400084c308c613041d6846507d205e409887df058a222c08a832d017202b400d811083cf13ec00041318932127c04a81e6824f182c000817903061cb2037c04f0dd601bc3b8878106ae0da41bd41158786102c46741119c520644098840b1a9103ae1e383c4816f001c3ea818f0332178c76d409d8d962ff45e181ad17dd0006000860b0982177c30893f880bf3e1c14240018002130402ec5df0e6d00060008181000212fc260860b00ba126441c81750e5a177c23e913f01d646c41e48685115a40840ca8ef880bb00043058175078600040ba860b013a1254000818502ea12fc260860b0bbe11f489f80eb081640ec8d883c9016e0b6434287df0a560bcc44580d9065a045410d8297049d000626080010932182c02e8331068605f40b581bf00be12443af86e1035a1a4a02fc4c300a612fc04782090932127c36888390bbe11f49a191b1079201fc02f840d043e0a2408881270562153401f90210e0a3be2144ccab17c606b46354111820620e405888ad0b3d017e1bf83b70932127c0298447269a10942ca83bd0efa119c05892270d1a125a02ec0010932111c305805d02e245b4235805f012a20ca02fc355242a1b2c601405d8982000441c860b00be1e8c02e858f014e09dc09d8607051206ec2ac8723127a405a02fc0010986063481e8101098220e424c849f00a612fc30585df20762414a2284b1065a0c8c16a82d10a7604449678595010a02c40f0805f1eba1a1c6da405f80be098c4c486cd1f99017e19c805f06f104460ef84368003182c19a8331068600043d1817d02d61d7c416811109c5000619a83430662130c25f84c10c16177c0779343076e46c40be816b07920cf405c88df00021b84056840d080e1a5c10f92d3046618841a680a321dd02b606a82d906da086c08a80ad0a93120c6a4400188fa125420582d9125e00041b6cea91b76068c77c400181aa086c08a8000867b38246eb81a51b990cd630583350b1e029c4168135013a05c421e8276866b13043058775078605c42ef8335259e0394079c33d01e6510a19ac36d01ca103420391b125a618841a683e5066a22b42a48f6286db1d641b647959f120a9c70a47758816130430582f30eb346c4456405f80be09f41d141e783ce12c239bc569235e0894851472d8b1e1d7c04e819509321242394c1931fdd079e91381e7024d14ce06b881489b3170429941058c660412092c12509b11c662d8889484cb1f1439440a381460992090c1330241007e1d6801e8cf719ac33d409981323f3a137cc6317b6064c5fd421f843e077c13792b48e0b06b47eb8e0900123dfa370cfb11da206b47e540959806)) (q (ReplayFast.packedGroup 6 0x11c4260811302e2431c21c81712162102c164876f09d62fea08ac273002a000c1b082f508e2044c08a8272838711c4089801500060d842c9858b038617ec07382f5022b045439590b083870054001836104e6070c17ac1850771070e139847102a6162c08983ad0a2a188c2c9861b06d2159c0e1821705ea10e485842f5802a0bd2139c01501cd085e08980150a2a145c23884c128a219c4001803d17f23204620806d009e0e2c139868f18aa050484a82b122f62ed40cd81971942102c5ba411382260054001836107e6039c0c28339042d0bd60b890c6842f2afc55c88d111a614d48908a15051a01c44c441138226000c3a880150a2a145c23884c128a219c401e851917f232045748ca3009e09cc3478c550282085c0ef8c1484e700546524113802a000c1b083f30a2a11c42c9858b0d1617fc943822b01ce32940c28339293e262200ac1890c46186c00a82f5022607542c341138b3609cc28a851708e20bd4260945102260eb42c986dd09f648ba1d9cca717f6310c6418545173109ce0c58179022611c417a84c1002a188c2c9859d0c5214541d986d70d8e102c13984c909f64b3c39580850d1a218a1d9c4f70a19044e00a86230c361a54939811285eb005417a86230c360ecc2c3c3490d290bd600183610b36162c8a3818b02f21d441d985150a2e11c4311861b002a1a5426094510a320ccc2c381df0afa0bd40278c85294a533446a42f58a36000c1b092930ce200f4376875d0d820bd439f8c51186a178c62b451b827605045c643b388e21a2c28d81790765146e2c9858b0a2a2b8c11585ff250d0ece00a84710d16146c28a8517098251443a680031802324c60d8b9d17c2316410a83b3258d146e00a84710d16044e33886230c5e18c430d88fd173a3164a4e888e802b05e400a401f80060d84366401588e21a4494281590d1e188c28a85170c36146c1d6801509823254a28811303f6062c3a2801f00a6004c064c0c918011d1664a800306c21dc42be80c9973a03245f0451b88e21a44942868f0a2a145c26094510226062c28d8745192a000c01e8c0119262e745f08b55027620d228dc4710d221a3c2c9858b0bf2000c28a8b0f183632b428d8b15154a532a3a6c74d233e05423bac05300a2217a238c62908e20624032477180da2fa406a8b3a8eb3000c5758a2d17a91d460368bf501ba2fa239bc73723ce084c604474d809e01245b747458c4618a402a919f18de218a39fc003007a1bb43ae82f5186a50d48064737a3ce30d2396c04d00962e9a395c07900e610fa394c21911e11c1610184ca8dab00dc66d46d18c0e243c2a189148d9b2c7ca4f8998850b164c2c582848b2f01e403b86ba85730ae45f5813717450ae609a814117550ad62cb82b505711b2e09b81411c81021e2b480870ae6172c1d7878a8d5f129c412469d843a083c10a8f64850b126414244e18d521382272c4e51061125624a819d0326356a349c007105238ba142c285106d1a1e7cd873f1d0d0f1e6d388571e7509c63438fe4827304e41e382711e4d00060008030890f039c243468d825204b4016810324a11a1e1538f8a85730ae47cb42558b920952342cdf31f3e0a9c7b541cb90fe072a33ccf4d0cee3d4a2d1cf1b0cee3c7a09cc14302710176335805c8247145409145618ac2168a310c607144e28041568a0a8c3b0e64254448787be11ca23fc47f090d0cd6321833486330c640a79424873b196c1ce41118cda4efc97183810221182e31c8a410c822cc22b1c7e3276107e611e81f883e707cc2b193888beb18e433c41f583ea0b722c1ca03055a28fa040c29b0101136e2c184da8be71b9c3fc86ae8bd7153c8d645838d4a160a238c62308e1121632991210b621fdc3fa8603219e1ecc24245bba242447c2dc8998890b150c24287c88b3f151c4504485890a19e22cac6410c7e28722aec4c9098e17c22a6c6270d2914ee0f7826c8a631874312869488c31a4c7d8435da8a21fcc1ae43c5878a118479c4525892e3abc0d98e1889d72f6c0c78bb689cb083c10c8f9089c73ba40c98fec88e3186c318862f08e11376232882e886f10dc75a8f35034a38e2234c4691ac5109621284dd1e6901be0378f6089bb109475a81a91ad90bee029814b05f604b21e2c4610789130e6d28edf03463a0a1c3c2a124bd016e1c3805a8937126c0c9909289373b7c0ce8d5888c3118424d44bf85224d3a24dc9e31c4a068470e4497834e06b471944959d7635d40d48f3c88d33ab40d48f2288cb11940c9818f1cf9119676d81991c4111860c9818f1d0510de8c1891e884b109476e81911b4110960c9819d1aad10367fc81991d4d10166d28e83032e3ce21f4c0690e55093e127883f1e6d0f563a88a9d063e292a11ac641053a08d209cc139028a38c21e3c141026a39ba1e2ceb7034a38f2043c08727950ef64be8313130d0eee3318364874307f416d4387833206746a0438391c61d12138c1371c7107e60fc827086ff0c6c18f8a5086f718e48c843798b2209c21b6c6a508090da6a4b85f286bf40d4372880e842f085c2ae433d8892117427241c983922a6a110cd71035e38f20e4c1c91625073619290d5039a0b6c11083548673000c1ec83d316950cd6401874f100a2efc0e98297a05e50c4157428d87422a0a144ce971d52149472d426f8b7209ba142c3b1075a) (ReplayFast.packedGroup 6 0x68476892df1f9504d66248143028204d409d8fc71f5239a46fd916d05920b34161846b09260622023c38f008e12a4734847d059100fe288863f007d0ffe2ed86ce857b0af433a848e85e3047c178430d8cb60c321f9c50108410f9632e90a10062515a1d2c5470a822a8217ec53f210d08c617e91410bd905563ed826281db16e41e69371048903862eb81fd0a724d941d08231074a03b40aa85cb01c209b21f1c5bf0b3d04469df805702210f7e31c86491eb10f6e3308645088e06221ecc4810fa10f4e11d865703ca2bc21e6c5b9223d0f1633692e287734ed454a43b3a066445c2f543938c3218ac23a438b853e26d2169c28505a5063e1f283db031d01be0378ef687073f8c796819b1ced0da611d90ec86cf3fe479e819b1d0d04163a3838281930f1408280c886af078c88e8af68673140c8e443198b6e16c455942f58eda3e72178c64f23690bb617c869a85d31e8432e92448573111c9e4428b82be413a001c00309c10a16001930484e7000c862426380064c2212cc00304b109460018846849b000c3cc424b80060f7a117c00307c5045e0018116842f000c56c41fb8006117a0fcc00325dd07ce00192d88213000c08441e7800648d20eac00305e102c600180b0814b000c05241c380061ba20c7c0030b4906260018634830f18e42424153833a39aa0a8c12f10a9051e259852a823b158c32585bf27f904661ee8a94822b1acc36240c9878a032429289e31c3904160d085248017002c08281ad034206d46a541058016126c75b81a91ae1002e082811500163aba08ac195033e3542082c49b1e7103c6187849481d7172418c40e78c6603aa05cc131017103260ca84968177189408240af8bae07e2048c5d703e501b617c847a80d7196c1ff40638ad61d0a023c38f04a100fe18984e6806b1e2420040158c4e02ea008c5b90d6d003632287ba801308540044003800600340ea4003802a000c1b085150a32004403b805500ae165c01a90ff17fe24b40ee9082806b004400a85150da2004400a859700a62eec028819716f50046006800306c200443c885e50232039a008c047006a00fc008800301920f6459d800d01ce42c40b88146806b00fc008853f0b26162c0238339006a17e41a485fc808f00340c280e6802300fc238800d0006146428b80e700222ffc0368119006602440238b5307b202bc37d90f90ee61c8c031806d0375018e001806b026a0d9c5dd835704963212023cb7f00c62f7c0c88b7a80230054238800d01ce00445e883ad02a600fc28c851703f61de402390a12076061c08c90b10066101c0628151002a181c973828d074619242e4876915e628644ca806580e24482008c471001a039c0a9803f002a000c28a85190a2e03c45ff8bf5297e07ec1d880650ef20e4c1e9875125d208241158be717d62f940268119006602440c28b3b278e00448e382ed131903c600680e700060d8403680f1252632441e9818516a647fc089c783085503c600680e7002a1454a5f83b100ca4ba4104822b030a0ce400a80030c0e234455c8989142a50d417681d309aa304201fc471001a0054001836117f2039c01f83c907e60ee45e88b7f17b203c40c78bb481e311f4006800304964b34640403f801a11c407380f10226061401f4113801a0ba4652403f801a11c40738153007e328c28c81df001a000c1b0948d022903c6006847101ce054c01f8bf900060034651839700da00541b085930b1618442fe85f915c60d3ca468c1518aa243441540c9802a181c28a8ab90a862aea01fc00d17f201b400a800306c21454a5f856903f60ec403285df25d21de4104822b18aa050401f883d019100fe006800307160e4c6408c8d24e2101c125803e81930034616804d1882000c01e900d22662d3c297811280cb00549184035802a14541318ac513f22b2a006c1830019004e27d872a801b00340bc8774801b06240c18179001a0d24064400d801a070c009800306c2164c2c580350bfa062c0bc811d277615f4199806503ce1b041d980f112d9079e31186290496079a08ec345038500d600a86230b2624c436f400d802a070c00685150ad2177c009818b02f249cc032811d0762476435d8225006a4f1c078c195296900d639b8751000603c401a86ff0e96085c28d8533187a0a2c628421780062fd45c28beb027a14ca0fdc0152425070e0098179180232a40ca8be08027060c0098349002605e4064c32f18022f840c98c68803f056434b40138312060c28c81df0026019400f8345031605e400a800306c2188c2c9862f0c6218a42c5861b0afa03242fe8285081617ba064c333002a1b7c00081790d82288200fc18b0ee205e493881fb003e076c94581510191004e00a806524e2000c01e86230b2618bc31886290b16145430d83b10ad21aec9748285041208ac112801305721cb40c581790bde102c2ff81c30dd60ccc87c80f1278e52d43ad8193079903c63ac8034802b005407881d582fa039a08acb4f1331044e6208c2d049a2dd2078c183002b000c1b0801504e60bd40898349022609cc0c28471002a000c1b086230b16186c10b83ad03aa03c408a8896842f044c311861b21be11c400a811304e606140a983b1045e329419c88d32161070e001838b072631f208ad27f0d29044e00a800306c209cc17a8015042e09cc0e181150dae)))) (q (q (q (ReplayFast.packedGroup 6 0x1cc028805300ee01e42ec85090a16106c2a58127065e0c9c004805500a2014c474889b10b2047c113414b80ae015402990110ffe122c144414989de0a2a023c90311ba1aac86486b90c8e1bd200cc04700321b643034019924e24840a586df0262246c00c84fb041500660a484fd08da0064400944111d1006621c86e5003221ea0a5c0470dba181a023c9210262011c33886df0d8613f402b80510a12142c20f83b711a623ec88c88e8826b246c48a889b026a2162023c92102620ccc0a586db0416059c023414b80aa01449f640478c72014402982c506a21e2407c814b008d059e011802121e9052e45d82ad1135011e466886b115e211414f85b9008d052627b820a8277428c28641358a8e015402981e5229610cc72c41339e7a3b8c0ca8ff8824b46c41d890a3044a19ac2ea93b3088e50440a6808f0266107406181248267111ca08814d2362130433585d527660ec48518225011e10ec8d74123a74e46c2090c3a51529045e14e838a822b014402b813128f61caa082c5c928e9040686c84ef0be503f63b2880523a502c616b80b081f7050406c870e80cf231c03383be81f3045408240ef9e7a0fbc77140df9e2a36240c88ec6808f51b488f4041a15a048a019c071246d00ae3fa9236801300ac79080091cd200cc76881a5027500ce0158f2101be00ac79080091cd201047e581b11b1e00cc6fd80f703663ec419b8fa924ca09a47c882b7026e139412481691a02043c38587150e2e1ccc3b5812103da11f424685010a463efc27887f3080e0daa020c02b1e42002473480471f7e01040778fc901f2363c0b4840b1a023f1412d8167071a37ec09980d281f300ac79080091cd206bc09d404180560104790404780563c840778041008d03be0158706808f00ac79080471f9200ac79084151b1e059c6fd802b1e42002473481330182100c7e240b185a2045a020c0091cd203ec07b80fd1da100260b5817d1bf6002409e804080130024020c3431f5100260be8dfb1da203e40808fc505ce04d4389875d00120e241d683af1f8e3f34823935709760ac423e91c280133b4409a870b0eee04047e280ef0292014c624808f00823eec004814b08fa12742878fbe801301047dd814900a604047e280ef011e3b4409a87130eba0b9c0be8dfb01f23f1c1ca80090562470c23e84bb208e1de40b68f908083052402981011f8a03bc0478ed1026a1c4c3ae817d1bf602c47e38041025a0ac4004c00926ae3dc41158fcc808302c476881350e2a1dac0be804103063f2c2238fc920de133c25584f10792095a020ced1016211f47e3814900a604047e280ef011e0b9c0be8dfb01f2010425d904704561de47b88f91001205b6159813b86623ec2058c14900a604047e280ef011e312409d814b093e312405892330dc1052e398864503e504ee24c846703e504d60be91ef1bf504060be8dfb02d63b4407c83431f5204f40c081831a023f241eb92050d6903f60b38dfa81bf05b47e440d387ae10ac9e1810e81834814997404782d23402019c1a702ce3b42015c1b90056227c734819b1f96102c7e28033059a04d40608fc9008e06ec680872707ae1e1a060c02b03720fd40b98dfb037200ac44f8e6903363f2c16681350879011e0158e6903363f2c0dc889f04460fd462480df08224a740b7841504ce37ec7df88130792092c2144033871a24da015c13b00563f2c0cf81950342363c7688fb102e2040499b8dfb026a00cc0ba8d0101a60df2019cdfb00723ea408082a71ee205d40bc8d01288a115c0698f9109ca0134885912908e60e243e7402b82763f1c015847d094a3efc0198ed1008e37ec01c80fd071e013c09a80c1221503f606d80cd1f8a102c6c740c1827600ac23e910d1f8d011e027813502de340401b80d3221a011a019c13b1f8e00ac2528fbf071e013c25384a108fa03f409a8c490322064c6c78fb1266e03040198dfb22da0a142378fbb007a0b3425440338322363c7e3813500660a1a060cfa90412139410e8817038a171c13482d51f9a14b4933403381b600e4060402b80563f14205813b1f8e00ac7e28041059203f4094814b1bf604bc16c8d8f019a06747d882d509ca00ca020c38f08063efa019c039026a442a015c2c901fa04a40a5812f02763f1c09a8399006600ac02082d91b1e06747d882d509ca05da020cfc70732036c0a58fa9059237ec01c8083026a031c20a8fbf009e01040bb81db102d01067df804f204609247e3839905623e4427286ed08621cec2ef81ed110e0102019c0fd0252020c097805305863ec40c9819d1da2363c050935f228607dc01942c382763f1c1cc80fd0252052c164812f026a0b547c884e5009a05de06d88271bf503f609d8fc7026a040476881910326363c7d882cd081610547e28fbf0732013c0bb87ab1f5203f46fd80f5005a1bc410481dd102d05de7e3839901fa37ec07a847d222904ee09d82c302ee3ec47d492df25860f3c76880f501fa0b540c88dfb1f2213946c7804d059a102c20a8fc51f7e0e3440e42cd81b60a1e2058fc482ef04ec7d882c3029a31247e5819f032a363c7688101207a41dc8db920f05a20b5408b81771a02034c143417782ee40eca2242879bf613947d480391f7e013c09a81bb22160a1c1c88f7106c63f32161c13b1f621eac9c784991da206547e5413b8326) (ReplayFast.packedGroup 6 0x285c03581050ca6141440188010f1e40d4a1287090c260a6424782e10346516208dc057024d038617c866305fa03848cb8057023627244f093f112b5046e260803f02361f2c868880702920414a3f414993264fc456b411b807e2a544c08a93153a2a1c8d688bf0fad015e2e8817f0646003417c93ef00ae018c30082ed107652ac34b40e185f205a2035c1e7210d01a609e8243001d00fe32e86dd0fe2142401f8a8d007e2a6c32e86dd0fe213f499c806b00d2293408d863f21ca291a034c03f15361b74035814920a2272403485b30fee433c0d3853f0abe4fa2035c03f01c24ce439780e1007e1b740a4897f15362a1431f85112672291482889c90cba1fc427e8a0702b61a6c25b84c100d5056e29f855f235a2a543d787ad04a501ae0358aae82930cb488740698cba1fc427e8a0d023619048728a88807f00fc03480e1221e0c3c99c90510dba046c1d183e9284a1d8c3aa8ad114ca08948618489181900fe0a4806901c24ce436e84ef02362abc973803f14ad05260a480691102038499c90510dba046c1d190270ec61d9c3738add029e110c1da8ac914b20e7450a4149a672414436e89df14d243c43b1875502362b541128357218501a632e86dd0fe201a40a4815b0a162b520adc14900d2038432e86dd0fe213f40af815b204e1d9c37384d702360ed4557415b8dba414408d89d88293038432e86dd0fe213f4887830f267241440ad815f029241344f2917d137d056e03480e1221e0c3c99c90510dba0c6408d8a5b15a6275414f863f274905262db83b5029101a68289339221e0c3c32e86dd0fe213f4070815b03ca184c14f806903560b8c4e2406983ca18248289339221e0c3c32e86dd0fe213f4070815b21ca01a20f2c0e10cba1b743f884fd221e0c3c99c905104c206ac18c81e513ba18fc114895883cb098411d9425280a1d8c31f825f14cd06ae99c905113be29a408f865d0dba1fc427e910f061e08ec878822503561d8c0f19245223a0c3457b415b82b629644e987e7156d056e0ad89bf06d229520adc15b13a2273431f830c82b7047c11d822521da06ac2448ab48237197428587f081c31b7413d800d801a13ec0f2407d9ee61a747ea400d8dba0a541498341001a03840f9869a8027187c2a6400d8116046c03e83470dba0a540098293068207cc006815b06e600bc097411b8dba0a54149834103e61a6c08d80e0844b0c741e9420b8832082a111c63d0555023e336808e814b168405240cf819e154a035c6a300d5021e9d38086842b0e4c243420b81c609620fbc4c10499079614a829303ca07ce26384c90045079636e829506821a6c02a901b02360c2a03ec6dd052a0794010856500f9079636e881880270be436e86630025071618d8321139106f615a868683733f5c7fa86771ff506ae32d82be834f1b64853419b8cc2202a0cac3b10ef105de38587770a1d03ee2ef86f8809f013c1c780fa82e7210c6ee416f898605bc0d581a71a7105be6a881b11c3905b62348193033a353a0b4c65f0dba157c8434167a7160ee2007c04b042a0a9c3f283fd241a1c44007833e82ab334c65d819719d9025e911823f012d004618d8010829f1404a33414ba7ea0c6c0a74131953604c4a138a868263052c828847d15b604d4098414b82962b6c546414b8c7250ca09ac6390c0d04c65459433151d048e334945a822b19ac2858385022a01040918452824f0be433186dd03a2191440c815524ae1ab41b240ed847203b2092c63d0c92477a08ac3850249039e10f8f1d01aa33a2052c5990b22039405240e1852a015205bc14d04a1025e811937d0702014a009c0130461023e00980e080f3004c2b040778026157203ac01301cd01ce00982de80bb004c04b4057802606f202ac013089d014e009861480a3004c2fb4047802617c2012c0130895008e009808e8043004c180401983363592009c01911d2004c01088fb09fe110c0118131122a17142898653124222ec43d86410fb1008e00c88e900262484303802111f613fc2bb84391242004c85f891b01fe243a010c92100261acc00c913109ee13f422e815d22ca22ea00cc46d0042015c029801900264b4c337814a804300648988013022a004c01090c92356245409a889a8043015c0298019095a12dc00980230042009440187b308da005c02e86490da217d200cc0130d66015427e80191242141c09d90bf11f6234c05b891480330144023807700ea01e400c8073087e13e42a5805302ce0cc4093416780261acc23686de808f011c01180210a0e0592023c4fd0032141c204892108da014402982c5061e004c359801910aa1b7c21a804708720dec2dc85b71041052e45588c9055a254a09ac05700aa17549b241318baa015c02a9186822b140c47d4013924e004c02b805500460084028805300ee01e4a3c86db0db204542b884e90d8e0594162835106a624843c4826d0c0e18e409a4013924e51e40098019214201d403b80790262132c2b788e9122a1b440a54131886a015c02884e92142214c27e88e9124223ec46986f7121d004e0098921214223a4a3c891500ae014403b807909d223ec0989109217e246c018890f0ada15040a5413180ae014427480230042014c0b284128027004c00cc01902d2082c09881670306082a0b3c05100a6059c42a41698032015c028841d00ea)) (q (ReplayFast.packedGroup 6 0x15e4116404d8bbe3f5c0a08c6b04f207a41058f9b0b4e013410785e90bce4e2c06d839b0a7e07b439986e3114e0f1421640c784f213f41978349068e0c6c79e80e3237220043728c6b018e182414e80eb0ec2447c0ae85a7041603ba075ca3b052226e2071c31b01fa421411d904103220952063d1b9100240d432480eb26ce0c142bf823925f226b4148895e818b181c06380c5133d031e1a3832f0682003401484fd018a09e45128239063603f43a0814b10da170458e40c5818a00a427e831b056a25b2062c31b005213f41af82ae817326ec4b0805513e102d62d584c103361a6c31b853f0d62425c11640a98caa02a44c18a0f0b7240cc32087f70c061d042bf886d153d02a6133871d12e501e633183dd07424eb43ed80788123448499e8a2e80ab18fc0e980ec804f0d241978055004e0d248ce805506920cbc1a380e280ab00a40488349065e43541a0834704f20a4488d83ff0fa602a4338814703d206f41e786af025a12cc097808b005a03d462d8c7b226a06e40c98054815329bc4bc85af016a02a452840b587c629b2054c6a52206280c53d8a630c7a151c2df83d92715024604890510c0d02461a4832f0122009e2e69339052a0d1c0a384bf018e009c16740918c0e0d2419790d500520d041a38091000202a40e6905304a102a60fb83ce814b14ac96f80ee81230bd434d406d9fa20e647e740598c4a185c4c8847680ab3b0c76c8dd71dc63b0410782b3244100a61a4832f068e01bc12684b12262511a011c0a90696060c0b5824308ba1dbc65580a902ae02d40b582430ede060c398864502fa0d0c0df834b056e0d7422e818100460824198834704c20164036802900aa02447e98e051f5a342c7fb87391fd6035421340918ede19c407c85d100c60d2c052402982ae02d43988645069606fc198826100da02a40b582430ede060c0be8343056e0d7422e80290ce2008c1a392cf012208ac052c1eb1c2a3f8c262888e8123004c843853102160d3404881c7269a017406280a48123063c2ee81288053060c0df8157016a008c05c80290e6219140be809106ba03c420e4029805202d43988157037e19141a18103032a0d2c5ab81fe820702e405480b50e6203c432283310686040c1a18261238618b48ed410385b6056a05cc0a902fa02d43988157037e008c07881330ede191419881030172499494e844100da04a607c8ff8817302d40df815700461cc4014817d01e21914048835d01724b24017844d0aea11e2014c1bf02ae02d40118331068e00a409480c703de08f49c24129837e055c05a802306620d1c29d8731068600b40948387015203c40adc16b01f205ba099c6450e0503c6054816b08b902d61d483ad076202a40df834702ae131c09986df030606040b5845d103602d410380f102b62b3a099c4c70696080a054c1c30d4e0cc40be83430e62463c36c865d0c8a069c3cf81f9015205ac09941c387520cc40be834b03060b02099c645038604cc27b90b9248e0dda103c03105a213dc018833d05a107fe0ff8207011a197c84342d18a1a1dbc24841d9814e102c0ec4227888a518c11342cd89ee0c2c0b892b6858748949be922303fa0a8c11f867a849b09341b3424389ee0cf20d6c243035900ee01d86d4857f28944db8a0b144e20244b642b78cbe01e434a42b585ca0abe40091d3219640b2113c1d30f521d3c8d6902f07a20abc10e83971039038e3f080e3044d0aae77f8e45032e35ea113c8e701dd07ae1a5822681c70d243f0934f01c607ac16742a1865e0ccc00440118b820042113c3470011037e06f82271d56037c11381a91ac1051e0a380ee8513447c89086411419080e3988347040506c63b78288820704a409682fb02061fa40f891da81e3228c0788491157903c60788704803306c400c429782ea0b120d6c0d5222104ce3548455122101be099806f034206b475d42938a0a2b72145c60d14310a262868f6084c3053413041f7864a1a9c17c8663232e421c0fb80a8850f0a1c9f8407b83a62efc3a091ad00f614fc1ee89c8842f194429388bf2165014e0298216850f074c2da864304720a743b28763177e1d043a7902f10da518c1e882af072e08641f04267862a1ed481b87b8823314fc2a181188483074c3d4874f052d04ae0b184df025609020a9c1531c62358c0d78f2284531a8c114426387564d22130d17b0cc6098a12fc4430a02136a0c6d1b70592063200ac0150a6d096e32684432746053a12bc64d04ad096664f919a84af18f414e83f280a318cc150810700a1094e53f89b1166226745554251837a29ba126c24d081a3d82126c1b303423902125c6791e4904c609889c884631e74221814f0b021bca114c29f0626110c3ee814f08864e7a0b6c46902da3b4c0c88d9081330fac11480990bc63f540cc8e74845339740cc8f9e844f06740c98d4c82a724e40cb8152844b056434888a283cf0c4c17841e5853a17ac11c93f2835726843038979055a2602078c0550c0103be07880ee83472424290891c82ff1fd4401916282d316241bc400d801a1b741aa415b8a0a2aba0a4c161287e000a095c2a10311049e73c8d9b032e3cba08dd4291cfd041665b8ccb032e3382070cea70256406202bc6dd00ad01ae79a8e3309163cc202bc11b061e038402b9197096e074401f82f90cc6289c4db8a0b0982) (ReplayFast.packedGroup 6 0x3d432c8a0281a32b6c9878a9b064e2bcc4f3815f21420c9436c8a730c0e045417587c11469010655f80d100822b02068ca8301a2034c55780db007e063c303806714ad036e55780db20a2273c0228a1481b71a7c3038a1501ab04d4326829d267a08c43f740d3950606e450a8045284e273a068cadb15610106541831b157e2a0c02082b5142901060698aaf15062afc0208abb214a20041728a14808313f402080d081a7034c27e84ff22622ac2069cabf15060ad432986b910020d7c4b340d195062afc52b871d1429033610d88d681973c8c99a8fce81833bfc6778f7b01b600dc88540bf826a447a059ca8d1506040454340938c0e2bcc56e89e704ae2892047c15b03860642035ca5714ba439453240678a02057c221864d053e08a408f8313213e1d4c3c682bc80b707f426993630546023c21b944500b5006600c80d480c305eca3e8978809b13f48ba876e803303ac00c404980ce23641cc8049009a066407b80d3196501361cc8d31016632ba024c399033a06bc3808cc2808f043c024813f021a00e4276809f0182011c0cb80cd08e605dc0828093009a0f2405f404d82ee04141d3801901aa04ec0b780850622100c73d838f009a078415540478182043c0308e33008e04148f6809301961c4440f84830dfa0a0499692f106220f240ca8126808f38cc060801901aa05dc2018f2f1e6201ac02340c1827e043c03380d11c6603dc060811281a3027c033810f01a2044e14b810481a303441cc80b387ae02cc089410f827e027c69c8d6501ee043c38a870d0f361c8c1b88d9d0236006420180d482371d5c033409f80b6046a048c843013d006600c80911a7101a6082817300d20aaa09bc67f037a062206ac0d50809036603383110bc6035a013c027085e3ca206ac3f90441015606a80d919d9009e0a08137004e04f45fe8e3d00aa378207ec27701f906860e4860681d700640d081b51a61012e025873481770aac0ce81991a6500d6192930f0d32176433486a7204651bc0fe841507020d3c19480bb05ba03ac11f80348387100c07e40978646025a0dfc449059902962ef80a4818f177c131405780ae031a01fc03f018d04562ef8114837b177c1f341b9a806031a043c5df010d06ce2ef93a6815702ac06341ad8bbe156a0d3c5df2959067e2ef835a833720f406341958bbe1fea0c8c4bd018d063e99c80c6830f177c96241818bbe4b3a0bbc5df227d05be2ef909882d709ec063416783a2031a0b2c5df0ae1056e2af80c682af1b7406341478b9e031a09dc5df087d04ce36d80c68253177c2b9410b8bbe15a2081c5df0b7903f630080c681eb18f431c89b881e3279c4ed89d72232273a076c2990c3e14749de841681af0aec1e340438d0a010c0ce84d080eb04b409780830fd100563138014803306cc00c405180a201d2069c0d701a503ae30f82d2801f04dc00740e38b8a061a063ca971616031c8908afa818f246457d899b00e22882062c31b26d1029636f80a5096102e614e86a50c7a096a05ac6a508860962058d12f02c902a632486068123067c71940799486160c5084055816245b2026c2130359011e0bb91ec805300341aa4027828205147ab401391f2057c45c400d809a009c54e804d004e2c4c0268027001a289c4d0829104f216e402a93e513e100360268027144e01340138b0d053a013400680270c1600a400982b104f201144f4860713420f8c1378b09268205740fe813b081e4c32009c00d009a009c1a48341065e0d1c13c8a9d0026011c59789b30b5e01e45214047812218e40238f2d1fae0ef40c9826504dd011e31c804714fa25e42d586b1047203b43f78a05046a0a9c821815d24860b3c0c9916d1bc902463058252808f18e4175899d12ed004e54e834906820cbc14880f91fae004c5988a4305d62a02009c0f90c16094c0098977133a2812009c2eb12f24f9c4e3400d809a009c54e8347065e0d040068671009a009c1a48279008e2cbc4ab89b3148616bc03c82b1002627f418b87cb050e2c9203cc23915020c4c3fe8fd70eca1d0412282a71c1245b40b882ce808f0d1c1978341001a0134013834904f2024400980470a5609740de8a6b12f201545024047804e01341a3832f068200341a480290122004c2aa8079008e141c2594047808e03ba03cc8190f3d011e35487970b7a082a009c32f06820d241478079068e003402388870d36004c0a6925e808f198c1a083492282011a048c279211602e418b8f3d1efe26bc11d831701221fdc3f785c3210a410c85d8308809b0d1c1978341018a0034026802909fa0d2413c80b501c62a9c4c18a0f0152469c4e4828f018d038e27e8a9b09b2181407140b5868e0cbc1a080c5001a013401484fd069209e40e2831f051e031c05a898514220dfc03c8a95042e2a8a05ac4fd016a038c3298651148e01e454a40e38b56170430186411415031e5538983141e293c81980790fde495458140c5809a00a427e8279018a07141488a97038a181c2e093fb100a1f0c1e585c1130a0dfc2d781670bcd0316026802909fa031407188010dca031c54d40e3a372181a063c13509b20f344c140c5852227242e48a9b0c0e26040928a0a809b00a406282ad063613f41a48341065e0d1c13c8fd71e7a03f48dc87c3100240d407180c70b820f7c02680a501de3fd40ae86770612))) (q (q (ReplayFast.packedGroup 6 0x24199834500360c4406f82c9236e02240f080431449008e4a480231ae6358c33b8d6c8047490c0d4916e8013006c00480290a5603bc98793d0801351ac0118327064a0cb4187801b00621a6c0048607004e153c2a385e1005a4e840f180390cfa0bba01cc327064a0c3c3fa8039139209f44bc808112c900e63f790430fea1d541938325061e00e44bc8081218625a201cc27d0472045c182402d952a026c13e823901ea27d49bb89c2804f0bcc25990548047007c0d18001064e0c94196801b0bb2428456d802322a247dc08586652056499c2018027036604b2013c4e505b2215409c8db1060605d41cc933500c10096045808902c9008e016890502a100864dc827d12e9007e19683e480370cc400d850b00620d2c0c1817d20de45fa00ec0c70676040a00dc34b06621b4a00aca8722322a32007c50d0db2181c363800f013e0b141a2817902e205d40a98139049e024433b804701ae11cc02480d3018d003e01880030a1a003c01180150666006496a800a802b003c01890cd002a000ca228107001e0284482802525aa0ccc01180310ede04dc6328bfd03322ee200ac00f0666008c01880c9013a02dc866400f801e008c00a801b22f64b54163806e803700540078023065a093200ac00f0046006c079801b0046003c0018031003a0f0c1c1815d02e2241400a8089010607748a1876f0f2a01a200ac023001e006c00e824d065e000c0188014803b006c011800f000600c432284c70ede00a4006802707860e0c15081b1195605e40b88175288a042410c821f0a7a385434084590e2200e481083ed201d006e007801b2706113496a917b029a008c04a806f050a0c8c231929d0319006e9c1844d25aa45ec0a68023001e000c01880ad00160a141978645002b228c97d82d0801f000c018850c800701543548023006211241218161002a1a2c11281d500520034001800f003e0caa007c00300aa191422484f70062090c00a822500461a2c0b88479005205d435481d50d02058c13084c70646014c028812b06de01040cf8409095e05541eb830280070154322844909ee00c41218015044a008c345817108f2058401486a903aa20440b180030646014c028914306b2106404281a6800702f402a8645089213dc0188243002a0894011868b02e21aa4130801d00520c3c0ba800d02c20754408885d053205740268671065650fc1528073049209ac0e0800f000607642d3801b036e1c7c39090350dca201c183828928ba2ab200dc43d1c02147c6f7400f804605d40b8800d096e38540708d1d213a039c7c4800f1fc50056018824302c21aa402a86450892131c00d8077002a1a0c17c8021031221fc9eb80c3003d005602a801b00ee00c4121816302c21aa43228261098e132427b84490ce2008c02e8355026e44c42ee8171002a0d7402580c303e615440e5404b803a128c136815301ae02440a481db03e2251405d804b1c55017602a801b00ee00c4121816302c21aa4322826109ee1124026867100460c3c191805d078202c4204840308164ee40e7813702e205d40ec805f03b651a442789450f61017e01184f7099a00c40b4827303be01cc02f84ae80e7008c030405f803a06ec39187a709e6165426c8a271612268454e873d1601017600d832300aa01dc018824302c2112426384c90d52008c02e8269041a017c09b92f3046607cc45b889280bf015400d80770d52191413084f700621124026824300461244416858f02e205d420a839f084603f202ec01b0646015403b80310486058427b8449098e132432286a9003e075c0b883c106ba4d6200fc5dd039d006e018824302c6058435480550c8a0984011801b003e017408883330cfe058c27b83bb010a0d240b8914300e6060406c405d8892015401886a90046191400d801f026e090c0b082610ce20cac07c887f25e601f41a4913102e20174205809900be381c6f985e31c05017e446894508b61a142f18f7a80bb0aac0a989450121007e5ab832b0051006e01886a900aa191413084c70992008c34182f9068a0cac07c801f003614aa00fc34505fe008c295801f08c10156011803104ea433412192d500aa450c052832f0656002402e82f30bc60c0c97d82f710a251a4303817102ea0864365884f02aa155c067854880bb023402e4055811a015402ec3b1025101560118031219a13dc121816102c601e401482a102ea01541878171001a034496a815d0892023402f81ad09ea100c205807f00ba0bcca34884f015e0aa416591590241017e124882d01fa47b40f08711019a09c43a485e300bd01e601890cd00f10346018824302ba13dc866802300d201e60ac92fb09960ea40ba80d080d3181c8668029061e0c8c03c81350d620f7c3f78a1304ca0802025c21d012200e4006817522be0c440ec8069035e012c1c88d6881a7101c201801881a30fc4068406b80d629ca068c81b0081024e34f84430cb6451486c4005800a048c068400580820014068888115362b745798443076a053c192919d048e1e843038093144a18f401a829d26e62c1a068cadb15e60014068850115b903460028add01a229cc36c860700ce2a6a068ca7300820ed454d83130cb6047c03382290c0e0ba40a74005a84e034485093e10db20454583930f1536440c85086d90c0e0c3c2858547000a0ae41ba811d0c7a) (ReplayFast.packedGroup 6 0x3c14e80070c0e153c31d85a927ba1a9428880bf07661fd44d089930f6603fc324847f0be9000e9ee8002801317040048a00801f13dc81d8001001e004c5258a9d000e00142d886070c7213dc224804d26e90066006815702d5004e000800f1496282c14d8a9d000e004c006815707aa191422484f713020cd49ee9131009a023c35040138002002e0078a4b153a001c54d863f0015003e505800115362a7400989c90b92003c30381c5024a2602009c00f000e2a6c31f8607023216ec2bd8980801f2a6c0038057130240cc3fb8bbf00f6149c54a400795fe001c00780570b5628743208013223e1fbc8218a9327ea2662009c0011601003e000800f144e2a7414e8aff0c0e18e44d09033047209bc3f7815d2086466c38d8af4801f2a4c50e829d15fe181c32486390189002e1ea9262801325b49298a0a800f00045358b01143a2bfc38e8a928007000c0df4005834200060008005007e181a002cadb000e002c0028a19151a079c3a99035230a2652002c00b000e019c0028511152500160058001000e019c505829b001218e4099800d01260012005c0090c7200040c780070c9a2b6c5258a651402057c14e84430a02136c2c28581016900260008adb15e6001c0c78a9b00ce29ca003c0010372285ca358a8728d6001c31e8001031e29744ce8992800f51ac56e400582d60102000c005000246243034001800e26644cf898112da0014000854f008a1c644ad836100b245ca003c0050002006c0058607000e002430b86250cd2199c02c8361001e0574064812d025e45b4045802f29a100260058005000e45e2002c0010016181c002815d02f205c423983610012003e007867d153628940f28afe801f1fdc3f78bbf208648ec549916f14390026005800502f200040b8847306c2181c4b6899f267a1fdc5df923b133100163038009000a282c54d83b31525001600380050012006c0068001003e006400785e315b6004c579815f1de2007408540138b5e001c30380bf026a1fd43f7899d0f66410c009401f9d9a3eac0c98f1a802708e456d80010bc609f42fa860f0c9a192c182919b15a229944ed805b15dd002656d860728d6008a003c325064e0a84003896d1302267c022895a800f181c13e80f513ce27244ce89c0800b007c0028adb0025001600c801f004a181c000800d003600140a18193001219dc0138043014e06ec391870d25c2001c1cc838f08ca22247f484a50591001e0a180a703761c9487e8727105612e423e800704321af406092b1030e3422003c007059237ca004c01f000a064c0a18019004a00040068fcf00da3e7c56d80e90bc600c43918027266a43e402182812532340a002c02d0032007c012801b00521afc000800d0d4e00840218037001200141b18cdf1e261144364896d1302267c02294c880130064000800d0012006c01a4037807a00dc11b803b19c621740fd40058036003400c801f004a01240a28001005a008402180a7000a00e40238692809311440ed8728808f42dc30e871108fa47bc1648dd880870034004818b030a11cc20a80c6800b05140168019003e009400d80290d86003410c800500720a0c13f80a712da256c0c28063040900e626e90b709521c4423e82c923de2222002c2190c0e19d40a284fd001a002456d80dd0dde18743c2847d0046105413e842b079204c400280f102be26748118a64805b006400f80250c0e00040068009003600b401a810b07d6092c83c85a3028a19dc56d80dd1e76004c01881a5095242dc71f847d0e220b248f78de2806b10547a3403191ea057c45a402d8032007c012801b0c0e050c0c9802d0216009a016c5570ab2151c33b842d1226032a013c019001a1f547f882111faa3ebc1cc821925ba381ca3582c8804b003400d8345065a435408584610326163a00fc01f0042007633285d30032000400680090d4e10548ca80a3045e0074081818b030a0852010c00d001210543d2401f80320034085875f068a0064006800900360fdc1fd814303761c9487e80211dda3b5c767801f073208640c292dd1ba900860a186070ab24d4c2a38ed5085a244c3bf401f99ae3b5c7678037009e10547734019801a0024205946b0002007c34c8018803f003400480e500360ccc1928327228601d41e14019803645e430b8625003205e425a401981920b2409691c501f5003e2718f4c80171b6400f82468013008400486d90b5a0ccc1a2801b001e002c16286bf28d60b2400c84fb0366042c04390af03ea04b200cc0090666006c00780df0db22b6c303946b004609f400585ad084a0d140b6867509fa008400280b301e2267403580350215003e56d946b0042002436c801b0032003c0d991b68033008400483330db2006c2c68019004a46da010cadb28d6002436c86070042008e440896d132626044cf80d51329008600486d90042181c2d683450036009c2d780bf0fde410c01189b71432409c50540278b5e002436c8021017e1fbc82187f7219e04d430385ad06660d1400d826d03c614a40118a0b143e26741ee8a0080470ecc0118a928043002436c860728d616b419983450036009c010826d03c6289454d80230eca1d8c3b38bbf219e1d5437385eb0a5200b456a8af703ce0f74534402d81722b92010c27d0042276407a89c913be0a74326823902be02d42c0825e804f)) (q (ReplayFast.packedGroup 4 0x292c3bd801100820a340498a870cc2005c1ed80ed130100460058018801f001454d400b800200140054009800a000c5464005800a00040018af30c1a2c4a002c0050012000c14540098002289a002c005000e44843f7904327ea000c3068994800b000449289a100ca001a001c007001e000c00480110b6a001453988990065001600780110472002414e80070c86001422484f70c8a09043b187fc802300040078009000e190c001899f134242344bc40098002001400193dd001e112427b8a01144e25b418a80090f6a00340ab90d12262023c403804d0d11001600080030c4200040018005001e06ac00385b50c0e18ec9ee829d03a600443d4874f235a088c1e880bf0ce6297444c801a802316d401540038002003c008829d0006015c27b84490c0e004c589899f015247844f3801d0ec64fd200ec323000e18ec3d487b304824fac30f937d160d006e0e982390b6a0a743fb87f50e82089c1b6401380020044007800300ae001c2d880bf0026249403889a08027001c2d8800f0006015c05f87ef20864094008829d01520c6c92540118002000c02b80070c0e18ec00693dd144e289450b82bf0152038c2d880bf143e1fd43d980968007000400780030026289c512801112d9004e00093dd001e004c589899f052617040a540138002) (ReplayFast.packedGroup 2 0x2010427d800f0016003400380ab033614fc1b08718800300040048005153a140c00886070c92001c00785b10c7e002c006800309de0ce4355801506f605fc52590c927ee0c3c3d98147152a0b0c4e44011800e003c31f800b0012001400185110ce2055c02b81671416))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29880 : (runProg 6 (evenMask 217) (s29880,get4 s29880 0) p29880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h94 h96 h103 h106 h112 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29880 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R Z7807 u64 64),(R u1 Z4 1)⟩,⟨Z966,(R (R (R Z5320 u48 48) u90 90) u112 112),Z966,Z966⟩,⟨(R u103 Z2007 103),(R Z6346 u64 64),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2910,(R Z7127 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u68 Z167 68),(R Z4294 u90 90),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1195,(R Z5508 u126 126),Z1195,Z1195⟩,⟨Z2191,Z6638,Z2191,Z2191⟩,⟨Z3086,Z7261,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z424 65),Z4638,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1439 96),(R (R (R Z5842 u48 48) u112 112) u114 114),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u15 Z2414 15),(R Z6828 u64 64),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3380,Z7405,Z3380,Z3380⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R (R (R (R Z5108 u48 48) u86 86) u93 93) u112 112),(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨(R u103 Z1803 103),Z6102,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2731 53),(R Z6958 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3651,Z7540,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4144 u86 86),(R Z7852 u64 64),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z5399 u48 48) u90 90) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2027 103),Z6406,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u121 Z2935 121),Z7182,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4352,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1276 121),(R (R Z5574 u93 93) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2228,Z6690,Z2228,Z2228⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7287,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z517,(R (R (R Z4668 u48 48) u112 112) u126 126),Z517,Z517⟩,⟨(R u15 Z1573 15),(R (R Z5860 u114 114) u126 126),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2585,Z6884,Z2585,Z2585⟩,⟨Z3467,(R Z7433 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z715 15),(R (R (R Z5177 u48 48) u86 86) u112 112),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u68 Z1851 68),Z6170,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2750 117),Z7004,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3737,Z7635,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4186 u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5416 u90 90),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2083,Z6478,Z2083,Z2083⟩,⟨(R u57 Z2953 57),(R Z7201 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z310,(R Z4406 u93 93),Z310,Z310⟩,⟨Z1368,(R (R Z5692 u48 48) u112 112),Z1368,Z1368⟩,⟨(R u106 Z2271 106),Z6736,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3244,(R Z7319 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u4 Z563 4),(R Z4701 u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z5982,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2667,Z6912,Z2667,Z2667⟩,⟨Z3531,Z7466,Z3531,Z3531⟩⟩,⟨⟨Z811,(R (R Z5215 u48 48) u112 112),Z811,Z811⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6234,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2808 53),Z7041,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3795,Z7674,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4238,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1165,Z5478,Z1165,Z1165⟩,⟨(R u106 Z2173 106),Z6578,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3028 121),Z7230,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4510,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1391,(R Z5802 u114 114),Z1391,Z1391⟩,⟨Z2336,Z6784,Z2336,Z2336⟩,⟨Z3317,Z7368,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z632 78),(R Z5072 u86 86),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1712,Z6042,Z1712,Z1712⟩,⟨Z2700,Z6934,Z2700,Z2700⟩,⟨Z3591,(R Z7487 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z5292 u48 48) u112 112) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨Z1959,(R Z6290 u64 64),Z1959,Z1959⟩,⟨Z2872,Z7079,Z2872,Z2872⟩,⟨Z3854,Z7730,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3907,Z7821,(R u1 Z10 1)⟩,⟨Z970,(R (R Z5332 u90 90) u93 93),Z970,Z970⟩,⟨(R u103 Z2011 103),Z6358,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u57 Z2918 57),(R Z7144 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4306 u90 90) u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1207 u32 32),(R (R Z5553 u93 93) u114 114),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2196,(R Z6652 u64 64),Z2196,Z2196⟩,⟨Z3094,Z7265,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4649 u48 48) u112 112) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1471 u30 30),(R (R Z5846 u48 48) u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u103 Z2441 103),Z6848,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3388,Z7412,Z3388,Z3388⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R (R (R Z5131 u48 48) u86 86) u112 112),(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨Z1818,Z6118,Z1818,Z1818⟩,⟨(R u117 Z2737 117),Z6973,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3694,(R Z7565 u64 64),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4164 u48 48) u86 86) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),(R (R Z5403 u90 90) u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z2051 u39 39) u48 48),Z6426,(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,⟨(R u121 Z2939 121),(R Z7187 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4362 u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1304,(R Z5583 u93 93),Z1304,Z1304⟩,⟨Z2235,(R Z6706 u64 64),Z2235,Z2235⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7292 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4673 u114 114),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1597,(R Z5866 u126 126),Z1597,Z1597⟩,⟨Z2635,Z6892,Z2635,Z2635⟩,⟨Z3475,Z7441,Z3475,Z3475⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z5185 u86 86) u126 126),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u68 Z1859 68),Z6186,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2754 53),(R Z7008 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3749,(R Z7642 u64 64),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4194,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1129,(R Z5423 u93 93),Z1129,Z1129⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6492 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3000 57),Z7211,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z334,(R (R Z4416 u93 93) u126 126),Z334,Z334⟩,⟨Z1374,(R (R Z5696 u114 114) u126 126),Z1374,Z1374⟩,⟨(R u106 Z2284 106),Z6753,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3256,Z7335,Z3256,Z3256⟩⟩,⟨⟨(R u68 Z577 68),Z4707,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R u94 Z1647 94) 96),Z6002,(R u96 (R u94 Z1647 94) 96),(R u96 (R u94 Z1647 94) 96)⟩,⟨Z2672,(R Z6916 u64 64),Z2672,Z2672⟩,⟨Z3548,Z7472,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5228 u48 48) u93 93) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,Z6246,Z1924,Z1924⟩,⟨(R u53 Z2821 53),Z7050,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3809,(R Z7684 u64 64),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4250,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1172,(R Z5486 u126 126),Z1172,Z1172⟩,⟨(R u106 Z2177 106),(R Z6598 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z3038 121),(R Z7237 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4596 u48 48) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1396,Z5808,Z1396,Z1396⟩,⟨Z2346,Z6790,Z2346,Z2346⟩,⟨Z3341,Z7383,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5079 u86 86) u90 90),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1735,Z6054,Z1735,Z1735⟩,⟨(R Z2713 u114 114),Z6939,(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3596,Z7501,Z3596,Z3596⟩⟩,⟨⟨Z940,(R (R Z5297 u48 48) u112 112),Z940,Z940⟩,⟨Z1965,Z6302,Z1965,Z1965⟩,⟨(R Z2883 u64 64),Z7089,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3861,Z7776,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3963,(R Z7832 u64 64),(R u1 Z14 1)⟩,⟨(R u4 Z980 4),(R (R (R Z5338 u90 90) u93 93) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2016 103),Z6378,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u57 Z2927 57),Z7161,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z175,Z4322,Z175,Z175⟩,⟨(R u96 Z1217 96),(R (R Z5564 u93 93) u126 126),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2216,Z6666,Z2216,Z2216⟩,⟨Z3098,(R Z7271 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4654 u48 48) u112 112),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1564,(R (R Z5851 u48 48) u112 112),Z1564,Z1564⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6860,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3417,(R Z7422 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z707 15),(R Z5137 u86 86),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1828 4),Z6138,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2741 117),Z6983,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3722,(R Z7577 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4170 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),(R Z5408 u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z2055 u39 39) u48 48),(R Z6446 u64 64),(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u121 Z2943 121),Z7191,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z251,(R Z4374 u93 93),Z251,Z251⟩,⟨Z1341,(R (R Z5680 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2239,Z6715,Z2239,Z2239⟩,⟨(R Z3183 u30 30),Z7299,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z546,(R Z4679 u114 114),Z546,Z546⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5872 u126 126),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2649,Z6902,Z2649,Z2649⟩,⟨Z3495,Z7454,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z723 15),(R Z5191 u86 86),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u68 Z1864 68),Z6210,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2758 53),(R Z7030 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3776,(R Z7659 u64 64),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4218,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1146,(R (R Z5429 u93 93) u126 126),Z1146,Z1146⟩,⟨(R u121 Z2123 121),Z6510,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3010 57),Z7215,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4487 u48 48) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1379,(R (R Z5789 u48 48) u112 112),Z1379,Z1379⟩,⟨Z2302,Z6762,Z2302,Z2302⟩,⟨Z3260,(R Z7342 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u68 Z586 68),(R Z4722 u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1651 96),Z6018,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2678,Z6923,Z2678,Z2678⟩,⟨Z3568,Z7476,Z3568,Z3568⟩⟩,⟨⟨Z859,(R Z5252 u114 114),Z859,Z859⟩,⟨Z1933,Z6262,Z1933,Z1933⟩,⟨(R u117 Z2836 117),Z7056,(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3828,Z7700,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4266 u90 90),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1178,(R (R Z5491 u48 48) u112 112),Z1178,Z1178⟩,⟨(R u106 Z2183 106),Z6610,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3052,Z7244,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z379 68),Z4610,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1418,(R (R Z5820 u48 48) u112 112),Z1418,Z1418⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6798,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3355,Z7390,Z3355,Z3355⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R (R Z5083 u86 86) u90 90),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨(R u106 Z1749 106),Z6078,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2717,Z6943,Z2717,Z2717⟩,⟨Z3633,(R Z7511 u64 64),Z3633,Z3633⟩⟩,⟨⟨Z948,(R Z5302 u114 114),Z948,Z948⟩,⟨Z1970,Z6318,Z1970,Z1970⟩,⟨Z2902,Z7107,Z2902,Z2902⟩,⟨Z3874,Z7785,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4130 u86 86),(R Z7847 u64 64),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R (R (R Z5390 u48 48) u90 90) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2023 103),Z6394,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u121 Z2931 121),Z7173,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4343 u48 48) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1235,(R (R (R Z5569 u48 48) u93 93) u112 112),Z1235,Z1235⟩,⟨Z2222,Z6678,Z2222,Z2222⟩,⟨Z3102,Z7280,Z3102,Z3102⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R Z4659 u48 48) u112 112),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1568,(R (R Z5855 u114 114) u126 126),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6873 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3424,Z7428,Z3424,Z3424⟩⟩,⟨⟨(R u15 Z711 15),(R (R (R (R Z5172 u48 48) u86 86) u112 112) u114 114),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u4 Z1836 4),Z6158,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2745 117),(R Z6991 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3729,Z7603,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4178 u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5412 u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2062 103),Z6462,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u57 Z2947 57),Z7197,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z269 78),(R (R (R Z4395 u48 48) u93 93) u112 112),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1358,(R (R (R Z5687 u48 48) u112 112) u114 114),Z1358,Z1358⟩,⟨(R (R Z2264 u42 42) u48 48),Z6725,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R Z3234 u64 64),Z7305,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4690 u114 114),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1639 96),Z5966,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2661,Z6908,Z2661,Z2661⟩,⟨Z3503,Z7458,Z3503,Z3503⟩⟩,⟨⟨Z758,(R (R Z5206 u90 90) u126 126),Z758,Z758⟩,⟨(R u117 Z1903 117),Z6224,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2762 53),(R Z7035 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3784,Z7665,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4228 u48 48) u112 112),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1158,(R Z5452 u126 126),Z1158,Z1158⟩,⟨(R u106 Z2163 106),(R Z6530 u64 64),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z3014 57),Z7225,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4499,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1387,(R (R Z5798 u48 48) u112 112),Z1387,Z1387⟩,⟨Z2320,(R Z6778 u64 64),Z2320,Z2320⟩,⟨(R u96 Z3297 96),(R Z7352 u64 64),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R u68 Z592 68),(R Z5065 u86 86),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1689 65),Z6030,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2684,Z6929,Z2684,Z2684⟩,⟨Z3582,(R Z7482 u64 64),Z3582,Z3582⟩⟩,⟨⟨Z888,(R Z5283 u126 126),Z888,Z888⟩,⟨Z1942,Z6278,Z1942,Z1942⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7070,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,⟨Z3835,Z7706,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4287 u48 48) u90 90) u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1182,Z5500,Z1182,Z1182⟩,⟨(R u106 Z2187 106),(R Z6626 u64 64),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3073 u64 64),Z7257,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4623 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1427 96),(R (R (R Z5838 u48 48) u112 112) u114 114),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u78 Z2383 78),Z6821,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3373,(R Z7397 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),(R (R (R Z5095 u48 48) u86 86) u112 112),(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨(R Z1788 u39 39),Z6092,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2725 53),Z6948,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3644,(R Z7521 u64 64),Z3644,Z3644⟩⟩,⟨⟨Z956,Z5309,Z956,Z956⟩,⟨Z1974,Z6334,Z1974,Z1974⟩,⟨Z2906,Z7116,Z2906,Z2906⟩,⟨Z3878,(R Z7795 u64 64),Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3883,(R Z7814 u64 64),(R u1 Z7 1)⟩,⟨Z967,(R (R Z5325 u90 90) u126 126),Z967,Z967⟩,⟨(R u103 Z2008 103),(R Z6348 u64 64),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2911,Z7139,Z2911,Z2911⟩⟩,⟨⟨(R u68 Z168 68),(R Z4298 u90 90),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1198,(R (R (R Z5525 u48 48) u93 93) u112 112),Z1198,Z1198⟩,⟨Z2193,Z6642,Z2193,Z2193⟩,⟨Z3088,Z7262,Z3088,Z3088⟩⟩,⟨⟨(R u65 Z427 65),Z4640,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1444 u90 90),(R (R Z5843 u48 48) u112 112),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u15 Z2417 15),Z6830,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3382,Z7409,Z3382,Z3382⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),(R (R Z5111 u86 86) u93 93),(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,⟨Z1805,Z6106,Z1805,Z1805⟩,⟨(R u53 Z2732 53),Z6960,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3690,(R Z7551 u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4154 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z5400 u48 48) u90 90) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2028 103),Z6414,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u121 Z2936 121),Z7183,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4354,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5575 u93 93) u114 114) u126 126),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2230,Z6694,Z2230,Z2230⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7289 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z529,(R (R Z4670 u48 48) u112 112),Z529,Z529⟩,⟨(R u96 Z1584 96),(R Z5861 u114 114),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2613,Z6885,Z2613,Z2613⟩,⟨Z3470,Z7435,Z3470,Z3470⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z5179 u86 86) u114 114),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1853 68),Z6174,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2751 117),Z7005,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3739,Z7637,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4187 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,(R (R Z5417 u90 90) u126 126),Z1088,Z1088⟩,⟨(R u57 Z2095 57),Z6482,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2955 57),Z7204,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u103 Z317 103),(R Z4407 u93 93),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1370,(R Z5693 u114 114),Z1370,Z1370⟩,⟨(R u106 Z2272 106),Z6749,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3245,(R Z7331 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u4 Z564 4),(R Z4702 u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z5986,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2668,Z6913,Z2668,Z2668⟩,⟨Z3534,(R Z7467 u64 64),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z814 1),Z5217,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6236,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2810 53),Z7042,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3799,Z7676,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4239,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1166,(R Z5479 u126 126),Z1166,Z1166⟩,⟨(R u106 Z2174 106),Z6590,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z3029 121),Z7232,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4590,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1392,(R Z5804 u114 114),Z1392,Z1392⟩,⟨Z2342,Z6785,Z2342,Z2342⟩,⟨Z3321,(R Z7369 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z5073 u86 86) u90 90),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1715,Z6044,Z1715,Z1715⟩,⟨Z2701,Z6935,Z2701,Z2701⟩,⟨Z3593,(R Z7488 u64 64),Z3593,Z3593⟩⟩,⟨⟨Z917,(R (R Z5293 u48 48) u112 112),Z917,Z917⟩,⟨Z1961,(R Z6292 u64 64),Z1961,Z1961⟩,⟨Z2878,Z7080,Z2878,Z2878⟩,⟨Z3858,(R Z7731 u64 64),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3915,(R Z7822 u64 64),(R u1 Z11 1)⟩,⟨(R u4 Z973 4),(R (R (R (R Z5333 u48 48) u90 90) u93 93) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2012 103),Z6366,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u57 Z2920 57),Z7149,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4310 u90 90),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1208 u32 32),(R Z5556 u93 93),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2198,Z6654,Z2198,Z2198⟩,⟨Z3095,Z7266,Z3095,Z3095⟩⟩,⟨⟨Z436,(R (R (R Z4650 u48 48) u112 112) u114 114),Z436,Z436⟩,⟨(R Z1472 u30 30),(R (R (R Z5848 u48 48) u112 112) u126 126),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u103 Z2444 103),Z6853,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3412,Z7414,Z3412,Z3412⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R (R Z5132 u86 86) u114 114),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨(R u4 Z1822 4),Z6122,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2738 117),Z6976,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3696,(R Z7566 u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4166 u86 86) u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),(R (R Z5404 u90 90) u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z2052 u39 39) u48 48),Z6430,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u121 Z2940 121),Z7188,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z225,(R Z4364 u126 126),Z225,Z225⟩,⟨(R Z1310 u30 30),(R Z5585 u93 93),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2236,(R Z6708 u64 64),Z2236,Z2236⟩,⟨(R Z3179 u64 64),Z7295,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z543,(R Z4674 u114 114),Z543,Z543⟩,⟨(R (R Z1605 u79 79) u93 93),Z5867,(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨Z2639,Z6899,Z2639,Z2639⟩,⟨Z3489,Z7442,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z720 15),(R Z5186 u86 86),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u68 Z1860 68),Z6190,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2755 53),(R Z7015 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3756,Z7655,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4196,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1134,(R (R (R Z5424 u48 48) u93 93) u112 112),Z1134,Z1134⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6498,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3001 57),Z7212,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4418 u93 93),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1375,Z5698,Z1375,Z1375⟩,⟨(R Z2293 u112 112),Z6755,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3257,Z7337,Z3257,Z3257⟩⟩,⟨⟨(R u68 Z580 68),(R Z4714 u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 (R u94 Z1648 94) 96),Z6006,(R u96 (R u94 Z1648 94) 96),(R u96 (R u94 Z1648 94) 96)⟩,⟨Z2673,Z6917,Z2673,Z2673⟩,⟨Z3550,(R Z7473 u64 64),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z849 65),(R Z5234 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1926,Z6250,Z1926,Z1926⟩,⟨(R u117 Z2833 117),Z7051,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3823,(R Z7686 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4252,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1175,(R (R (R Z5488 u48 48) u112 112) u114 114),Z1175,Z1175⟩,⟨(R u106 Z2178 106),(R Z6600 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z3039 121),Z7239,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4598 u114 114),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1398,Z5811,Z1398,Z1398⟩,⟨Z2347,Z6791,Z2347,Z2347⟩,⟨Z3351,Z7385,Z3351,Z3351⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R (R Z5080 u86 86) u90 90),(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨(R Z1736 u42 42),Z6058,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2714 u114 114),Z6940,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3613,Z7503,Z3613,Z3613⟩⟩,⟨⟨Z941,(R Z5298 u114 114),Z941,Z941⟩,⟨Z1966,Z6306,Z1966,Z1966⟩,⟨Z2897,Z7092,Z2897,Z2897⟩,⟨Z3866,Z7779,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4122 u86 86),(R Z7839 u64 64),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),(R (R Z5339 u90 90) u93 93),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2018 103),Z6382,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u57 Z2928 57),(R Z7162 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z176 1),Z4334,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1226 96),(R (R (R (R Z5566 u48 48) u93 93) u112 112) u114 114),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2219,(R Z6670 u64 64),Z2219,Z2219⟩,⟨Z3099,Z7272,Z3099,Z3099⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R Z4655 u48 48) u112 112),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u15 Z1565 15),(R (R (R Z5852 u48 48) u112 112) u126 126),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6862 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3418,Z7423,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z708 15),(R (R (R Z5158 u48 48) u86 86) u112 112),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u4 Z1831 4),Z6142,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2742 117),Z6986,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3725,Z7582,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4171 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1018,(R Z5409 u90 90),Z1018,Z1018⟩,⟨(R Z2056 u48 48),(R Z6448 u64 64),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2944 121),Z7193,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4390 u93 93),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1346,(R Z5681 u114 114),Z1346,Z1346⟩,⟨Z2240,Z6716,Z2240,Z2240⟩,⟨Z3211,Z7301,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z548 4),(R Z4682 u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u94 Z1636 94) 96),Z5954,(R u96 (R u94 Z1636 94) 96),(R u96 (R u94 Z1636 94) 96)⟩,⟨Z2658,Z6903,Z2658,Z2658⟩,⟨Z3498,Z7455,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z5192 u86 86) u126 126),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1871,Z6214,Z1871,Z1871⟩,⟨(R u53 Z2759 53),Z7031,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3778,Z7661,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4220,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1151,(R Z5430 u93 93),Z1151,Z1151⟩,⟨(R u121 Z2125 121),Z6514,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3011 57),Z7216,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4488 u48 48) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1381,(R Z5790 u114 114),Z1381,Z1381⟩,⟨Z2316,(R Z6763 u64 64),Z2316,Z2316⟩,⟨Z3261,Z7344,Z3261,Z3261⟩⟩,⟨⟨(R u68 Z587 68),(R Z4724 u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1652 96),Z6022,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2679,Z6924,Z2679,Z2679⟩,⟨Z3574,Z7477,Z3574,Z3574⟩⟩,⟨⟨Z882,(R Z5256 u126 126),Z882,Z882⟩,⟨Z1935,Z6266,Z1935,Z1935⟩,⟨(R u117 Z2843 117),Z7062,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3829,Z7702,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4278 u90 90),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1179,(R (R (R Z5492 u48 48) u112 112) u126 126),Z1179,Z1179⟩,⟨(R u106 Z2184 106),Z6614,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3061,Z7245,Z3061,Z3061⟩⟩,⟨⟨Z384,(R Z4614 u126 126),Z384,Z384⟩,⟨(R Z1419 u32 32),(R (R (R Z5821 u48 48) u112 112) u126 126),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6800,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3357,(R Z7394 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z5084 u86 86) u90 90),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1761 u114 114),Z6082,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2718 u114 114),Z6944,(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3635,Z7513,Z3635,Z3635⟩⟩,⟨⟨Z950,Z5304,Z950,Z950⟩,⟨Z1971,Z6322,Z1971,Z1971⟩,⟨Z2903,Z7109,Z2903,Z2903⟩,⟨Z3875,(R Z7786 u64 64),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4134 u86 86) u93 93),(R Z7848 u64 64),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R Z5396 u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2024 103),(R Z6398 u64 64),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u121 Z2932 121),Z7176,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4344 u48 48) u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1239 57),(R (R (R (R Z5570 u48 48) u93 93) u112 112) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2223,Z6682,Z2223,Z2223⟩,⟨Z3103,Z7281,Z3103,Z3103⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R (R Z4660 u48 48) u112 112),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u15 Z1569 15),(R Z5856 u114 114),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2576,(R Z6880 u64 64),Z2576,Z2576⟩,⟨Z3425,Z7429,Z3425,Z3425⟩⟩,⟨⟨(R u15 Z712 15),(R (R (R Z5174 u48 48) u86 86) u112 112),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u4 Z1837 4),Z6162,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2747 117),Z7001,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3732,(R Z7604 u64 64),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4179 u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5413 u90 90) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2066 103),Z6466,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z2948 57),Z7198,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z277 u86 86),(R (R (R Z4396 u48 48) u93 93) u112 112),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1363,(R (R Z5688 u48 48) u112 112),Z1363,Z1363⟩,⟨(R Z2266 u42 42),(R Z6730 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3235 u64 64),(R Z7306 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4692 u114 114),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1640 96),Z5970,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2663,Z6909,Z2663,Z2663⟩,⟨Z3505,Z7459,Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z5207 u90 90),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u117 Z1905 117),Z6226,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2782 117),(R Z7036 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3787,(R Z7666 u64 64),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4230 u114 114),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1160,Z5473,Z1160,Z1160⟩,⟨(R u106 Z2164 106),(R Z6532 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3015 57),(R Z7226 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4502,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1388,(R (R Z5799 u48 48) u112 112),Z1388,Z1388⟩,⟨Z2321,Z6779,Z2321,Z2321⟩,⟨(R u96 Z3299 96),Z7364,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨Z595,(R (R (R Z5066 u48 48) u86 86) u112 112),Z595,Z595⟩,⟨(R u65 Z1692 65),Z6034,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2691,(R Z6931 u64 64),Z2691,Z2691⟩,⟨Z3585,Z7483,Z3585,Z3585⟩⟩,⟨⟨(R (R Z913 u86 86) u114 114),(R (R Z5285 u48 48) u112 112),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨Z1951,Z6282,Z1951,Z1951⟩,⟨(R u117 Z2847 117),Z7071,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3837,Z7709,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4288 u48 48) u90 90) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1185,(R Z5501 u126 126),Z1185,Z1185⟩,⟨(R u106 Z2188 106),(R Z6628 u64 64),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R Z3074 u64 64),Z7258,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4624 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1429,(R (R (R Z5839 u48 48) u112 112) u114 114),Z1429,Z1429⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6823,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3375,Z7399,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z5100 u86 86) u126 126),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1789,Z6094,Z1789,Z1789⟩,⟨(R u53 Z2726 53),Z6950,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3645,Z7533,Z3645,Z3645⟩⟩,⟨⟨Z958,Z5311,Z958,Z958⟩,⟨Z1975,Z6338,Z1975,Z1975⟩,⟨Z2907,(R Z7117 u64 64),Z2907,Z2907⟩,⟨Z3879,(R Z7796 u64 64),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3884,(R Z7816 u64 64),(R u1 Z8 1)⟩,⟨Z968,(R Z5326 u90 90),Z968,Z968⟩,⟨(R u103 Z2009 103),Z6350,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u57 Z2914 57),Z7142,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z169 68),(R Z4302 u90 90),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1203 u32 32),(R (R Z5526 u93 93) u114 114),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2194,Z6646,Z2194,Z2194⟩,⟨Z3090,Z7263,Z3090,Z3090⟩⟩,⟨⟨(R u65 Z428 65),(R Z4642 u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1469 u30 30),(R (R Z5844 u48 48) u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u15 Z2420 15),Z6833,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3384,(R Z7410 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R (R (R Z5113 u86 86) u93 93) u126 126),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨(R u103 Z1808 103),Z6110,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2735 53),(R Z6970 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3691,Z7555,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4158 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),(R (R (R (R Z5401 u48 48) u90 90) u112 112) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2029 103),Z6418,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u121 Z2937 121),Z7185,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4355,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5576 u93 93) u114 114),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2233,(R Z6698 u64 64),Z2233,Z2233⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7290,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z535,(R (R Z4671 u48 48) u112 112),Z535,Z535⟩,⟨(R u96 Z1586 96),(R (R Z5862 u114 114) u126 126),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2623,Z6886,Z2623,Z2623⟩,⟨Z3471,Z7438,Z3471,Z3471⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z5182 u86 86) u114 114),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u68 Z1854 68),Z6178,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2752 117),Z7006,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3741,Z7640,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4188 u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1098 u30 30),(R Z5419 u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2099 57),Z6486,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7206,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u103 Z323 103),(R Z4410 u93 93),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1372,(R Z5694 u114 114),Z1372,Z1372⟩,⟨Z2278,Z6750,Z2278,Z2278⟩,⟨Z3246,Z7332,Z3246,Z3246⟩⟩,⟨⟨(R u4 Z566 4),Z4705,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R u94 Z1645 94) 96),Z5994,(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨Z2669,Z6914,Z2669,Z2669⟩,⟨Z3540,Z7468,Z3540,Z3540⟩⟩,⟨⟨(R u65 Z840 65),(R Z5220 u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1914 117),Z6238,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2817 53),Z7044,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3801,(R Z7677 u64 64),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4242,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1167,(R (R Z5481 u48 48) u112 112),Z1167,Z1167⟩,⟨(R u106 Z2175 106),Z6592,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z3036 121),Z7235,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4592,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1393,(R (R Z5805 u114 114) u126 126),Z1393,Z1393⟩,⟨Z2344,Z6786,Z2344,Z2344⟩,⟨Z3331,Z7375,Z3331,Z3331⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R (R Z5074 u86 86) u90 90) u93 93),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1724,Z6046,Z1724,Z1724⟩,⟨Z2709,Z6937,Z2709,Z2709⟩,⟨Z3594,Z7499,Z3594,Z3594⟩⟩,⟨⟨Z935,(R (R Z5295 u48 48) u112 112),Z935,Z935⟩,⟨Z1962,Z6294,Z1962,Z1962⟩,⟨(R Z2880 u64 64),(R Z7081 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3859,(R Z7732 u64 64),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3950 u114 114),(R Z7826 u64 64),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R (R (R Z5334 u90 90) u93 93) u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2013 103),Z6370,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u57 Z2921 57),Z7150,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4311 u90 90),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1213 96),(R (R (R Z5559 u48 48) u93 93) u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2207,Z6658,Z2207,Z2207⟩,⟨Z3096,Z7269,Z3096,Z3096⟩⟩,⟨⟨Z440,(R (R (R Z4651 u48 48) u112 112) u114 114),Z440,Z440⟩,⟨Z1473,(R (R Z5849 u48 48) u112 112),Z1473,Z1473⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z6855 u64 64),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3413,Z7417,Z3413,Z3413⟩⟩,⟨⟨(R u78 Z700 78),(R Z5135 u86 86),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u4 Z1825 4),Z6126,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2739 117),Z6979,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3718,Z7567,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4167 u86 86) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),(R (R Z5405 u90 90) u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2053 u39 39),Z6434,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u121 Z2941 121),Z7189,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z249 u14 14),Z4366,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1311 u30 30),(R (R Z5586 u93 93) u126 126),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2237,(R Z6710 u64 64),Z2237,Z2237⟩,⟨(R (R Z3180 u30 30) u64 64),Z7296,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4676 u114 114),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z5868 u126 126),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2646,(R Z6900 u64 64),Z2646,Z2646⟩,⟨Z3491,(R Z7443 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z5188 u86 86) u126 126),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u68 Z1862 68),Z6202,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2756 53),(R Z7021 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3763,Z7657,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4198 u93 93),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1135,(R (R Z5425 u93 93) u114 114),Z1135,Z1135⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6502,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3002 57),Z7213,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4420 u93 93),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1377,Z5699,Z1377,Z1377⟩,⟨Z2295,Z6758,Z2295,Z2295⟩,⟨Z3258,Z7338,Z3258,Z3258⟩⟩,⟨⟨(R u68 Z581 68),Z4718,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1649 96),Z6010,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2675,Z6920,Z2675,Z2675⟩,⟨Z3563,Z7474,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z851 65),Z5250,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1929,Z6258,Z1929,Z1929⟩,⟨(R u117 Z2834 117),(R Z7052 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3826,(R Z7687 u64 64),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4254 u90 90),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1176,(R (R Z5489 u48 48) u112 112),Z1176,Z1176⟩,⟨(R u106 Z2180 106),Z6602,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z3040 121),Z7242,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4606,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1410,(R (R (R Z5817 u48 48) u112 112) u114 114),Z1410,Z1410⟩,⟨Z2348,(R Z6792 u64 64),Z2348,Z2348⟩,⟨Z3352,Z7386,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z682 78),(R (R (R (R Z5081 u48 48) u86 86) u90 90) u112 112),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1738 u42 42),Z6070,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2715 u114 114),Z6941,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3620,Z7509,Z3620,Z3620⟩⟩,⟨⟨Z942,(R Z5300 u114 114),Z942,Z942⟩,⟨Z1968,Z6314,Z1968,Z1968⟩,⟨Z2898,Z7093,Z2898,Z2898⟩,⟨Z3868,Z7782,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4126 u86 86) u90 90),(R Z7841 u64 64),(R u1 Z16 1)⟩,⟨(R u4 Z984 4),(R (R (R Z5356 u48 48) u90 90) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2021 103),Z6386,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u57 Z2929 57),(R Z7171 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z180 1),Z4338,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1228 96),(R (R (R Z5567 u48 48) u93 93) u112 112),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2220,(R Z6672 u64 64),Z2220,Z2220⟩,⟨Z3100,Z7275,Z3100,Z3100⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4656 u48 48) u112 112),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1566,(R Z5853 u114 114),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6868 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3420,Z7425,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z709 15),(R (R (R Z5165 u48 48) u86 86) u112 112),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u4 Z1833 4),Z6146,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2743 117),Z6989,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3726,Z7586,Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z35,(R Z4174 u86 86),Z35,Z35⟩,⟨Z1023,(R (R Z5410 u90 90) u126 126),Z1023,Z1023⟩,⟨(R u103 Z2059 103),Z6450,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u121 Z2945 121),Z7194,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z254 u14 14),(R (R (R Z4393 u48 48) u93 93) u112 112),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1347,Z5682,Z1347,Z1347⟩,⟨Z2241,Z6719,Z2241,Z2241⟩,⟨(R Z3232 u64 64),Z7302,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4683 u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1637 96),Z5958,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2659,Z6905,Z2659,Z2659⟩,⟨Z3500,Z7456,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z725 15),(R Z5193 u90 90),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u53 Z1879 53),Z6218,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2760 53),(R Z7033 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3780,Z7663,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4222,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1153,Z5446,Z1153,Z1153⟩,⟨(R u121 Z2126 121),Z6518,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3012 57),Z7220,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4491 u114 114),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1384,(R Z5794 u126 126),Z1384,Z1384⟩,⟨Z2318,Z6767,Z2318,Z2318⟩,⟨Z3263,Z7347,Z3263,Z3263⟩⟩,⟨⟨(R u68 Z589 68),(R Z4730 u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1657 96),(R Z6026 u64 64),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2681,Z6925,Z2681,Z2681⟩,⟨Z3575,(R Z7478 u64 64),Z3575,Z3575⟩⟩,⟨⟨Z885,Z5277,Z885,Z885⟩,⟨Z1937,Z6270,Z1937,Z1937⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7066,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,⟨Z3830,Z7703,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4282 u90 90),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1180,(R (R Z5493 u48 48) u112 112),Z1180,Z1180⟩,⟨(R u106 Z2185 106),Z6618,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3068,Z7246,Z3068,Z3068⟩⟩,⟨⟨Z387,(R (R Z4621 u48 48) u112 112),Z387,Z387⟩,⟨(R Z1420 u32 32),(R (R Z5822 u48 48) u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2379 106),Z6803,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3359,Z7395,Z3359,Z3359⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R (R (R Z5086 u86 86) u90 90) u126 126),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨Z1765,Z6086,Z1765,Z1765⟩,⟨(R u53 Z2721 53),(R Z6945 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3641,Z7516,Z3641,Z3641⟩⟩,⟨⟨Z952,(R Z5305 u126 126),Z952,Z952⟩,⟨Z1972,Z6326,Z1972,Z1972⟩,⟨Z2904,Z7110,Z2904,Z2904⟩,⟨Z3876,(R Z7790 u64 64),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4142 u86 86),(R Z7850 u64 64),(R u65 Z22 65)⟩,⟨(R u4 Z990 4),(R (R (R (R Z5397 u48 48) u90 90) u112 112) u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2025 103),(R Z6400 u64 64),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u121 Z2933 121),Z7179,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4346 u114 114),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5571 u48 48) u93 93) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,(R Z6686 u64 64),Z2224,Z2224⟩,⟨Z3104,(R Z7282 u64 64),Z3104,Z3104⟩⟩,⟨⟨Z493,(R (R (R Z4665 u48 48) u112 112) u126 126),Z493,Z493⟩,⟨(R u15 Z1570 15),(R (R Z5858 u114 114) u126 126),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2581,(R Z6882 u64 64),Z2581,Z2581⟩,⟨Z3430,Z7431,Z3430,Z3430⟩⟩,⟨⟨(R u15 Z713 15),(R (R (R Z5175 u48 48) u86 86) u112 112),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1838 4),(R Z6166 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2748 117),Z7002,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3733,(R Z7626 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4182 u86 86) u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5414 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2072,Z6470,Z2072,Z2072⟩,⟨(R u57 Z2950 57),Z7199,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z281,(R (R Z4398 u93 93) u114 114),Z281,Z281⟩,⟨Z1364,(R (R Z5689 u48 48) u112 112),Z1364,Z1364⟩,⟨(R (R Z2268 u42 42) u48 48),Z6733,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3237,Z7314,Z3237,Z3237⟩⟩,⟨⟨(R u4 Z560 4),Z4697,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1641 96),Z5974,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2665,Z6910,Z2665,Z2665⟩,⟨Z3527,(R Z7460 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5208 u93 93),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u117 Z1907 117),(R Z6230 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R (R Z2805 u86 86) u114 114) u126 126),Z7037,(R (R (R Z2805 u86 86) u114 114) u126 126),(R (R (R Z2805 u86 86) u114 114) u126 126)⟩,⟨Z3789,Z7671,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4234,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1161,(R (R Z5474 u48 48) u112 112),Z1161,Z1161⟩,⟨(R u106 Z2166 106),Z6570,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z3026 121),Z7227,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4504,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1389,(R (R (R Z5800 u48 48) u112 112) u126 126),Z1389,Z1389⟩,⟨Z2325,Z6781,Z2325,Z2325⟩,⟨(R u96 Z3308 96),Z7365,(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨Z599,(R Z5068 u86 86),Z599,Z599⟩,⟨(R u65 Z1700 65),Z6038,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2692,Z6932,Z2692,Z2692⟩,⟨Z3586,(R Z7485 u64 64),Z3586,Z3586⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z5286 u114 114),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1954,Z6284,Z1954,Z1954⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7073,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,⟨Z3840,Z7720,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4290 u90 90) u114 114),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1186,Z5505,Z1186,Z1186⟩,⟨Z2189,Z6630,Z2189,Z2189⟩,⟨(R Z3075 u64 64),Z7259,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4626 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1430,(R (R (R Z5840 u48 48) u112 112) u114 114),Z1430,Z1430⟩,⟨Z2401,Z6825,Z2401,Z2401⟩,⟨Z3376,Z7400,Z3376,Z3376⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R Z5101 u86 86),(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨(R Z1790 u39 39),(R Z6098 u64 64),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u53 Z2728 53),Z6956,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3647,Z7537,Z3647,Z3647⟩⟩,⟨⟨Z961,(R Z5312 u126 126),Z961,Z961⟩,⟨Z1976,Z6340,Z1976,Z1976⟩,⟨Z2908,Z7122,Z2908,Z2908⟩,⟨Z3880,Z7801,Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3886,(R Z7817 u64 64),(R u1 Z9 1)⟩,⟨Z969,(R (R Z5328 u90 90) u93 93),Z969,Z969⟩,⟨(R u103 Z2010 103),Z6354,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 Z2917 57),Z7143,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4303 u90 90),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1205,(R (R (R Z5552 u48 48) u93 93) u112 112),Z1205,Z1205⟩,⟨Z2195,(R Z6650 u64 64),Z2195,Z2195⟩,⟨Z3092,(R Z7264 u64 64),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z430 65),Z4646,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1470 u30 30),(R (R (R Z5845 u48 48) u112 112) u126 126),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u103 Z2438 103),(R Z6838 u64 64),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3385,Z7411,Z3385,Z3385⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z5114 u86 86) u93 93),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1815,Z6114,Z1815,Z1815⟩,⟨(R u53 Z2736 53),Z6971,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3692,(R Z7556 u64 64),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4162 u48 48) u86 86) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z5402 u48 48) u90 90) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2030,Z6422,Z2030,Z2030⟩,⟨(R u121 Z2938 121),Z7186,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4361 u126 126),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1302,(R (R Z5582 u93 93) u126 126),Z1302,Z1302⟩,⟨Z2234,Z6702,Z2234,Z2234⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7291 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4672 u48 48) u112 112),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u96 Z1588 96),Z5865,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2634,Z6889,Z2634,Z2634⟩,⟨Z3472,Z7439,Z3472,Z3472⟩⟩,⟨⟨(R u15 Z718 15),(R Z5183 u86 86),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u68 Z1857 68),Z6182,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2753,Z7007,Z2753,Z2753⟩,⟨Z3743,Z7641,Z3743,Z3743⟩⟩⟩,⟨⟨⟨Z88,(R Z4190 u90 90),Z88,Z88⟩,⟨(R Z1101 u30 30),(R Z5422 u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6490 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2999,Z7209,Z2999,Z2999⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4414 u93 93) u126 126),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1373,(R Z5695 u114 114),Z1373,Z1373⟩,⟨(R u106 Z2282 106),Z6752,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3247,Z7334,Z3247,Z3247⟩⟩,⟨⟨(R u68 Z574 68),Z4706,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5998,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2671,Z6915,Z2671,Z2671⟩,⟨Z3546,Z7469,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z843 65),Z5221,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1917 117),Z6242,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2819 53),Z7047,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3806,(R Z7681 u64 64),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4246 u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1169,(R Z5482 u114 114),Z1169,Z1169⟩,⟨(R u106 Z2176 106),Z6594,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z3037 121),Z7236,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4594 u48 48) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1394,Z5807,Z1394,Z1394⟩,⟨Z2345,Z6787,Z2345,Z2345⟩,⟨Z3337,Z7381,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z5076 u86 86) u90 90),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1734 u42 42),Z6050,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2710,Z6938,Z2710,Z2710⟩,⟨Z3595,(R Z7500 u64 64),Z3595,Z3595⟩⟩,⟨⟨Z938,(R (R (R Z5296 u48 48) u112 112) u126 126),Z938,Z938⟩,⟨Z1963,Z6298,Z1963,Z1963⟩,⟨(R Z2881 u64 64),Z7084,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3860,Z7770,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3954,(R Z7831 u64 64),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R (R Z5336 u90 90) u93 93),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2014 103),Z6374,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u57 Z2922 57),Z7156,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4314 u93 93),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1216 96),(R Z5563 u93 93),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2212,Z6662,Z2212,Z2212⟩,⟨Z3097,Z7270,Z3097,Z3097⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R (R Z4652 u48 48) u112 112) u114 114),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1553,(R (R (R Z5850 u48 48) u112 112) u126 126),Z1553,Z1553⟩,⟨Z2507,Z6857,Z2507,Z2507⟩,⟨Z3415,Z7421,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z5136 u86 86) u126 126),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1827 4),Z6134,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2740 117),(R Z6981 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3719,Z7576,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4169 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),(R (R Z5407 u90 90) u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z2054 u39 39) u48 48),Z6442,(R (R Z2054 u39 39) u48 48),(R (R Z2054 u39 39) u48 48)⟩,⟨(R u121 Z2942 121),Z7190,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z250 u14 14),Z4368,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1313 u30 30),(R (R Z5673 u48 48) u112 112),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2238,Z6714,Z2238,Z2238⟩,⟨(R (R Z3182 u30 30) u64 64),Z7298,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4678 u114 114),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5871 u126 126),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2647,Z6901,Z2647,Z2647⟩,⟨Z3493,Z7453,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z722 15),(R Z5189 u86 86),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u68 Z1863 68),Z6206,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2757 53),(R Z7026 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3775,Z7658,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4206,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1137,(R Z5427 u93 93),Z1137,Z1137⟩,⟨(R u121 Z2121 121),Z6506,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3003 57),(R Z7214 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4486 u48 48) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1378,Z5704,Z1378,Z1378⟩,⟨Z2299,Z6761,Z2299,Z2299⟩,⟨Z3259,Z7341,Z3259,Z3259⟩⟩,⟨⟨(R u68 Z583 68),Z4719,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1650 96),Z6014,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2677,Z6921,Z2677,Z2677⟩,⟨Z3566,Z7475,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5251 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,Z6260,Z1931,Z1931⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7053,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,⟨Z3827,Z7699,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4258 u90 90) u93 93),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1177,(R (R Z5490 u48 48) u112 112),Z1177,Z1177⟩,⟨(R u106 Z2182 106),Z6606,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z3041 121),Z7243,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4607,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1415 u32 32),(R (R Z5818 u48 48) u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2356,Z6797,Z2356,Z2356⟩,⟨Z3353,(R Z7387 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5082 u86 86) u90 90) u114 114),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u106 Z1743 106),Z6074,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2716 u114 114),Z6942,(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3632,Z7510,Z3632,Z3632⟩⟩,⟨⟨Z944,(R (R Z5301 u114 114) u126 126),Z944,Z944⟩,⟨Z1969,Z6316,Z1969,Z1969⟩,⟨Z2901,(R Z7106 u64 64),Z2901,Z2901⟩,⟨Z3873,Z7784,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4127 u86 86) u90 90),(R Z7842 u64 64),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R (R (R Z5383 u48 48) u90 90) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2022 103),Z6390,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u121 Z2930 121),(R Z7172 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4342 u48 48) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1231 u86 86),(R (R (R Z5568 u48 48) u93 93) u112 112),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2221,Z6674,Z2221,Z2221⟩,⟨Z3101,(R Z7277 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4658 u48 48) u112 112),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u15 Z1567 15),(R Z5854 u114 114),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6872,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3422,Z7426,Z3422,Z3422⟩⟩,⟨⟨(R u15 Z710 15),(R Z5167 u86 86),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1834 4),Z6150,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2744 117),Z6990,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3727,(R Z7587 u64 64),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4175 u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5411 u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2060 103),Z6458,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2946,Z7196,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z263 78),(R (R (R Z4394 u48 48) u93 93) u112 112),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1349,(R Z5685 u126 126),Z1349,Z1349⟩,⟨Z2242,Z6722,Z2242,Z2242⟩,⟨(R Z3233 u64 64),Z7304,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4686 u114 114) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1638 96),Z5962,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2660,Z6906,Z2660,Z2660⟩,⟨Z3501,Z7457,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5201 u48 48) u90 90) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6222,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2761 53),Z7034,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3783,Z7664,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4226 u48 48) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1155,(R (R Z5447 u48 48) u112 112),Z1155,Z1155⟩,⟨(R u121 Z2128 121),Z6526,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3013 57),Z7224,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4494,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1386,(R (R (R Z5796 u48 48) u112 112) u114 114),Z1386,Z1386⟩,⟨Z2319,Z6777,Z2319,Z2319⟩,⟨Z3295,Z7351,Z3295,Z3295⟩⟩,⟨⟨(R u68 Z590 68),(R Z4731 u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u1 Z1663 1),(R Z6028 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2683,Z6927,Z2683,Z2683⟩,⟨Z3577,Z7480,Z3577,Z3577⟩⟩,⟨⟨Z887,(R (R Z5278 u48 48) u112 112),Z887,Z887⟩,⟨Z1939,Z6274,Z1939,Z1939⟩,⟨(R u117 Z2845 117),(R Z7067 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3833,(R Z7704 u64 64),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4286 u48 48) u90 90) u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1181,(R Z5494 u114 114),Z1181,Z1181⟩,⟨(R u106 Z2186 106),Z6622,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3072,(R Z7247 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4622 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1426 96),(R Z5830 u126 126),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6818,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3372,(R Z7396 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z5087 u86 86) u90 90),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1787 u39 39),Z6090,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2724 53),Z6947,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3642,Z7520,Z3642,Z3642⟩⟩,⟨⟨Z954,Z5306,Z954,Z954⟩,⟨Z1973,Z6330,Z1973,Z1973⟩,⟨Z2905,Z7112,Z2905,Z2905⟩,⟨Z3877,Z7794,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4143 u86 86),(R Z7851 u64 64),(R u65 Z23 65)⟩,⟨(R u68 Z999 68),(R (R (R Z5398 u48 48) u90 90) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2026 103),Z6402,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u121 Z2934 121),Z7180,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z208 65),Z4350,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1248 57),(R (R Z5573 u93 93) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2225,(R Z6688 u64 64),Z2225,Z2225⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7286 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z512 15),(R (R (R Z4666 u48 48) u112 112) u126 126),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u15 Z1572 15),(R Z5859 u114 114),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2582,(R Z6883 u64 64),Z2582,Z2582⟩,⟨Z3462,Z7432,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z714 15),(R (R (R (R Z5176 u48 48) u86 86) u112 112) u126 126),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u68 Z1848 68),(R Z6168 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2749 117),Z7003,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3735,Z7634,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4185 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5415 u90 90) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2082 u112 112),Z6474,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2951 57),Z7200,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4402 u93 93),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1367,(R (R (R Z5691 u48 48) u112 112) u126 126),Z1367,Z1367⟩,⟨(R u106 Z2270 106),Z6734,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3243,Z7318,Z3243,Z3243⟩⟩,⟨⟨(R u4 Z561 4),Z4700,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1642 96),Z5978,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2666,Z6911,Z2666,Z2666⟩,⟨Z3530,Z7462,Z3530,Z3530⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z5210,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6232 u64 64),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2807 53),Z7038,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3794,(R Z7672 u64 64),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4236,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1163,(R Z5475 u114 114),Z1163,Z1163⟩,⟨(R u106 Z2171 106),Z6574,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z3027 121),Z7229,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4506 u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1390,(R (R Z5801 u48 48) u112 112),Z1390,Z1390⟩,⟨Z2334,Z6782,Z2334,Z2334⟩,⟨(R (R Z3311 u112 112) u126 126),Z7367,(R (R Z3311 u112 112) u126 126),(R (R Z3311 u112 112) u126 126)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z5071 u86 86) u126 126),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1706,Z6040,Z1706,Z1706⟩,⟨Z2697,Z6933,Z2697,Z2697⟩,⟨Z3589,Z7486,Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R Z5290 u126 126),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z1957,Z6286,Z1957,Z1957⟩,⟨Z2859,Z7076,Z2859,Z2859⟩,⟨Z3841,Z7721,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4291 u90 90) u114 114),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1192,Z5507,Z1192,Z1192⟩,⟨Z2190,Z6634,Z2190,Z2190⟩,⟨Z3084,Z7260,Z3084,Z3084⟩⟩,⟨⟨(R u65 Z418 65),Z4630,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1438 96),(R (R (R (R Z5841 u48 48) u112 112) u114 114) u126 126),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2413,Z6826,Z2413,Z2413⟩,⟨Z3378,Z7402,Z3378,Z3378⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z5103 u86 86) u93 93),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u103 Z1802 103),(R Z6100 u64 64),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2729 53),Z6957,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3649,(R Z7538 u64 64),Z3649,Z3649⟩⟩,⟨⟨Z964,(R Z5319 u90 90),Z964,Z964⟩,⟨(R u103 Z2004 103),Z6342,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2909,Z7126,Z2909,Z2909⟩,⟨Z3881,(R Z7802 u64 64),Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29880 ok29880)
