import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s27648 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119855693643820) (lf 90117) (lf 90117)) (node (lf 8486285992611741450374) (lf 125351036895276) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1062963875027697860) (lf 1022399588180606988) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2072821) (lf 1153003977911222292) (lf 2072821) (lf 2072821))) (node (node (lf 10403029131) (lf 139647037456438) (lf 10403029131) (lf 10403029131)) (node (lf 8781442908838841073806) (lf 927837188803641390) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51133398212635) (lf 1022424877887946778) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326211) (lf 1153030366593335322) (lf 3326211) (lf 3326211))) (node (node (lf 10403111059) (lf 1035953265466703877) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115739) (lf 927843783054671926) (lf 34638576115739) (lf 34638576115739)) (node (lf 61029942616103) (lf 1022431476971077688) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424565) (lf 6936804530807277813808) (lf 3424565) (lf 3424565))) (node (node (lf 87971266199692) (lf 138549069316150) (lf 87971266199692) (lf 87971266199692)) (node (lf 1441185969377509408) (lf 1135009369001230394) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 7449927727) (lf 6789122472035066576908) (lf 7449927727) (lf 7449927727)) (node (lf 3391851) (lf 140751447752784) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335431) (lf 918829990555516974) (lf 1335431) (lf 1335431)) (node (lf 11879653543) (lf 112158239719468) (lf 11879653543) (lf 11879653543)) (node (lf 114912858300559) (lf 1022401787338113038) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114783975) (lf 1153018271562596372) (lf 17114783975) (lf 17114783975))) (node (node (lf 918813498284261508) (lf 1135009369605242938) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959840803) (lf 1035923579860729902) (lf 3959840803) (lf 3959840803)) (node (lf 1826911) (lf 1022439171941974048) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 1153018272367902752) (lf 3260685) (lf 3260685))) (node (node (lf 47832447000599) (lf 138547391594616) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548349) (lf 1135020364117164086) (lf 1548349) (lf 1548349)) (node (lf 13282196222757233557544) (lf 999902478013808700) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3408193) (lf 7231970454783723536440) (lf 3408193) (lf 3408193))) (node (node (lf 105014032031887) (lf 113260301566030) (lf 105014032031887) (lf 105014032031887)) (node (lf 15369543875) (lf 9298140910026889052236) (lf 15369543875) (lf 15369543875)) (node (lf 17248936145) (lf 828739303424589836) (lf 17248936145) (lf 17248936145)) (lf 3375485))) (node (node (node (lf 1613957) (lf 927840488345157684) (lf 1613957) (lf 1613957)) (node (lf 12550758563) (lf 1035953265466703916) (lf 12550758563) (lf 12550758563)) (node (lf 1513254010252525584) (lf 1022401787740766228) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 68727329235005) (lf 6051252714582900473878) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7600842271574581174406) (lf 1135019265209892940) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 103916265447589) (lf 9297996781644673400884) (lf 103916265447589) (lf 103916265447589)) (node (lf 1144036915530023070) (lf 1022413883576811558) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3227927) (lf 1153030366995988512) (lf 3227927) (lf 3227927))) (node (node (lf 1269787) (lf 10603905068) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1135033558256894006) (lf 1564735) (lf 1564735)) (node (lf 614443) (lf 124807858061382) (lf 614443) (lf 614443)) (node (lf 3178833) (lf 8191246182614638837816) (lf 3178833) (lf 3178833))) (node (node (lf 1319057) (lf 125354929750116) (lf 1319057) (lf 1319057)) (node (lf 7047028807) (lf 1035941172046774350) (lf 7047028807) (lf 7047028807)) (node (lf 1153052362061512880) (lf 6789095451536813932558) (lf 1153052362061512880) (lf 1153052362061512880)) (lf 10604306476))) (node (node (node (lf 335897) (lf 112159246352438) (lf 335897) (lf 335897)) (node (lf 34637904994319) (lf 1026916379263418414) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728707) (lf 1022407285433204758) (lf 1728707) (lf 1728707)) (node (lf 115457101795695841518534718) (lf 8191246163922941165590) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14026940559) (lf 125353251864662) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730989123407855638) (lf 1144013269855027252) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876195) (lf 1022424879364341808) (lf 1876195) (lf 1876195)) (node (lf 3309861) (lf 1153025969217847332) (lf 3309861) (lf 3309861))) (node (node (lf 120407194820755) (lf 1135002774213197870) (lf 120407194820755) (lf 120407194820755)) (node (lf 139650796044462) (lf 927843785873408058) (lf 139650796044462) (lf 139650796044462)) (node (lf 1941613) (lf 140754334498910) (lf 1941613) (lf 1941613)) (node (lf 3342685) (lf 1153029269497610302) (lf 3342685) (lf 3342685))) (node (node (lf 1026913085091496068) (lf 1135002771930857516) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14698504331) (lf 1026940569861783642) (lf 14698504331) (lf 14698504331)) (node (lf 2023651) (lf 7305739393590442262542) (lf 2023651) (lf 2023651)) (lf 126454441500774)))) (node (node (node (node (lf 548871) (lf 126450682658821) (lf 548871) (lf 548871)) (node (lf 1384489) (lf 918836583665713196) (lf 1384489) (lf 1384489)) (node (lf 1062962225558880396) (lf 1022408384273760268) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007221) (lf 6789122476433113088020) (lf 2007221) (lf 2007221))) (node (node (lf 11476787339) (lf 927843786880041018) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 95665565384750) (lf 1450033) (lf 1450033)) (node (lf 104576584816600607743361050) (lf 1044959918455324698) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3514795) (lf 6789140497428692369440) (lf 3514795) (lf 3514795))) (node (node (lf 14161240211) (lf 1135032459349426276) (lf 14161240211) (lf 14161240211)) (node (lf 94905178115550791936065562) (lf 1144016568389681206) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 108203214782563297027211302) (lf 140749837197368) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408183) (lf 7010609521500759752752) (lf 3408183) (lf 3408183))) (node (node (lf 103364831641740) (lf 981886983952089146) (lf 103364831641740) (lf 103364831641740)) (node (lf 13356277955) (lf 8043708269816829296716) (lf 13356277955) (lf 13356277955)) (node (lf 1958119) (lf 8560009903114404757516) (lf 1958119) (lf 1958119)) (node (lf 3359091) (lf 140753058463836) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597579) (lf 1035923578652311557) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 1026933971449659436) (lf 12416524453) (lf 12416524453)) (node (lf 131405666967695) (lf 1022413881966198798) (lf 131405666967695) (lf 131405666967695)) (node (lf 1693419988264583224) (lf 8560117993903508357140) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 9961593089371192508422) (lf 1144016568994218042) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12550824099) (lf 918833285130797108) (lf 12550824099) (lf 12550824099)) (node (lf 69825364418639) (lf 1022413883442593828) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244303) (lf 7305739403486046912544) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546404981246148614) (lf 139646433427463) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33539064504365) (lf 138546787303478) (lf 33539064504365) (lf 33539064504365)) (node (lf 15638241449) (lf 140754334220348) (lf 15638241449) (lf 15638241449)) (node (lf 3178821) (lf 8191201146618365050936) (lf 3178821) (lf 3178821))) (node (node (lf 122606218043535) (lf 1135020366399242318) (lf 122606218043535) (lf 122606218043535)) (node (lf 47834058006599) (lf 1135019264605880396) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906709713) (lf 1153029266142167052) (lf 15906709713) (lf 15906709713)) (lf 3473789))) (node (node (node (lf 319495) (lf 1026919680013271092) (lf 319495) (lf 319495)) (node (lf 33538393350181) (lf 126451891093548) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027448525) (lf 1022413882368851988) (lf 14027448525) (lf 14027448525)) (node (lf 14020088513050138345532) (lf 7010483406417541988374) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2214731791) (lf 113258758062158) (lf 2214731791) (lf 2214731791)) (node (lf 9002857885867424759972) (lf 918833288083767348) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 17248805073) (lf 1022421580158320678) (lf 17248805073) (lf 17248805073)) (node (lf 3162395) (lf 1153043561135718432) (lf 3162395) (lf 3162395))) (node (node (lf 1270064576834265106) (lf 10604183596) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 4228309039) (lf 1144052852273938486) (lf 4228309039) (lf 4228309039)) (node (lf 2056429) (lf 140752723689542) (lf 2056429) (lf 2056429)) (node (lf 3293521) (lf 1153035866164822072) (lf 3293521) (lf 3293521))) (node (node (lf 12013838499) (lf 1135033560538775654) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 1144027563506466894) (lf 1663051) (lf 1663051)) (node (lf 958547) (lf 6789122473134578204686) (lf 958547) (lf 958547)) (lf 10604306486))) (node (node (node (lf 1187975) (lf 9060401206) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122169870) (lf 837765193974366254) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728709) (lf 1022420479572934678) (lf 1728709) (lf 1728709)) (node (lf 9445881521099734106334) (lf 140747555438614) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11879587985) (lf 138547391594582) (lf 11879587985) (lf 11879587985)) (node (lf 3825655833) (lf 9298140896832749518900) (lf 3825655833) (lf 3825655833)) (node (lf 1876069) (lf 1044959919931719728) (lf 1876069) (lf 1876069)) (node (lf 3260711) (lf 1153018272770555942) (lf 3260711) (lf 3260711))) (node (node (lf 8043618172539877081226) (lf 918833290633904180) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228358193) (lf 1135009369000951866) (lf 4228358193) (lf 4228358193)) (node (lf 8389501005) (lf 5903597691702104670220) (lf 8389501005) (lf 8389501005)) (node (lf 3375461) (lf 999903577189875774) (lf 3375461) (lf 3375461))) (node (node (lf 1368103) (lf 918833285130780716) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 1135026961187274842) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859795) (lf 1153024868229808142) (lf 1859795) (lf 1859795)) (lf 138549069406332)))) (node (node (node (node (lf 286739) (lf 138547391594540) (lf 286739) (lf 286739)) (node (lf 7046766631) (lf 1026922976333217836) (lf 7046766631) (lf 7046766631)) (node (lf 52232238784583) (lf 1022421578413490188) (lf 52232238784583) (lf 52232238784583)) (node (lf 8121147479) (lf 6125057704176870785044) (lf 8121147479) (lf 8121147479))) (node (node (lf 7453250302387237781643) (lf 981886982408585274) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11215841098488869093392) (lf 8486484154289517969454) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1126021967331868826) (lf 1022418281220735008) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211529) (lf 6789149504627947126816) (lf 3211529) (lf 3211529))) (node (node (lf 1243006692703223812) (lf 126451891093509) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105016045559963) (lf 112158239719478) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076870068535266394278) (lf 882808887701962812) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359035) (lf 882802290162434096) (lf 3359035) (lf 3359035))) (node (node (lf 88521357582479) (lf 1144016570537721914) (lf 88521357582479) (lf 88521357582479)) (node (lf 8338874188302428700867) (lf 9298086866831360507980) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114718439) (lf 6789194529629104635916) (lf 17114718439) (lf 17114718439)) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 1135002772535476270) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 125351037157420) (lf 15637881001) (lf 15637881001)) (node (lf 8191291231262545068174) (lf 1022424877082640398) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1040507) (lf 7305766418486741418004) (lf 1040507) (lf 1040507))) (node (node (lf 96216999387275) (lf 981896877879017548) (lf 96216999387275) (lf 96216999387275)) (node (lf 33538930286613) (lf 98964100005940) (lf 33538930286613) (lf 33538930286613)) (node (lf 14967070879) (lf 1022421580024102948) (lf 14967070879) (lf 14967070879)) (node (lf 3178773) (lf 1153022670414479392) (lf 3178773) (lf 3178773))) (node (node (lf 10604437638) (lf 1144052852273938439) (lf 10604437638) (lf 10604437638)) (node (lf 8389107765) (lf 119854821228598) (lf 8389107765) (lf 8389107765)) (node (lf 1007725) (lf 140752723623998) (lf 1007725) (lf 1007725)) (node (lf 3342661) (lf 855785090444673080) (lf 3342661) (lf 3342661))) (node (node (lf 8191075032088930599054) (lf 138549069316182) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 98531217821732469624815622) (lf 113257751429198) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17248886993) (lf 6051198666989325418510) (lf 17248886993) (lf 17248886993)) (lf 3408255))) (node (node (node (lf 1368199) (lf 98964972961844) (lf 1368199) (lf 1368199)) (node (lf 90671650296583557193433100) (lf 1144052852273938476) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027432081) (lf 1022424877485293588) (lf 14027432081) (lf 14027432081)) (node (lf 1153060609606975676) (lf 1153018271696814102) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3288473613) (lf 1035941173053407310) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424645268) (lf 8043708256622689763380) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1712289) (lf 1022439172344627238) (lf 1712289) (lf 1712289)) (node (lf 3178785) (lf 6936768495413189017636) (lf 3178785) (lf 3178785))) (node (node (lf 12550660251) (lf 95668115259438) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705591) (lf 8412634134196832010298) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056431) (lf 1044959922079203408) (lf 2056431) (lf 2056431)) (node (lf 3424599) (lf 1153025970828460092) (lf 3424599) (lf 3424599))) (node (node (lf 29140078338083) (lf 1144052854421438588) (lf 29140078338083) (lf 29140078338083)) (node (lf 13893214411) (lf 125352379449430) (lf 13893214411) (lf 13893214411)) (node (lf 974899) (lf 8191075022739054264334) (lf 974899) (lf 974899)) (lf 113260301967438))) (node (node (node (lf 1384593) (lf 126450682740741) (lf 1384593) (lf 1384593)) (node (lf 97318524477583) (lf 837765196256067630) (lf 97318524477583) (lf 97318524477583)) (node (lf 134154513055892) (lf 124804636835862) (lf 134154513055892) (lf 134154513055892)) (node (lf 9408965512754617893054) (lf 7010591495007622332442) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1204243) (lf 1035947767908483077) (lf 1204243) (lf 1204243)) (node (lf 8120639513) (lf 9371972909123995729972) (lf 8120639513) (lf 8120639513)) (node (lf 107598678076773038304280612) (lf 140754334122032) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522861) (lf 7010609516003201613862) (lf 3522861) (lf 3522861))) (node (node (lf 10403094669) (lf 102265185058870) (lf 10403094669) (lf 10403094669)) (node (lf 4228259873) (lf 9298140900131284402234) (lf 4228259873) (lf 4228259873)) (node (lf 2072813) (lf 5903624713299868942348) (lf 2072813) (lf 2072813)) (node (lf 3359079) (lf 1153030369411907652) (lf 3359079) (lf 3359079))) (node (node (lf 88859811084653856798556166) (lf 98964099989548) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59929625501773) (lf 1144039658134372452) (lf 59929625501773) (lf 59929625501773)) (node (lf 2007157) (lf 8191291195521168441358) (lf 2007157) (lf 2007157)) (lf 98964972404780)))) (node (node (node (node (lf 1335429) (lf 95666437537838) (lf 1335429) (lf 1335429)) (node (lf 3825606697) (lf 1144016568389681196) (lf 3825606697) (lf 3825606697)) (node (lf 100949364644900102929465414) (lf 1022439170599796748) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523800631) (lf 7305658332095684329492) (lf 8523800631) (lf 8523800631))) (node (node (lf 9887797121270329483268) (lf 1035930177937129530) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1466419) (lf 8486529190285791756334) (lf 1466419) (lf 1466419)) (node (lf 68725718605901) (lf 1022424878290599968) (lf 68725718605901) (lf 68725718605901)) (node (lf 3326217) (lf 6936768493214165762080) (lf 3326217) (lf 3326217))) (node (node (lf 12147925139) (lf 1135033558995271782) (lf 12147925139) (lf 12147925139)) (node (lf 9224227824150620029082) (lf 981897974504865846) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66527500755045) (lf 936852083230507068) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506491) (lf 140749300269104) (lf 3506491) (lf 3506491))) (node (node (lf 122608365609119) (lf 1035940075085283404) (lf 122608365609119) (lf 122608365609119)) (node (lf 11953940559313576148996) (lf 1135019264605601868) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 17114718383) (lf 7010591487311040937996) (lf 17114718383) (lf 17114718383)) (lf 3449251))) (node (node (node (lf 565253) (lf 98964972421172) (lf 565253) (lf 565253)) (node (lf 3959808043) (lf 1026940568519524396) (lf 3959808043) (lf 3959808043)) (node (lf 1712209) (lf 1044959917650018318) (lf 1712209) (lf 1712209)) (node (lf 2089211) (lf 8191291198819703324692) (lf 2089211) (lf 2089211))) (node (node (lf 113811198828687) (lf 1035940071326973957) (lf 113811198828687) (lf 113811198828687)) (node (lf 93091568025198314593337364) (lf 7600896326860307644468) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 140202699612367) (lf 124805576359972) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293461) (lf 7674701306558673305632) (lf 3293461) (lf 3293461))) (node (node (lf 3825410071) (lf 10603642924) (lf 3825410071) (lf 3825410071)) (node (lf 139100906021045) (lf 125352379449398) (lf 139100906021045) (lf 139100906021045)) (node (lf 909387) (lf 1022439174357893188) (lf 909387) (lf 909387)) (node (lf 3342663) (lf 7674728341350577111096) (lf 3342663) (lf 3342663))) (node (node (lf 8191210140077751713934) (lf 119857371611226) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 126457663250566) (lf 981897976518230094) (lf 126457663250566) (lf 126457663250566)) (node (lf 1153052362330144976) (lf 1153002877996924942) (lf 1153052362330144976) (lf 1153052362330144976)) (lf 3539327))) (node (node (node (lf 204805) (lf 1144013270459334708) (lf 204805) (lf 204805)) (node (lf 90673421238059478307602444) (lf 9371756733043346669614) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107619411) (lf 1022439171136667668) (lf 6107619411) (lf 6107619411)) (node (lf 14093884496544902529118) (lf 7010609507207108591638) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5436219409) (lf 1135020364855738446) (lf 5436219409) (lf 5436219409)) (node (lf 34638307680279) (lf 9298086853637220974644) (lf 34638307680279) (lf 34638307680279)) (node (lf 827491) (lf 1022418282294476848) (lf 827491) (lf 827491)) (node (lf 3326241) (lf 7231952429390097743908) (lf 3326241) (lf 3326241))) (node (node (lf 12550627467) (lf 95668115521582) (lf 12550627467) (lf 12550627467)) (node (lf 140200551866543) (lf 9371864826031473524794) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859755) (lf 17181728860) (lf 1859755) (lf 1859755)) (node (lf 3473755) (lf 999902477678247996) (lf 3473755) (lf 3473755))) (node (node (lf 88255274414891845003001860) (lf 95663283355692) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893198019) (lf 138546787582038) (lf 13893198019) (lf 13893198019)) (node (lf 2023669) (lf 1153012773601722382) (lf 2023669) (lf 2023669)) (lf 119857371717722))) (node (node (node (lf 1812045835) (lf 138547525812278) (lf 1812045835) (lf 1812045835)) (node (lf 105015105904783) (lf 9298077843139431333934) (lf 105015105904783) (lf 105015105904783)) (node (lf 12618104422856248672278) (lf 1022408385213284378) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105597) (lf 1153022670011826202) (lf 2105597) (lf 2105597))) (node (node (lf 1812127763) (lf 1135026961791287386) (lf 1812127763) (lf 1812127763)) (node (lf 1515688) (lf 1135006070466347060) (lf 1515688) (lf 1515688)) (node (lf 9003074085041039229092) (lf 855785090914435128) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244337) (lf 1153030367398641702) (lf 3244337) (lf 3244337))) (node (node (lf 12684894357) (lf 119857371365430) (lf 12684894357) (lf 12684894357)) (node (lf 3825606689) (lf 9371972912422530613306) (lf 3825606689) (lf 3825606689)) (node (lf 16980484301) (lf 8191020978444014092300) (lf 16980484301) (lf 16980484301)) (node (lf 3539303) (lf 1153035867104346182) (lf 3539303) (lf 3539303))) (node (node (lf 127004935774371) (lf 112155286749228) (lf 127004935774371) (lf 127004935774371)) (node (lf 100344827939107644646129676) (lf 9372081023002843512934) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389566565) (lf 1153049057485979662) (lf 8389566565) (lf 8389566565)) (lf 112159246352428))))) (node (node (node (node (node (lf 155653) (lf 119855827861548) (lf 155653) (lf 155653)) (node (lf 1035920284480454790) (lf 8053506092) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 936861435992506508) (lf 1022401787203895308) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16980549813) (lf 6789095454835348815892) (lf 16980549813) (lf 16980549813))) (node (node (lf 11476770955) (lf 918836587491065914) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715651726) (lf 9298086850338686091310) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 104576584825608357357961290) (lf 1022425977399590938) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3416479) (lf 1153035864151556122) (lf 3416479) (lf 3416479))) (node (node (lf 12013723795) (lf 1035953267547095140) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665770) (lf 981886979388424246) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 57731273252903) (lf 124806918537272) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473717) (lf 7010591507102250238000) (lf 3473717) (lf 3473717))) (node (node (lf 103364831690900) (lf 139648580960310) (lf 103364831690900) (lf 103364831690900)) (node (lf 1441184869865881632) (lf 1144016568390189114) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 8523735119) (lf 7010483400919983849484) (lf 8523735119) (lf 8523735119)) (node (lf 3457387) (lf 1153043564356943952) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597575) (lf 927837189676056622) (lf 1597575) (lf 1597575)) (node (lf 12416524455) (lf 1135019264605519916) (lf 12416524455) (lf 12416524455)) (node (lf 122609573945543) (lf 1022405085873045518) (lf 122609573945543) (lf 122609573945543)) (node (lf 17047675110) (lf 7010591491709087449108) (lf 17047675110) (lf 17047675110))) (node (node (lf 1171471) (lf 1135009369000722439) (lf 1171471) (lf 1171471)) (node (lf 12550840499) (lf 1135002771931463726) (lf 12550840499) (lf 12550840499)) (node (lf 52232909938767) (lf 1044959918857977888) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326221) (lf 6936804522011184791584) (lf 3326221) (lf 3326221))) (node (node (lf 47832446984211) (lf 138547525812344) (lf 47832446984211) (lf 47832446984211)) (node (lf 4094124085) (lf 1144027563506122806) (lf 4094124085) (lf 4094124085)) (node (lf 15638257893) (lf 1044938474623098940) (lf 15638257893) (lf 15638257893)) (node (lf 3440961) (lf 7305757431078695960632) (lf 3440961) (lf 3440961))) (node (node (lf 122606218076303) (lf 981897979068366926) (lf 122606218076303) (lf 122606218076303)) (node (lf 15369609413) (lf 8486529206778466173004) (lf 15369609413) (lf 15369609413)) (node (lf 17248936113) (lf 1153022669072302092) (lf 17248936113) (lf 17248936113)) (lf 3391869))) (node (node (node (lf 1105927) (lf 98964972683316) (lf 1105927) (lf 1105927)) (node (lf 12550758539) (lf 125352379449388) (lf 12550758539) (lf 12550758539)) (node (lf 1513254010252492816) (lf 1022405086275698708) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 14020088513050675347548) (lf 6125039690877872898070) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7600842271574514024582) (lf 1135019265344110668) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 101716973625493) (lf 9371783757939645825076) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827025) (lf 1022418281623388198) (lf 1827025) (lf 1827025)) (node (lf 3277079) (lf 8191291205416773091360) (lf 3277079) (lf 3277079))) (node (node (lf 50031738707979) (lf 119857371365420) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228341815) (lf 1144040757645852726) (lf 4228341815) (lf 4228341815)) (node (lf 109412288176133264657432618) (lf 1022439174492110918) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3211601) (lf 1153030368606601272) (lf 3211601) (lf 3211601))) (node (node (lf 2617548835) (lf 1135032461027147876) (lf 2617548835) (lf 2617548835)) (node (lf 5436416069) (lf 9298194954321929224270) (lf 5436416069) (lf 5436416069)) (node (lf 1153051262549885104) (lf 1153006176531857422) (lf 1153051262549885104) (lf 1153051262549885104)) (lf 95668115922990))) (node (node (node (lf 598041) (lf 113258623778870) (lf 598041) (lf 598041)) (node (lf 25841409253391) (lf 95665565122606) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728659) (lf 1022408384944848918) (lf 1728659) (lf 1728659)) (node (lf 140204310388959) (lf 1153030366324899862) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10805715085) (lf 125353386082390) (lf 10805715085) (lf 10805715085)) (node (lf 1515577) (lf 8412697181293080428596) (lf 1515577) (lf 1515577)) (node (lf 1892579) (lf 1022425978875985968) (lf 1892579) (lf 1892579)) (node (lf 3162407) (lf 1153030367264423972) (lf 3162407) (lf 3162407))) (node (node (lf 102815008776331) (lf 1144009973467955246) (lf 102815008776331) (lf 102815008776331)) (node (lf 139650796044446) (lf 9298086856935755857978) (lf 139650796044446) (lf 139650796044446)) (node (lf 8389501029) (lf 140753059471464) (lf 8389501029) (lf 8389501029)) (node (lf 3162463) (lf 891817185998585918) (lf 3162463) (lf 3162463))) (node (node (lf 8412526037914533249156) (lf 1144009971319816236) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8043708269824413548682) (lf 9371972930014716657754) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023635) (lf 7674674275065304383502) (lf 2023635) (lf 2023635)) (lf 10604290168)))) (node (node (node (node (lf 155659) (lf 126452763508780) (lf 155659) (lf 155659)) (node (lf 2751782949) (lf 927843783054671916) (lf 2751782949) (lf 2751782949)) (node (lf 1062963875027648652) (lf 1022413881831981068) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023543) (lf 7305631310497920057364) (lf 2023543) (lf 2023543))) (node (node (lf 13624270987) (lf 102263507566650) (lf 13624270987) (lf 13624270987)) (node (lf 3288719405) (lf 1135002771931185198) (lf 3288719405) (lf 3288719405)) (node (lf 104576584825607806998102042) (lf 1022407286104293408) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3547567) (lf 7305649331493499338784) (lf 3547567) (lf 3547567))) (node (node (lf 7748434236364146507923) (lf 1135032459483644004) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124557991190806554) (lf 112155958018102) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 128108608413863) (lf 140752723574840) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424567) (lf 1153024870511509552) (lf 3424567) (lf 3424567))) (node (node (lf 88521357615255) (lf 1035930179480633402) (lf 88521357615255) (lf 88521357615255)) (node (lf 13624713411) (lf 8412643151291691417676) (lf 13624713411) (lf 13624713411)) (node (lf 2089199) (lf 1153009474932572172) (lf 2089199) (lf 2089199)) (lf 3391859))) (node (node (node (lf 1335443) (lf 1035923580733145134) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 113257751363628) (lf 15637749925) (lf 15637749925)) (node (lf 122609439695047) (lf 1022418280012775438) (lf 122609439695047) (lf 122609439695047)) (node (lf 1693419988264484920) (lf 1153022669609173012) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 81605370723237347941498886) (lf 927853682350473292) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550824083) (lf 927840484519755828) (lf 12550824083) (lf 12550824083)) (node (lf 1576329145188302926) (lf 1022418281489170468) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3260687) (lf 7674674284960909033504) (lf 3260687) (lf 3260687))) (node (node (lf 10256777044238889312262) (lf 139647037456504) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 68723570860085) (lf 139646433148982) (lf 68723570860085) (lf 68723570860085)) (node (lf 128108541542568) (lf 124807321190462) (lf 128108541542568) (lf 128108541542568)) (node (lf 3195205) (lf 8560136028093227171896) (lf 3195205) (lf 3195205))) (node (node (lf 122608365592727) (lf 1144027565653999694) (lf 122608365592727) (lf 122608365592727)) (node (lf 56630687948871) (lf 1144026463994839116) (lf 56630687948871) (lf 56630687948871)) (node (lf 17248919761) (lf 1153035863212032012) (lf 17248919761) (lf 17248919761)) (lf 3539325))) (node (node (node (lf 581639) (lf 1026919677798285319) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 1144040757645852716) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712335) (lf 1022418280415428628) (lf 1712335) (lf 1712335)) (node (lf 114852565098911132447113276) (lf 1153009475603660822) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3288473615) (lf 981897977390645326) (lf 3288473615) (lf 3288473615)) (node (lf 9002857885867424759956) (lf 9298077846437966217268) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14966988961) (lf 1022425978204897318) (lf 14966988961) (lf 14966988961)) (node (lf 3195163) (lf 1153049058693939232) (lf 3195163) (lf 3195163))) (node (node (lf 1270064576834265098) (lf 138549069316140) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 8523341879) (lf 7600977394952135344186) (lf 8523341879) (lf 8523341879)) (node (lf 1941707) (lf 140754334302278) (lf 1941707) (lf 1941707)) (node (lf 3342673) (lf 140749837140024) (lf 3342673) (lf 3342673))) (node (node (lf 12013854883) (lf 1144040759793533030) (lf 12013854883) (lf 12013854883)) (node (lf 5302231115) (lf 9372081009808703979598) (lf 5302231115) (lf 5302231115)) (node (lf 958515) (lf 7010483402019495477262) (lf 958515) (lf 958515)) (lf 102265185673274))) (node (node (node (lf 1384583) (lf 119855693643830) (lf 1384583) (lf 1384583)) (node (lf 105015240155307) (lf 8043618181331607306286) (lf 105015240155307) (lf 105015240155307)) (node (lf 2007237) (lf 1022424877619511318) (lf 2007237) (lf 2007237)) (node (lf 9445881521099734106302) (lf 6789122479731647971354) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14027071633) (lf 138547525812310) (lf 14027071633) (lf 14027071633)) (node (lf 8120639543) (lf 9371927873127721943092) (lf 8120639543) (lf 8120639543)) (node (lf 57731139018789) (lf 140749300326448) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309863) (lf 6936804525309719674918) (lf 3309863) (lf 3309863))) (node (node (lf 10805797013) (lf 98966650683444) (lf 10805797013) (lf 10805797013)) (node (lf 4228358177) (lf 8412697184591615311930) (lf 4228358177) (lf 4228358177)) (node (lf 8389500973) (lf 6493893502061884063756) (lf 8389500973) (lf 8389500973)) (node (lf 3391845) (lf 140750239793214) (lf 3391845) (lf 3391845))) (node (node (lf 30239724216359) (lf 927840484519739436) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132458688525) (lf 1144034160576233562) (lf 51132458688525) (lf 51132458688525)) (node (lf 1859763) (lf 1153025967741452302) (lf 1859763) (lf 1859763)) (lf 139648581017726)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646903238700) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 1035930175722176556) (lf 3288670245) (lf 3288670245)) (node (lf 44535523106831) (lf 1022424876948422668) (lf 44535523106831) (lf 44535523106831)) (node (lf 8121147447) (lf 6493992585651732906004) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155085) (lf 1026922978548154426) (lf 1155085) (lf 1155085)) (node (lf 11879702697) (lf 981880384332185646) (lf 11879702697) (lf 11879702697)) (node (lf 1126021967331803290) (lf 846764697520144416) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3227913) (lf 7010510433512864399392) (lf 3227913) (lf 3227913))) (node (node (lf 10182836929063844724740) (lf 126452763656294) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916399648939) (lf 1135019264605519926) (lf 103916399648939) (lf 103916399648939)) (node (lf 8781695141208057757862) (lf 1022424880169648188) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391803) (lf 1153029268558086192) (lf 3391803) (lf 3391803))) (node (node (lf 105014166282391) (lf 927853684028194892) (lf 105014166282391) (lf 105014166282391)) (node (lf 1613893) (lf 1026932871938097228) (lf 1613893) (lf 1613893)) (node (lf 16040911055) (lf 7010555458514021908492) (lf 16040911055) (lf 16040911055)) (lf 3375481))) (node (node (node (lf 106501) (lf 1135002772669693998) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 8053768236) (lf 1400875) (lf 1400875)) (node (lf 8781587041621250719886) (lf 1022425976594284558) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1007707) (lf 7674701299961603538964) (lf 1007707) (lf 1007707))) (node (node (lf 113810124972175) (lf 981896878013235276) (lf 113810124972175) (lf 113810124972175)) (node (lf 31339638464533) (lf 1135006070465806388) (lf 31339638464533) (lf 31339638464533)) (node (lf 17114587343) (lf 1022424878559035428) (lf 17114587343) (lf 17114587343)) (node (lf 3195157) (lf 7010609512704666730528) (lf 3195157) (lf 3195157))) (node (node (lf 86871553228934) (lf 1144052852877934716) (lf 86871553228934) (lf 86871553228934)) (node (lf 8389107757) (lf 1135026961187029046) (lf 8389107757) (lf 8389107757)) (node (lf 893003) (lf 1022425980218163268) (lf 893003) (lf 893003)) (node (lf 3162439) (lf 8191210153817619808312) (lf 3162439) (lf 3162439))) (node (node (lf 8191210140627843104918) (lf 139648580960342) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 113263053914246) (lf 1135020364117229646) (lf 113263053914246) (lf 113263053914246)) (node (lf 17248886961) (lf 6789068429939049660430) (lf 17248886961) (lf 17248886961)) (lf 3441023))) (node (node (node (lf 1630343) (lf 98965107179572) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651620) (lf 810743594062610478) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027432081) (lf 1022425976996937748) (lf 14027432081) (lf 14027432081)) (node (lf 1153060609606910140) (lf 6936804516513626652694) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 5435957261) (lf 113258624122958) (lf 5435957261) (lf 5435957261)) (node (lf 34638441930791) (lf 8412643138097551884340) (lf 34638441930791) (lf 34638441930791)) (node (lf 2105505) (lf 1044959919260631078) (lf 2105505) (lf 2105505)) (node (lf 3211553) (lf 7010555471708161441828) (lf 3211553) (lf 3211553))) (node (node (lf 14698143899) (lf 837765198806204462) (lf 14698143899) (lf 14698143899)) (node (lf 69823216705583) (lf 8486421110491804434490) (lf 69823216705583) (lf 69823216705583)) (node (lf 1958091) (lf 140752723771472) (lf 1958091) (lf 1958091)) (node (lf 3473751) (lf 1153029269363392572) (lf 3473751) (lf 3473751))) (node (node (lf 55528894341157) (lf 810743593928343596) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980291) (lf 1144039658134208598) (lf 13758980291) (lf 13758980291)) (node (lf 811059) (lf 8560009904213916385294) (lf 811059) (lf 811059)) (lf 10604290134))) (node (node (node (lf 92368641507460) (lf 126452897726518) (lf 92368641507460) (lf 92368641507460)) (node (lf 105015240155279) (lf 9297996778346138517550) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232641470487) (lf 1044959918186889238) (lf 52232641470487) (lf 52232641470487)) (node (lf 17249067261) (lf 7674674281662374150170) (lf 17249067261) (lf 17249067261))) (node (node (lf 1543675923) (lf 1035947770123173978) (lf 1543675923) (lf 1543675923)) (node (lf 12416614568) (lf 1035926878395613236) (lf 12416614568) (lf 12416614568)) (node (lf 107598678076771388835266596) (lf 846777891659677752) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408175) (lf 1153024869840420902) (lf 3408175) (lf 3408175))) (node (node (lf 12684845205) (lf 112160789856310) (lf 12684845205) (lf 12684845205)) (node (lf 4094107697) (lf 9371927876426256826426) (lf 4094107697) (lf 4094107697)) (node (lf 1941709) (lf 6051198665889813790732) (lf 1941709) (lf 1941709)) (node (lf 3408231) (lf 1153035866970128452) (lf 3408231) (lf 3408231))) (node (node (lf 88859811120682653817520134) (lf 1135006070465789996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132727140365) (lf 9372081021903331885156) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389599349) (lf 1153035863346249742) (lf 8389599349) (lf 8389599349)) (lf 8925921324)))) (node (node (node (node (lf 1597573) (lf 837765197128482862) (lf 1597573) (lf 1597573)) (node (lf 7046832169) (lf 927853678659469356) (lf 7046832169) (lf 7046832169)) (node (lf 100949364644900102929465358) (lf 1044959917515800588) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986798679) (lf 8560036929110215540756) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731940491) (lf 102263507845178) (lf 9731940491) (lf 9731940491)) (node (lf 3691421747) (lf 1026916380605972526) (lf 3691421747) (lf 3691421747)) (node (lf 191321265094732) (lf 1022425977802244128) (lf 191321265094732) (lf 191321265094732)) (node (lf 3178765) (lf 7010555469509138186272) (lf 3178765) (lf 3178765))) (node (node (lf 1220755) (lf 1144040757645852677) (lf 1220755) (lf 1220755)) (node (lf 9224227824150619963546) (lf 1026933971449659446) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66527500755017) (lf 1022431477239513148) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522875) (lf 1153043562209460272) (lf 3522875) (lf 3522875))) (node (node (lf 87421577519247) (lf 112160790216780) (lf 87421577519247) (lf 87421577519247)) (node (lf 11953940561512800755716) (lf 1144026463994560588) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16040714415) (lf 7231952416195958210572) (lf 16040714415) (lf 16040714415)) (lf 3539321))) (node (node (node (lf 1155205) (lf 98965106638900) (lf 1155205) (lf 1155205)) (node (lf 11745452195) (lf 119854821228588) (lf 11745452195) (lf 11745452195)) (node (lf 1513254010252525640) (lf 140752723230734) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2056411) (lf 140747421220884) (lf 2056411) (lf 2056411))) (node (node (lf 6420178585566483398790) (lf 1035940073541779532) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93091568025196665124454420) (lf 8043618184630142189620) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610245034143) (lf 1022439172210409508) (lf 122610245034143) (lf 122610245034143)) (node (lf 3326229) (lf 8191210140623480274976) (lf 3326229) (lf 3326229))) (node (node (lf 2214797333) (lf 102265185058860) (lf 2214797333) (lf 2214797333)) (node (lf 16980091067) (lf 1135032458745249846) (lf 16980091067) (lf 16980091067)) (node (lf 909355) (lf 1044959921273897028) (lf 909355) (lf 909355)) (node (lf 3457357) (lf 882806688208945208) (lf 3457357) (lf 3457357))) (node (node (lf 1318945) (lf 1135026963469008986) (lf 1318945) (lf 1318945)) (node (lf 1035941177349128326) (lf 9298140911126400680014) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1153052362330144944) (lf 5903633721598635327502) (lf 1153052362330144944) (lf 1153052362330144944)) (lf 9060139013))) (node (node (node (lf 204817) (lf 102263507337270) (lf 204817) (lf 204817)) (node (lf 1433647) (lf 837765192095285294) (lf 1433647) (lf 1433647)) (node (lf 5839151171) (lf 1044959918052671508) (lf 5839151171) (lf 5839151171)) (node (lf 14093884496544902529086) (lf 1153024868766679062) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 9731956877) (lf 1144027564110495822) (lf 9731956877) (lf 9731956877)) (node (lf 30239992635415) (lf 9371873829932193398836) (lf 30239992635415) (lf 30239992635415)) (node (lf 843875) (lf 846773493613166640) (lf 843875) (lf 843875)) (node (lf 3178789) (lf 828752497564123172) (lf 3178789) (lf 3178789))) (node (node (lf 14698111115) (lf 981880386882322478) (lf 14698111115) (lf 14698111115)) (node (lf 140200551866527) (lf 927843783591706682) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056363) (lf 1044959923018727518) (lf 2056363) (lf 2056363)) (node (lf 3490139) (lf 140750105575484) (lf 3490139) (lf 3490139))) (node (node (lf 125906229436579) (lf 981880382318559276) (lf 125906229436579) (lf 125906229436579)) (node (lf 14698537163) (lf 139646433427542) (lf 14698537163) (lf 14698537163)) (node (lf 2007267) (lf 1153018271159943182) (lf 2007267) (lf 2007267)) (lf 119857371365383))) (node (node (node (lf 1812062219) (lf 139646432886789) (lf 1812062219) (lf 1812062219)) (node (lf 131404458745999) (lf 9371864819434403758126) (lf 131404458745999) (lf 131404458745999)) (node (lf 1794139) (lf 1022418280818081818) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 8191201130125690634266) (lf 3162371) (lf 3162371))) (node (node (lf 3422773267) (lf 1135026961925505114) (lf 3422773267) (lf 3422773267)) (node (lf 12416614568) (lf 1144013269855305780) (lf 12416614568) (lf 12416614568)) (node (lf 9003056068993060733092) (lf 1022421581366280248) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260721) (lf 8191291208715307974694) (lf 3260721) (lf 3260721))) (node (node (lf 12684894349) (lf 125354929586230) (lf 12684894349) (lf 12684894349)) (node (lf 1441185969646010416) (lf 1035930176930496570) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1957999) (lf 5903633720499123699724) (lf 1957999) (lf 1957999)) (node (lf 3228009) (lf 140750776664134) (lf 3228009) (lf 3228009))) (node (node (lf 127005338443943) (lf 113254932594732) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912724082829) (lf 1144052852273938552) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389566517) (lf 5903633724897170210836) (lf 8389566517) (lf 8389566517)) (lf 113258623778860))))) (node (node (node (node (node (lf 90119) (lf 125353251864620) (lf 90119) (lf 90119)) (node (lf 1035923583082487942) (lf 138546787041324) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8707800064226900869260) (lf 1022405085738827788) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007269) (lf 6051252713483388846100) (lf 2007269) (lf 2007269))) (node (node (lf 13624254603) (lf 918836587625283642) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715618958) (lf 981880382318886958) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 104576584825608357357961242) (lf 1022431474957811738) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3449251) (lf 1153043560733065242) (lf 3449251) (lf 3449251))) (node (node (lf 14161207443) (lf 1035953267681312868) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 102262634922038) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 108203214782563847118798918) (lf 1022439173552586808) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522869) (lf 8191183127821809025072) (lf 3522869) (lf 3522869))) (node (node (lf 103364831690892) (lf 918836589168787514) (lf 103364831690892) (lf 103364831690892)) (node (lf 1597507) (lf 9372080998813587701818) (lf 1597507) (lf 1597507)) (node (lf 8523735087) (lf 7305631306099873546252) (lf 8523735087) (lf 8523735087)) (node (lf 3285391) (lf 1153049061915164752) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 927837189810274350) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 1144026463994478636) (lf 15637749927) (lf 15637749927)) (node (lf 114912858267791) (lf 1022407284896333838) (lf 114912858267791) (lf 114912858267791)) (node (lf 1693419988264583272) (lf 7674674278363839266836) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 43433863553039) (lf 1135009369739460666) (lf 43433863553039) (lf 43433863553039)) (node (lf 12148170915) (lf 1144009971320422446) (lf 12148170915) (lf 12148170915)) (node (lf 69825364451415) (lf 140752723378208) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162383) (lf 7010591498306157215776) (lf 3162383) (lf 3162383))) (node (node (lf 10256632912558071889926) (lf 139646433427461) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4094124077) (lf 125351037157430) (lf 4094124077) (lf 4094124077)) (node (lf 128108608659625) (lf 1044959920737026108) (lf 128108608659625) (lf 128108608659625)) (node (lf 3522881) (lf 7674692312553558081592) (lf 3522881) (lf 3522881))) (node (node (lf 122608365592731) (lf 1026933975342153806) (lf 122608365592731) (lf 122608365592731)) (node (lf 1026932878448541828) (lf 9371972922318135263308) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040730801) (lf 1153024868095590412) (lf 16040730801) (lf 16040730801)) (lf 3416479))) (node (node (node (lf 122887) (lf 981883683739484212) (lf 122887) (lf 122887)) (node (lf 837765199679471754) (lf 1135032458745249836) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1513254010118275088) (lf 1022407285298987028) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 14020088513050675347516) (lf 6493974572352735019030) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1187857) (lf 1144026464464650316) (lf 1187857) (lf 1187857)) (node (lf 103915996881045) (lf 918833285802065972) (lf 103915996881045) (lf 103915996881045)) (node (lf 2105567) (lf 846767996055027750) (lf 2105567) (lf 2105567)) (node (lf 3293463) (lf 1153035864554209312) (lf 3293463) (lf 3293463))) (node (node (lf 1270046982567772170) (lf 125354929586220) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 4228341807) (lf 138546787582006) (lf 4228341807) (lf 4228341807)) (node (lf 1958125) (lf 1044959921408114758) (lf 1958125) (lf 1958125)) (node (lf 3244369) (lf 936849883737489464) (lf 3244369) (lf 3244369))) (node (node (lf 2886000675) (lf 1144039660281905252) (lf 2886000675) (lf 2886000675)) (node (lf 7047028805) (lf 9371981930616901648462) (lf 7047028805) (lf 7047028805)) (node (lf 974965) (lf 6051252710184853962766) (lf 974965) (lf 974965)) (lf 98966650806324))) (node (node (node (lf 598057) (lf 113258757996598) (lf 598057) (lf 598057)) (node (lf 34637770711055) (lf 1135002771930923054) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698569923) (lf 1022418280549646358) (lf 14698569923) (lf 14698569923)) (node (lf 140204310388927) (lf 8191291199919214952470) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 11879456909) (lf 8926462038) (lf 11879456909) (lf 11879456909)) (node (lf 3825655861) (lf 8486484157588052852788) (lf 3825655861) (lf 3825655861)) (node (lf 1859779) (lf 1022431476434206768) (lf 1859779) (lf 1859779)) (node (lf 3211559) (lf 1153043561404153892) (lf 3211559) (lf 3211559))) (node (node (lf 120407194820747) (lf 98966650142772) (lf 120407194820747) (lf 120407194820747)) (node (lf 139650795946142) (lf 1035930175722405946) (lf 139650795946142) (lf 139650795946142)) (node (lf 7315693645) (lf 140754334580840) (lf 7315693645) (lf 7315693645)) (node (lf 3277151) (lf 1153030369009254462) (lf 3277151) (lf 3277151))) (node (node (lf 1026919682161262724) (lf 98959670804524) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1679437) (lf 1035947769116541018) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 8191183109130111352846) (lf 2023603) (lf 2023603)) (lf 10604306552)))) (node (node (node (node (lf 286731) (lf 8926461996) (lf 286731) (lf 286731)) (node (lf 3288670247) (lf 102260353220652) (lf 3288670247) (lf 3288670247)) (node (lf 1695823) (lf 1022418279878557708) (lf 1695823) (lf 1695823)) (node (lf 8523817079) (lf 8191075026037589147668) (lf 8523817079) (lf 8523817079))) (node (node (lf 11476885643) (lf 102263641784378) (lf 11476885643) (lf 11476885643)) (node (lf 3288703017) (lf 1144009971320143918) (lf 3288703017) (lf 3288703017)) (node (lf 122610245066907) (lf 1022408385615937568) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 8191093047033168429088) (lf 3383707) (lf 3383707))) (node (node (lf 1220629) (lf 1144039658604183652) (lf 1220629) (lf 1220629)) (node (lf 105016045559987) (lf 981896874993221686) (lf 105016045559987) (lf 105016045559987)) (node (lf 135805189808295) (lf 855787289937690684) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473719) (lf 8191210149419573297200) (lf 3473719) (lf 3473719))) (node (node (lf 88521357615247) (lf 102265185566778) (lf 88521357615247) (lf 88521357615247)) (node (lf 13624729795) (lf 8486430127586663841868) (lf 13624729795) (lf 13624729795)) (node (lf 1958095) (lf 6789140486433576091660) (lf 1958095) (lf 1958095)) (lf 3424627))) (node (node (node (lf 1597587) (lf 1035923580867362862) (lf 1597587) (lf 1597587)) (node (lf 12416589993) (lf 1135020364117164076) (lf 12416589993) (lf 12416589993)) (node (lf 122609439662223) (lf 846754801915494414) (lf 122609439662223) (lf 122609439662223)) (node (lf 1693419988130267192) (lf 7231970434992514236436) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 9961593105863934074886) (lf 927853682484691020) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1482805) (lf 98961818304564) (lf 1482805) (lf 1482805)) (node (lf 14967070927) (lf 846766896543399972) (lf 14967070927) (lf 14967070927)) (node (lf 3293455) (lf 828750298540867616) (lf 3293455) (lf 3293455))) (node (node (lf 86871553228934) (lf 1144052852273938437) (lf 86871553228934) (lf 86871553228934)) (node (lf 68723570860077) (lf 1026940568519524406) (lf 68723570860077) (lf 68723570860077)) (node (lf 909421) (lf 1044959920871243838) (lf 909421) (lf 909421)) (node (lf 3227973) (lf 1153024871048380472) (lf 3227973) (lf 3227973))) (node (node (lf 122608365592719) (lf 119857371365462) (lf 122608365592719) (lf 122608365592719)) (node (lf 98530627489893313900199942) (lf 9372081008709192351820) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17248919729) (lf 140746884349964) (lf 17248919729) (lf 17248919729)) (lf 3359103))) (node (node (node (lf 1171591) (lf 1035926877187244037) (lf 1171591) (lf 1171591)) (node (lf 33538393350157) (lf 138546787581996) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027448465) (lf 846758100450377748) (lf 14027448465) (lf 14027448465)) (node (lf 1153060609606975724) (lf 6936723451720333836310) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5435957263) (lf 981897977524863054) (lf 5435957263) (lf 5435957263)) (node (lf 9002839869819446395028) (lf 9371864822732938641460) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 17248805025) (lf 1022431475763118118) (lf 17248805025) (lf 17248805025)) (node (lf 3244315) (lf 1153012775078117412) (lf 3244315) (lf 3244315))) (node (node (lf 10671579283) (lf 139648580960300) (lf 10671579283) (lf 10671579283)) (node (lf 8523341871) (lf 918836584336949306) (lf 8523341871) (lf 8523341871)) (node (lf 1941675) (lf 124808529150032) (lf 1941675) (lf 1941675)) (node (lf 3359063) (lf 1153043562746331192) (lf 3359063) (lf 3359063))) (node (node (lf 8338730055520019054755) (lf 138549069316216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107537483) (lf 119854821228630) (lf 6107537483) (lf 6107537483)) (node (lf 974947) (lf 7305631307199385174030) (lf 974947) (lf 974947)) (lf 102265185689658))) (node (node (node (lf 1187973) (lf 119855827861558) (lf 1187973) (lf 1187973)) (node (lf 97318524510351) (lf 8412553062806469427246) (lf 97318524510351) (lf 97318524510351)) (node (lf 1613973) (lf 1022425977131155478) (lf 1613973) (lf 1613973)) (node (lf 9445881521099733975230) (lf 1153018271965249562) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14027202705) (lf 139647037456470) (lf 14027202705) (lf 14027202705)) (node (lf 8120639541) (lf 1026919679140855860) (lf 8120639541) (lf 8120639541)) (node (lf 64328745918533) (lf 140752723509296) (lf 64328745918533) (lf 64328745918533)) (node (lf 3375405) (lf 7010591501604692099110) (lf 3375405) (lf 3375405))) (node (node (lf 10805797005) (lf 1135006072748081204) (lf 10805797005) (lf 10805797005)) (node (lf 4228325425) (lf 8486484160886587736122) (lf 4228325425) (lf 4228325425)) (node (lf 7315497005) (lf 7674485122781442850828) (lf 7315497005) (lf 7315497005)) (node (lf 3424613) (lf 1153043563148984382) (lf 3424613) (lf 3424613))) (node (node (lf 56628540203047) (lf 981883680853491756) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132727140421) (lf 9372081016405773746266) (lf 51132727140421) (lf 51132727140421)) (node (lf 1728691) (lf 1153029266276384782) (lf 1728691) (lf 1728691)) (lf 139648581034110)))) (node (node (node (node (lf 1138821) (lf 139647037456428) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 102262634922028) (lf 3825541157) (lf 3825541157)) (node (lf 52232238784527) (lf 1022425976460066828) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523800679) (lf 8191093040436098662420) (lf 8523800679) (lf 8523800679))) (node (node (lf 9887652990688889487364) (lf 1026922978682372154) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702673) (lf 9298140893534214635566) (lf 11879702673) (lf 11879702673)) (node (lf 1126020317460381850) (lf 1022420480244023328) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260681) (lf 1153012774809681952) (lf 3260681) (lf 3260681))) (node (node (lf 1243022085866012676) (lf 126452897874022) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 105015911211163) (lf 1144026463994478646) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076870067985174806694) (lf 891816086956720188) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440955) (lf 1153030368069730352) (lf 3440955) (lf 3440955))) (node (node (lf 122606352326807) (lf 112160789938252) (lf 122606352326807) (lf 122606352326807)) (node (lf 11953832472922519257092) (lf 1035940071327055948) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040911023) (lf 1153018271025725452) (lf 16040911023) (lf 16040911023)) (lf 3408249))) (node (node (node (lf 172037) (lf 1144009971790233646) (lf 172037) (lf 172037)) (node (lf 3154485291) (lf 138546787303468) (lf 3154485291) (lf 3154485291)) (node (lf 8781650092566125297806) (lf 1022431474152505358) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1007675) (lf 1153025968144105492) (lf 1007675) (lf 1007675))) (node (node (lf 96217938911371) (lf 1026932874152804428) (lf 96217938911371) (lf 96217938911371)) (node (lf 33538661720085) (lf 1144013269854765108) (lf 33538661720085) (lf 33538661720085)) (node (lf 14966972575) (lf 1022425978070679588) (lf 14966972575) (lf 14966972575)) (node (lf 3227925) (lf 1153024869437767712) (lf 3227925) (lf 3227925))) (node (node (lf 1677910037) (lf 95668115193900) (lf 1677910037) (lf 1677910037)) (node (lf 68723570810925) (lf 1144034160575987766) (lf 68723570810925) (lf 68723570810925)) (node (lf 892971) (lf 1022431477776384068) (lf 892971) (lf 892971)) (node (lf 3227975) (lf 8560145035292481929272) (lf 3227975) (lf 3227975))) (node (node (lf 8191210140627843104910) (lf 1026940572411920474) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1035941177349128326) (lf 8412697195586731589710) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638077617) (lf 7010429358823966933006) (lf 15638077617) (lf 15638077617)) (lf 3473791))) (node (node (node (lf 139271) (lf 1135006071070359604) (lf 139271) (lf 139271)) (node (lf 90673421238059478307651596) (lf 810743598491795502) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712273) (lf 1022431474555158548) (lf 1712273) (lf 1712273)) (node (lf 1139548161054703804) (lf 7010591492808599076886) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3288604689) (lf 113258758340686) (lf 3288604689) (lf 3288604689)) (node (lf 34638441930775) (lf 8486430114392524308532) (lf 34638441930775) (lf 34638441930775)) (node (lf 17248690337) (lf 140752723427366) (lf 17248690337) (lf 17248690337)) (node (lf 3244321) (lf 1153018272636338212) (lf 3244321) (lf 3244321))) (node (node (lf 12550627475) (lf 918829992099020846) (lf 12550627475) (lf 12550627475)) (node (lf 69823216672815) (lf 918836586618650682) (lf 69823216672815) (lf 69823216672815)) (node (lf 1958059) (lf 124809468690524) (lf 1958059) (lf 1958059)) (node (lf 3359067) (lf 1153030368875036732) (lf 3359067) (lf 3359067))) (node (node (lf 88253503491431971867082756) (lf 95661135872044) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698520779) (lf 126451891093590) (lf 14698520779) (lf 14698520779)) (node (lf 679987) (lf 1153009475066789902) (lf 679987) (lf 679987)) (lf 10604306518))) (node (node (node (lf 1138699) (lf 8926462006) (lf 1138699) (lf 1138699)) (node (lf 131404458762415) (lf 9371783754641110941742) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232641372183) (lf 1022405086678351898) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249067261) (lf 8191183115727181119514) (lf 17249067261) (lf 17249067261))) (node (node (lf 1812111379) (lf 119855693889626) (lf 1812111379) (lf 1812111379)) (node (lf 1515700) (lf 9298194940028278063156) (lf 1515700) (lf 1515700)) (node (lf 128108474179749) (lf 1022420481854636088) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457327) (lf 8191210143922015158310) (lf 3457327) (lf 3457327))) (node (node (lf 12684845197) (lf 113260301500470) (lf 12684845197) (lf 12684845197)) (node (lf 4094107681) (lf 8486529196882861523002) (lf 4094107681) (lf 4094107681)) (node (lf 16980484325) (lf 7010429357724455305228) (lf 16980484325) (lf 16980484325)) (node (lf 3424615) (lf 140750642446404) (lf 3424615) (lf 3424615))) (node (node (lf 88859811120685952419553286) (lf 1144013269854748716) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 51132458639373) (lf 1135033558257041510) (lf 51132458639373) (lf 51132458639373)) (node (lf 8121131109) (lf 140747018567694) (lf 8121131109) (lf 8121131109)) (lf 102263507337260)))) (node (node (node (node (lf 1138823) (lf 837765197262700590) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 112155958018092) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644899552838074382) (lf 1022398488803180558) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986798647) (lf 7305703368091958116372) (lf 7986798647) (lf 7986798647))) (node (node (lf 13758472331) (lf 102263642062906) (lf 13758472331) (lf 13758472331)) (node (lf 3959857203) (lf 9298185929530488422446) (lf 3959857203) (lf 3959857203)) (node (lf 191323345494106) (lf 1022431475360464928) (lf 191323345494106) (lf 191323345494106)) (node (lf 3195149) (lf 7305703374689027883040) (lf 3195149) (lf 3195149))) (node (node (lf 1482901) (lf 1144040758115811430) (lf 1482901) (lf 1482901)) (node (lf 9224218816401005428890) (lf 1035941170838618166) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 13282128667113555558440) (lf 103360737542204) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3350935) (lf 1153049059767681072) (lf 3350935) (lf 3350935))) (node (node (lf 105014032031895) (lf 1135019266887614540) (lf 105014032031895) (lf 105014032031895)) (node (lf 13758931139) (lf 8412697194487219961932) (lf 13758931139) (lf 13758931139)) (node (lf 17248936169) (lf 7305739392490930634764) (lf 17248936169) (lf 17248936169)) (lf 3187075))) (node (node (node (lf 1220741) (lf 837768495663366196) (lf 1220741) (lf 1220741)) (node (lf 12550791339) (lf 1135026961187029036) (lf 12550791339) (lf 12550791339)) (node (lf 12396576851988690042896) (lf 140754333843470) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056379) (lf 1153043560330412052) (lf 2056379) (lf 2056379))) (node (node (lf 7600770206283894702214) (lf 112159112495180) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103916265447603) (lf 8486340042399976734772) (lf 103916265447603) (lf 103916265447603)) (node (lf 140202699612319) (lf 1044959919126413348) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162391) (lf 1153025968949411872) (lf 3162391) (lf 3162391))) (node (node (lf 3825410069) (lf 112160789856300) (lf 3825410069) (lf 3825410069)) (node (lf 16980091061) (lf 1144039658134208566) (lf 16980091061) (lf 16980091061)) (node (lf 811083) (lf 140752723673156) (lf 811083) (lf 811083)) (node (lf 3457359) (lf 1153029269094957112) (lf 3457359) (lf 3457359))) (node (node (lf 158331889188880) (lf 1144034162723766362) (lf 158331889188880) (lf 158331889188880)) (node (lf 4899528773) (lf 1026933972792016974) (lf 4899528773) (lf 4899528773)) (node (lf 1071986469257216176) (lf 8191029986742780477454) (lf 1071986469257216176) (lf 1071986469257216176)) (lf 126452897726469))) (node (node (node (lf 335889) (lf 102263641554998) (lf 335889) (lf 335889)) (node (lf 34637904994343) (lf 95663283421230) (lf 34637904994343) (lf 34637904994343)) (node (lf 5839151123) (lf 1022401787874983958) (lf 5839151123) (lf 5839151123)) (node (lf 14093884496544902398014) (lf 855766398747000854) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10805715087) (lf 119855693643862) (lf 10805715087) (lf 10805715087)) (node (lf 34638307581975) (lf 98964100268084) (lf 34638307581975) (lf 34638307581975)) (node (lf 811075) (lf 1022420481317765168) (lf 811075) (lf 811075)) (node (lf 3195173) (lf 1153022670682914852) (lf 3195173) (lf 3195173))) (node (node (lf 14698373275) (lf 1026916383156109358) (lf 14698373275) (lf 14698373275)) (node (lf 140200551768223) (lf 8043708259921224646714) (lf 140200551768223) (lf 140200551768223)) (node (lf 1663147) (lf 140752387334238) (lf 1663147) (lf 1663147)) (node (lf 3539291) (lf 1153043563014766652) (lf 3539291) (lf 3539291))) (node (node (lf 125906229469349) (lf 1026916379263352876) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893197963) (lf 1144052852273938518) (lf 13893197963) (lf 13893197963)) (node (lf 2007251) (lf 6936804512115580141582) (lf 2007251) (lf 2007251)) (lf 119857371734106))) (node (node (node (lf 2885902347) (lf 139646903238710) (lf 2885902347) (lf 2885902347)) (node (lf 7010555477762724118670) (lf 927837186521940014) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52233044189211) (lf 846761398985261082) (lf 52233044189211) (lf 52233044189211)) (node (lf 3195139) (lf 1153024869035114522) (lf 3195139) (lf 3195139))) (node (node (lf 10134659219) (lf 1144034161046044762) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 9372080995515052818484) (lf 1531963) (lf 1531963)) (node (lf 9003074083391570215076) (lf 1130507972423172152) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375413) (lf 1153035864956862502) (lf 3375413) (lf 3375413))) (node (node (lf 12684796045) (lf 126454441230390) (lf 12684796045) (lf 12684796045)) (node (lf 1441185969646010400) (lf 9298194943326812946490) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 8523735143) (lf 6789077436038792790028) (lf 8523735143) (lf 8523735143)) (node (lf 3309929) (lf 1153043563685855302) (lf 3309929) (lf 3309929))) (node (node (lf 127005338427555) (lf 5771804716) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724033677) (lf 1022395190134030348) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852564533) (lf 6051207677487115059220) (lf 7852564533) (lf 7852564533)) (lf 113258757996588))))) (node (node (node (node (node (lf 155655) (lf 125353386082348) (lf 155655) (lf 155655)) (node (lf 1035923583015338118) (lf 139646432886828) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062963875027697804) (lf 1022407284762116108) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16443547829) (lf 6493974571253223391252) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403045515) (lf 927843786745823290) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959233624260750) (lf 1026916379263680558) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 104576584825608357357895706) (lf 1022439171539320858) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3482023) (lf 6493992592248802672672) (lf 3482023) (lf 3482023))) (node (node (lf 12013756563) (lf 125353252028516) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 1135009369000722486) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 108203214782563847118798886) (lf 1044959920468590648) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359031) (lf 1153022671488221232) (lf 3359031) (lf 3359031))) (node (node (lf 103364428988556) (lf 102265185288250) (lf 103364428988556) (lf 103364428988556)) (node (lf 4765294659) (lf 927853679196356684) (lf 4765294659) (lf 4765294659)) (node (lf 7449731119) (lf 7674566187574735667212) (lf 7449731119) (lf 7449731119)) (node (lf 3482023) (lf 140752387293276) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335435) (lf 1026916381478387758) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 113255469662252) (lf 11879653541) (lf 11879653541)) (node (lf 122609573945487) (lf 1022408384407977998) (lf 122609573945487) (lf 122609573945487)) (node (lf 13872496543863466164280) (lf 8191183112428646236180) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9961448974183116652550) (lf 1144016568860000314) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12148170899) (lf 9372080992216517935150) (lf 12148170899) (lf 12148170899)) (node (lf 69825364451407) (lf 1022408385884373028) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211535) (lf 7231952427191074488352) (lf 3211535) (lf 3211535))) (node (node (lf 10256777027746147745798) (lf 139646903238776) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8389107771) (lf 8053768246) (lf 8389107771) (lf 8389107771)) (node (lf 15638257833) (lf 140752723607612) (lf 15638257833) (lf 15638257833)) (node (lf 3547567) (lf 846777891189915704) (lf 3547567) (lf 3547567))) (node (node (lf 105014031999119) (lf 113260301844558) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630279) (lf 9371981929517390020684) (lf 1630279) (lf 1630279)) (node (lf 17248919785) (lf 1153025967607234572) (lf 17248919785) (lf 17248919785)) (lf 3441021))) (node (node (node (lf 188423) (lf 981883683873701940) (lf 188423) (lf 188423)) (node (lf 33538124898341) (lf 1144039658134208556) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027448525) (lf 1022408384810631188) (lf 14027448525) (lf 14027448525)) (node (lf 14020088513050675216444) (lf 6789122477532624715798) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1140973581) (lf 1144026464598868044) (lf 1140973581) (lf 1140973581)) (node (lf 6936804533563976614036) (lf 8412634130898297126964) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1826977) (lf 1022420480646676518) (lf 1826977) (lf 1826977)) (node (lf 3326231) (lf 140748226527264) (lf 3326231) (lf 3326231))) (node (node (lf 1270064574753816586) (lf 126454441230380) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 8523341883) (lf 139646433427510) (lf 8523341883) (lf 8523341883)) (node (lf 1941731) (lf 140750776721478) (lf 1941731) (lf 1941731)) (node (lf 3260753) (lf 8191291218610912624696) (lf 3260753) (lf 3260753))) (node (node (lf 11208532131) (lf 126454441377894) (lf 11208532131) (lf 11208532131)) (node (lf 7047094345) (lf 1135020364117508174) (lf 7047094345) (lf 7047094345)) (node (lf 958563) (lf 6493974567954688507918) (lf 958563) (lf 958563)) (lf 10604290102))) (node (node (node (lf 79791760605869320014184452) (lf 8926183478) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169894) (lf 1144009971319881774) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569875) (lf 846759199962005526) (lf 14698569875) (lf 14698569875)) (node (lf 140204310257855) (lf 1153035863883120662) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14026940557) (lf 9060679766) (lf 14026940557) (lf 14026940557)) (node (lf 66524279136309) (lf 981883682867068980) (lf 66524279136309) (lf 66524279136309)) (node (lf 1859747) (lf 124806381666352) (lf 1859747) (lf 1859747)) (node (lf 3227943) (lf 1153049058962374692) (lf 3227943) (lf 3227943))) (node (node (lf 120409073901723) (lf 837768497341087796) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228358201) (lf 102262635151418) (lf 4228358201) (lf 4228358201)) (node (lf 7315693613) (lf 5460875833932270125068) (lf 7315693613) (lf 7315693613)) (node (lf 3318163) (lf 1153035866567475262) (lf 3318163) (lf 3318163))) (node (node (lf 1026919682362613892) (lf 837768490630152236) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 51132727140427) (lf 9371981937213971415130) (lf 51132727140427) (lf 51132727140427)) (node (lf 2056371) (lf 1153022669206519822) (lf 2056371) (lf 2056371)) (lf 138549069389948)))) (node (node (node (node (lf 548875) (lf 9060679724) (lf 548875) (lf 548875)) (node (lf 3825541159) (lf 981886979388424236) (lf 3825541159) (lf 3825541159)) (node (lf 44535523139599) (lf 846753702403866636) (lf 44535523139599) (lf 44535523139599)) (node (lf 8121147495) (lf 1153009475469443092) (lf 8121147495) (lf 8121147495))) (node (node (lf 13624369291) (lf 981886982274367546) (lf 13624369291) (lf 13624369291)) (node (lf 3288702993) (lf 8412697177994545545262) (lf 3288702993) (lf 3288702993)) (node (lf 1126021967331868874) (lf 1022413883174158368) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178761) (lf 8560027928508030550048) (lf 3178761) (lf 3178761))) (node (node (lf 10182836929063844724740) (lf 1144039658738401380) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105016045559979) (lf 1026932871938015286) (lf 105016045559979) (lf 105016045559979)) (node (lf 9076870068535266394310) (lf 1022421581634715708) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522871) (lf 1153025970023153712) (lf 3522871) (lf 3522871))) (node (node (lf 105014166282395) (lf 1135009371282964538) (lf 105014166282395) (lf 105014166282395)) (node (lf 14161600707) (lf 927853681478058060) (lf 14161600707) (lf 14161600707)) (node (lf 1958063) (lf 1153011673955860492) (lf 1958063) (lf 1958063)) (lf 3539315))) (node (node (node (lf 1597603) (lf 95666438078510) (lf 1597603) (lf 1597603)) (node (lf 15637815465) (lf 1144027563506122796) (lf 15637815465) (lf 15637815465)) (node (lf 8781650092566125297862) (lf 1022421578547707918) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1024123) (lf 1153024868632461332) (lf 1024123) (lf 1024123))) (node (node (lf 87420906365067) (lf 112159112216652) (lf 87420906365067) (lf 87420906365067)) (node (lf 33538930286629) (lf 981883680853508148) (lf 33538930286629) (lf 33538930286629)) (node (lf 17114587355) (lf 1022420480512458788) (lf 17114587355) (lf 17114587355)) (node (lf 3326223) (lf 8191183119025716002848) (lf 3326223) (lf 3326223))) (node (node (lf 10134634630) (lf 1144052852743716988) (lf 10134634630) (lf 10134634630)) (node (lf 4094074925) (lf 1035947767908483126) (lf 4094074925) (lf 4094074925)) (node (lf 893027) (lf 140750239850558) (lf 893027) (lf 893027)) (node (lf 3293509) (lf 7674701319752812838968) (lf 3293509) (lf 3293509))) (node (node (lf 7010483411371519295630) (lf 10604183638) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 98531217785703672605851654) (lf 1026933971449725006) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906513073) (lf 5903624714399380570126) (lf 15906513073) (lf 15906513073)) (lf 3383707))) (node (node (node (lf 1237127) (lf 1035926879268028468) (lf 1237127) (lf 1237127)) (node (lf 33538124849165) (lf 139646433427500) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712333) (lf 1022420479438716948) (lf 1712333) (lf 1712333)) (node (lf 9445872513900345131196) (lf 1153012774138593302) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2214731789) (lf 1035941170838618117) (lf 2214731789) (lf 2214731789)) (node (lf 9002857884217955877012) (lf 927840485056823348) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2105553) (lf 124805710577702) (lf 2105553) (lf 2105553)) (node (lf 3277083) (lf 6789194542823244169252) (lf 3277083) (lf 3277083))) (node (node (lf 10671579275) (lf 810743601041932334) (lf 10671579275) (lf 10671579275)) (node (lf 34638576148527) (lf 8043699252721969889338) (lf 34638576148527) (lf 34638576148527)) (node (lf 1958115) (lf 1022439175163199568) (lf 1958115) (lf 1958115)) (node (lf 3408215) (lf 1153049060304551992) (lf 3408215) (lf 3408215))) (node (node (lf 1351717) (lf 139648580960376) (lf 1351717) (lf 1351717)) (node (lf 6107553867) (lf 1135026961187029078) (lf 6107553867) (lf 6107553867)) (node (lf 974931) (lf 7674566188674247294990) (lf 974931) (lf 974931)) (lf 112160790339660))) (node (node (node (lf 1384581) (lf 125353251864630) (lf 1384581) (lf 1384581)) (node (lf 105015240155303) (lf 8486340039101441851438) (lf 105015240155303) (lf 105015240155303)) (node (lf 2007189) (lf 1022431474689376278) (lf 2007189) (lf 2007189)) (node (lf 9445881521099197104318) (lf 6936804518712649908250) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7674638256168252850316) (lf 1026940570734198874) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639529) (lf 9298185932829023305780) (lf 8120639529) (lf 8120639529)) (node (lf 107598678076773038304280644) (lf 140749300523056) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457325) (lf 1153022670817132582) (lf 3457325) (lf 3457325))) (node (node (lf 12684894363) (lf 1144013272002838580) (lf 12684894363) (lf 12684894363)) (node (lf 4228325409) (lf 981886981401952314) (lf 4228325409) (lf 4228325409)) (node (lf 1941733) (lf 1152999579327774732) (lf 1941733) (lf 1941733)) (node (lf 3457381) (lf 1153049060707205182) (lf 3457381) (lf 3457381))) (node (node (lf 88858040197222780681601030) (lf 1026919677798285356) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388872717) (lf 9371981942711529554020) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224480056518695862450) (lf 1153030365788028942) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 95666437472300)))) (node (node (node (node (lf 1204357) (lf 810743599364210734) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 1135009369000722476) (lf 7046766629) (lf 7046766629)) (node (lf 52232104501263) (lf 1022431474018287628) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523800663) (lf 6789149498030877360148) (lf 8523800663) (lf 8523800663))) (node (node (lf 9887797105876965343236) (lf 1035930177802911802) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318457376912) (lf 9371927869829187059758) (lf 97318457376912) (lf 97318457376912)) (node (lf 9224371956382669815962) (lf 1022421579755667488) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293449) (lf 6789194540624220913696) (lf 3293449) (lf 3293449))) (node (node (lf 1243022086067363844) (lf 1135033558256893957) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 9224227824150620029098) (lf 113255469662262) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1908841) (lf 1022425979681292348) (lf 1908841) (lf 1908841)) (node (lf 3473723) (lf 1153035865627951152) (lf 3473723) (lf 3473723))) (node (node (lf 105014166282383) (lf 981896879556739148) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681079912863791333380) (lf 112158239801420) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114718415) (lf 6936804511016068513804) (lf 17114718415) (lf 17114718415)) (lf 3424633))) (node (node (node (lf 303109) (lf 1144009971924451374) (lf 303109) (lf 303109)) (node (lf 3959791659) (lf 139646433148972) (lf 3959791659) (lf 3959791659)) (node (lf 8781650092566125265038) (lf 124804099964942) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2072827) (lf 8191246162823429537812) (lf 2072827) (lf 2072827))) (node (node (lf 113810124955787) (lf 1026932874287022156) (lf 113810124955787) (lf 113810124955787)) (node (lf 93091568025198314593337380) (lf 7527109350565335220276) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 17114587295) (lf 1022431475628900388) (lf 17114587295) (lf 17114587295)) (node (lf 3277077) (lf 7305766425083811184672) (lf 3277077) (lf 3277077))) (node (node (lf 2214797335) (lf 98966650126380) (lf 2214797335) (lf 2214797335)) (node (lf 12685107381) (lf 1035953265466703926) (lf 12685107381) (lf 12685107381)) (node (lf 909411) (lf 124807723843652) (lf 909411) (lf 909411)) (node (lf 3260743) (lf 1153025970560024632) (lf 3260743) (lf 3260743))) (node (node (lf 8191210140627843072142) (lf 1035947771666677850) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 126457193447558) (lf 8486484171881704013902) (lf 126457193447558) (lf 126457193447558)) (node (lf 17248690353) (lf 8191020979543525720078) (lf 17248690353) (lf 17248690353)) (lf 3506559))) (node (node (node (lf 204807) (lf 1144013270325116980) (lf 204807) (lf 204807)) (node (lf 90673421238057828838834188) (lf 9297969756748374245422) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1728595) (lf 124804502618132) (lf 1728595) (lf 1728595)) (node (lf 2089087) (lf 1153022669743390742) (lf 2089087) (lf 2089087))) (node (node (lf 5436088337) (lf 1135020364721520718) (lf 5436088337) (lf 5436088337)) (node (lf 31339772698647) (lf 927840487338524724) (lf 31339772698647) (lf 31339772698647)) (node (lf 140752388227232) (lf 140754334040102) (lf 140752388227232) (lf 140752388227232)) (node (lf 3277089) (lf 6936804524210208047140) (lf 3277089) (lf 3277089))) (node (node (lf 14698111123) (lf 927837191353778222) (lf 14698111123) (lf 14698111123)) (node (lf 105015911243935) (lf 9298077849736501100602) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859787) (lf 127558583386204) (lf 1859787) (lf 1859787)) (node (lf 3391835) (lf 1153035866433257532) (lf 3391835) (lf 3391835))) (node (node (lf 88255274378863047984037892) (lf 837765192095219756) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758980235) (lf 1144040757645852758) (lf 13758980235) (lf 13758980235)) (node (lf 111830139851395718072385586) (lf 1153011674090078222) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 119857371365381))) (node (node (node (lf 1006739467) (lf 138547391594550) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221903) (lf 918829987267182638) (lf 131403519221903) (lf 131403519221903)) (node (lf 12618104422856248672326) (lf 1022407285701640218) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105599) (lf 8560117997202043240474) (lf 2105599) (lf 2105599))) (node (node (lf 5570207763) (lf 119855828107354) (lf 5570207763) (lf 5570207763)) (node (lf 12416614568) (lf 9371981916323250487348) (lf 12416614568) (lf 12416614568)) (node (lf 9003074085041039229124) (lf 1130506872911527992) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522863) (lf 1153025969352065062) (lf 3522863) (lf 3522863))) (node (node (lf 10805747853) (lf 10603905078) (lf 10805747853) (lf 10805747853)) (node (lf 4094042145) (lf 1026922977675739194) (lf 4094042145) (lf 4094042145)) (node (lf 15906676941) (lf 7305577262904345001996) (lf 15906676941) (lf 15906676941)) (node (lf 3457383) (lf 1153043563551637572) (lf 3457383) (lf 3457383))) (node (node (lf 96218610196643) (lf 102258474139692) (lf 96218610196643) (lf 96218610196643)) (node (lf 100344827885064449117683724) (lf 1144040757646000230) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8121131061) (lf 1153043559927758862) (lf 8121131061) (lf 8121131061)) (lf 112159112134700)))) (node (node (node (node (lf 1204359) (lf 918829990421299246) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 1026932871938015276) (lf 11342766245) (lf 11342766245)) (node (lf 122609573945547) (lf 1022399588314824718) (lf 122609573945547) (lf 122609573945547)) (node (lf 7986667575) (lf 8560081965106489327636) (lf 7986667575) (lf 7986667575))) (node (node (lf 13758505101) (lf 1135009369000722437) (lf 13758505101) (lf 13758505101)) (node (lf 3959873587) (lf 9371972905825460846638) (lf 3959873587) (lf 3959873587)) (node (lf 191323345494092) (lf 124805307924512) (lf 191323345494092) (lf 191323345494092)) (node (lf 3244301) (lf 8191147090228696973344) (lf 3244301) (lf 3244301))) (node (node (lf 1237015) (lf 1144040758250029158) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 113257751363638) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108807751456828358694338600) (lf 124807186972732) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375425) (lf 7010609525898806263864) (lf 3375425) (lf 3375425))) (node (node (lf 122606218076311) (lf 1144026466142371916) (lf 122606218076311) (lf 122606218076311)) (node (lf 125907840311491) (lf 981896877006602316) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040927441) (lf 7674674273965792755724) (lf 16040927441) (lf 16040927441)) (lf 3219847))) (node (node (node (lf 1351813) (lf 918833288956182580) (lf 1351813) (lf 1351813)) (node (lf 11745452171) (lf 1144034160575987756) (lf 11745452171) (lf 11745452171)) (node (lf 12396576851988690042896) (lf 1022399588717477908) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2072701) (lf 6789095455934860443670) (lf 2072701) (lf 2072701))) (node (node (lf 7600842263877932630150) (lf 112159246712908) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103915996995749) (lf 837768494790950964) (lf 103915996995749) (lf 103915996995749)) (node (lf 140202699514015) (lf 140752723410980) (lf 140202699514015) (lf 140202699514015)) (node (lf 3211543) (lf 8191246169420499304480) (lf 3211543) (lf 3211543))) (node (node (lf 3825475609) (lf 113260301500460) (lf 3825475609) (lf 3825475609)) (node (lf 138551150198964) (lf 126451891093558) (lf 138551150198964) (lf 138551150198964)) (node (lf 811051) (lf 1022431477910601798) (lf 811051) (lf 811051)) (node (lf 3490127) (lf 7674737348549831868472) (lf 3490127) (lf 3490127))) (node (node (lf 1319071) (lf 1035953269224816740) (lf 1319071) (lf 1319071)) (node (lf 5436416071) (lf 9371972923417646891086) (lf 5436416071) (lf 5436416071)) (node (lf 1153052362329948336) (lf 1153003977508569102) (lf 1153052362329948336) (lf 1153052362329948336)) (lf 139647037456389))) (node (node (node (lf 598033) (lf 112159112134710) (lf 598033) (lf 598033)) (node (lf 26941189316623) (lf 981880382318624814) (lf 26941189316623) (lf 26941189316623)) (node (lf 1794259) (lf 1022405086409916438) (lf 1794259) (lf 1794259)) (node (lf 14093884496544365527102) (lf 1153025968278323222) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11879456911) (lf 119855827861590) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730989123407855654) (lf 1135006070466068532) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 811043) (lf 1022421580829409328) (lf 811043) (lf 811043)) (node (lf 3227941) (lf 1153024869706203172) (lf 3227941) (lf 3227941))) (node (node (lf 102815008776339) (lf 95668115800110) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015844126878) (lf 8486430117691059191866) (lf 105015844126878) (lf 105015844126878)) (node (lf 9224444023323630321834) (lf 140752723886174) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3195229) (lf 1153049060572987452) (lf 3195229) (lf 3195229))) (node (node (lf 810740302977712260) (lf 95665565057068) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14698504387) (lf 8486529214475047567450) (lf 14698504387) (lf 14698504387)) (node (lf 2007219) (lf 7010591488410552565774) (lf 2007219) (lf 2007219)) (lf 125354929856612))) (node (node (node (lf 9597722763) (lf 139646432886791) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 8043708253324154880046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51133398278171) (lf 1022420479841370138) (lf 51133398278171) (lf 51133398278171)) (node (lf 3260675) (lf 1153025968546758682) (lf 3260675) (lf 3260675))) (node (node (lf 10403094675) (lf 1144034161180262490) (lf 10403094675) (lf 10403094675)) (node (lf 33539064422427) (lf 918836583665713206) (lf 33539064422427) (lf 33539064422427)) (node (lf 1892455) (lf 1022425979412856888) (lf 1892455) (lf 1892455)) (node (lf 3391797) (lf 140748629180454) (lf 3391797) (lf 3391797))) (node (node (lf 846764701211852940) (lf 10604183606) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1441185969645944864) (lf 9371981919621785370682) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 7449927759) (lf 6493974566855176880140) (lf 7449927759) (lf 7449927759)) (node (lf 3359083) (lf 1153049061244076102) (lf 3359083) (lf 3359083))) (node (node (lf 783718705347707014) (lf 119852807667756) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 130306155323533) (lf 1022398488668962828) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980549861) (lf 6789077440436839301140) (lf 16980549861) (lf 16980549861)) (lf 8926183468))))))
set_option maxRecDepth 524288 in
private def p27648 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x41da84bc58f04fd3f1e0ae8fc6a12b18bc30b865ca09318f42f682a90556412424b507f8c7a12442f6831e9cf739ec573815d1cf63f1c57347a38d061e8a7e3c63d1f8d40ce22784069eb318cc1e68569206539ee33c89f11cf62b242b683cd0c663f5457c84991eb20c8432487a10d1a1d5483ed07f09053d667ea83331eb139ee3198e7b028219dc57d89f1212615cc83e50939faa18f427084e30ab217ac5768af3063a159c30a857d06420cec32c8af90f5a17e4848c68d0f42191283ec9f10cf22be42b5867715f64234319885310a20ccc227865f0f5a1a343d090870c8a0a2483e85f914aa2bb42c783a30b7a102c294908f813e01ca846c63d0af6160c2c28ad714aa0f44845c23d0abd421e2b586ed0f4219142f885f915da0e8c20584fd0126073c12c4e7b9cf6407633b8afa9cf739ec32b901c9cf739ec1908fd50cf22be424c8ac9089e15cc4f8856b15ba185c22c90870cb215ec2c1858515ae29544b583d1211302e421a50878c661eb43d8868d0d061e843ab8645091617e41e48aed210b0e8c2004e7b9cf6420e33c8af8a103122c83fc45915b939ee7ea89f10666419c73d507d851627c2821c7af0ea940767ea867915f2417c3198afb090a1d5434687a10cbe14b480e44858c66121c24285392085197e7ea90110cbd41ee318865ea0f30cec83bc63d0c02194283ad06d156141ce2c1865e9f9b18f47e650718b1619ba837c7a30f4a1c82836c6190cb9417e31787ad0f621a3434187a10eae121c24285330b92190a099c10102653bd6558834b1ed907de7ea863d06b60c7c2f2900b156207dc2cc859114aa2bcc0f683491de9118e23084630061402e31e835b0ce13f567ea824304821574250863d10a621448058ae702ba3e2a805d00b20be2bea807c22f052d402e7ea85550c7a406c25086770cdd3f567ea900f15f6128431e896b06b619c42f2900a9fab2b748078afb094218f42a9859715ae128c573896b02ce0d6c7ea831ea03b4074324506b8b0a18c430c83550cb541a61ee83d90061404e8098ae6a0cf05444b550658c62190c831d02920c318c430a857d0cb5403e8078ad71f7e2b9c82fc4a515b94176339866aa0b70d643355059844a087c27c505789c6139c100477f8d1a1dfc2a150558a86099c3c087a50de51d6e2a187a10f5e1dfa344c6890eb5414e2b4849920a3129c31890510c861e8434687550f5a3f0a828c4a7079e160c31885c50b9219647eb8482a09f1e943ab504d87c24122825c35712d541261ef8030a08f0f5c1e980309faf3f5c3ab5045855600c23bac7750f65410e2e78658a08313942738030a06f15e42bb8af9206e2bb281fd01f0cb140f630b84a90cb140ee3d4873b8f0e1cea81cc15f02c600c281bc5f90c8940d62568434a0671ec434187570f5a1a343d084990c86172424150318c62196a817c15d15921264573502d8c7a402a815c0b9047a0d5c1415029a00e1eb280ec33313e1406e1ad896a8def0cb44f8468b8d161bda80cc59b15ad40461a58ab083f318c480d41f7a04607dc429825b0b12081a0fbd0110b162bec318901d03ee2954558834903f22bcc30e857b03d227c411a9018a04f0dcc16f47758f321dd2812c23904cd407680e90238b1e29527d2cfa50a8514261d58508a0431ddc3c38752a03f1864558501d84b6214c2c48204a03708d41a690188eb3150c3ac87870f05406633087b50d0e1bd41458266a02f12c44b55015853e0c0a809c16712d540462c68ad70b162bec807c4a915b919663188658a01b1804326500b82a20c7a804c755200f1ebc3d050058f0e1bd2801c7850d2940061c483b485a300fc10f81c703c50b1e16385df05a13ffe359814b8f3e1b4a0a4c14b001605227fec2a3062d3fee01e80729fd7142c7f54ff9838e07827fbc60905953fd627084e5074910ae64d83bf1939108e215838d07650eee1dd83b9076e108c1c48400877710ac1dd4ff3801e00041ca4feb80a23faa7f8c051044601ca7f7c35f0b320d8a7f6c3d50abd3fae101802f076d3fa602980729fcf05dc0bd82ce8dbb1e7c36e4fe5843e01440e382029fc7014411082048e671e743994fe18f421a343888789060614fc2eb4fdf8a5e14d42eb83031fbb1e343cc87149f7f117c0b2c63b095a3efa0b0c16102ca00c27edc7af0e213f66318829f0c320c2c7dc865a9faf1a0c3d84fd58bda125a7c5cf8b092d3ec626c85fd0ace3ec27e9c2e506f93f4615182ce8cab18dc32a4fcf89c213da7e6c3190636177c2a686549f97073c14482529f930a2412a4fc788be12427e2c11d03053f0e3188583079e19642e784828e4b1a2c3924fc18c9214d41814fbf87b6123a7dec4e1074613f27ddc5fb0ad60cd43224fb58c623eea389c6311f6a1a343d08faf0e261a0c3d88fbb8cba197c2e2852d0c893ebe18285cb1f5d3ee63d88fb78f4a1c4a7dac6310e221eb418285d10cb93ece14e83029f63074c2794faf860e14d43224fad8c621d543ab868d0d061e843d886430a5a19627d5c6a50f3a1d027d4c6310b0a08d432d8fa78a861ec47d2c7a50f013e8e2f985690c893e862fb82ed0c513e7e1458585069a0dec32d8f9d8e3e3e6e3d787ac9f3315ac19986489f2f04741654f958c0219527c9c6890f6d3e4624a85ed06393e3e22f84949f1b12547c5c46508ce00c21ddc38d0775) (q (ReplayFast.packedGroup 6 0x1e1c3b746a5808a1e7435280a8a12715f4282508d8e8e1e1436b46938f221a4c03346d98e9606f438e86d8a10f17e42b184d9059a0b2c0e7832109e21914840c76d0f321e9a83ec6a50f3a1b440de46bd8f3a1af216dc2db0f171e943c585d68d2b1a540334fd5837a3f5436046b38f3e1aca83bd02f0d211a7607981268297052c34e507588aa01ca81fd03f170a0d34539503f868e40fa385c7990e1541962fe878d8f321e342eb46ff8f4a1bfa82fc04500f606f4053905b8da241363ce86a49fab1e4436a4bbb97763f545e74bbb894a12a45dd5045868e0d2c58350218c3611dc8108504a07f0d1455350378e8640be3cf869c9acb03a40394d4b865a0cac3f84cd79aca335c2818d4aa03f03ac0394baf894a129c5d746958d2a04443c286b6a037019c22286930f221d1280cc04d050d405e09d81bc8dbf1e4436f490f921a243c039501581c201ca806cf9d06f53f562538bb29f2b08dc19683069f1f163c141475d827211e23aac6371f291a1e183868709151c6e15582a9208d1bde31c859920b51a1e38d87270eb9150e31c86210b2219aa284c63506a241b20fbc6372019009e2a18509157e009c83c8af8804f1bdc57386330a122afc0138afb03ee405419085730d0e2b243d08f8f079a1ebc3aa86f715ce18cc2848abf1faa41f280ac509157e009c57d85430a9a15242a2901b2027427433547518f321d42808c45f091d1426284857115f13f3607680729f871c9c38d4f8f893212bc57345098a1227c23c1c70d0eef1e1c3bb46878ac2152c2a485730ade2b2457685f90c961264573845f095e123a284c96b0f061ebc3d0832d0c6a158428490371592126457384b10d0d3e3631a835120291eb614582688f0725ac3888237065a18d42a185490a8a1eb457d84b70cde0d043c147ad9f1a08dc19687110c6a1e0e181829f1561150e2b0854d0a96151433b8afb0c62009c55f86f715ce16ac2b985ad0ae215bc56489f115f22bb41e682370932414c26c850915ae1ea43d087870f5e1e0c3d685430b0a295480f896b017210d414184a1068219727c6c351156135763d687110cb718c432d85d106051bde22f854b0a92405c247468d9fb61e82343c54b0a92054c24946838c6a0d0c80a45098c6a158437b8648890b136c2844027804e1d5c34187b10c623f548089074804f3e3457c863103ee3f543438ac9004e357429c858315ae1214346907d15cd1a360138d5d0b062b5c0fb84bb12d5121624c84ad15cd009e3438ac9090a009c2a58f8d15f23f5431e8f591f1e2b9a242cf8d15f23f540a0868d09092bce30a857d0cb11a367c68af9205e1a1e2b98026814b037c05e40279f1a2be40528a55047a18f480c903f004e1a1c27084e30bd62bb4579831f0bf2158c1a090648d0f18c480c8321207e009c3438ae71faa18f40528a55047a3f3424185cf0b923e3457c885310a2191c3d0868d0f5a3f0c6ae865d15ae15ec1a0855f063e0f641ee82a920891a1e7c68af9014a295411e86310c7a404c6ae87ad0d1a1e84343504b8aae17a424a50138af6160c2af83db15ad009e0138ae70cbf405c0fb44f787561412013c3211f1a2be40528a55047a18c431e885310a2126456489f10ad6424c846865f0f5a1a343d086450be217e457683a309fa13dc11581df004e0aa40e3831f06ae163c227855f210e102c1e88289013e02f41404485a026417c2425019a03240fe0a080a514aa08f43188fd50c7a214c428815502ba056457390411f9a4202811c39d006140667c68af9014a295411e86570c6207dc7ea863d10a6214418d831d06820d5c2f582a905562ac4836812315ce3d6456490470abe166c2604fcd87920f3c80c855e9f1b0cec83380a514aa08f431e904b06353bd611682fa9a5f112421940a5814a25aa3c0c28b06fd1bd61e884008d0f19242b48ac90d0b0f547c741238c7a39ec18e8f9105520aac82640a59faa0d342c286311562186433087b10d061d5c052812283f30cec31e85791f29048e0fb8fd5096a12c456b8ae715ba0f3c22c8482814b1a143188585069a3f5455886190cc21ec434187810f5a1a3438f875703ee12c45738add08b212d456b83cf0916050417a87b50d0e1bd437682fd13e208d414581f91a5e09a40cc81ab00f602944f8828b028206140498ef506662be47c683811f9a048409181bd028a400e36886c98f3a1b227e6c6791cad3e3616b83750cf2392a77ac28b046a18643188f9f04aa0b5c2b590831cb51a163188585069a3f5455886190cc207dc2588ae715ba11643d986850ea20c844f881f91f3e0b5c23c4e85a006019a697c1f70c7a214c42883191f9a0c6c15482ab15f215342ae82430ad612640188543159234bc1ce84c9080139ee31e855d0482090c7c64d5d8c62197a0fbcef50aaa419c6ae8afb03ee25aa6aecfd51dea15ec81f87b10d061e047e38ae71faa39ec7c390671d0a120483b8af91aba3bd42bd863313e215ac2a1823520453bd6854904b1faa39ec8528ef515f542a68528afb14aa42a473d8fd5069a3db2854d0a515f641dc57c8fc715ce18cc73d8fd5068242a4558906d1eb22b240df90ab889e135a854d0a506c9429e22c8478a14b39ec31e901b0cdd428e31e83590cdd428634686eca13f15cc2dc509d8bca0c5a83bc33b20ed426e3c18542a133162c33450779cf6) (ReplayFast.packedGroup 6 0x449e7cd84830a721962892c3d50aee0e8c2618400a24740a432241c98392077a890c3890765408e08e82a5204611c288fcec51d82104c6ea511da09e120a88dc3950e62019a3b8c7710f25446604380baa22f03f409651158f461e52889c22905f144462fa85190c4d443e19b831ca21b0844349510b847a0c5a884c08701853ae675c8f1aa20f40243255105805202ea881c67d0d4d440622383d1210b15dc84250ff810e029287ec087017943ee22383d1085d43e61ea848ea1eb166433750ef8ad2190a809c577202542ce2ba81f6a13717cc849c569093241dc8048642a10f0384060507788b21264836c3cd090541762cb84b30cd140861e78482a02718141d18fce9fbf165c3344fd98ea211da7e0c0df01813ece11a876c8863154c2184faf87120eda7cfc03320ed3e6631790868d0f18d43434f958c5e3f027c8c04d21e93e2e26d90208f5f18ec7c545318a623f7a3d2c62f1f5d1e7e3188f9e89ef186c27b479d8c72404a1ddc05307751e6631e8f908f2f0d447ec47918c7a42ca3c7c6351f651a76023869c8f13136c84947878c6a3e523c2c62f1f311df631c905c8ef718c483643078c6a0c1a277c4d909dd141626d850483af00dc0eb41d9806e07620eac03703a90e5e01c8396872b00e41ca439980720e6204ac0330129025e0198096813300cc04c4129808e04a2093c047024d04ae023812a824b011c0924113806a044a053c045014d02ae02280aa8153011405440ad808a02b20f8c04903e107ce02481f283df01240f74117806a045a1cdc039073507d602481f4822b00d408a4111806a04421d7c04b075d0ec602583b0875b012c1d6465d8c6219723b5c7a50ed51a5e3d786968ee31ebc3b8474d8f5e1d32383c7af0e0d19fe3c2867e8dd31e1437446a18f0a1a8237dc7850df51aae3c286aa8e8f1e143a347378f0a1cda39ac7910ef51cb63c8872c8dcf1e4437346c18f221b0235ac7910d691c9e3c887348e1f1c9c38747058e4e1c12378c7270de11db63c3909a8ecf1e643cb47018f321c023b0c7990ed91c7638e87608e631c74398474b8e3a1d2a39cc71d0e711d8e3b3877c8dd71d9c37546e18ece1b8233ec79f0cf91d7e3cf875e8e571e7c39546cb8f3e1b2a33dc79d0cf51b8e3ce87628d331e7437145d78f1e175a34bc7890bad019e34c80668d231a5c033468f8d22019a340c68f00cd004e34080128cff19fc009467d8cfa004a3abc7b10f4a1d5c24550738c6241ca181c63506050c2e31a830a860b18d418243098c6a0c22321c62f0c85192e317864a8c9318bc3244fa38c5e3e8a330c6310cc1121e3198486891718cc24544838c66120a244c633091113c626c84f089e7136427950ed809a43b2857c639215d029602680a49e9f138c7a74e37889238da871c57321c5436e2b990daa0e318e483850998c724262851c599214541662709058a003014c800502b8b3640aa099c04f026540f62c1903c9ffb18f47fe442380a6108a7fcc21f1ff13fae1128fea83ff01440ff420180a20802101c0510405081e0288206876f014c1db43b580a60ed21d9c05307650ee602983b88cdb18e4336466b8c7219aa337c6390cdd19a631c86688ce318e4338420580a208120f0c03f03c1124e31d8492892318ec248431f8c7a0c7a24bc63b092d123e31d848e892b18ec24a50118c764042328c6370ca1073627381cc872313941c840bf809a02fa061c04d018514562718514825f013c0974131809e04c2060c04d018102ee02680ba817b013405e40a180760282096c04f025913e627084f889f7138427d451389c6144a288c4e30a21143e271850e83bf00fc0ef41e7807e079a0f1c03f03c5079601f81e4874b01041d243178c7a0c5a18cc63d06310c6e31e831a863b18f418e4fbb8c5e3eea27ec4e109f9194e31b86528c9f18dc327464d8c6e1932872c04d21dd415e31790e48d0b18ec342504b8c76412a7fac05120ad363e0208ff4849309341248d8e8cf719ec00950f781aa036475550f581760224879c08b0abd043e033810f0d661a42878c5590aae02448204f939d6a3cb41bc8f0a8e7f06240c180810141106e3188583083619847c9873ea1df038421090ed811602f2875c04d00a20a02874c9a9095226c2873c56703a6094a872c6330c622fb275ccf4d06f23b2271ccdeb04be3bda71bc58d07a210d26dbce391b6e104c71b4eb79d6e372c2098eb8a1c7163422485bea12318bc848450789b6160430e8506a1430d4c850450783da141a850c5851abb18bc6ae4711a1421c42870c5f90ac619163178644a1bf145c14485baa1bb1c0c377c7870ddd436e01d8041089e102a86cc70b0f4d435e2c6844b086d43567ce837ca1a700f401d8180a1a308e434146478c5e191a7d9c2391f65433e2c6844b0b7d401e2c485ba9abb19148038d5c8e7b1e1c39e50cd869a0d1c40d50cb894a1962848d0910e2143263d5872506f5418e31790630c89431e0b48180a18b0a7415b50c38bda11c2860c2a3066e0b3a85fc237064a1a0a852c28b214942f614d82e505bd42ee2aa85bea173401438b4fdd9fba175a85bc1d3195d42d61058cd2a16709b4139831ea0ef019c83b8098a16301b40378296a15f162c3354f4f8b12144276ecf4f1dba13ac79e50ad9fb61c7a854c58d089616e2852c23504cd427622f84708edf))) (q (q (ReplayFast.packedGroup 6 0x403481852798ade42a293bc26d04ee157a0cfc19f026549d607383fb010a028212cc0f50566044a128c2510a6a0962939c13701f23f5409252718416070c0ec51cb826a472a937c08904da02fa936c1bd1ffe0442216c42d224133769368cdd06f233d2936c37506ee3362935c0872081498e9318cab19ea0ad46255269819230d256ac50315a90ac6158813d0225498609a80f30249497e1ba8c4a9a77497c69d83c31aa142d693090b51979499e35b8110a4cb036c03f80baa4c7498c62782af1889498e15882b3195d498610b8211194d497e1e383c51a69496e92d868ea4bb033c06b8c16a4b71acc08b525980fe02fa669d25919d2083466952598436084466052578d86049a92ac07105f5052e0a581bca4a73f6c37e4c7b98f631dc1598c40a4a304dc093524f816610d20f1c4e109ce08ac0f1524d884e4702925c4e309ca0eda286c03d0a1947ce65e8c5b0566341a6fccd0706f233a2676cc9f1a060de467346818d321a0261ecc9119160acc621484b994a342c1bc8cec8a1b03fc040904085a317fc32a415782b6055c0184103808e36fc61d8c3d009237640258def24961434082804b1bde01246ec924b0a1637e42868103187a30ec2ef860523e60b446f38dd708d611bc6f6884b1b71492e0258def24930edc016812e820718240248dd9009637bc61e8c3b0205212e15984eb1095040e097802d020614341db52479b720acc6f35245838e077a921c2a904820c5a920c4fd04563f3a91fc0e501da101291ec0dd223148ee2d785a50abd48e61ea8492a09317b482447af8aba090412187aea46f050491ac459091548ce1a5877b05d645468a887b2a3ff47fc3c952318d561b3a3dbc48b0d121edc81e5107a0ee1264883514ba24619622e1c1d3229517062e185450b8148be2b9844f0b7113de26d84f6a45b17b42468e7b063d48ae8048488a453445431252278536187c34b5225a22a18a2824c49707c24122865c6172195488e3d18644a4430e4c277521f9f861ee48184fbd8c0a3ef23b5c56705da074c3b5521d869640c23b8c227052d14163b88504a43740c429d8302a18b0bb486252198a4616242dc5217a31e40c290ac4b3225d452e8d7829b2295484e257866883cf08ac0f35211868e08dc8dc520f875640f425487b50e7a1062856c2eb068642fc856837aa41b08dc181520b8a2e404a904c1c703fd481e11882f88deb111c37a520587aa0f7c1d25203874615dc27e82c508e11dae27886270ed61e52900c2a702320b2a8ffcf9b0cb147f60ae8684a3f70e8c2384105825e040e08281030bdd47c68f88680881703cc08944038816152c20146d981ae1b6421e51f98552090418e51f78a0607c28fac0d70daa06f28f9c22305ed47c635e8124a3df00cc0698680a3db15342ae8406a3d716a42cf855ea3d315bc29546c78c0e13f221bc7390d8d10c62188436a3cf164433851e5869a0d141a48b088023049400881eea3c7476c08851e188be477e0a98490a3bb16641ae866ea3b71cc435d51d98e3e0df2352c07b0d49475e1e0869288d711a423585eea3ab04d4079811123aa02a28d3c0db234d475635a86a8820f041c2f751d381e604428e5c0f3239547461d2802323591be635a86f8a39f45dc08851cd81ea04423b2c6ab0ec9472e34e86bf0d66044235cc6e10d71472616b81c303e5471603b91c4a38f40bc35351818226460409351c58152471435346cd81f2051c09386c10d9947168178096a387051c364869aa38301fc06d80bc8cb73e6c7ed865aa37f1c8438f8fb71f36196a8dec63523761db438b87b50cb546ee2e685d3237340c48dbcfb90605164e8348592a36b182408e91b385960b3c8d8c22903c146be14d82e5056d46b60208072a3572b0419289f2a3530cbc1918a16a34f01fc05051998ece189a899c4a52265465e8cb9198a3130c9c8c451a58c26184459451a38d2e1e4a8d0d08109dd467e2e88302a33b03e4092444180f602a221dc43b00be11028cdc585047235723a4c7630e9146661938a14a32f0ccc1928b80a32b185483087750f11464e0858030a32308e4134518f8ece1eca8c6c1c303a9462e13980df052d46261928a3493cf0ccc193833113cd14be297878ca30f15ac324518581ba03028c1c11323031acc35f45938b26157a8bfc701057145f611e8ffca2f7085c742517986b208f437b85e5063d19ae18c831b0bca155433551778d421ada8bac23d063d45ce306865ca2e315a4324516f85ca0a6c170516d8aaa0c7a8b5c1d30bfa13c28b4c29b0f19459e2a0830aa2cb183c3c65163819e02628b0c1d3056d457e2cc83590ce144d619b82a3226a454a7fec3371ff9454e19b9152a2bb04747fb4fd386623f4a8adc2eb0c514566834855ea28f19b433785e5228d14f629e8482a2ab17ec2b59154a20f15a4883515783da099a283c61d03da141c3c1c78305bd455619a864aa2a70a8c18c4fb38b0e3eca8a8c7670c51453e8049076a29b0a7c182514b8e0a175a8a4c2230409451e2aa8316a28b0a2c1bd514385460b2a8a0c15d024544fe1928237060d44f62cd855ea2771d9c38a513986220d8a89bc2a30bdd44d618e823d06c944ce30685f31f59030e04480c2a2630f54808512f8c421644334512d8ad60ccc3224fad9f5a120c29985390c8640a432c512b8e4e1d12894c52d0cb1) (ReplayFast.packedGroup 6 0x4ec633f86b6a28b0d248a253af8d6a1d129d6c15122a54eae06a821b25914ea6175931106f6145c14485bca74f0c9c3178343053e187c2988fe10c894e867ed93a0a74b155c2f753a3896a4d529d0c53f0ba60c0a9cfc4eb072d4e761e392c8952f2cd41a48a96a7174e2c04b510f8546443a9aac44726a94e6e1ab831aa7330a8c998539789461b629cac35726694e4e346912ca723161c3b6538f85ca0ae29c6c05100a61452374c1ef0dd21b0a9c5d03708794e267d7842e8403071c1005387866e45020a5c079019e052a7ffcfff03794e163a2872d072d4e0e1ed84ad092508fe11f823b00614e061ed90889fbb18d414f90bf0c3e3f729bfd1c504a94df62b384eea6f742fc89d9310a6f30d0c8a6537782a612c4248537589b615fc3b65325805e0e7c999459b8b360f6c256932b04764c92183c4890a820c1a9b9c6110c4d367e6cf83ed1b354dc63778254a47312c40a99238a6df469c0c045118b221884288535b8b2e4d6a9b6c69323e94d6e1e8935aa6d707a428853698ece4c429b3c3d1080d4d964c78325129545f61ab917c9b433d141f78da09fdb15cc7f651698c2645a29b1c0e501414d862b6876ca6bf08b414b438b87160f8a9aec07105f14ce699c8af905ca2d1299cc2eb26714d6e2238434a6b3178c24b5357939226040f68960a2eb0d648ba470989b618740f687089e073c7c78183771d494d561e89088a6a715142a98400a6a308b417c534f8312039439f534d939e0bb44b7534b8a2e073c27c5349a68a2bec1728b46a68f2d241a48aa68a0b14143135325a64a123a9a2c2ed05d62ad29a1c04f009a06da9a0c525044e13e299fc167096241fe83f855d09252f9e5f58bc909462f6a5e2cbe717ae128c5e2533da4aa02fa99dd05904054ce61768ab2a66f0be416647af82ce12c43d79049063d4cd625a80b903694cce27e924103bd42262cd9088a66308f41ab831ea23b432c22c84a5223a1ec2386c239053e07b416f8267200a1c32997c51705c6189a996c6191f363f6c818853b0d0513c62b185f909e10ba63dc87250f661c2c174837d026e0b82995d32702ae4ca6248849308ce0f84018532788ca0f7c24753118c264c42992c5e90abd494e2288072a06b163481a50c58646074c906925321894c8e197828b046a439a990c327047243843468682a63f0c9c32287a11fb60d1c30c86830a76448a987c7a10a764c3a378c6f10f55448e8919030a41b0a74194920ca63b0b9c30986268b27138c2c953158c624c52919c60d246549b609d926c8ed717f43b54f8d8c323e3297dc0c725f5196e192865aa57303e495c476580f61d9296dc60d25b54a76067929ca41f04dc0de52038b06483a303c607240546ee29b91baa32f18fc8cb5317853e4c5a97ec13d25f9407e027901e84b304f412c5287819a4a1a945c0cd25154a161e29284a63704ec08851c5818e47128fbc21123ed44463079110a58708ac96152a981b64aa2960c22525814636105918c89ef15fc27b52198ade486298cc22703c11a7609a869c8f1318543c4477d8b161df2937c67925c5482610f9208a4b3037c9374103808a040a90fc0db24b1479e31091e69ff300fc7fc4f8d86a2487c7c65317846e0d44181531589b63e9c83052f3854e4bca989d0470e36055418e531185d6189a862c5f721894c3e7ed8302890f129c243530d8a5a14d48dc530b845a01ca984c5950a251c263c5870905bd13ee30284fa8af315e432a50fd833643f2879c0df017e49bc87940ab801e02aa983c50b07694c1607084272607068c87e53018b1a16f497fc54b0869002601c872d0d2600241ca400381be4462000c0010006051a97ec2b3022d4bee1fa91c4a5f3038405f52f7845e3f32047c08f011a157a97ac60525a54bce1528030a5e3020c05052ef805e0782976c58d07a215cc2af51378c7a44da975c33105da438488a9110a15b0c9485652e982b2055482052e7a4ee037c7c852e5936626ac25189bca5c715c40fb4285a09a1af4054800b024909f6142855504f90b462ba82d0a5c31ee483d52df8bf6452a96ec0dd21f94b6e2f9914a8f2f08e43cb52d98b12143a96bc3ab0a323e2a96ac13523a54b4e2b784f8821303c408841078212041a968c3f3259f01dc9674fbd8aee3ef2967c0c7012d4aee20892baa59b070c0f7414b8296025a943c07b250d49360d4924ca59710941d952c99d0a1b5c0de52c7827603c493652c5886e0ec2961c4f50a553eae7d58442a583142c10152bf81e604d435a81108ecb033420a847d01521d9425552bd81a60fbc04b52af82764aba95dc3bf07594ae609b8fd5024d4ade1188072a56b117c24a418b831604ca959c0772563031c05452af81e649b2956c3ed07294aae1c3847507594aa68e0835724b14a9e1158fe8a53b40bc395929ca54b03f409752a388be12423f6c7ed0fd601ca950c5970cdd4a7e11882faa53b0fd41ca800f012d475e02591d6a537005c00f8072a533005400e8072a52f0efc208843ca52b0fd404b529387160e92948c2310a55021609d91cc8107020c042855ea51f1a4c0038110a51b13d41d2528b882a02a2944c0d7019a3722922c21f24894a1e20980a88d2b00d434a5285870e140c1d7528383424462940c4210852157a93fc323068a1e3a93ec5f30c89196e1a382370cb549ee30c834b05ca)) (q (ReplayFast.packedGroup 6 0xb7c1be812103d215bc498892d037a1b54349862b0a2e146c2de8fcf17f2112c890851288af163c17493f117ba115c5f9856f14a242b49bd90df0512145c8d1c4cf0b79115e08e860905d213a48d1845708b22fb42389205092a054c4e851a389b2468a9f8c33d28710b46190832505a14e7e193939e8e0b11649d345d78bee175c3c587050f2a4fc2168ca5105a2291a9f8c2b72696189a9cfc5f322b61e5429acfb70f461a0c29a8644a70317ac9f8508b8c7a422a992c3c5273d45ae2bb93249fdb18ec7f65035889640d2233c56f08cd28b630b940e880b15cc20244bb89764e0233ac56722d5177633a85dc8f330cec0ae831d0bbe28b43cc51f1809247c2811c5df2045437e85690df26f5500e2919012a8030a7ca0090d08bbb12bc9de864d0bba17642a99212a77b12bc2a2854b2437484c2f1848ea3bf12dc8ee438b81160e2a8c4c44f0b7d46060df84b72155459e6b290aa9fdf19a47f7866c8c070cf43014bc38cea42ca2bac575277928f6037803f007a0be41634a2d8a96195246bc153036115e607991808a1308e418142e9a4de0ba2185d2d51c5d0ba6a0c830b0c260ba41a88509094240c42bd9403053e15e446b84a5284228d48c491672835235e174850909420d4430990310af6500c51e90bf0e2a1c2ca1189ba86170d4430982e9206214ec185941905d2142425083510c2640c42c1857b20c2195c17e940b178628b446c88d7254642b49958153051208ec0fe836304fd459e385921a8af350648ef82e98f661c2c1a8829f0c260bac16f81e90f623edc85f916705d2195c17e94410af20b4432a85450a9a51142fa85f713de201408e8945037e062439f934f234e4d74781828106c151169df87b2a88318048b354398ae21d528b3d16728330c9ca0c5167a8721ec47db82e906a20a7ca2090bf146a1164252916702823f140df894aa8870e241d251679f6e413c8b354418f623edc3d98767217e50f44f9543f8ece50f2a1cc7b11f6e50e485f8a3ca87b17dc8ad54398f623edc22f90bf287150ee191896ca8734ddc4a554378b1a10ca233c58908cd48862de84010a2e4882a1ac5170c4945662c69158a2cf459c2455421a8421422892d125226119461d284708c07180c32854338bea0a7c17381d3241a0ca4a038714a63b17dc98e5431879a3ea2a17c767243550b622584b509ad50ae0a081b09faf50442538fd6a85308c42e05427846247a2a12d1a726c60f7421a541782a650528dcc2eb1e6d0ba61748fbf23725094190941924de505c51a84a50a115096190941924de28f28dcc2e91f7e0c841a8829f0c26486c3859419237249bc11b93171f1a3f0c2bd87b90a125094a1089baa84b12841a89423094a506e309829f28362a2aa11c613053e2a54a0dc2eb215a02e422582df051210d40f4941aa84312944d842e98642506493782e92842477ca0bc32106a21ee4392829f0c26486c38591b9282d50861748321283249bc98b8fc30f72477e5dd850885d30c841a8829f0c26486c3859419237249bc8ef8a2d05d64cb42c182df0e3e40c41bd837d05d21bea8efc45f262e3f0c3dc85090942477c87446619f861ee438c868908b2129433085398a72122aa0fcf2f1e620fcc6cc541d8b1e0a029d8d3b125a9506e2ae8280a833184c2f993dea82f0bac174837b06fa0b7c37dc0d5037a083436b86fb05210c2e22f83db0615505625892a2a827112c256938302de135aa08c583094e1982a07c58309521982a05c58528154f7e14f835127bd50362a585530b75502e2c18a828a2716242894797a242144a1ebc5850f2d027604e83d7080d0e7e2bb904700620e7c2005409a61a448a2eec5dd0c994f3631e831d0bd64bb29acc4b907b64d649e653fb8b124fea9b5c5910c424daaa03c701056d5016027804d035d45fe8bf87a6a8070d549ee45dd8bba123a185c351053e123c24a84a102820c2c32e477d8bb21df2a00c1ed0e2a1c2c16f453d8f4e1e843c690430a794fee2b793faa6c318d411b83cb26c10c2e7dc830a840b089410253ff8b0619628dcc3530b0a08e48dc53fd81460a1a9fdc5230b754e461e79390a7f302e40db4fd99fb21eca9fbc56f1f9d4fd62b592daa7e70e7c1c8415b82b60f8424b50a1865a08dc2b590a0a7e3176c2708ff905911c4e1a38712a7df15c4339864ca7db160c9ea53eb85da18349ed51bd8ada46f28abc2350516455a9f4c55d092946f62c183cb23794f9e2b5931ea0df41bc9e153e5851642b29f1c34d27b9415626d858103da41529f0c58d089216f29ecc63127b14f7e986931ea7bb1614818423fa09608fc24a53db865e1e7a7ebcfd72041486e38a921aa7b346ec2eb878d1f86486e3d9921aa37714fc8dd53d7810e02fa845c58f21154f562b5833322454f4e90f81b0a7a3088414b53cf8c72166484553cd89723f7a329c33b0ca54f2e0ae8e7aa793027c14b44678a4616f2232c341275108fe2328467047e157a9e3c57308924d9a9e2c2a3066e442a9e1c3332289101622483d108094f0688a915aa2774de489d915aa2170d6488551a38c6a0a7c30991a322b5479e25f91e6a77f1d9c8ad53bd808200fc27e53bb8b320d74338515b8c26456a9dcc44f0ae64ede1ea8406a6e315ac896828b046a4dc43d453b589b615fc1e7876ca2cb136c8b253b38ade16f47e5cfcb09f1) (ReplayFast.packedGroup 6 0x3de240ec885112a22a433b881c912b0134029888521ae222444a84a91119225644e85f3112921767c18f7d082637da40ec04d00a6435c44480510b2241c4360888d10ba0eac77c81ed0f9a0d7440e4d2f8b1a014c02683d11a5d4ca61e59202a5af160c9f2520b84c63e9244ad23310b92216442889109621f32442d329111251dc250889d111a221493788a4910b116424c888528f222a42c886c1075615fc96b8f8b241622522c8c5910c424e32a3cc5f30c22116402980510b06432c3d987510ece11dc31283ab0a2e144c3605477a8ee4ca444454778f9a12dc25888a9111a225c4485329896a1f3220fc58d0a96107c2dc4161a64e058499452a7807e4a9aa3ac12f005a0eca2e6c2350ad60d342c2863109320f343c287a90f421db47cd85cd27b91eb611a87aca8e718641a590bca207440c054547182ba4e0aa37c5532021409e1f98415238940961bb83711ea11de616b81f28d17161c14f83430c3e07b424287730ef23edc345870f21a2409c812546d833a04ca9fec1e927f949fe1a3920c8e2349fc38893228157019c34987390d5202ac1d750b98b0242e2a35c32d046e51a61a994678b0a3572330c6170cc1519624c90eea8c70cdc7e25407866a452a995c4af26554e962e58644890b186c24244978c764e9424b448d8bc6123433454018c3a50029d0c6350c8a1ea43d093a1280d1d6e26c85630eb64382848d0910611518627184e10a555116a2287a0a63f17e498f51b7846e0cb41a38d5d9aba51842e591b6a8c340c42e28d5c871b14541c683b2a1730d3c86881ed2172099aa2fc22b03c151761548241063d444e30482cf22260b2aa2dc23505164152a2cc3a108e114e67cd904308b2129429c90caa8af092c60244858afe12127d6c459094a185c7d64487879e121aa2ac0810061514e8fc91b48b9f08dc19283028b9317542e785c9064e50261a3930fa61a50249878644a8a3182401f803d059946c60a8910e9fa31824900811923623f4299bc60900de00fc01e9336a13319dc84c52d78afe4b5aa27c677215d427e2c5909ea89b146427b468d865a1e1c34690e0a89712dc9dd4fb389b23ecaa24c3d508014da69b487a6a88f157420052dd831a4b723c4c5190f112c6658c82e916b92dc65b882e916652a161938347224529fe54284a914fd4fb61a593eca88b3e6c83554418b1a10baa1cc21509e150ce1938b5ca847508c26784d11d91508e7c184d31d8550860df81b4a8372d8c1748b20a24f410c89354198c1a506258ec2e91639423684684429f67159c7d953e982ba4fa4887503587b640d2a0cc32721c21e847cd94188d0324c49e390e301ca403a0fac68103e950661a3865ca81f0d2c3bd519f868e41ee83d865d0a76467aa03c23927212df633b8b7ca7e319dc25b9098a4a714ac2e0518381e604d48c15241894e41ca814d02921c146e630c93dea0df41bc896519b86a60c9c8cd5177864e3e8a5bfc3270c8d2df62c5921296f715cc8454b75869646e25b6c0dd01752d962c184a70cb1225e1e7889696bf0edc2174b5387b612e42474abda2ee4b52537c6050c85284e30283a308064904929498b889e100a360c98b24de1b0244cc2ed0bee189a44bc58322391b065be81bf112e2dfc33b889716fe12dc3608b5f0896135a360c89716fe12dc5bd85f32132178c5b290ab16a61b042519092912f22645a9889724722db244bc89714de2d7a44bcb650c2e116444b8b750bf212940df85630b060f3c81e914b0f620c84827848b02823f145098335157929be5b28617112e2dd42fc84a511322d4c2b193a314de284c2c283332295226644c889716ea17e45b2908f894a424a44bcb65112e2d7c7df8b6d094a44045a9909b16f5225e44b8b5320a62266a0b8b6c912f18141d18577224a49045b68b6508b20f3c2c184a90c2e225c44c86590f62413c3d1848b037e05049f8908f03014fc608e8abd1f76284a9f2c60d0cb14f2e30284f8a7630c843aa521d8c324872360d37716d9004636086e700214e4e03b80a6a697010402680df2615190e2fb87010ece46bc9a5931c83f301f456181f9159a4e4c57e93b103f22b349c98afd0ad217cc9e08642a7631264575815d282a25ba922c56f09f249147a7539b86e23cda9c9c07d15864dee19d943883f301f456181f915fa27d42f993c1225948162b9844f0b7946261d184028b870cbc2e14799a7961e628aac67f0d9e05128a1c23d02a24e6a89ec573266217ac38d908aa277047486fc609059d40861718fca9f9f455419a81d3280e1e9a7e5c337023a18248a149318892163484f492d847a44f2383c4590946408237fc0931f91175e1c9810d08e1065e0cb82808a6b128c883451b8ade4fec2918fca88bb15cc8c4407da73e01f222dc0f30d2901f603e926f05d22a9c9f28a5080fb4e7c03e4457864e14d2168d393217d01f617482d100fa17dc170d26f15f907161e6876c80fb0b44174926f17ba24b44988afd038a2fcc302856f05c2116c22e832305d60d0c14f861300f90b8619182f505d60a7c31a82fd0c26175c19f8cf2838b0b44174926f15fa0d0ca198a5080fb456c89d87950f263edc37f87070d060ae485e82e100fa07149d842d185d60d0c2c782e9053e184c22b85f10bea4fc45ee8bf305a22944856828f217e0a2414687151fb61c2c3b3871f05c2)))) (q (q (q (ReplayFast.packedGroup 6 0x145c68590e10f521dbc27881cf29424d220f7c339031e21f444085470bb60c8432781f91691065e19c8d27031e065c3b58b48832f0ce40c784e31686138459e819728f62d1a0cbc3390b6a145c270818f167a17e42b1947f123e0a2443d887f234634c46858cbf19aa43846a9821503861ea43d5876f0e4a13bc1bf83c3027e035c34886eb03de096c0cb8360867313840c78b3d0ed62d2419c8517106e0c8487087a90ede13c40e78881234617ac2ed8a070b6619d455a82cd02f230323b5c339031e281c41b851709c62d0c2708b3d168e183c3b5891c906f0ce40c7888109c22cf48d185eb09ce176c503945f05922ad457b90b68673138c0c78b4309c22cf419c88158a322d1a19cc18f10fa138459e8d2d102a2d245038837067232f40e9891d867a2ad219cc4e109ce51fc0f28339123a0d8241bd1a31a0e063c44085eb0bb6349457b8373297a0b2240ac18f09c22cf42b185f9102a0c8487087a90ede13c427781cf106e2fbe2708b3d234617ac2ed91f31f322ad241bc3930aae151c0be8d57183610241fa8b14832f0cdc0cb4815831e21f44408d2503f30c9ca488b08832f281c0e98ab4831f063c0cb891f28fe153c270854709c613940fc90a9245e0ed41d284e109c652ba0fcd4ab031d065e0c7819705122054190883717de0dec39087a3234651fc65584e10b66341ca4b833703f23eeca474bef832e20dc1728c2e923f138c27382210405216648f80510a9e15641ab9019123d20de40a8197067e063ca3f91a328f9063e40a81972346153c2f485590bd6139c272818f21d620dc5fc8bef10b233041b18cdd0502068405a81a70062046c0854cdda346138c7f282672946520a660c197106e30be19b81f8923f17ac48f4bf9a8a2215a5f7c517293124762ac854f21d617a42f584e309ce13947f282c5050209fc1b180b5034e06848c94837902a468c27084e7055a24745f981e5106e294248ec91d29312bf62a785470b7524760cb82ad03c6145c2fd8321234613841728cab2096074c896936917e122a601e84e709ca021c07f803090b3153c2ac827f04ce34b20c7c18f032e216419b89e309c22a7c8d184e703ca20dc52c4859831e205455384e1153e17e453a82d113c5205633c948a8eab19e42dd41f983f22bea133c4e309ce08941014197a3461d5467a8d0f04ce176c8d1854f0ab217ac1b1836126920b249c0947f032e3372133c755234633d440a826705ca215ca4842678bd6156418e8cf5102a138c2ed945105920b2c0b18fe504cd20560278051297d1d562a3891d15fa21643aa8933066a0cac40a88a895fb247457bcaf710ae27d4192949115852bde19783231026524450c4a4b98c631cc2818c6c923b468c2f585db1f2d099e88b94be831f138c273825b040e063c1b08cc903da52ec1338d0f064a292a133c4e309ce096c103818f06c233240f691a319f60b9457b8267067a2fe2133c4e309ce096c103818f06c2332427081ed17de4c84a5d418f985e063ca3f826703da138c2708bef0bd6156418e91a3066e2bdc525883785ca1bce0e98caa84cf17ac2ac818f063a0c84617828909c6139c12d82072346138466182e506760cdc4fa8af715e22bf411a858104ce529c379418f89c6139c12d8207234620dc6618cc906ca0c440c78cc706ea323241bc25b09c620dc0f6891d25d130be12d91a309c6330441b81ed123a46c40b1836528f2337c91e825f185d46c627181ed04b6468c2ac85eb063e0d94a608cd905ca46c457b54c189c607b41458a4a9983138c273825b040e330427184e704b6081c8d18cc305d60a2c52754bf98d20b5c66354bda8fe33a2a5dc6c103da29d28d1d457234552dea5b8d3ea96b52d464d54b9881a4002a5bcd510a063332a5acc8d0a06328a6a4cd491ac552ce69984eb1969468e2a7854726a2468a6a4ccd50a06352248fc163266120de440891f03da20daa58cd631a7a13ac65f54af9ac634f465f8cd51a92140c2758bee82c7057c0b19040902b15642f58815063952462ac85eb292140e62ac85eb09ce139441a8a67106e0d0c53a9039063d52b62a785470b76515c42554ab845e5182a4bc4e109c6525c52354a998260fcc69a54a78f464382a2bc4e109c64a42825c4e109c6293c5238a4b20964382975c10d0311412e88a911099db3014647824b1915205640a881325d132a630792ea981b33742ab8547007a05f48258ced181a294451f849920662892606cced1096155c2708547181a515c6748ca9181616c42038ce507e62e940e9811d1599515e1bc9457191552961108ff4a94717ac2ed833f294305e4166549f94a20c945c24c0d99b232ac1258c0c87fb0ff41d2549d8bd2176c238549b86664dc2a4cc5470a9e468e8d185baa92f293c28c8a4aa92b43248705493a25a1bc49915491a5d20c72a47cbf303a62942825c4e709ca412aa46c1a90259522e2a385db0c99522614e832b056d521e2a385db02f61952a42c4e309ca0ed2825c1572095520e6fc8ca2a9030cec360547d8bd6176ca3e4cdd99ba32546488373191d51fe27084e7263151f608e82cca637002c98d526b820249aaa3dc5191ac551e667d8cdf06f2325aa3bc54d0aaa16ea8ccd1990f4d4f962b5927ca5ff3c647b583711d8d44ce2a292fe9f070c9c324489588b244ca40ed26f103a2292442cdf3082e) (ReplayFast.packedGroup 6 0x153c2ab84e303524e22162cca3049a322c10b8c9d078e0b1402684e509ce010403f803101e21a5462142c580961d92126cca30a9e151c126947f0b790936026804101c209341148072849b138c3518c9b07820ff4602803309c2139c6488bf928fe07947fc8c8f055a3234068824d192a0b14621813d022e1acc1084bf99922087427186a319360f0402584e109ca0e941f283fd180a11b4621947f027a323c0688f9e89ab055c26a8ca495fb4d2c64841e384623fea04cc3fd0b6a2bf46028c8f01a2138427283a507ca11b4a2b8c43192204f404c869f0d6a045c15681e318792bf627084e728be33b226ac18f09a21352351c425200113562368d8f0082153c2ab854709c6139c2728407098e3ebc2178c3b009a01fc8e080310bd217ac0c8818d02150ce62a78547295616fa0abc18f02ae1a8c0c784d109c610348008339098e135248ecd5108263512468c351023115e609a85788d47138c20690011936104c20b8c9d1942138427283a507ca0ff460292cf0d3e1ad42368c4303024b540cf8c5e82af055c3518765a496326a351c18f09c2139435183fd074a0f9437991c518291bce27084e5074a138c223900084cf053413346a3a496063c35180a30aae153c21984e10ab217ac27385db15fa1d94629945f02da05eca438cb51fce345c18e88d08d471bcc9258d450eca363c1f2816d19060f1c06686a28de7492c69f4157831e055c48e86f295fb05dc3b2491d89a2247255cc193025924762698d5288b704d422d46ad8dd61ab2366c47d08ea1b32379c4e109ca32741fe83a5180a0f948e241578de6055c64f46f382ae063c2ab83a70a9e028c21c84330eca15642f584e109ce176c0b6948702f605dc18e8d1f18ae46cc27084e703ca234465c41578aae0e9c2a780a3087210cc1df818f0ab217ac27084e70de6055c3b2816d290e05ec0bb831d18fe31048da81e518ee234615a887f95722b6419689ea8ecb155c270854709ca101c1d2415798ea055c0668c0500ee0fcc9c541578aae153c0518439086601042a385db02ea19540ab88d910fe05344d4415787ce317c0b88c430aae153c05184390866033427384e511a2055c3b2849925aa4ebc21e48d18aae153c051843309c2138c035805111a214aca5a476582ea325446692e928651bce27084e50de60f941d246f3877e033421e8741209a4a1a352c0cd09c6400420686a3887a1a943a043fd89c213941fe464d9aaa350423a8c7089df0d4c08c44d59a9e104c6a143e7809e040443f4339882a105c69f418f8de631440c78c81067205ac64c43398d4634e40c78c810c9a30c43798c51019205cc0b88d131826247403b84ef05ff471c04a418f8d46135469b818f0c9a30c469c847d067217a42ab8141092a01ec3798c510a9e151c2718d35080210d494584150eca1a9c4d18b89176e15f436581b502fa0fc41f381490682344c17f9314867334dc609864d02820ce4618807b15fa34e423e84ef17df48c40a34afd982619346188d370986492c69a94a91a6622a620991c48c9b193469c86a3898a34f2326c4d51a6a193406b8afc8c9b1a8c635864d009a1bcc62888a919024ae457ec18f19311a8e26a8d35009a1bcc6288d37007a03f457e90411a7201d403f8c132952034c04b86a30e964a5c9258d3289ab133c69e418f9a6e1bcc62885570bd215642f5854702ee05ac0bc81bf092a10246408d13031e0c7426a94a9133a34f42668d3908fa0c9c5a74b7981fa410257ec0fd29192bde02688a8923b093c1268cb328fe338243fc4e709ca00eca2a487b844209c47fa48378436475a40ac27325051dae1f980988de70434a4e44f18aae151c278469186a21b02327c0d70379193627184e508ea0edc699421180920844347410f81e6043a26ac4d51a7913c620091a689df01dc27184e52562103420b83b51a650ce60788c8101ea03e46288c6b007a013c8784267829e41020f7c34b14b5065e2fe85fb1489063e2a385db0ca9058e06480d51851046608c8267123e526208cc18f0682153c2ac819703de258c14383390232058c8d185eb03f21fac4b7831f05ca49ac63282dd19850ce62a7855905070134028828683df063c0b1828302320d0c56182e503dd0a0e0c783410ab217ac816419782c60d240c7411982c6063c1a48119031e0d0481c89628233063c1a0854f0ab2138c08c8fe5032d04668d185eb0bb60b34a288163031e0d042a785590672014448f828311520c7c08c4339a34617ac2ed82cd28a2058c0c783410a9e156413f8287009a22a43c881198232410405a81f9868626420f7ca1909c22de48d184e703ca1bcc5614197a8fe09fa0b1c1ef1692138459e85f9032e058c503912d0f4e1d9ca3f84e316862d1c28c860f0c4e4d1408e8bee82c7065c2d981ef1692063c1a0854f0ab2065c48f816314ce0a1c44084e1167a468c2f585db140e51fc1998d0b197e349c1b781d3194a2ad4a5182cd11520c7a0f7c19703de16cca4541ef83de065ca3f8a07031e138459e91a31a0e32f41b381d3123a34920f7c4e31686138440a8b3c832f138c5a184e1167a063c8d18197102a341c1b68ce8832f063c1a0854f0ab2099c13f8a6702c721f4440818f068215642f591e5063e058c4c1418f8a8e176c19c864d2346063c19c81ef032e349c42584e1167a17ac2ed8b4915fa)) (q (ReplayFast.packedGroup 6 0x26409341d581e2018c02d80c503aa494409282d7253608b4682847519fd0756031805f00ba1b1435f86c30dc21b2c39b82030436350c65a8d1708fa070c0a483250646075210dc007070e0eb494284750b6a356a101c007190e4aac641418f80c601fc026803b208217a42f5811f021609cc0c780f100c621ec026805b018a049410182dd05ae33ec11690148407332416a8cc3045a4a6a0c7c06304e6096c0be804d10f6139c270931900ba1b140c7820319920dac66342038076031416e82d7261633ea0c7c6eb031e0dac65892cd1991063e66392cd195d0426031887b00b601740628cb9199e070c08480bf04b609cc69582dd02c71ba40924109823e016c02f8007081a109c212864d1a82049c1c380998d861cdc1d640638eca058c026803b00fe410400383930bd2176c08d8470800f0264126813b006a018c0c78d8f07ca001c1fe87650406086c16286d30daa0424605883718290b1604c818f000e0ff40318765202e093210dc0070de6063a101c099000e018c0dd8203043616c4425421b840602640318df88407001ca2b84cf1ac5042681786b317f1001e031818f1b1e155c2a38407058a042410180071aa233a41f382191a0d001e10180630856001c10e821b19b110ae10183c70855001e162824d013210ec003926c887709340c782c50132363c09d83e50d5e10ea101c54702120b140c78d8f0aae101c35282030e960f9e35a804b077e0f9a101c06309c6139c104820319a50f9e04c824d02762de422d8c8907ce31ca3a5c6a50a8e0424162818f1b1e155c2038099049a04ec1f28041013e3fc460686ae8d6b492c6a246af806a0f1c22287450d6a4a3a352c54700c604240c78d8f0aae101c02084e319ca354410d809f1fe23334024843b07823ebc69f443b8132063c16285471b1e155c203824d02762de422d8c8507ce31ba084d457058a0264126813b006a063c27084e3258614ac0358209044a042480086a308761ad434986a5077e340497e8cb68d4b093465a92fd19fd10ee162809900c6063c6c783e50e8a10ac22283bf19c60de467f442b8132018c0ab42c580c6026406b80d519c9042604c8063031e363c1f2840d02121d1421d81568213151c0c78d8f0aae101c04c824d027601042a786b5249610cc03f8109208109360c784e31f5e063c236809918a609340318c490a8e153c1bc8c4b28ae16f2126c09900c6063c2368c49049a316ca2b8379189509360c7846d1b1e0b14625845104990b16031818f08da31241bc8098849b0f04031818f08da312410d83fd17fe026402580d51b1e0f940dd8041049a30740269015045231141258f9f030204dc9358c3e849b063c23680411fe2311c2818bff00c631246c783e50a9e156427180a3259e097c140869f105a1b9c03991f70452070c6224063831e151c6c78557206610ac0ba818f07fa11b46c783e5013201042f485eb00c6035c26a8d4d18aa3214026807f010a410435d810b0e3a126c23e8d4f035204c2031c42b02ea063c1fe846d1b1e0f9404c82c518aa31041268c1d15aa1abc826874b0da206f4031843d0d4a104c6294ad5831e11b42719287088252e4629424d89ce138498c818f08da0b1462283fd18aa093404c887b2696311c6258049041604fc9258c5310830efc9b642c5831e026402082c5009a01fc9639040858b10ac0ba80e509ce138498c818f07fa026402082c52616210460984e709c24c640c7846d01ca0104985842b02ea31ec1fe8c850bd6176c166854f0aae138c9258073086608bc1108c79190632242098ad4982703d49364841813204ec6158c21186a309410a924b1866012c1df8b78858b026409d804f00a630bc957818f1b1e0f9404c8c6d183e0efc162442b81ca139c2709319031e0ff423680990082153c2ab85eb0bb60b3c2158c1326964c2c26a804f00a610cc6178c3b18da307c6308c6908260ad44204c3ba55e0262618c333093d30be04c84d5255e31ba614c3bf1d09304e0c7842b013204ec27384e1263211b493181170d6a0ff46098c239a020dd468d4c13a3ea0262215c18f08da039404c8041189e10ac027930b24bd10ae04c818f08da313c61f925f013204dc0c7846d07fa31540728d8f07ca01049a5930b00a6314c1df842a981b13842738cd3263242d240ac0df1029301606f930297f34c6c04b4b7981ea1a5257ec04f16f11d9606a80cf18151a8e02580491995135606b9268885730746298c55058b104c36c424d806a00dc622415799ca0de4680409989aa134c26a8157031e308c12685b328ae02640c784d502ae308c236824d28c232446478219193a0364621813d006a139427083a5009a01042ab854709ce08941158c8d187a0124203807f006203c408986b71d0a492c215424d899e11b41264267868e1b02126cca3193a0f1c6218267180a034c162824d027a2bf2126c24d191621ec64680491946085c01b80410d1e1acc35191cd18e91a8e43d8c8d01be013427384e5010e49ac0188c5f01e247c416e8815192d0b162a785470b79099e621854f0a8e099c09e8c91269616f2133c04d09ca139c020807f006203c46218c9d1946093464582c501b2323c43d8c8d0386099c12d86a302261ac434c91f70ec91a8e1568ef51879099e02684e509ce010403f803101b617a42f5921f01761a8c133810a8d47) (ReplayFast.packedGroup 6 0x10440f90cd080a35742c18822887710ec86d883e8877109c00a85fb066a10ec413912d03a61e9c38091af103110ee2fd842721b6524c45a43b1884e212217bc33122450b6614d801684b320440a18804849b186419393de83e70104788401b868e431200ac2d908b6005424b860524de24240e9860903e600fc020806f05ee093400d8edb07ea3b6200dc03b007e01bc17b824d1b19005616c81f30ada116c2f88609002a006c278850d0f423e6c3d387670c0a18341d8862908763efc12c450d9f761914196883c88770054318843b0b060f2c81e888b11c208dc6a5875a887710ec00a44f188b6181430485f105b20ec4278884511de3eec19a81d30f4e1c048d7886a89e300f401d815d0302131c95143b188b617c400a801b03e651943d4876f09322254302860905b2210c47083b10ce9116e00d845b0be60b64278912c88b710ac16c926f03e6005447c88e9079a129422c845b114208dc1a383250d0e05043f381bf21a5116e00a926f085623e447484a508b6006c306887709aa0d2c42a865d231e4c72278c45b002a006c306922888b7145c21582d924de006c00a83b111ba23e42f98333225a1e843d58f9b0e4a40f443588cb0fb210dc22580b9096a0a2498043b1808200fc28b84fb24de005400d860d03e618c41d884a508b2426c48484d90bea21dc174834b1142197426a87b322d221521d8c041007e145c27d82d924de006c0f988e111d217d422d886709aa0bac421829b09323f3a16cd26f003607cc00a82d91022126444a87fe85b30b64302842b10010b66937801b002a18344088267100217cc7df842b0ff618242c187ff0fe212a4198914a8037006c21389068037006c9378920803707cc2b284e911ca0f9400a85f9101a006c84788f48037239430b803d0036117c7df865111a618242c184a9280e21420f9c1f321b622f20f9c1f321b6109c45a41f3a1b617d426c80150c1a07cc3c987a10c520b8c93787f711823eec1d8883e83e722bc00a86311f361d3481e88ab1f7e22c40f98459214e197434b82d910bd13be173829b056d13561519336892f1824300885488b7005444582e910cd10ee44382e910c510de1a582c585d60dea101c7a70ece1894309887c802b005410190db1189080e00a820324de24ba101c015058a23f424c84370406215a21bc015124e109c48685f5102621f414d82e71f9d109e01f80410c0a0e6e2b784fc858b005422f93770fd5005e26c9064802b10dc3f1839b0f960b1421380150bba1f9c9cf87c6802b00f401d8017002a431a21bc2c5289510ae01e80412139109e26384d31fdd0ff61f792ce87cf0f9c42882e510e90f9e17582ed10710ec601e80410c12430ca28439b858a1bdc262915e858b00f402085d90bc611c2133c5630ad6201212cc86b108a0b9c47a424d90ee21541738920843701dc06382ff2725080e493887d266e01f415188a683e722bc25288b083ab13643bf86ed21cd070e88a862c831f06fc0d941438bfe15d2085c051009a15742a9828682131f5425487d081331f4425387dc80ff057c155933080c71ae412c405581420602009c05f000e033c064806300fe49745fe85b510f6306c6048099182a0e1c28180131802015460180f902120ec421b92508213026460a84750986306202ac007013230541c38af7260a2ffc60c8475258a1a72009c0cf00fe018c92e85b5183603245fe887b1812026460a850300aa0134935801280ab001c27084e3007e240c2758c068027004c01e8afd00fe033c03180c917fa21ec604925d0b6a306c04c8c150a06001c27084e328fe301c2758055034e26fa02ac5e10a9e15642f584e109c6304418f86c1137e06a405a867109de2a62009c0cf00fe300c03180c917fa21ec604925d0b6a306c04c8c150a06031400385e10a9e15642f584e109c651fc60384eb0026042c608831f0d8226fc0d4867111a22cda009c07f019e018c0648bfd10f6302460381c3000e49742da8c1b09d62ffc07a8099182a140c1c3805500be00e427084e300ea004c33f89bf0e721b3c0d492850762051c2518c1880ff01fc26a8007072613c203fc0c900fe492c619800700c616d461c84e709c24c6461284eb007603142718109183e247c6138503120a4c2c61582d7166d042600380c900fe492c619838700c616d461c84e709c24c6461284eb0076017c062804f261601cc6158221184e140c02e872f073101760e1805f00ba1bac370876303e649c4173851e81331094a42407f80fe176c0038393009a14342f4847080ff013401d807f2082018c43d85b509ce138498c8055018a17842f584e30132049c05280bf04b609cc3c88143290a0424926818f2776329c65a8cb10232140c133410981e2001c2ab85e909c631746308c6318da292c0e1838723ee1b0424a81090dc9063e003814309d601fc0628127017e018c052803b10f617842f485eb09c2138c2ed8afd249a125c9dd924b0232063c62c8c4718a62ebc2818bde831f001c275804d007601fc82080f100b6017c06280a107ca478c1cd80068287018c2da85b71ac5049e22391a68217069c13980ba8213001c01c84e109c6070c275867d02862f7a04cc06300fe013401d90410bd217ac08f810b02fa139c270931901e2042443d805b00be0314003818f017e1034213842503aa3344665838708ea))) (q (q (ReplayFast.packedGroup 6 0xf34324903b07f11ef63de8335065a21343ec86c08fe7081c01783b4802b005480a47f1802a21623f7c0152655058600a81608fd7005450947e7802a44f23ccc0150f311f8e00a91668fbf00548ac439f802a0e7a11fc015047d1f6600a93868f5f00543d747d3802a4d3a2cdc0150b351f2e00a91408f8f005483a47c5802a407a3c8c01526251e3e00a92f28eff00549854765802a4bda3b1c01524591d6e00a90488b2700542c94755802a408a39fc0150e7d1d3600a8d648e37005438d474b802a39ea091c01502451ce600a90688e6f00548234463802a118a38fc0151fe11c4600a8fe8806300540184073802a01ca386c4a925c91bce6d2824b1dbd1ba600a8fcc8c3b012c30e46e1819e483a36ac62f0eb51b3e0158fd08d8f17ec7e7406d869e01b2037c04b00dd1b1631e892c8d87158c98f46b98bf652220fcc34b03f10e362a9838c8d6b0d3ca00440b826a102a165c0e105951abe19993e483e719cc0f946ab818e4e4a352c609226d0b2630482c8831b063491e46838ae6488229ec6330a7919d63048f988ce318cc9c8464d8bee45a231bc34b2659006633b9180801f00541178d64801341f4945400587de002434f8097000a003c00c461d81ae30a21d6c13501e611d41d692568bff4d9419383331275174675a836f1e5916dea2290ee8aeb185ca0445598a8a152c219451f823a1f1227dc8a512460ba443c44f1827e18a2274ce610826399226ac053009a3b0c6e884131d7d125e49890e3045e11242b983d1278e10040728393000e422c14b42cd8c120b3222dc527200d10ee00a92b680df0f0403744278192304a1f5c0c920bd0eb635587370152003c1d643e9870e0ef41cc42e7878600e406b813f0d1d0b3e1c392ac8597109405e42c5895226b2133c7670e16184c173931d05be145c9b5420385360b9c12c414382863af41b68eb082870de49cd406f806e45ea020c609054e0b3a01fc7191f861a243d584890a66192201ec015009e01ca01dc015023a182416592010bda408a00cc03907de0f0c88d4015802a00ec00c8427104d006601d8015105e00f42fc801500762064037801903fe050c40d83e908ae1e54988403b858a080c40683eb007a00ec01f80410ac21b1c13343eb807a17cc1a28327047200ec93e87a70f421d9c7ed830305321744a2883e785c618a2162c20302861fd2101c14304060d141a4885a8407109c145803d0666050c1018893292a216c175889a8407109c11a828b007a0ccc2b5820324fa4384483420380761e843d58fdb0e4a0c0c1bd829905c651420a1c4d5007500f601d8609007a00fc860926f1142050c1928810828749bc490926f114221dc0a18015106208e43418fdb0e3e0d3c1624143a4de0054418828b102101b630e870c807700ec428926f007621542f9806d04061e9c3b38142840700ec9378855225a1fc20a1d311107101b601d88510076145c1f388490286215c00a801900de146442781ff0a2100ee0a1801500da01bc17d803b106a249c17682030a2e0f9c48783eb1025102622c84888407050c4938203084e2432101d26f028624bc19885fb040643821f3c03f008213ea01dc06f05f6102401d8427120e0f9c00a803b105e0fac406403b866217ec03782ed007613a487087a70ece10ec28b852b0c4e184431093f10fa510ee01d82ed007e010433b8edc807700fc020843b09f610ec176858b0076010433b922f1e7a368c45a83f51e9510ee03784270a5618849f887de881349bc204842712111026937892105da01bc17d840888571d9c2fb82ed26e510269378015106220441f5c015007e0a2c0e990b11d9d0fa60a18015106a145c28c85111055093e7858d95049e3b521d8c239217109662fe916083e715c42c585ba83ab159c0ea414384b210ac1d8828b0876125c30693e30f721c940a18855147a0c8421b8876828710ec0a181f308b621220f9c571276210ac1a68259092e18349f187b509b2159c7d48571046a0a2c3dc87250dde10ec00a90b1007a00ec1bf8255037606241e4803b0082102427883eb07d207ca278c33d107d125e21d83b11242214422dc33d147910ee12c8015216210ac145834d046a16141d88631007e0cbc9f5843b0c2a248431b81430ae2241c48985670e22074c271858903aa226c7688ed307920c3c2af443b885609649f583b127c61ed437793231242050c483425988760ec42158811147a15c400a82590fe220342fa860d21620bb49f187b30ece4444313880b0a2e16243aa443b87622044406842b069a0cf43f883210c1a4f8c3d88fb70f1e0cec3fa442b876200549378830880b0d4c21d43b1884e10ac1d88497002a1fbc40b8fbb0f4e1d9c00a8fa1105d0ec621583b1100a1fc419890e10f423e6c83587f2876310ac278840507623eec3d08f9b20d621ba202c333046a1614202863121c21d6c3d487a10ede3e6c835937107d23ec441c442b802a109c26a842b0fde209c40d85f927ce2062215c405084e13542b48585085620144498235065a116a215c40509aa15a42fc842b23361fd2215c5f909b218242b490a110b610ac30c83552862223a286c60d0c5113c62fc85fb0761125e00a860d105d101620290db0fed10ee11c9466880b10ec304803d007e430420290db110510162b5832d046e51a4202445b86a63572202c0150076) (ReplayFast.packedGroup 6 0x23e677485031e2923d6236817d080523c616e82d71e6d21de72f8e4f05a6395a1bbc37710ed23be2fd910691d3400c0a3484990923c5a15fce0f06f238aa0e4c2bf0391237609c88dc81030204050457988ea15e2472c12f036123862a385570801208e1b68e98858f0b1c7fb45078e6e208c1c842c78a0e0b1a46ec2d70019234e117868491a3117c99391310ca12316251909a910f118c462486390c6221a316c2e5163d18ae31585c50c59233e467836d06f23aea467cf0d06de3a7a0fcc1f912e20d1c4c148cb8c0a5162462c60528b200c2460c599050122f619889e89173394c78f82dd1dd522d620b92fa872300c42318390916304ec09f8e24915f0cfc0c14887910e37ec09c8e0891570b5416e8e90914f1534a2348a58b2e10d421883d9076d228620b8f3e91370b4c72148638276218a449c21304323a22447c051044201ca445c03524b5217e06b885e910f04f409d81351c8d220e1e183988d0b0134342487da532028243bcea11e160dd47834875a3a211c2438c8711f0a0f047bc4871878e0efc7bf486f844e08b4163485790ae371c0638d7e90d721ac43780d3019a35a2437cd87018e373a435c0cf01ae03246b6449b88fa126a433c1370f09218e09f81371bfd036e02680db00e5217e0648df290b7089c11682cc90870474421915c90b3045c03786b690af033c0648d6a90ab070403948519e0e3a841b78f0e909f0be416640ef813603ba426d0e10bf24682425d2f1010601a43c7437785123e4c1bb83731d6121267a483791d892116012812e908708a486f483780a220da41fc0cb01a235a241ec0d5106904a607981289073098410d438fa2420ecc1c78470906f1e3c01881c721bd20d609d8fff022d20c606a80d11b010406080812e905f15cc37a482d85ae21ca415cb7306862cd21f4d1db07d102ae0228413077e02aa414c22103fd070e2f9833105da070c93e400d84be00321d6c4170759025655e8094904f209c4148dad07da36a2414c3ef07e63dd2413cf731b560fd47c046f39bb6104c78a424f90ba10542088dee800b0f0c0024249849e09243794823873a00c240fc4b32541206e19682370ad64e94181481981d610ea40bc56b28d5204e2ae8555095e486a00ac04d002920461f683c301a610f43a287430e5a40bc7f99294901b155c2a7843289eb13d4977928c90170384026843a900f03cc9284575853a0c8c2fd85748ebb1d9c44c44798eba0df409b84788f332aa414f8ab68d0b037c039452f80a2089403942838a9a1514141427983d2093630c82de81330264972419795760a6c581412384f243942af406d901628440368151128901b6036926f148901b64a2824d101628441ab89dd00da291c500906b0f66161430c812314720d0431881bf14621164a3189ef0bf60cc414d852f2245048e4058a1100da291c4038fbf0d0a4a8c0918a29143e12841908a310b06185c3cc8a450ad2452c0cb87d913dd1e663cc880b80da2034523432b8bf60cac8dc47af8c1a2262283c2a503c109364088a4500da291c500850713de065c1268a1106620b941a5861914860bd478f87af1472202c32e84a514611ebe40387af12892046500806d148e4dec40845078a0e01b4523881194220ba4521406d8cee01b23ccca11100e1e62283c2a31ffa0cdc12091b483e717cc5bf406d80da12dc4a2406d90222844500834314860bac14f912f148241c44a2835d13ba160428386b500da145c193828903e62912408c94506b641c225ec4bd23c1203652182e91401202e3d98767066e3e844f7415f8556057c18c480986961864193829f100b18dc98687a11f0520061158231059915662ac85be8fff0b8c16641b9825e06e23fbd38d122917ae1a590d5281d083618e91f90bd60aac3ef416381f2051a008c21d2871003610680110d52029c005800d02c51ef620a80ac8f0b031c83e86aa860b17541824775879a519424c922a8403087c10042ffa56601dc17f4703889a493a339c22f04423d3a0e2c633038919562bb863d0abe090c8b580308c8f3b9c77185031d990bce11482f28c030c9c1a390310f623edc3d186470b963e52279c35b0b1612dc33743f98696418219ec4f70eea40f201bc3f9122e180401b85710ca900de1fc8917006e0cf44264037806e17dc488403786420fe448b8037006a13cc15d829d290113ce1fc89170e061bf43b78fdb09e62404859833b10121b0493f8673123513ce01c8fb110110fe6404856b07f2233c01980370f0a1ea43d086ef1f361ef447887f704ae13cc11b82350b8a17ec360882916ca21349e2891a89e71ef447887850f521bbc404856b07f2233c019803704ae08dc11a86c110521ffc27993c520a2246a3ffc785006e1e9c3808035109a0aec14d88708f7b1e143d387010f521bbc404856b006600dc22f87bd04ae08dc36093e9109a21c42fd91ae8f0b20242b5878511e21ef43ff4785901215ac3c286c1065a1ffe32285f312211e164048fbb109a1e14279c337023a202401c8035093222e419984f31c5a0e8c48044f38ac6438484084f28feb057495a43f9806600e43fb87f5117215a47df83f911e11fd63ff844907a21fdc404856b210a240427987610f4e1fd2279c037007217e427947ff9f7e23c23fdc14125691fde19988088feb438432489010932440445c43f98932)) (q (ReplayFast.packedGroup 6 0xe1c20885bd088631bc3a08503209a333ca52887b04b602b461b4c85898a3562641c4e109c652ac673929106f2340a520c3ed0889139e02884e109ce4c645204c8181da1dfa520c0070726138427194b1148121f6072887c98ff001c1de83c31a7d31ee25484a5119931e60098c9d01b2323a4f3c9e7235246aa63bc06b28c122e62c58c6890ef2d1c1a18b8285ab21dc16a88b8874b15bc2b983a48b4f16742d3808298eb254c4b282eb12d531ce2b7933298e331c43098619139d31c64bf860d13051df63be93ee98df0efc1d7912b088531b675282d71d2531ae77b88f11cbd31a62e091e90b7d305660a8bac98cb183490b862896870f0c9c284449473184c5a148b985ba3bba169c2d31172396416b8ef084d31614134445b94723c3c77482651bb507fe22d81fe98c7153485d4c3b8b7e17042c4820488b7116c1034217843a085c76b42d391720b541698e4c98572a9c61d8a728e3714a48094407a3da101c38d831e95bb183430c8adc9687183c5a14b3f819a10542204af794a60bb45314add8c2a2cfa316cc2b15ee18b244dc89b1c8d07be1a381ee955b2ab41758adc98572bdc56b4abd85ca0bb4593478182ce30aa284c34d0f023e749ee435386a62af42844c5d8be648a23abc4590ead29fe1e78fb294fb29fc25284a714f916061758c5c838b136c2c081c498c3529c0364c5f8c9a1eca623cc47155e0bac57347a58c2e1e9230dc61b0c222fda62ec34906f5316e1ab933e94bf0d341a58a5e98b317cc2fd8adc98af17cc837430797b22be45e38aa317ea2d1499c830698ab0d242c0915698a70a2c11a825298a3113c2b98406989f0eac39e8777083a4ff42424c4785da311a625c58f08b91e061a687808f4b18643d24c498be62bec2fd8bfa928b0f344a24c4795ce0b945984c45846a0952621ca2105d227e20fec23b03f931060db8101036930fe2f9862483df0d340f747a58c1a2c9a182c60d0c2e2d9a01fc5c9068e00fc3d290090609244e4898be0987b2acc1748af8987729941748aa29783506c5e34b1d963a2f0261acb9705d22c2a3c1c4a925bd0c1e14d878284cf0a6c1334305860a0c1a617c577185d1e0e30f81ed06921e0c24247f18fe20d5c5bd810b0fcd1d661e787590e0d30ae3f8807f06ae30ac8454c3385ca4f6a615d45d185530be1d18605266530ae1f083df021600c2614d0e10c8a15ac0364757879e1d5a3c6c23d052d1d2630f829f0f1914861e385210e921112613c63705ca476246ec0cb11b930962a585530b71107e20f94369843208c7c7492d8b5e09ac14b4763925a1d8a4a9c2ed05ca25fa3b1c9530686254224ac7630929302e60583270662259a294c52900e5307e2a585530b79208e2a685550b790d9e1b38eb310463a8a60ed0251e160dac7874a4581fe00c20cbca45032d306e82d84408f6f11641e787b6847f163c11f4a438ad6290a0fec1fd050130662fa8c10982f17dc6084c1596ae2ea41748b1294db2a7c5308a6d05d22a6a608c60d23fe189a606c5f50c4d2fe65fc89cc981750ec4c74c098afa206e2b591b688a73edc3d1881a86e7114c03943698b4230221b3c37306d20d9c74b43739e060dcc74d4c098b56301e07392f0980717e48a54c01879e1d5ca0846839f921a0a5ffc34b16052dfe2d08b7e97fb152c2a985be97f3263c17489808bd70bac2f54b73966a01f45b94be98b12494a2ebc00707ea0fb460b43398a9e151c19c85b885773ec42eb82ba97cf18341a3829d285e3e825bfc5ab0abd2de62b9809d0ea92cde2b58b3696e3160c96d450f8b12149c2874b37846e424257ecbe916e22fb257bc2eb05da2aaa56acbfb170a01f45a44abd9f864b8255dc04d00a610c2189c2ab06261f7a54cc293052a01ca525c57327c1291e7ed83450a11291614f829d155d290e2b1806c948335244824a3da1da49da13ac4131bc909ae13582750abd28e671c825d04c23762518c07b001128a66dd825f1c85287e8688ab0800b034c002400981ae0022386c40d0e191dae069876a942701ac17c4a118c664ed2426c56310991c0e2c687028f7b03343de42c5894e0b12167c3bd059d082e10591c88d9f0cdc3674a0189664d6a094c1350251232e23088ca89eb08ac27a49ef87a64fca4f4c58d21f5277606481bc8eab17b43aa49458692516a11fc63b047d166e31d859a8f2315743c8492f9c2a092c6bc492d86920d144b8491f9c7a247c7a648519e1e394416a8f068fe7050c428450b8a161fca006cea11baa032c006416380f6058a1d6c3c10759249e06b926c92434e0c8768492923f0acc772491b80a600c4231838908e1224e30291fa842b224c74382151d2d233e4678f051e660dc4757491797ce245c25384a51761245e5dc84a91799244e1748b2c8a4b510c2928fae8a8b367c1f983f51e7109fe2a2854d04fd141e06b80c91be10ca619a832916ad072e02881cb0a0d24468ee93d2910b05cc1bb485d837e04c2127c24f110a2172487c0cd01b2376a43fc87f06462d8a47ec0d101a63c5a336c66d0cde17948b6485791fa3be241fc83f10ad243609d81371c01242609d813f1c55241e20b91d48867510c94984329207362c76383f31d89240606480cf1add23f616b8e62801b3a846ea88fd1c96003474a42bd857a0cfa47eceb11c960b5c74a48f991f23c7241fc0d5107d) (ReplayFast.packedGroup 6 0x4fc78983f5234e365209fc46d07ca08bc1188f07027e08ac76a8e2125fa1acc36991a71b2a033c0de42cf9bea37b41678df2882310446f28f4708263d02208c8a11bc210446f148a1882a2282274c4e91b792dae2c787c7153216fa5a9c0e50ee12d3606b939c96170fcc0a54ac59cca3d1c16b8efa953f376416b8dbe8b2f165c9ac848d16a52a1e22584b309ad13c627882f106f929de19a82588de315ac38186f104a5287662e86ae8df30cbc99190dd04b10a4614585cd06664dfa042c37b0426035414886f9010927667ed8f9b064e129c8cf49958a464912301c3650635006e5358b990cf2006c53590791731006e4ca8b9b14d62e645a68b970c062b148598a1d00362e4a4cac9d9132929d69ae873e94db0b9419885fb24f60dec29692230e4129ae4ca89d9173629ac61a8b4c94d72c2c4ec8b9b037e18641a589e1158a0cc42fd82e5143a1e7c9ea8a770b062dec5c349e182a206fca3149d9972e276c5a684b70cee477c8978b0b14ee2e5417589d90d69276e25b835b0cee41c24ecc325143925868f28b6a915f17ec7dd833522fd1ab635686aa8ed31da46c983791b051da66c88d9906e23602381c56b0c8919ce3398a328d1b0d2c49c46738c2e432c25284591fb10c062fb82d985da3192041c681220249bc33b867313c201b47df926f20ae20bc1ce83d118a20c0488089d71a5e16342b9863d0e26020c4ed89d913be278c12084590c1a00c436789d3066243843d382d913a919ce7df926f0cee44043398a9d151e2a7c5438a9b094a1abc3d08f9b281e2982339c82f07260f4462880930cee0c047df85670ce60ccc870884d0f521e8428b86ef1f36292c1448255046614ec389863d14d629d48658a688ce720bc1ce83930cee34bc1e88c5124de16342b9830122023efc5398a9515162a9c31e84a50e26020c12080310ce61da47cd940f14c919ce7d886cf14ad0c061808019105e0e7418084b513d20f44381926f088e2aec17e9101037e11b41db80730a4e29b46158b6b149619cc2f2885b115e25840a0868c92c3274c4f1833913bd25761df86d88d2f479c1db43018602153e937896086032e8c5ce910107a231449328e370942258c49a8635065a25744ac84d90bf2438422c86170f421a5c7cd85390602153a5d1c3d1140249946284b9d9f7e256a5b5c1ef16d50a066318280971f0ecc7aa44358b1a10d253dca7b159a2e949918a24947b4b9451e92e5058a12944d04b8da6324d441644b8b86622aa25c4c331066627b25bfc52b0b712dee0a8939496e70ccc5074b6b94ce0d0c53a4b43868e2ffa2dbc5b715cb171c7d446c785ca1b1a55ecc4314112ab604392f894831e343344a3d858a268a13dd08704f6048a489c91316d5001e00391ea8b4f001c2d3492d800e24b251cc007180d24760038b7e86d3001c1b44313800e0c4a135c00704d5041600381049097001c4254123800e048a470c00725e1195600386548d8b001c36248b7800e2dea43dc00725cd1f7e00387de901b001c845408f800e023a3f5c007279d1d560038fec8e4f001c8794713800e4bb2352c0070d49020e00380828d47001c9404693800e49da083c007020d19a6003923a88d7001c235464b800e3e422afc0070abd17be00385ee8bd315ac2b48a248bc30d349ea45db8c12076c1cd453d8a7a192a2ebc54d0aaa16e22ddcbf507562f622cacb7317d5155e0038ae50d4a1b022a7c4e50cb9151e7e0800701be28f2275c9af207a269a273c941095224fa272c60d0c2e26ba271c60d2331004e1e18012892b2af455641ff905207fa1a9c58506a5107e20f8430807f0c9c01f42ff892a41fa063c0c705fd1386193871286730c8c5f3420d8c1a28e20fec59503f902ae06680aa82af18f410641198aee1faa04cc2a70ea9004e1f780d3257a40dc2224007800e134c2688338800f001c00984cf18ee151c2a7805309ce16ea003c01318ee014c026804f000e0e4c2a785570bd213842a384e50bb6238440685b90cee21ec2628119091e19440ab85d707da05c46a781b10131055e27084e3117e22ec28c88b682330134029880d000e0e4c4708c771aa230e41f6891d1159004e0ab854f0026133c261854708aa112c2dd948528fe223c2a785e10cd204642ab85e9091e001c1c984e109c6357c6a494b1175e2f7a0abc013099e52aca56401389c613941db815710f6001c1c988e10a9e155c270854709c6004c6518c9d19360fb42dc84c5085e32842088b8d171614645c7401382ae21ec003839311c2153c2f484e10a8e13942ed80130d26135c32886770b7a51fc54c94a509d6175c1f680e502fa1dfc61144eb8aae153c2178007072634ec47084e109c61a8c6a884eb196d1a8e0038a410e8a1cb41ca86a3070e3512275c4eb296e2e8a351c1190aae17a42478007072613843518d4329662ebc5ce46a38aae17a42478007070e2d0c9928cbb122e104428c8c6e8d27055c262854f0a8e16e20abc87b000e0e4c470854f0aae17a42a394ab0b7e31e433b84c50232123c0ab8c9d19420f0c1f68a410e8a1c9c925842f19360e1c20892bb094a2e220abc4e309ca0edca3082250412138c27094ab252231e443d8007007231fc351815707da29043a2872d0d260e5409f838719fd21ee27184e5193e004c6418c85076e35546ab80071a9a0f0c2a785471a82))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c094865315f20b3c57d8ab1228629542c283550c324f544f842cf825213cc4b5426987b640d42c6887b219d04a64f8901d210625ac0948ac903be2b9c24c82cf0ada0f341348abf22862ac452a861906aa16da167c129159209a455f81df15ce0b3c57c905315ae25ac0a885cd037e4e5452a42cf84d20cec55f412982524072157c5f9185e2bb2148c7170f6a41ea134d08303be2b9c33b8afb02522b2424c88091561077ea0b896a8253077c0948ae683bf19e457c844f13e20ccc0ef90e115da4624107c33303be43845768853013e1c6a0efc56b10a61ea43d086ef200a3e6c4b581df157e05443f38a55069a0a2c11a826924820a420efc96b102e276452a93a315ad04a691c896a800b00145098de682070fa4088400580a2013c6df8a9f000a040c0ef81291b71077e08e810300a2013c54f883a8207008403582ad0206077c6eb4103800a013c6df82b3055e36e46f4817902fa05cc6ea89012572370a002c04f1b7e014c6f784751bee130c16e86b7009e36fc00292d51b7100166f9804f1b7e014c6f780511bb2083c09c810308da37b4167872b000a0b9c6b781771ba90b760298def1be601440278a9f0f7636fc23a8df71bb2083c09c861d098e3752094d18302510ad61978331129508e6612944080930124886423181ae4aba0b0c3d70159051616b8137233904fe0258039077a4b22054c47d028d005652f8a96800300540548ea10002394409d92a51c4100560008e51002a0404736401581523a840008e511e3208c42618f1b08fa08e41658ddb002a069c7878145027e06f436886c90dc605241a384aa828b00540548ea104720b2c0b08dda827f3a842238144802b0004728823101523a842618f1b04720b2c6ed80150412038478c847d02820ad44908447084a1f5c3ed89971e2a04fc78e83c1028a4b22165c0c91836277211ccf190462130c78d847d01523a840008e51081a08e415a8ddb00f6277436886c9025a03c40a342b581c202f4012812c8473103411c816180023944054823109863c6c78c847d28ea069c78780e1009e04bc015802502c24be48ef807f0fe610ec38f88f926122cbc3488bc48473103411884c31e3600047288ddb082e51d478a423181523a8478c80011ca23c5c26b80d71616193c6ca86d70e8e08c4206823903521bcc8908f1307da0f0c2224239881a04b48e0802d07661bca118c0a91d423c6478b864f0da241345858d9501ae135c2208ddb04621b641f291a68153131c78d84d11e2e00047288f19031639b423e82391c4203d409881911bb6243c03d841517de02a211cc0011ca206fc88b4145819e03240a24087827628c2000c0010472388478c80871cda03e42688f17098e3c6c23e8b8702ee365211ccf19026a021c73680f902221aec38e86b10d92134478b84c71e3611f424d8b8702c60f940a2c2391b29021e043816b1c41021e78c84d11e2e05146ed813501e6021a0a2c4d11e2e05b496e8d95081a05ac47e8e21026a03cc0a28f15077e3c641f9843d275e04420a2c0dd02d63884079813509a205b46ca88a1028a3c4c02382b511fa3c5c38881110412149435b8e85078e3c7215acd951e2e0f9478c81110d6e1aec0b786a10e3a3c2c618876a828b05ac71080f3026a134478b814502da36544088f18828b103496e8ddb1e32021e043811fa39e4b42043c16d1b29000604384c30001021e7508137008e3c6478d84d70d9a047c6ed80e1028a3c4c01c80871c4205c40b980151b2a082406786e107ea4b2436983c5077a40bc78e8f1522c60ac69538248810f021c09b80f324da474c06786b11b2a1af40ba869d08ea307478a81a10595051608f8ddb056211b40a28e210d621af440342b188ea3c541c492ca828b11b496a8e20823f04dc78c80c913ba1b44369904d205e047c6ca807725664a5420684171e26448478a411f8192047a000cea1026e3c6478b84d70c9e1b4c81786b3000239b40a28ddb25a236540b881751c423c2c079840b05620ab415a8f0705e63b520a2c1371e32193c36b874701ae068c1188145238236541f98444828b08c409b8f190c9e1b5c3a380d7081a10f41f98d95023f05c49578e2080033a8409b8f191e2e135c2508141161600046ca848108fe047c0a28239a34e376a0a2c0d7257249cc30f80f9026e193c369872b0da21b248268cef19d64a1c03d83eb08823c5423b81450b0e08e4206912107661d4c3a7829f1e260e143b6878b07da0f0c2768396823f3a8409b8f170c9e1b5c3a386d1209a035c26b83e5023e103421e84410462376a08fcf191d420504000847f09023c5c06b927309ae0b746ed811f23810b7678b80d7257249cc30f80f9026e193c36886c9209a12846788cef19d64a1c03d83eb08823c5423b81450b0e08e489084230ea64d4c453855f0ac21db208fc4d7023e06b4787885105ba3ba411182f880033a8409b8f190d9a3c5c32786d10d9239b406b92731616365436b84d7008e047c0b180010292376c1188e8504122e4c25a84ad096626e417489bc972747040d682f910a11b3673680f91d423c642618f1b08fa1b346ca86e100f223a2366c4c321563a847368f1909863c6c073813708960284014807507661b3478a4b8791fa01e404bc3f32386025a450c035006638840b88d9484630efc1e18f15085a3c4a09fc3e5045e) (ReplayFast.packedGroup 6 0x71469784bf0f9d071613a8043038a1f420fac01104ea3d9c02181f51c6a014c7b283bf009a001406682470e8a110a123c04f257e397a0fac01104ea3d9c0298f65077e01340028043048e07d42368f60848f033421f87410e8641348178441259e39fc0b88da683eb0fb47b541998086004413a92e3009a014c46c94370216066443c80511dee013c72f806b05f223c20ccc833069221e2021c01104ea010c026800500a607ac13282470f8607d42cc810b05061fac0cc87c10f921f3485687e4848f014c026824f096e0134002805303d606fca028151103a0d1c1a1888083eb01a403587ed0f86042c141880d068e1f320f5cf6708263d920f0c06900d61e342498296838b12dc0df84d6806f08d40e2401184ea0044029804d0942093c21883d709ad004613a81e1002200dc97188d8806f004413a803709f90666028804d0512097c14087c280870134002805300a23be42098efc802300440fa806900d61fb40298275009a00440f081f511b6093c0cc81a5009a09d446d8053223e217c49585f30f7e18bc028804f11da184412388ff08b2010c6a38e631df23a0423b927305b61d3a021c04d04ea217c00280510086013c20983a91cce3bf4741813707d649cc0f592c8848f014c02688db0962093a0fac1e104ea07d425e87d100a60134257824e83eb09d40f0824703ea235446685f30fa20d6c4328705111107d613a804d00a6093c25b87e50f920134002805300d60be40fa4247809a0014029806b11ce232417c886903eb0bac26a41e1802209d455d81e109660fa449541e195764b8c2598932802309d40088abb25c610f41a08d2f009a014ca1b83db0b1a07840268053286e0f6c697834122e617cc20f85170c1a1ecc3b3862703ea1ec43d186af0ff107d617187b10f463d647d182ed064e211c7e5889083c323dc45f8f5915e6197430587f6802309d49718010806f09d4971401184ea0134002834100a2013c24090730f6a1ecc3d8876704d613ec2768011006e104c7338efd05ae21e201bc05300a2013c42b8878802318343d1876f04ea0d040f084e90b0618c40298051009e21c42898037120a13642b1801103ea399c4168efc83eb0134002805300a2010c02780cd0826103c7318ef910ae3e9409c826303e907862f987770c6209d4026800500a6014403584ff0a56144428385031ef2103c614805300a200840358a4303c201b49ba82470c8d140e20985031df9141e28391948a2314643c4850788263e12276c27509f613b4491426b84ea09ac27ec92309fa13ee029804d09f6001227ec2eb10f109ae13a921904d624542f984fd05d621ca27ec56f0b060134002806900a6304426a85170b8216e42c7935e84d709d4026800500a609ac27684fb94261352276c34120e61ec43d182e3101e0e247dd889d1f96009a135c34120e61ecc3b382750c2a15bc13584e98a2e30fa135c06900a6014403585c119ae3094135829689ab3d242098f4289030d0446a88d922e61ec43d18480895b1f943e7909b0fb9124e028804d0b1e0a1a240c6af0ff910f625a87e887d312842568d2f11fe0fa44764275898a09d21f4d09b118d0e5e49988791216160c1758c1884eb19dc93783e9087a0e5c13a88ed094e414c535848109aa239c2f9860d25ae1ecc3d887670f4618a431285172026238c1ba90e0890306fc3ea4275a4de0fa41cb83cf094609d481e87b30f621d9c827923509a60134029804f09d203e40a084d50362141c93692731b6e1f94a1e851e84eb49bc1cb83e9009a013c251805100d624ac30884910902220417c82eb04ea2b12240c4a308b20f3c034804d009e01ac23b874f0fda413c240449180d201ac0df87ec890348dc0d8443d872e24cc25383cf009a013c475903d08b21ec43f4904f037e50ac24543e9a4de0fa449988fb2546057427d443b875624621f4d26f072e0fa447f88df09521f74026804f037e06c40a0815109c222421f4d26f072e01a4035842307d21e847cd87ed207a1f521f4d2a302ba207489883e9118e45dc49543e9a546108c029804d086204241f44423809a013c0df88d687d305040ae84e110390e5e02680530862236c46c8397119a505c9518109028205742708888872f0134029843111b6235446484a5072d0f5e0df87d0872f17cc91988648713160c40d43558a46144219dc2eb05ca009a173c5f30e063e8c4fc42dd981a0b8c33a42cf8cee0abe0df942c841f12bc24984910aa6178c90941df895e51bc0ef41f79e863d3423a8e5683bf12bc33b912f0b2e4c9c1da92130cde178c17a8491267251b47a18f4d1cae11d40a989b08253162c3aa4119a82e302a013c12902322be401381f6823304640ef8ae68233046455f8129041e2bec1578ac90ad212644b583271f061e847ed91df143e2952157c20f15f600644b5420f82322afc558820f14aa202424c896b15924e8c56b8583103627c2107c119157e205c4f841199562197c573896b037e054401381290ca62be416e89f10ad60b3c57d83210c320d2c08c939506ae2b5ca2e858320a6448c1578ac88233009c094865315f20b3c57d82dd0696186432f8ae713e215ac190885314aa16142e69123159217e4576820f02310b7683380270252194c57c885312d6450c0df818505ea0ddc0728b5305ba17c42fc8aed09f213f411791ac85bb)) (q (ReplayFast.packedGroup 6 0x118a179c177181e445c07e8ab9032234346168ef505e6336c656824b107101860bb8c0f00f2016402b806109be137421e86db0cf603e423bd2a518cd10f626f84d9055a0b0c21e44638cf61a6c94a844388da344221fc177181d10f60ec8cac82cf1a941b1406b82ce01aa04bc07901a6025a21dc347046e0c948de44238662226488a8fa2872f05443f8436d889e2fa422e425386da094a07bc0f701ea1222123c67f24cd08ee30c8c3283bf0f4436241598486056418d41cd8cee4b8c33b81df23be08ec2f981cd28ca4f044b841cd839a477c4c4423ba3be26320efc67723be263a0e6c23b0bba07340ef423b872e073608e8609095e091c1f4901104760a940ed854b039a0b3482c82f8872f12f44c68967095e4a8c1cb8970883f15fc9ba8233189d103e2f992252259101e04f802087d3047430484af11a10f8e9378a7314e217cc4eb912d0f4e1d9c538926f14e617cc53486110c5229c41758a5a818f105c06343db8c1e2e9a1ebc32d046e1bc21e9c5cb0b8a0c9490843bf89420c8496d42f78bf615a417b412b826e3f5409543a98c9602fc0d4842e873f15542a680e10c950e5e31f82ad02ba302c7d1943f0f4d00160028b6a872300146404373800a206218ac005080d0c4e002871a85ff001429442db800a0bfa11fc005047d0b5e00283128593001454c4283800a2de2140c005072109f6002888684eb001442a4157800a055a135c0050ca9098e00286e88077001401d400f800a003a0f1c00503c5091e00287ee83eb00143ec41e1800a1f8a0e2c0050fbd05a6002839e821700142cd4109800a1f2a083c0050f8d03fe0028790813300143c7408d800a1dfa039c0050ec901ae002875a80d300148d64053800a164a028c0050131013e002874c809b00143a54043800a1ce201fc0050e6d00c60028462804700140184021800a01ca00ec01d115631b200ec89b1c91004633b83370022162c22e4011800a0a8c885858b0ae600448fc831d03fe2e342ae935106aa0b24113829706e648fc96185b88023004430485730b1618e418a808f0e26157c1e9801d0c420e34083811d106d007631c858b0ae60c542af83d3011e0a8c002857326a23fdc16480ff044e00c41b981db16fd0046151858b20e242bc2a1866b0f3a490c2f1808d096600145c6935107723fdc4f78a44800b0074008844b0086001425281090952505c466400580860084008844f0896001401188ad09864a8c466909b11a9008e02180210022112c002801d087201ac2c1903d0f6a1cf401f92a3009a0f2c82984190216008c17c886d1e9a0bac47b404d800a00fc95180430022113c00e843900d622cc1e792031176008c17c88611e9a0bac45f404380420044227844b003a232400d905311be505c3ea40218022112c937801d11b2010c010860d1245010e25488ea80430044227926f1186112c46c83cb003a160c32b843900a6014432c87b50e7a106449188eb009e144c0218517072d0016937803f000a01a40108141003a05a446484a7009a05443ea41698042050400e88df08460574084804c8043004422388eb0042058624c8a6a80d30044225806902a205740028141003a195c0088a3d0fd205844668499089e22b20b0c01d207a1ec48278161246a1f720b0c011079e0f2c22788b280d300fc034842302c205a43f441998cae0d8a0b4c03f08460074084814109c21f320b0cfbf00d300740a08011089631ec0b0834709c223ec03488d882c322443db888880d31d5c516404f88762362026c88d09c223aa01fc4c30021001600884c3000900867df88de800b0044268801d000a00841a587c88043001400e865700421f740ae836300a6013c7b48e5d1ec611d43ea4021800a1f5400e80110c2e11647eb844b0fa100160a8881d02a60504002926f1f861eac38c8689003a0044029804d21ae113c01088fb116615a47c14021890e00fa002d3430682001489f8802800b008400e804d009e00147638f871cd203242538137037a1b448268161050900fe01f88d88047014c02885b10a25007600e8021899e004200ec01d0331007e77982d71e5900762c5801108960074011844f003e12dc21183e30c7213cc01091df048a157c2b7806b00d20a5c9f885e30bb20be402681bf009e06c44428874803f0714123801f02ba07d200fc2470022113c22581c50c7201a400f801d004601ac1f1816914820784028804d06b209f2123c011089e112c0e2824722f2083c0f04247838a07d63f487e50f924e7c3e641e18b221fa43e887e10fba1f0c3e087cf0faa18bc2bf84db046a15b424c8758838b17745e185910c720044034801d004601ac225844f0b1615c43be83e30abe14ac49694768087014c028804283330044261849103320044034804d009e01ac47687ed1256108c0d885f311fe050422c8775089e231a0ccd2e31265042e47983ab1199010e2918512802309d4029804d0022010c0cc81f5038a0f94123907103c2098c085943711aa21949cf888884c7128413184b9097e12b43ea426390ca20941a7888883c301ac2c8858b03c231a2123c053009a091c2c694370ab2042c034806b052d091e46d834d104a042c1418262838b07d40218011038a091c46d88ad0ae60d34412810b04c720341a38888848f014c0268d2f286e231c085834d10410716008827520e2) (ReplayFast.packedGroup 6 0x3d5401c8eb5026e01640de86d3008e018496482090e2211b47a98f5b09ae4a740738da4807300e4022406180ba396c236811d1ea60f147af8feb253e007a02fc05d1cb63ad409b8059037a1b4c81786d10d7a4ae4928800b9cfa002c0b88f5b1b4a4a54022405d80ba217475a8131254a04040978e2f1cfa03c409d82cb24da37a406b80d5034e3d5c7858f510722174202cc0d71eae033c06480591b4a049c6f4405d8202217475a92a51c5e103473e80f500ba4a947178e7d01ea217475a89271ead017693680599a52035406780c91e1636946f491a7243e0fec1ff869280af0de4000404588da3d4a01ec3c7001e3d7a019c55511c1002602b803d1a2200cc0228c4d0012319c26884c31926348423a92af1a2a032489084251859015e022805d1899011601e8442806700f46888033006a0bca019c03d1a220114179803325d5011668c8033192601140b88c4d001208c463340459a3200246338c7d01f2015c616807b0089015e0198c930012319c63e8d1901ae00f468880570a6e14fc02f8079181e01643658d1d0c9e49cc36886e300c2345421691211a42103423e84ab1f1a0522030cd190066324c02b80d70012319c02388410412036a02fc00918ce03e402384df09ba19f402cc6d30066324c68c80570c9d00ce68c800918ce011c02b84df09ba016463e80f900be303c01980790cf61ac40318c2d01ba008403091cd1899018e0048c6701f20112030c4dd09be0024633805918fa03e402f8c0f0066011c03c867d0dca3464069805700e208243478063078e348a02fc05f02ee313202fcd1d01c60024633805918fa03e4023805709be137401a8111048e1aec03a871d098e348424d83e50141017600491cb18cd016602c8d1d0012319c0b58c4d01e63464023805709be136c069811f022230b435880dd031a1a64010825b041207c434a8cc5078e14bc691405982da303a022c0cd007a34440048c67008e0114206841322423452022c4df09ba440a01ec04509ba13641cc805d1a32017c64980eb0042082401e8c4d078a0ef402c8d231a2a1b941b992a70dba33cc1108cac80bf0024633803d189a03cc02284dd09b249b402f839880bb011426e84d9110500f602284dd09b200f469183c5073100f602284dd09b20e6426f84d900ca0f0c1de8d191a2a01cc66d803d1926016407586e5254e1b7465681d7049610fa01ec07319b60174616880b007901760398cdb0012319c02e81e30a5e33cc46e8cc480bb137c26d80e7181e0174662825f0d5a07c202ec44d260e00bc96040458e5e1ca439886eb209a1aec022806507860f141de8d191a46345402e8cdb00c2313403180e101ce30b460786ab2566096c12f840d0a163312030c6bd00c1018e0048c6709be136c0f1852f19e61de466240618012319c930840b055a0b9494f8cf280bb01141e28d23078601cc68c4045808a324c39486bd0012319c0318c4d00ba035406b811500c2336c68c8cc518fa0e440a28cf280bb018c62680390e620024633804700ae019c104805d19b608641098cf3195a0b0c17d405d8012319c02380570e6200e4033820904c6346402e868518590176396869f0e521ccc01c80a71a2a017407283fd181d029e26e84db08260eba031c7310d760024633805723a501860678171181d0176398872f0012319c023805709b61364388820900ce033406c8c2d19b6234c447808d044e348c6628cf300ba32b202cc00918ce136c1e183c5077a34646918d1501d614bc1b992a7198a33cc1058cac808b1cc435d800918ce011496a8c4c808b1ca401c800918ce011c26f84dd02ee05ac6078c7d00f203e433d400980b2018c0c58c7d0012344401c84df09ba03d40988191185a011403d867b0e520182031c10118fa324c9528c4d025e03c401680630012344402b80a71a2a51d420682cb185a069c05c8d0d02be1a5c4b040a780ae13640814063a22e04cc0c140098262040463e82f301ea029c649800919b6018c68c80d924d9029e0318d190012336c26f84dd0316064c0ca819118fa34346908c2d04c2011403d87bd025e1a9c07880fd0cfa00d462640638012336c10e8c930f8a062c1048c7d0262064c0c88d0d185a0984065807b014e1aa436f86e700c63314111821f19e632b41108058843b002466d80d5025e03c407e926d1899018e26f84db03e2097412f8d0d034e30b201ec37919e50026004806319e64a946268263020208241138c7d007a32b2031c22d056500260048cf31a32015c26f84dd00c6348c11788d300d230b40728045181e00cc03b812f254a03c41238c4c80c7015c26f84dd043a0f1c0318cad044e008434280e5185a303c022803323de01dc33d80f1025d018e10e8101254a31f4626803d80c60882004c22d007a346407480df01ca324c6168c0f00120bce2368c4c801300cc03b804500ae137c26e80091a42067c63e80f5048d0ace076803c8443137c26c82b303b104e61178068809f0884027411581ae035468c8cdb0442098a030c4dd09b2220c2688d1880af015c649813718ce04ec02cd2a51899015e02b818b18ce04d40b58c4c80af015c679813d027211dc626405798fa0184626813518ce03d402c805709be137417a82ad02620644616807b0cf61ac408a406180b6016402b84df09ba05dc68e8c0f00f201841798c6701f2))) (q (q (ReplayFast.packedGroup 6 0x14f20f9c34912fd077e937935682b725dc25484a512f23efc4ba40bda4de27f45028a030c2202f450382fb02b6077c4fb8575064e50641a389e500da19740c387b10f460b9a0efc0bd140e280c4fe86110c7a07cc4fc844f0ae6027417b89fb2202077c417871313aa0e7412093e300460b6436789e485ef07cc4fc80bd140e0bec50192d705b204544f242d9a4de1ec43d187b30ece281450189fd0c220d4444c83310a2e404c61441f3a4de02f450389fd03e6280c3088a05093227fc7df941703ea27ec34689e50b060bda0add26f017a281c17d8a051406056c7df89fb25ae1ec43d182d9021247f419082e685b349bc05e8a0705f62814501815b1f7e27ec96b87b10f46117c1a889f701b60c9c08e82e7112630a20add26f017a281c17d8a0503e6280c4ff849913f2113c2b9809d02b627dc06d83272832007c03686071f7a076c018415ba4de28140f989ff093227e422780bd092e056c1cb88b7098208b20add26f017a281c17d8a0503e6280c4ff849913f2125c4fd92d70f661d9c2c189fd0c220d444ea834d05b218a481089e4817b49bc50281f3017a27fc24c89f9003224e205ec58b0cee12f422f8fbf095e0bcc337901102b602f217dc9fd0952129418889fa83e749bc0f98a07140a0c2c1a882fb0b0627ec22589fd1f5a27fc25d893885f749bc0f98a0705f627f21a8d26f140a17cc50143119f7e27fa185c9fd24de07cc50389d50b0a0bee17d89fb061627fc502889514050c2e93781f3140e28144fe86170c0251c44fb42fb92720beca0b89fe85f707cc503889713f907ce0f989ff097a24e20f9d26f13fa0bec4fb8a05140607cc3d090430e0e24e416789fa85f719dc279893885e719dc0ae820e82a7054c10742d7837e05447e242d586762bda165d26f208a2b52149c609023a00c423840dba4de036a002c58f08ba0a4c2b98004858749bc4e842bb868e2612159cb15054f136415342b186760662153c61f04f50a86252826a81931614064427b8bfa170a01ec03d04f507ae7b68ec906e200020ebc36703ae07ac1b783791e110a0e4d38949133610ec4c64281968620aa135c351262e3ee43bd426983a61d8438082ba84bb087c4c842519cae3ac49398e78848f3d2c7a483f31b4508c67a68e7908fa3d2a116c4d717fa003c61242299b463d2c1fa8f3c844315146d08f3a843f01f44c141d9a82e28ea0a5c5850415051e0df8fc481f71e6ca1e40c9864a183481887b11f6e0c0c150913f01f649fc3da9005237e196c3c983d309e21bb48dd828b23221e7c284807b05de03240de86d10da6413436486dd0882051c21d86710296159c0ec8250843b0bb460b4219a746020a109d00d0cb9082e1a582eb18c907c619385f30c6a14c47f0927c83d70b8c190837506cd078e4bb82eb135d069e19b816b034d075e1b38f0306d60dc478041a78546444a0cccb2503270664596897b03262cf416793f100322ce458d85d9161e128c84d93ef1675064e0c984a512f62ce484d85f3161e113c2b981a716364d9c9d1809300da526c53041a7a07a1ec43d186af00d90666a0b897a832b19dc2c584af1f7e4044951866f07c20c4405ec0bd06bd064e9378b3a8317077401040e1823a0382023c135008d03861518ff7031603842e0880105f1038608e82a321be06241648b52818318f487280e1101a03020c8ca4f05162a920c5c2a3023a3fdc86f8229020d043e2ae824304820a02076c0ed0ee1011e0238035021d061e08e85730746404c44985db0b62027401840bd8cee15742a58005059201c4a0680bd0a5e23020b1c16f063d057ea14836c8293311c2188411134505160a88184824b04944cf412786762e2c99c4125803612944cb412384be219a08fc1eb1bd5045619b811185463f2c42182f8820725344a184a5128103ce2b38c0281d70d4414f86191009039e30b8459224e1e84324852d0a664472071c677213d037633b845c81b70cfc4f3801e81b30ecc28a40c18182163432540d194523912006c8630019032e31a8748814f18649f640978c7609a203ac327233d01ce2f382d680cf0a9c14140338a9a00ca032c5f709dd018e1a58a6c80c319dc543405f837e2dea02ec6330eb1016e2f3884a807f00fc13540598ae61002022c2d518d500f62148123073e1a8a01cc4c709a22d7a00fc0391d6a016400f40399eb6131c7ae84d11eae017472d800b1c5e04d401a804700721ac435b86bd0d921b8c350869d24c211d47aa81bf038209d4104804502da3694069876b1d0a0f1c01e82b11ebd01167ad8f5d0016017472d8e7d030e11f40b181491bd20bf48e0840d068612ac0cc8f508073017472d800b0615007e02e8e5b00164abc717400b801600e42368f53001605dc6d280791eb6018402e8e5b01f201147ab801f0d361b2402f401f80ba396c94a805b01a2049478580451eae002c02e8e5b0722013c00f40618d7e1b2c02e8e5b01f201147ab800b02ee369403c8f5b00bf051c23e84cb1eb9011600584c71eb6017472d80451cfa03e40058f5d08fa05dc04b8da4808b05ac005403982d639f2005ceb500b2017472d81371eb6002c7ab846d1ea60f0c1f686d9007210341c28387171d00e61e183950e561d0c222400b89863ad402c805d1cb604dc0de86d10da61af4817803924e6002c092403980be3d7402e8e5b08ea) (ReplayFast.packedGroup 6 0x28cc0538b26834f030c1ad89ae82e70d64061411f8a460922061c0c30cee43d426182c9023d04c64bb939f130d047e06185990cee150c2df88b90b82089413f40c38cee030c25b857b037e135c6208aad25f2035642281b28187513c061867720e212bc2a1857b02e6069c09883b903ee3d947b58ebd1cbe04dc06a8fc11fc63bdc0ef83170932113c7b3811f12b903560d3867703ee3af4a2790710b1604c472f81371ed615ec2a183b91eca12bc06181730002037406a81bd0dae0c5c77b8201040a3b840378f6e862f077c24c897312aa07b44cc41f7a89e030c3b141a78cee131c8384173931226b44db895b134625e41dc83ab069e3d920b7c32707610526061835b0cee199c0a481310a5e18842dd82f500c20ee463a81f682c710b42a784ad09220e6422685f7053618cc22c870882931344061835b02620d6433386770a5e18840a4818d034e058c17a83b9049e18b40fb414983820bcc061835b06b2199c33286770c4205bc88782f5045a05cc8c283b90292093c316823082e7058c882803882df318c80785d682c7112c452405d80ba25fa061c57b0cee1794061825b221645d48ef90a30266058c18b8175278a05bc0b98c7510c6379c75887851b450c5e96e8c050fe5058e06193c505e9030e22d80c326ba4d7a061c62108b63f8c2f2857b13b6030c33b81630b7604c463a80451e6e379c777826512a1058e22d86770bca170c26580e9052e08bc2eb8163062d116e33b845b0fe6171c2e1c5c30cd9171e33b845b098e1fca22dc6770bca15ec4ed80c30c420bd48a4845b20e2198c25785c7034e454a2e3c67725fe153c4ad849901ba25522e1c16f228d01764a4805d12bd16ee19b80e08a5f14bc2cac9db128115ee33b881e8187030c884831e8a5f276c29781e389ba25dc4ac89af03c6315a297c5e5221645d419b815102e60bd424a81330cee38ac8e58e56863b44b4199828b21910c4630687a70f6644a493e425395fe08ae00d8b55063a2d441158b59062217e41298fbf169e0ca62529232863b2d541888a090ad60c74304822b16b217cc129861906960ccc896906327aa1ea4360853b0af61bbc291844b27650c765048ab706223eec19487a700cb1c043b38065263a073c28b92f484a70c445aa85f3169608ac5ac80a7141109262c4856f0c0a4fdc9e592090f2d08ae4c2822b097a2d3a115c4b7003619dc167912f16961b0425183ab07723df20b5c59502d60454575416b82d628fa0bbc2370ad60cc412986b882d70ebc198816b0f4e1c0459a829b05ca09645f18a3f075e15bc5f586af0f4e2fac1d7833114de2cd20b5cfbb075d049614d938e801705dc08e817902d611b4263800b037e4a8c297812509a605ac33584c709a242642f28665063a08ac2a6800f0b7108ae269816b09a2318c18e412584ea06fc09284d10806134c2e1822b104e09242dd45c389a2049e26985c0824b134c26884c71dea100c4138125024e3d32005c4d30015046608481188b7722f418540c3847a030a2dbc63d02a204140d845b1864e2dca2cdc363116e0d922c9d26f21d1049e9378126823349bc08c42b5a4de0ad22c8d26f1781161e9378c488ae349bc2dd4559a4de30522aad26f15a9154e9378afc8a8b49bc6154307a4de0c1a29fd26f268d14f69378c3c8a6f49bc81f4531a4de2fe2297d26f181514ae93789e6865349bc1944529a4de21fa15ed26f0579149693785fe8a3f49bca4f4515a4de502a288d26f2671142e93791a48a0f49bc82b4503a4de2eea27ed26f17e513ee9378b4089e349bc58344efa4de2cca276d26f165113a69378a9489bf49bc52b44dda4de26c226ad26f151512fe9378b62897749bc5d944b9a4de26a2258d26f15b112b69378980895749bc526449ba4de2ea224bd26f178d124e9378bd8892349bc4e64489a4de2e02243d26f16d112069378ac088ef49bc4514463a4de227a226d26f1375110e9378bce888349bc532443fa4de2c8221ed26f169110ee937898e885b49bc4e44429a4de2d12212d26f154510469378bfa880349bc54143ffa4de2a9a1fed26f17b90fee9378b8487c349bc5e543d3a4de2eb21ded26f14a10ebe9378bec867f49bc19f439fa4de2aca1ccd26f12d90e569378ade870f49bc5744379a4de27ca1bad26f15e90dce9378b9086e349bc53c436fa4de26721b5d26f17410d9e9378b1286a349bc5654311a4de2d5a185d26f14450bee9378a3485ef49bc4a542e7a4de285a16dd26f13850b669378a9c84c749bc577404d809a517416d831f07be0f841558022848b0b2412241d584c6135a071c44f0b16037411780e28253204c094405da4de07544cd805d137227349dc8093293617e489289c083ab49bc16c89a700ba26e41a48235139a15ac145862f079641540ea89c70c422df216cc05d04833efc4dc405da4de01744d389cd066609048c390e109322704880899a848301744d387a90f4240147cd8c5520d6271c4e781f38cee485202ec3cf00ba07569378349139a15ac4e78c7115ca029a02ed26f051608d41a489cd0ad618bc1e79055138e096c33b854306be49bc4d781f3046a27342b5828b066618bc4bf861f0482269c2c383cf00ba415424c89c71336500c00889c103aa009a120d26f0cee25fc4e6856b0c5e125c90a899b128a271a02ec4590b0e128c02e85c70ba6)) (q (ReplayFast.packedGroup 6 0xf0c80d414b8b16037422780c30ae6038c8c58a010222004484f85171ee637b44268415082626d47bb8f7124320eea099c393109a0e8c4da41298be604cc0a585730252113c1ea93b70126004400f8175028e08fca4d8962829704cc4cf8b7d029207344b941339f7e04cc088814b0f423e6c81e801a829704cc00885f30e0624f2099c1110b0618342278573276e4704a249121049e128432c87b10f461abc0a54121892226e4090899b0ae604a422783d5012e273c09984eb0f621e8c8709085138104864dc81210266007c4e784910ad20f94a0981110506160c2488337004e042c2728782826700442484121892203860088195003d016602c8403071a0394447403d97fa42140af403982ba0132017c4910cee00bc21d84ad05d6052484c80c306b2137401e844d08b218cc1a080390732058c261921905ee0a9c16d4039866e0382017c6770b160484259905d089600e403085d9045a00a4016802f0016246ca20412185fa04440f0836f092200f433b824904fd00f626e8677018618e423d8b7d095e07dc99384ad0bc618840998597277a0ed4247842d022208b41d5803d1cc637bc7bd8121093a1d7c26886d313ba3b020f0c0c30682137433b843b0b16038c094845d089a462c0f084591402128408883cf05ee149411b86870282001414fc1e1089e0a5c263809f030a23d40c0427f89ba12b41a182db0bea136417b90c51fba0e6422c83e90899092624884dd0c22030c1a0843b089a12b430282eb05ee14942b68237217e092438b857f0dde146c2164249853e18d412490bf05ed092625183cb0e2e1c5438c873d0e161a2416f870703d20d54216937507560fc420c420ba846131426184c71d8907660889125137a26cc22c90130a2e28f44e583ab1f15044625c89a70be604444c980111f461e9c3b3915b12e9044625c80110ae6113c4d389a10c2212e408889ab03b24f8c4ab858f000a0b2426285bd2262145c51e8c3f0ece0c42088c4b90cee162c06e811102ca26920ecc7b10f4612e42f98703127d051e0a381d90022293c2f982a303b2293c00885e924fa1e9c3b385f304910766008820b017a0d2c0ec827f01960b5c510849922e220243d08a151f36017c83589de85af12d44f493a3074e277c2c2867284ff28ac829924114421ec41008c6083b3032c0ec820b8be6004405e827f24fa14b410542a3840230a413fc7a70ece09268ad80bc8457184c17585f30c5108161a4834b13c5051e0658147059e030c25b867709e60d7489780bd003208141298a15141a23145054205a73e28ac51989df0d162922100c3a31316027c18941a78f561ee47da41658cee162c917851708ba038c008884d072600149e4898a8197052c4a6858b1292032c49e80110cee030c06e834105120444036949505d602f2088cfbd074600145a9898a819725240a5894d00222504088867708b217cc7d1909b0a6a1e9c250893f1fbe44bc0a48947017a24ec26d80ca8297195c00889410c2e052c49e8165020625242f981a7127e160c8a58a432026500c28b833d128d069e0b280110cae040c4a4814b127a44041e88a4300da4b6ca0c8585127622dc49a4165829624f40b284a1226105960b2893703ea24ec0a5893d07aa1fec2704165829624f44a0857523fa24ea0a5c0110296250432b894302061264073414b8ad2004422f8165127e139c5b88948822304440a382f3034e166417984af0cee07dc0a0848d017a43e40a58a21039b4e7c115414b817a00442b481cd26f23f0c3d5927d1291051e25e8111928628ec05e939f13b6283a033c35d01850046100801102962e22008c067028e0cc41998011022227d2008c20500ce0cc419981490cee417484c89eb1456289c25080112136286a112c14920b908160a3822509460812112c14700ce0cc4199822513ea030c1ad8936844b019c19082d7066625240338147040a0ccc84d894d002224f2102c0670666165451b414780ce051c0a88331066624dc0a5c06702230c8408841478cae019c19883210296051c013414b8cae019c190814b028f051c89a414b8be60ccc05e806706420cc449b91430296274a070c4c5098e0382100c067064204220a9cb6f1706129c5b0406782a60c9c1998a190a560c84102864104021264129844f142a0c145068067094a4574171820f1416454496b420f889e019c4218407278d08160a983270666286450a8a0d112a080650794171275054e199832702a6094c00c893a82a70ccc19381cd02a6080450741538cee054c0d34201864e0ccc50682010946282c16785248403426c8cb41f38be6009a0bfc2a3066e514a047c08f02fd069e1af80c282ef3eec3d487a70f421bbc3808fdb02ee48320b0cfbb004d042e0f984930402124c51981df17b6069c5b38817151207cc2b783891762042c5e68b27135e03ac9d1816084032f440d38b6703be2f6c2fc91b9164d07ce0d38b67064e124a01cc4b303e6112c030822d007107de33b820e83bf19dc0ef8609146626bc59382cf1762069c5b38237092615ac19390bf05a21c5c2fc86ef17a212f428d8bcd14222f520efc1a716ce124c19381df094244bc5ea89af23ba2a2459384950d69077e4d784b705ea12547a641a7935e06fc0a89463004e069c5ed81df15122c9c11d8a3283bf26bc0d38bdb092645f402f8c591762) (ReplayFast.packedGroup 6 0x1e603c8b830822004406e80d304b603dc1008bab168e21dc04280b10216051c97a90bf08a6145c2918fc30ee62fdc3d584f722e22f2424c8fbf02d502165a3841100222e0c2c3864505a2115c3d387a10e421c047ed8084816308042b7858f03b60774077802108aa0a542de84f501620a4a077c1c1031502c605880ee810b009c208801117062d1c9a488771fa645348d78085024903de2088bf10bf201e45c1814705a22d1a06ec4110ad2158c5d5820117e1034e03c8aa508222e0c0a38191012e073c5a3932102de2fc45fb80b58a464bd204bc56b00220f5c62985cb148e1bb203cc115007f293c0138b4705364d242088587002218f438188af00f21e9c0868701235e29dc0e78bf1139e05440df835700fe00fca2e827d25ea169c0c040798822051c55284110b0e2d1c9a4906e807f1044008801f066e01fc1ab825b0822051c0088929124a0bf42c380270e0605440df87a70f564cc4a2e8b4705ea4d2438087250bbe0a648d781250fe6050c73c838304b2074408680f512122fc41f59247016a09dc011803f070a469c8aa80791b4500de33b8fbf137a0f3424c844b0ad218142b780970f561c943d090430f4e1d9c3d486ef002217cc84d8409028200dc4e584670a464d0414484f9039e034c4c883d7028d034e2b784f9039e163408193b318a608cc4b181570392037201bc6771f7e26f41e68499012e1e84821840902821164225858d0ad215bc3d587250f4e1d9c3d480110be618bc8b2829901a603744b18037028d037611e831f08ca260a069c67704b9025e00886771f4649f4870899f012e44044e2404f809e13442e0851717fa131c0698011003e05ec628899b01ba287406540dd8c16183484c899e81a7013c02c83e5093215a406e832109a2131c2e08bfd1f02145c0bd8dad104e0fbc42681c105fe510c4e094410265013e0dd80590512004400f81790272052c24c9171079a38ec3d087ab20861c9407b838306fe04f41a080c301ce0bb40bc8e3b006a003c268817b1f123e046d683c701a6044c02786b304223bfa09cc011003e113c074817b18a2262c09c8c248297004400f899b00220a240dd814b0f561c941c1837f05da0d044b480c3066e0aec4cf414b81c6266a073c9cf0022139408580e71372052c27587b10f4643844e09125133615a432285fb004e07d4141414b8216139412080e7802212940a580e70932266c2b982011382158c2fc90e10212452c3d4858d07a24d9c29d876f0dde024c34189488297113c225899b20a60442099c10900220444070927d0f423e6c4d98131894e4b5a084c111079e11ec00880e10e1a042493e861121361e9c3d0870120863e6c91a8b650282267c100825d138a25340bf896f0406260a084c0e108f61c344e7861720a6160c4cd914b040217e44e040e18b16030c33b810901c20d0402c85f3002249f43d387ab0ece1c9409884a3213604cc1298573089e4ea44b841338cee016408480e10262128c84d939f12e608040b28192821319dc02c81df094603844c68459002225fc9d385f9138208044cd8499229e45c2070c67700b2052437b805d0cee004400f81490dee030c1a0862f0be649f43d38337028e31d417a81e3063a342422c894f0c9a254204bc5630ad214b44cf89c528060762026c47b00b219dc02682c31f7e025c2b085690ac6267c07089c4809b1834a3881110b0605740848337009a0d0481887b10f46038c180839881c71abc0a340e1889e0e8ca244097802217cc32280970f4e1d9c2f9867722b6260a04bc0110be619143d08f9b0222160c96b921d02b501a6070856b12850166090805900d2025c0888fbf0ad203862f980110c8a1e9c3b3822b12f1025e02c80690242038404b8989273e25e204bc12100b201a407085f3012e26f406181490dee0d044bc895b05d60c744a140978ad2160c162809681c315a4070858301c63f1c1df810881c7160c2b480e30b0618342b485f3150a261a070c0e113662df40a4813081c3038417980e10022007c3088337129a4d3420740e181c20972094c32d166d038e254809681bb004400f409780224b6a034c059024211347df84dd005e0b0c0888583207a1ed4034854b0ade0bdc16d84d926c21fd421d406980d2162426e802f0586044481e87b30ece1ed439e87b10b060f2c2c9863b0c1a18c404b82db09b215942fa8fa50466157c1ef83b301ba50d42dc40dd805e0b0c81e87b30ece115406e85f50c1a50d206ed40d111e144a04bc02f0586160c90c93fb0a4610e420c83a725b2144c2ec92d3095a48241c8826f16e901a626e802f0586044481e87b50eee1cf43d885830796164c31d8631085a136c19e93290756146424285170872107416d85d7184a15bc2af83b90b1e3dec2a783f124150166090805906de11342b9844f2892025c26e8393022201a489282da80d300bc161903d0f6a1ddc3b785f5289a10b42c4922f0a2e4df417b4059824204a44cb8059089e15cc09080dd00d2044451e84c12242358426b824f0a8e312c8c24069889e15cc8718931045e4d9c072806881bb20bc4d689bd0c1a113c088903d0f661d9c61f851726a648ba02cc997089e17cc2c580c301c6037484f918b0a2e280400881330296057c310805882bf04444d686110a2e1f5c3ed89b707720eac2bf85051bde3de417782f1019a)))) (q (q (q (ReplayFast.packedGroup 6 0x8dc008828b012e073c3d587250f423f6c181837b05321ffa02ec05d0cee00bc2b580e10222013c030405d805e039c35787a11fb63e6c03e801100ba056c8cf40638a2e4c0202ec21f01cd013601780850ad6271c026898d1812273c33b81210216013c0308108809b01740734037806e013202ec67700b90136156804c80bb03bc02e404d805e02142b580e70cee038406d8063022100de01b802f010a3eec3d38701002201344df820312f901362b786050c8625f201bc085055a00dc06d8677005e3eec3d387670c1e226428b8ca90f423f6c7cd804d24fe0fe44b8404d805e26444e280c102ed00de01780851f761e9c3b3860f1132145c654856b009a01a4099806301f627144d99279220200dc4cf40fb805e02147dd87a11f3615f41fc90cb12ed03060e792f480cb15bc17f80212796089c2de402f80ca0b6c0a484ad018200bc08a8398805f00bc30c8631024a0212060c1490922137422c804d08990196256814900ca0e6408a814880cb0bdc017834b0c320b949ed82b50a9e01940f490bd0e1e03ec2484065847a0b942b7802f0696124403287230f660dec8308289085a5074060846682ab05649218155055605a20aac577013a490c18c815502d105860ab8161188e12f463a416182ae05840b7801918e9055e0ab8c7482330c8408c4157a69214440af9417188e055c0b7908f0929055e9a49417188e14440af849502ae1e9425282010562158c8a585850b060864316416f86762aa41768b1082c3055c24a851118ea0b3c316853502bf17ec0f940b78892292c37f9366808b05bc0a3811502de02cc3d38767008a009c1158a52808b05bc2fd80450682004408a82d501661eac392837b05121e847cd87a70ece1c044ed80b7007e456c53340b78bf6418405b8a630c1a103a05bc0a7053650f45408a7715422a6c225846681671abc0b04045816e4eb40598ef502a2517499f81bf13b618f416a882902be39e479b8eb1002a08c42618f4901ae05cc022825082e706a49528de712120faa0afc5a30b5a1c9c26281b4816f06fc0a884b501ee06d4952821926dd02ce05993ad037e057a059c173037e054407b84b5036a02dc059817902a218f438992a500a905e60df8151096a06d422580f7016602dc2c6863d0a9a157441183a90e22149c924417382de051c9d689db02e600fc52c8a8d05da18442074173a67e4eb40df815114fa13140d981b5119e211499e416f822a05440b7941509d105be0b789db07fd05be21284d509be11040b2c4a502c717dc919415f85ea1fca0aecb89070d055e00885108297129c6004139864604e20a4c531005d01ce15480728287004429440338ab600ca09ec6170c3504e61a58c26824b136413d4113859e2442081c62f1f76489c3d040f7896a063a077c1490ded039e073849080ff0b8429e848080db112c26192f9036901ae19f818480c719dc112405389fa0ef40e982e0802f316c1ab80c30a0e014c8a1917d072e0544998945d020603bc00b84fd077a10f417083af08b20a9a029c05f00a601ac62d914322fa0e5c0a8933106ae51740818299064208f4036807f0bf2018c5688aaf014e27b2031c5f90642018c87080bd0f4e074c3808c47056d01fe0cc80f715c501b6190806d033201fc07bd40f05ca03da03fcac720a62b4a036c32100da40a4a07406d817a01b45559053155101b619090e10f4e1c0453b82ed0c5a414c588405380d6450c8be839702a24cc41ab945d02060a64190823d0942014c03f806d094e12945d78b1700c70d2c172806321c20a243d390970e1609e2036c15106ae5174250807f00a617ec0358c5b228645f41cb93310206044c0368199014e2ed2089c15106ae014c0359143266217b414c85df064208f40898125212e07a4a3990d921c104961448062822717ec05e90e104d21e9a03fc23d00fe18f409281c480a71284035914322fa0e5c0a8933106ae51740818a4318b617b42f28321047a01fc31e82fd02262abc4f68ae3069617e483180a70aae2b440298125a056010c2d7908882271284035917d02a20d5c03f84a7094a06e405c8ace80d7450c8be839702a24cc41ab945d020618bc62d85e50532163c03f81130942402c0b5806b0942128c22c81b901722c8c5178adb054e2efa089d14322fa0e5c0a8933106ae51740818c5b024a1e840898173064205ac8708af111de2e92092d043228645f41cb815126620d5ca2e810318b6044c0b9862f02d6116483b8a25159a0acc5d2411398b6450c8be839702a24cc41ab945d02060a644ed816b00d7006c5708a3716562f4c24c86c6802f01ac00b41038bca177c1ab858f047a31cc4ca856f26761e04406807307160a1a00bc0bd072e0d9c2b6917d073e185c31881512662179414c85df06ae163c62d805f09de10fc2818459079a40f43da87b3083e005c27d8995032501ae1a5815126620a648a1832122fa0d5c11e833b01ee1dec250806b00be140a07bc34b0f661ee43858725049a0dec0f48289212d03be27683fd069618c40a8810b05d603bc26a939906ae0e5417a8cf91ce24cfc02f84430a063cc43bd847f18bd03be0a882fb051613b41a4810b05d6142c1fe906b27b61e7c3dc839506421c941c081bb1f89037649d898d27ea10ea069c4d109a64d4490385c08197081405e402f805e0b0a042c0cb05ed) (ReplayFast.packedGroup 6 0x245a0cfc00d12c10676006851e832f00344b1407d801a01f20cac00d1479064e00685068323003427e418f801a188a0c5c00d156905fe0068a6682f300345eb4177801a2c8a0b9c00d06c105c600684c082df003452c4169801a2caa0b3c00d16110596006843c82bb0034208415b801a0ffa0abc00d07f5053600683bc82930034170413f801a2b6a09ac00d158504ce0068bd2824b00345784123a286000a047c00d06c9016e006836280832c0496b8b048047061c2b7811d0c0a4bd41cd913b008216741d085e7054a008c02d808e80bf017c0174121a7560df208fc49922e2402483641198a560cfc7944113830211b42018112822f15242a885b88227209c00d4111804e0c8c24441058aaa154c1e78590819f140c1f083fd094605aa040ca91080a1b0202fc0cf03dd011602283e28037017c00d800d07a5017e040802f00360034008805f04a62eac07187a70ece1ea437785e9144a2b3400b804f14f6314c0e7800d0036181496985170a460f6c44c408180be0454129405f801a006c5d5807d1629006e017801b0f621e8c040805f022a057c082401b8102005c022801b27c5041602f80110e06051a00dc617003503be2ef85e50209033e1a6804481030204129805f019e0cac1748026819f02041298aa900be15d400d408180be033c07782530b920d1c588860d03e200bc14c81bf023a45747e2818926ba0202067c25300be0ba400880cf04d62882077cabd04a603bc08882e9019f01bc0678b9e8223006c252806f161903be190805f068e114c0d387b11f8601d202fc3670036017c017941706d611641a5861906e6052c0a0802f282e0dac0df8657093615640b2946306a1017e017941706d61294a0787b11f6e1ed4802834b061642fc129805f06e216143d6823b01460d4419b80ee819f129400d40038a56054400181bf0306033c1a080fba54a06ba067c52b001a03ec08c8507008a004406781090a2a41ac3da900502220de40ae84b118aa0f3c1ba8fb3023e098a088c011065e03f618084aa81f714ac00180ef82a206fc25a81b123f2031c0c180fd0085000e295800d01a203bc00180fb243e051207dc151030605148d38447279a11b4453400381a200341b280d101f6446492a80030a56003407781d682130044170832f077903ee06892650a5600340c280ef831a06fc5b680890c0503b68e080e18e26469a068c52b228600ba067c011017a0cbc1cf40c7889610d2061c19f09ad01de3d293fe802721ac7c08ec71bea36b441a80771c76004c2368f74815b17942f6816703f23db204bc15f0c8902560a383bc811b216c40085c080df505c0174067823a025a023c5d5032e1dd407040198bee17d4131400d805e4fc43108677059e13cc1dc81bf003212dc033858b0c72135c00692a508da041c08e820902c20bd4023806f0b5e0cfc29580ef0e4e3ca46ee8f211e4622d46cb406f80de02346be8d911b36367409b8831027d023672b8f43019e04dc09f8f3c80df3abc7238ead1d523a9c6c0847507ea006a023c1710225003601784b70cee030c0df84d708aa4fc431082cf077203ec0c08189033a068400682f505f2481c38f808d05820ab4104883f00de011c7468e8b1c8238146e283ad1d1d011e41f80ad008e031c04a80771d3e39144838e9c818f374c6e68dbb026a2162023cd7b1b0a36241e08046812b092c03b821b012a0342056ce0d1ae236bc7058e070496031a037c83501da24340de86d7021202b470f806f1c3902b60de86d30dba4634056824b1acd042670d806f1c3102b60de86d30dba1b44826825f231a1e14056892f082e35da076cd731c22384c6fe81231b61003607d802f0cee030c0df81810342019c25b84d702124fc42f282cd01da20fc90482ad033a188416783b90222015c006411190c604447578e471d5215e47044111837a1b4c3598e57081638aa084c02f0cee13cc0df80fb067e062207dc02f096e19dc0df84d708aa0b3c00c8067243e0204050802511c903be0b082f50a563c9a074c3f31e49039e293802081c3094c14e879880d7469c03540dd80d24be4044891c816b0cfc39f408b809a02160df802e803b039407480c301be11441f2802f036e12d4890801d1c6638c46da88a91ae900761ce80df01d200bc0d7814d029e008c06f80e9018a218c042801d0396071c1668160803b00741568156803b045c41a86b11c923adc6e5801d050902167118ea5255e3952034c08b08424be2030ceab1162277202ed3e300b300bc027c017008901360d9802e806f0544017c04f005e057c008808501661e9c3808037004e01344a9897f053646bc12c81cf016a270201bc085006e0164017804f01661e9c3b38c711f410166017804f010a02cc3d387670456259201bc08500b2013c017815f006e030c1a0835900ba253a01bc085006e030c176802f009e02cc3d3805902be0d041ac831d04ce254202ec16106390166027805d00b201744c3805d131a018425484a502223efc0344061805e01744c680610f6203063d180e280c3195c0fc909480b3264433b80da809f017408a8987005e017408a898d0be6013c4c8897100b204447df832913110166017805d022a013c4c880110952160c06e404f8182045402e802f0cee2634027805900c204ca060c02f0ad60212034c069005d017602e8084812f)) (q (ReplayFast.packedGroup 6 0x20e7df80630105017602e8096814f0cfc78f4097803600bc2b986f5278e027c2c684b521f6039c7d7405d8a2e025c085403f807e2b7402e409780220ab40b08569012e056c3d38767263a05a2041c2af005d01fe24c816a80fb15cc11b80b680ef0c842dd812280eb02cc3d5872502c2062c9e1807d009e04d2033c063001a18340b0840e80c7014c006816100c607240ec807f00ce01d430c940f05361ecc3d8870b1f6e45bca3980770912044485f813906a6084c09b86fa80ef014c03f816300eb014c214833909e1019e02984a500a6042c19c848680c70034017804f00a6005c02f8161008216143d2879f01fa0de2020c3210005008e2c183cf1f4e01da006c0630046014c006805f00ce02140538321022a010402987a5094a19743d8904f0f6a1bbc08e807500360f342b692350282060404981bd0516311203ac0530f4a0104252865d0f721c9422c87b30ea2029c1908479022a1ec482787670f6a4014377811d07ca061c05881810126020c241849f0ebe1b4c05c842507c601d416c40b98b0a1eb44ee85088107150429983cf01060952058c14102ea48d41e48c50814f045402987a50082129432e87b11f6e413c22c84d31f8a050489f923502960f3425f820f0035020e14580828083014c08584d5008204542434067804600bc4f080a6801b008c08a8067001a029e17384ab00fa02f2033c11500460762006c1150b1e018c08e802300a6019c244846308ee121c2788459094a45cc3d8904f014e0c8401781bf1f8a050424583cd001a4e8c00d40a7894a45cc3dc87250f62413c3d987670ea21ed439d82eb08b21e9421b85eb08f20a2414681bb014e145c902801b079a15b491a81410302024c05c8b4d078a0fda053c2eb0c55019e02987a5023a0c9401781bf00ce01f42768459094a45cc14887b30f621bbc3b38fb7227e05040c0809300ea06642e7856f01624f2c2e58299265e0b3203ac325046e159c2fa93d90532095c0e783e70599019e029810b054210a2031c023022a0722020c237068e0322011c02f00ce05ac0df8041023a3f140c481150282024c2d8814700c617e42f98be100460592031c1570e06018c3d393bf1605019e0df8041023a3f140c4814102a2024c0338075028e0cb411b80630b9617cc184810b068e198203ac011028e15ac02081bf1f8a05040a8811d0312024c03380750f42438432285f301d62ddc02f80238162008a03ac7a5055a3e6c29c8b6502162d6c053807480cf01e404a819d0be61c0c3d3876701e6018e38187a90dde15ac11b812904ae0a640e7913a80830c8419b804100f202542f987030f4e1d9c079807d02d200bc02080790c220254190833700c6019c2f987030f4e1d9c079807d187e145c26784c502fe163c1649205183e006c844853502ed03ce03c85f322b6059a05cc12106f50106020814700ce018c19b8321017203cc01784b50262298c9aa801b023e042a098c32104d6129408540f3960a0d2c075c10b023e129484a801b0f62061c3d190e116ed02e605c815316c22c142c190530c3203cc00d818716ed02e61c48c09163a2c7c07586c309322ef4a01801a8083051c0338063066e0c8435787a11f363f6c09880750082129405c4041a81e467c02040b996b601f458b40758c1a1abc3d08f9b005e3f6c3d387670be6112c25a862522b6145c03a80b905924c0203ac3e300ea129452e406780c60c84156806700f2029e2c281470b9a0d342b580a70f521ed432285c527c5029e00d82350ad60a2c377900518a6095485287ad01264b3c628869f07921b7c36a927080cf0cdc19085f3014e025438187ab0e4a0a2c2c08167012a0c84381834500cd029e2f9860d010316142f0814680c70cdc190816b028e15ac040816500c618342f98585069a448a040c0a7089616340a3856b02d60cdc190860901022dbc11b8c0917ca055c59885f90c6e244c37681788103029c225858d028e15ac0b583370642182430685f30e061ea4377802f096a422405c808116860f642189123076e14ec0bc4081814e112c2c6802f21124e8c05c83d907ba10cc21883b705260b240fe4063814e112c2c681470ad605ac19b83210c1205941f1860d0be61abc02f823718121ea43d387a1261e020437787671f363f6c14c817900ea1e1c250802f0282018a0bcc5232765018e0df844b0b1a2a3c08e821903020b74a1291a700c5029e0a3833702f217cc0b5819116ba029c581419187122c620bcc16b16de28ec1c48bb882cb2dbc51d8817152505763078178823f1164252811e82b717cc2718fa282af2dbc51d93e7166105362c1857d176d052602f8109802e00ba029c14d00a615bc0b2815d03960bac3028115029204243218723228a0162029c053022a072a029c109032205242fe81650536014c0a682e5235e1be437e815b1fb642fc017801702ad06e600286808107020c200419d80220672082c05f037100360068104819f00340674109801a0422056c00d01590256006809483bb0034301407f801a01fa03cc00d00f100fe006803e80a7003402941db801a166a0b5c00d02d5054e006815283b3003416541d1801a0a020e6c00d03f1072e0068554839300342a941c7801a44e20e2c00d041906f6006854481970034065413d801a04f200ac00d002906e6006853e8353003429b41a7801a) (ReplayFast.packedGroup 6 0x48ba012c01f055a058417a819f0a56029a00fc3410012005c1568007004a05cc0478041035606b4015863d098a48bc00f858926a60c340c7846a8057013ca0b82ad02c200ac03185fb008d00ae00d8151037e005c156816105ea39e400f82471cae379c7a48eb102fa03e4066926d1c55009615680250a560c84091802e804b002401281ad005d009615682f502c20024012825b00560164019402b9cde377401781bf035601a47514025834a00ba004c017055a058417a8007004a00ac00488150342307c0e3808f03b6006c8d380d11b2e03a47934009804a0d0400b82ad02c20bd40218085254a0174019852b00110176017806f09ae018c2fd804f008f0c740a3400980de135c03185fb1cde3a8c7298f2900123c9406b92b924e611cc0818146808700ac0128017000e010c0df808f04e6049a021c02b004a060c0c080330c7a0c3c07092a880670ab419f402b802e0ab40b082f5000e00cc01781bf03624a940158e751bca3abc2138e26805700bc0df802b1b8239cc7358e031cee033420a813b078e011a015c04300ba389471480cd082a00ac59f405d80f600bc0df80f500ba3d14030847d11d1017607a807b005e06fc59f80870d4e3ab436580a8808700bc0df8de31b9236cc9448c12806700bc0128017055a058417a800702a205cc12d852b067e04646ee8f2b1e4a105406687bd00570f1c7d54025802e0ab40b082f5000e00ac01280431842017401781bf02a2067c7988f331e5e377c019902702ea1da2021c025008601ac01781bf0366019431e80ef063d01ae012802b25ba00dc032c2ad05ea0cfc0eb4025805601bc00b82ad02c20bd4003806501be009487f92dd27ae43f40a884d704e20cfc295811900c63c9c78f8ea31e563c941698e5303a2035c1e3812b026e12649cb40258056019406f802500d60b2405f406b837e0352012c0a5004a04b4045406580ba00bc0df8101036d010e0158017055a001c4119259008600dc02ed421005d010e92c833f006607340df8c408067058417a8f331e5e377c78f8415028500ae00b82ad02c20bd4003840d0b1a00ac019854d0ab6157441180c704da21ec0cd818d02a2010c79a8f2f1caa3a941e3813701ae011e846864e806700ac00b82ad02c20bd401b8033278e006ca0f8043839a067c0df810127f100ce15682f502c200ac01b817500661c4c2958cf68067163400b8007284a469c980402b8b1a005c156816105ea00ac31e945d00660c6c18f8713055601cc00d80430ade44cc2179443234e0882019c02b00de001c15682f502c2005c01980630bf61634119855d0486208c11e80c70512037c05d8041037e03dc09780650236290c61481810f52024c3778255028d00ae2c68017000e011c2a6855b0aba208c063808910f603dc097802b0489011e156816105ea00bc0df81b5266a067c67e871300d500ce2c6922f0bae309408b927904720abc00d80c7288603b41104017810a005c1568033005e054406d4033805e01bc031801100de018c2fd801702820ab42278151008e006c2b4845502c219143d387010572043405a4017810a00cc0c08017005e4a9426181b080670174019802f010a01dc00b82ad02c20bd400f817d1bce39e475884271c5500ce00b80850066115422782ad02c20bd40b9825b067e14ac05a8e6f1d463774952806987d604dc729405d80ba113c31e836880bb16ac2d0844f055a058417a833f0a5633dc51c4017889e469c00b8085009b11b40c04017810a00bc227801b055a058417a8017045100ce042802f0066013200bc06b089618f400b80dc809b06d422782ad009a005c0354033889e115415682f5099201a49528181006602d493a863d00b901a615682f5005e06bc264844f0896469c0c2833f0c7a005c03492f90486017633487f2809b0134017884500d9002e11e941c800f01bc003805d0a2e002c02980cf0976160c10e810a8017001c28b810b00f2148c00587af02ba226203cc0070216145c0e180790ac604ca03cc5170f5e002e0608794800f0174156807900de001c0b881950016135c2da929f1d71002e02e800b00de001c0ca8171003601e415681c1253e039c7a683b9027a0bb47be80950ae2125a04ac5fb0ad2424c008816b029a452a041c1730fe502060df87f3034a135a003c05d055a01e406d800b007e18f422a85a90b3e238422a8151002e18f40df84c3030211bc236811b01ce0ee4087800700d2063c2db403f81b6054400b81bf253e00fc117829701ca044a01fc1bf01b601dc00f8151003600040b08eb11cf243dc123817d182638aa005c07900ba145c1568573089e036c037803f253e014c067800b0c2e005c0a885150cb21ecc3b380810b7e162444c8306810308bc14f403f8bf60ab403c929f0016036c00b804102a206fc22785170402044c614809f01ce1e9c3d0813d0ece3e6c61f803e801701741568171032a42ac100800b03ce247a03cc517005e505c03185fb0106013c03c8617010101e6a0b807900c5020e017941700c6145c03c802f282e018c02e85170aea051c7dd87a70f421d9c7cd87af207a2d8202ec05d012d01e603c80950c223eec3ae87a680bb017428b80830bf602cc24c94651f5a1e9c21580788167017404185fb1f7e145c0598fbf02d6185c2ba842316dd02ce0b586170163020402c405d80ba))) (q (q (ReplayFast.packedGroup 5 0x20041a080138006006c003844b0986041c2688209023a18241c78439064201bc00680010026033c0d381471f460a3c3d387ab0ece1c940128e0f1d963b041be83c100960bc44454025800617cc08e806f001a015c41a850d00fe38ea009c003041620f471e400f866e0474037800d032a02b442d805b03d5001e037800d001e1704164801b0026001c017401380de00342e082c9023a18249b1887d16a600a404692f50bda1942003c003023a01bc00681bf09ae0cdc0c081a3000d003e001801b066e0474037800d004a0b2411788d3001e075443e8181005e001e0d2802b000e004a015c86b023a01bc0068003120620d471a4025805e01bc006801b023a00ac2f685e308d2118404688270042026c01885db17d20094929402b80060474304806f001a0abc1c7808509ae00046318bfd066e11c427a802b0b7e0e94014802d006613fc07380c526ba04bc42487f3057e218c0d68173006a20d412d8ec11baa0854055403380de00342df811d284e31a4040807100a900ae037800d0aa2163c2c4802b2522020a015c11d11960bfc01580990c12063c2f7402b813602bc0a78090804b0474037800d055e03647fc884e803f009c03a802e802f1834058401590de09d43e94009889e31442018c2517fa08bc13a804c800f06a424c80148007002400f8025005600cc001802f096a05440a2921f01f6060a001c00307ca009400f803302b2002400b82ad02c20bd40e084cd0142091a001c025003e00cc921802b0012005c003801b01fe314400181bf099a05b42eb81dc800700cc00f82ad0056058417a80371e3e000c0174037804a0ab400f80332486005c00d815503ca00dc01582fd001212840b082f5000e032c082856b066a3cac76b8ea3078e085c0e980d7088a14840cc87450e6a147427f82071dd607b4280804525b6065a01bc0330056007c00b82ad02c20bd47978f2501960cd408240338056007c0128009002e0ab40b082f5006e00e400d8573013a00cc04f817502fa05eca2e802f096a013c05f80430082378c71284271ce5010e6e4826104ca3a5c9e88e908083006c2b980411b66099426281ff1c2d010606b926d255e03c407a812f1c7d00e6015801f004a00e401b8105002a0024156816105ea12642628f4a806f00ac012801f0012005c156816105ea001c7988f2f006e0f941f98d99234e05d40be817b1bbe39c471184271d4900de7978f35078e006c2b98033013e05f40bd8e231d4a00d409d80d7088a1d140248eed27a2131461d40338ae600dc18a402b8212009600f8009055a058417a8007004a163c295833f1e3e3c9c0e681d9282e074424c801b098a) (ReplayFast.packedGroup 4 0x240a3800f00ce003406d400f800600240a38007003d00360018009000e009c0af80168013000c004801b000e009c1648ef500de014c031838706f2137c306805f079a15b47d481611a1100260018007059201bc0c982010012014c031838706f2098c26f8395037213642b38235094a008c25840098006080400380270592057c07181470f5200240dc80db002e000c003806f032605ac092816f14fe04fa004c003028e001c0af8027059201bc2d980670012000c0088201000e01bc0b58125026a05bc2b190e1068a4e843d4813f0dde01f40a34009800601bc0318011040215cc0038a4301c6051c3d480670dde05ac09284d9021205bc11a80b70ce204fa003c11d00de00340038009001e004c0698a74802701bc0068007001202141bb400f8ae6113c04e803d00750026003811d002a21bc10082f9058d001e08e806f001a0cdc0038573089e02741008051000a023417c8173033e09d41b68021013e100c00480c30039001e19b811d000e112c261810709a2003c00985a50b5e0b2442d85e702e61c9c6204013823a1824003844b071e134408384c3066e01bc00680250bca0af428787f31d720d0406781a7028e071400985171439009600384d1020e0cdc08e806f001a2004a3b80250fe6088c0099097033d009608e8007020e)) (q (ReplayFast.packedGroup 3 0x137a005c003000e00341ca800300de001c006838700a6129422c8063010a006c013860d0012002c28b929f0fe60d0432e87b50f621dbc827906d001e112c86788490ade0de41f6801926fa098a007c003000e01bc006838700a61294013860d00c60024042801b00164a7c3f983410cba1ed43bb8eb90a2e12c40b884f706ea039c22a803e8017000c0378007001a0e1c02984a5079a00240318001004e18342e084390896041c06d83790962052414593290836137c1ba80a303f6002a006c02f0006051c006800700ea009a006c003000e009c0af80170006001c0138147000e01bc03380da8013000c003806f004e) (ReplayFast.packedGroup 0 0x1806f000e002400680630002002c00283790516))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27648 : (runProg 6 (evenMask 217) (s27648,get4 s27648 0) p27648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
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
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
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
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h86 h91 h96 h106 h108 h112 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2279 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2281 106) 108) 112)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27648 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4158 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z966,(R (R Z5096 u86 86) u91 91),Z966,Z966⟩,⟨(R Z1971 u110 110),Z5962,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7052 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4368 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1178,(R Z5265 u124 124),Z1178,Z1178⟩,⟨Z2304,Z6262,Z2304,Z2304⟩,⟨Z3327,(R Z7382 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z424 65),Z4673,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1459,(R Z5420 u91 91),Z1459,Z1459⟩,⟨Z2620,Z6510,Z2620,Z2620⟩,⟨Z3566,Z7633,Z3566,Z3566⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z4964 u15 15) u91 91),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5584 u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u53 Z2819 53),Z6782,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3803,(R (R Z7839 u64 64) u110 110),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4208,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),(R (R Z5135 u86 86) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2007,Z6038,Z2007,Z2007⟩,⟨(R u121 Z3036 121),(R Z7117 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z277 u86 86),Z4414,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u57 Z1253 57),(R Z5304 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2401,Z6338,Z2401,Z2401⟩,⟨Z3376,(R Z7433 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z503,(R Z4722 u124 124),Z503,Z503⟩,⟨Z1500,(R Z5462 u91 91),Z1500,Z1500⟩,⟨(R Z2692 u56 56),Z6557,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3615,Z7689,Z3615,Z3615⟩⟩,⟨⟨Z745,(R (R Z5003 u15 15) u107 107),Z745,Z745⟩,⟨(R u106 Z1746 106),Z5685,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u120 Z2893 120),(R Z6835 u110 110),(R u120 Z2893 120),(R u120 Z2893 120)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4272,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5178 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2054 u48 48) u56 56),Z6106,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z3177,Z7188,Z3177,Z3177⟩⟩,⟨⟨Z332,Z4506,Z332,Z332⟩,⟨Z1325,Z5338,Z1325,Z1325⟩,⟨(R Z2453 u107 107),Z6402,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3425,(R Z7473 u64 64),Z3425,Z3425⟩⟩,⟨⟨Z599,(R (R (R Z4912 u15 15) u86 86) u107 107),Z599,Z599⟩,⟨Z1553,(R Z5501 u91 91),Z1553,Z1553⟩,⟨(R u53 Z2735 53),(R Z6638 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3689,Z7715,Z3689,Z3689⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R (R Z5044 u15 15) u124 124),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u4 Z1828 4),(R Z5744 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2910 120),Z6921,(R u120 Z2910 120),(R u120 Z2910 120)⟩,(R (R Z4052 u15 15) u86 86)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4324 u91 91),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1137,(R Z5216 u91 91),Z1137,Z1137⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6178,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3237,Z7275,Z3237,Z3237⟩⟩,⟨⟨(R u68 Z367 68),(R Z4598 u107 107),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1364,(R Z5389 u107 107),Z1364,Z1364⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6462,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3495,(R Z7538 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z638,(R Z4935 u15 15),Z638,Z638⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5539 u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2753,(R Z6708 u64 64),Z2753,Z2753⟩,⟨Z3749,(R Z7775 u64 64),Z3749,Z3749⟩⟩,⟨⟨(R Z913 u86 86),(R Z5071 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 Z1917 117),(R Z5825 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2936 121),Z6985,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4104 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4169 u86 86),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z970,(R Z5103 u86 86),Z970,Z970⟩,⟨(R Z1975 u110 110),Z5978,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7071,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4380,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1182,(R (R Z5282 u107 107) u124 124),Z1182,Z1182⟩,⟨Z2320,Z6286,Z2320,Z2320⟩,⟨Z3337,Z7400,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z431 65),Z4686,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1472,(R Z5430 u91 91),Z1472,Z1472⟩,⟨Z2639,(R Z6529 u64 64),Z2639,Z2639⟩,⟨Z3574,Z7643,Z3574,Z3574⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4971 u15 15),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u65 Z1689 65),Z5655,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6791,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨Z3833,(R (R Z7851 u64 64) u110 110),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4233,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),(R Z5142 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2013,Z6054,Z2013,Z2013⟩,⟨(R (R Z3075 u44 44) u64 64),Z7126,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R Z303 u15 15),Z4420,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1279 121),(R Z5315 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2418,Z6354,Z2418,Z2418⟩,⟨Z3385,Z7437,Z3385,Z3385⟩⟩,⟨⟨Z517,(R Z4727 u124 124),Z517,Z517⟩,⟨Z1505,(R (R Z5479 u91 91) u107 107),Z1505,Z1505⟩,⟨(R u120 Z2705 120),(R Z6568 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3632,Z7694,Z3632,Z3632⟩⟩,⟨⟨Z749,(R Z5010 u15 15),Z749,Z749⟩,⟨Z1770,(R Z5705 u124 124),Z1770,Z1770⟩,⟨(R u120 Z2897 120),(R Z6862 u64 64),(R u120 Z2897 120),(R u120 Z2897 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4290,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1087,(R (R Z5184 u86 86) u124 124),Z1087,Z1087⟩,⟨(R u120 Z2059 120),Z6122,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R Z3182 u64 64),Z7193,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4520 u107 107),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1336,(R Z5360 u124 124),Z1336,Z1336⟩,⟨(R u112 Z2488 112),Z6414,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3441,(R Z7487 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R (R Z4918 u15 15) u86 86) u124 124),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1558 32),(R Z5508 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u117 Z2739 117),(R Z6650 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3694,(R Z7722 u64 64),Z3694,Z3694⟩⟩,⟨⟨(R u65 Z845 65),(R Z5049 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,(R Z5751 u124 124),Z1871,Z1871⟩,⟨(R u57 Z2917 57),Z6935,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z4064 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4336 u91 91) u107 107),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1153,(R Z5226 u107 107),Z1153,Z1153⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6194,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3258,(R (R Z7289 u64 64) u110 110),Z3258,Z3258⟩⟩,⟨⟨(R u68 Z377 68),(R Z4614 u107 107),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1400 32),Z5395,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2560,Z6486,Z2560,Z2560⟩,⟨Z3503,(R Z7577 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z651,(R Z4940 u15 15),Z651,Z651⟩,⟨(R u32 Z1608 32),(R Z5557 u107 107),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u53 Z2761 53),Z6716,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3775,(R Z7791 u110 110),Z3775,Z3775⟩⟩,⟨⟨Z917,(R Z5076 u86 86),Z917,Z917⟩,⟨Z1931,(R Z5835 u124 124),Z1931,Z1931⟩,⟨(R u121 Z2942 121),(R Z7000 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4116 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4182 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z980 4),(R Z5109 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1982,Z5994,Z1982,Z1982⟩,⟨(R u57 Z3002 57),Z7082,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z225,Z4392,Z225,Z225⟩,⟨(R Z1205 u56 56),Z5287,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2344 u110 110),Z6306,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3352,Z7412,Z3352,Z3352⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4697 u124 124),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1476,(R (R Z5451 u91 91) u124 124),Z1476,Z1476⟩,⟨Z2661,Z6537,Z2661,Z2661⟩,⟨Z3589,(R Z7663 u110 110),Z3589,Z3589⟩⟩,⟨⟨Z736,(R Z4978 u15 15),Z736,Z736⟩,⟨Z1706,Z5661,Z1706,Z1706⟩,⟨(R u117 Z2843 117),Z6818,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4246,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),(R (R Z5159 u86 86) u107 107),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2025,Z6070,Z2025,Z2025⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7138,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z310,Z4482,Z310,Z310⟩,⟨Z1300,(R (R Z5324 u91 91) u124 124),Z1300,Z1300⟩,⟨(R u112 Z2431 112),Z6366,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3412,(R Z7443 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4731,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u32 Z1513 32),(R (R Z5485 u91 91) u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u53 Z2723 53),(R Z6598 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3641,(R Z7701 u110 110),Z3641,Z3641⟩⟩,⟨⟨Z753,(R (R Z5027 u15 15) u107 107),Z753,Z753⟩,⟨Z1789,(R (R Z5722 u107 107) u124 124),Z1789,Z1789⟩,⟨(R u120 Z2902 120),Z6887,(R u120 Z2902 120),(R u120 Z2902 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4302 u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1097,(R Z5192 u86 86),Z1097,Z1097⟩,⟨(R u112 Z2071 112),Z6138,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3207 u110 110),(R Z7237 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u4 Z346 4),Z4536,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1340,Z5365,Z1340,Z1340⟩,⟨(R u112 (R u108 Z2498 108) 112),Z6438,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨Z3469,Z7502,Z3469,Z3469⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4922 u15 15) u91 91),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1566,Z5526,Z1566,Z1566⟩,⟨(R u117 Z2743 117),Z6666,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3719,(R Z7740 u64 64),Z3719,Z3719⟩⟩,⟨⟨Z869,(R Z5056 u15 15),Z869,Z869⟩,⟨(R u117 Z1900 117),(R (R Z5804 u107 107) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2922 57),Z6943,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4080 u15 15)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4349 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1161,(R Z5232 u124 124),Z1161,Z1161⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6218 u110 110),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3263,Z7344,Z3263,Z3263⟩⟩,⟨⟨Z387,Z4629,Z387,Z387⟩,⟨(R u32 Z1413 32),Z5407,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2582,(R Z6492 u64 64),Z2582,Z2582⟩,⟨Z3534,Z7588,Z3534,Z3534⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4952 u15 15) u91 91),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1614 32),Z5564,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6733,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3784,(R Z7802 u64 64),Z3784,Z3784⟩⟩,⟨⟨Z940,(R (R Z5085 u86 86) u124 124),Z940,Z940⟩,⟨Z1938,(R Z5861 u124 124),Z1938,Z1938⟩,⟨Z2946,Z7024,Z2946,Z2946⟩,(R Z4126 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4194 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z987 4),(R Z5114 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1998,Z6018,Z1998,Z1998⟩,⟨(R u57 Z3012 57),Z7100,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z254 u14 14),Z4404,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1235,Z5298,Z1235,Z1235⟩,⟨Z2356,Z6318,Z2356,Z2356⟩,⟨Z3359,Z7424,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z472 78),Z4704,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1496,(R Z5456 u91 91),Z1496,Z1496⟩,⟨Z2668,Z6545,Z2668,Z2668⟩,⟨Z3595,(R (R Z7684 u64 64) u110 110),Z3595,Z3595⟩⟩,⟨⟨Z741,(R Z4997 u15 15),Z741,Z741⟩,⟨(R Z1736 u42 42),(R Z5678 u107 107),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2847 117),Z6830,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4254 u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5166 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2030,Z6094,Z2030,Z2030⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7160,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z327,Z4493,Z327,Z327⟩,⟨Z1311,Z5329,Z1311,Z1311⟩,⟨Z2441,(R Z6386 u110 110),Z2441,Z2441⟩,⟨Z3418,Z7455,Z3418,Z3418⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4906 u15 15) u86 86) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1533,(R (R Z5496 u91 91) u124 124),Z1533,Z1533⟩,⟨(R u53 Z2728 53),Z6618,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3651,Z7706,Z3651,Z3651⟩⟩,⟨⟨Z757,(R (R Z5033 u15 15) u124 124),Z757,Z757⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5729 u124 124),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u120 Z2906 120),(R Z6900 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4312,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1102,Z5207,Z1102,Z1102⟩,⟨(R u57 Z2095 57),Z6158,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3232 u64 64),Z7248,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),Z4548,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1353,Z5371,Z1353,Z1353⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6450,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3475,Z7514,Z3475,Z3475⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4928 u15 15) u107 107),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1594,Z5531,Z1594,Z1594⟩,⟨(R u117 Z2748 117),(R (R Z6698 u64 64) u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3738,(R Z7763 u110 110),Z3738,Z3738⟩⟩,⟨⟨Z888,(R (R Z5064 u86 86) u107 107),Z888,Z888⟩,⟨(R u117 Z1909 117),(R (R Z5814 u107 107) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2930 121),(R Z6970 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4090 u15 15)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4364 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1169,Z5256,Z1169,Z1169⟩,⟨(R Z2212 u44 44),Z6242,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u120 (R u112 Z3304 112) 120),(R Z7352 u64 64),(R u120 (R u112 Z3304 112) 120),(R u120 (R u112 Z3304 112) 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4642,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1445 u76 76) u91 91) u96 96) u124 124),(R Z5415 u124 124),(R (R (R (R Z1445 u76 76) u91 91) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u91 91) u96 96) u124 124)⟩,⟨Z2608,Z6497,Z2608,Z2608⟩,⟨Z3547,(R Z7617 u64 64),Z3547,Z3547⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4958 u15 15) u91 91),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1623 32),Z5576,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u117 Z2787 117),Z6745,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3792,(R Z7822 u64 64),Z3792,Z3792⟩⟩,⟨⟨Z947,(R (R Z5090 u86 86) u91 91),Z947,Z947⟩,⟨Z1949,Z5868,Z1949,Z1949⟩,⟨(R u57 Z2951 57),(R Z7036 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4144 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4160 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z967 u91 91),(R (R (R Z5099 u86 86) u91 91) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1972 u110 110),Z5966,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2979 121),Z7057,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z207 65),Z4374,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1179,Z5266,Z1179,Z1179⟩,⟨Z2316,Z6266,Z2316,Z2316⟩,⟨Z3331,(R Z7387 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z427 65),Z4674,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1469,(R Z5423 u91 91),Z1469,Z1469⟩,⟨Z2623,(R Z6518 u110 110),Z2623,Z2623⟩,⟨Z3568,Z7634,Z3568,Z3568⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z4965 u15 15) u91 91),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5585 u124 124),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u53 Z2820 53),Z6784,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3806,(R Z7841 u64 64),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4210,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),(R Z5136 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2008,Z6042,Z2008,Z2008⟩,⟨(R (R (R Z3050 u91 91) u107 107) u124 124),Z7119,(R (R (R Z3050 u91 91) u107 107) u124 124),(R (R (R Z3050 u91 91) u107 107) u124 124)⟩⟩,⟨⟨Z281,Z4415,Z281,Z281⟩,⟨(R u121 Z1268 121),(R Z5310 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2412,Z6342,Z2412,Z2412⟩,⟨Z3380,Z7434,Z3380,Z3380⟩⟩,⟨⟨Z509,(R Z4724 u124 124),Z509,Z509⟩,⟨(R u32 Z1501 32),(R Z5463 u91 91),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u120 Z2693 120),Z6561,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3616,Z7690,Z3616,Z3616⟩⟩,⟨⟨Z746,(R Z5004 u15 15),Z746,Z746⟩,⟨(R u106 Z1755 106),Z5693,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u120 Z2894 120),(R Z6838 u64 64),(R u120 Z2894 120),(R u120 Z2894 120)⟩,Z3874⟩⟩,⟨⟨⟨Z88,(R Z4278 u107 107),Z88,Z88⟩,⟨(R u117 Z1069 117),(R (R Z5180 u86 86) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6110,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R Z3179 u64 64),Z7189,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z333,Z4508,Z333,Z333⟩,⟨Z1328,Z5339,Z1328,Z1328⟩,⟨(R u112 (R u108 Z2485 108) 112),Z6406,(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,⟨Z3427,Z7476,Z3427,Z3427⟩⟩,⟨⟨Z619,(R (R Z4913 u15 15) u86 86),Z619,Z619⟩,⟨(R u32 Z1554 32),(R Z5502 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u53 Z2736 53),Z6642,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3690,(R Z7717 u64 64),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z814 1),(R Z5045 u15 15),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1831 4),Z5745,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2911 120),(R Z6931 u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩,(R Z4056 u15 15)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4326 u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1141,(R (R Z5219 u91 91) u124 124),Z1141,Z1141⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6182,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3254,(R Z7277 u64 64),Z3254,Z3254⟩⟩,⟨⟨(R u68 Z371 68),(R Z4600 u107 107),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1394,Z5391,Z1394,Z1394⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6466,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3498,(R Z7551 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z639,(R Z4936 u15 15),Z639,Z639⟩,⟨(R (R Z1602 u91 91) u96 96),Z5540,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2758 53),(R Z6710 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3750,(R Z7778 u110 110),Z3750,Z3750⟩⟩,⟨⟨Z914,(R Z5072 u86 86),Z914,Z914⟩,⟨Z1919,Z5827,Z1919,Z1919⟩,⟨(R u121 Z2937 121),Z6986,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4110 u15 15) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4170 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z973 4),(R Z5104 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1976 u110 110),Z5982,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2999,Z7075,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z214 65),(R Z4386 u107 107),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1184 32),(R Z5283 u107 107),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2321,Z6294,Z2321,Z2321⟩,⟨Z3339,Z7404,Z3339,Z3339⟩⟩,⟨⟨Z436,Z4688,Z436,Z436⟩,⟨Z1473,(R (R Z5445 u91 91) u107 107),Z1473,Z1473⟩,⟨Z2649,(R Z6530 u64 64),Z2649,Z2649⟩,⟨Z3575,(R Z7651 u64 64),Z3575,Z3575⟩⟩,⟨⟨Z732,(R Z4974 u15 15),Z732,Z732⟩,⟨(R u65 Z1692 65),Z5657,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6792 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4234,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R (R Z5145 u86 86) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2014,Z6058,Z2014,Z2014⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z7127 u64 64),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z304,Z4470,Z304,Z304⟩,⟨(R u121 Z1280 121),(R Z5316 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2425 u15 15) u48 48),Z6358,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3386,Z7438,Z3386,Z3386⟩⟩,⟨⟨(R Z518 u15 15),(R Z4728 u124 124),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1507,(R (R Z5480 u91 91) u107 107),Z1507,Z1507⟩,⟨(R (R Z2716 u100 100) u124 124),(R Z6586 u110 110),(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩,⟨Z3633,Z7695,Z3633,Z3633⟩⟩,⟨⟨Z750,(R Z5011 u15 15),Z750,Z750⟩,⟨Z1782,(R Z5706 u124 124),Z1782,Z1782⟩,⟨(R u120 Z2899 120),(R Z6873 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4291,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,(R Z5186 u86 86),Z1088,Z1088⟩,⟨(R u120 (R u112 Z2064 112) 120),Z6126,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨Z3183,(R Z7201 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u4 Z340 4),Z4522,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1337,Z5361,Z1337,Z1337⟩,⟨(R u112 Z2489 112),Z6422,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3443,(R Z7488 u64 64),Z3443,Z3443⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4919 u15 15) u86 86),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1560 32),Z5521,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u117 Z2740 117),(R Z6652 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3696,(R (R Z7729 u64 64) u110 110),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z851 65),(R Z5050 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1874 53),Z5752,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2918 57),Z6937,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4066 u15 15)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4338 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1157,Z5227,Z1157,Z1157⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6202,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3259,Z7296,Z3259,Z3259⟩⟩,⟨⟨(R u68 Z378 68),(R Z4616 u107 107),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1401 32),Z5396,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2576,(R Z6489 u64 64),Z2576,Z2576⟩,⟨Z3505,Z7578,Z3505,Z3505⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4949 u15 15) u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1609 32),Z5560,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u53 Z2762 53),Z6719,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3776,(R (R Z7793 u64 64) u110 110),Z3776,Z3776⟩⟩,⟨⟨Z922,(R Z5077 u86 86),Z922,Z922⟩,⟨Z1933,(R Z5836 u124 124),Z1933,Z1933⟩,⟨(R u121 Z2943 121),(R Z7008 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4118 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4186 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R Z5110 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1984,Z5998,Z1984,Z1984⟩,⟨(R u57 Z3003 57),Z7083,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z228,Z4398,Z228,Z228⟩,⟨(R u120 Z1215 120),(R Z5289 u124 124),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2345 u110 110),Z6309,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3353,Z7414,Z3353,Z3353⟩⟩,⟨⟨(R Z464 u42 42),(R Z4698 u124 124),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1478,(R Z5452 u91 91),Z1478,Z1478⟩,⟨Z2662,Z6538,Z2662,Z2662⟩,⟨Z3591,(R Z7666 u64 64),Z3591,Z3591⟩⟩,⟨⟨Z737,(R Z4991 u15 15),Z737,Z737⟩,⟨Z1712,(R Z5674 u107 107),Z1712,Z1712⟩,⟨(R u117 Z2844 117),Z6820,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4248,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R (R (R Z5162 u86 86) u107 107) u124 124),Z1023,Z1023⟩,⟨Z2026,Z6074,Z2026,Z2026⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7139,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z316,Z4484,Z316,Z316⟩,⟨Z1302,(R Z5325 u91 91),Z1302,Z1302⟩,⟨(R u112 Z2435 112),Z6370,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3413,Z7444,Z3413,Z3413⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4732,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u32 Z1515 32),(R Z5486 u91 91),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u53 Z2724 53),Z6602,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3642,Z7702,Z3642,Z3642⟩⟩,⟨⟨Z754,(R (R Z5028 u15 15) u107 107),Z754,Z754⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5723 u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u120 Z2903 120),Z6890,(R u120 Z2903 120),(R u120 Z2903 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4304 u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1098,(R Z5193 u91 91),Z1098,Z1098⟩,⟨(R u120 Z2072 120),Z6142,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z3208 u110 110),Z7238,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4542 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1346,Z5367,Z1346,Z1346⟩,⟨(R u112 (R u108 Z2499 108) 112),Z6442,(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,⟨Z3470,Z7503,Z3470,Z3470⟩⟩,⟨⟨(R u78 Z629 78),(R Z4923 u15 15),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1568,Z5527,Z1568,Z1568⟩,⟨(R u117 Z2744 117),(R Z6670 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3721,(R Z7747 u64 64),Z3721,Z3721⟩⟩,⟨⟨Z882,(R Z5057 u86 86),Z882,Z882⟩,⟨(R u117 Z1903 117),(R Z5806 u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2927 57),Z6944,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4086 u15 15) u107 107)⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u100 100),(R Z4352 u91 91),(R (R (R u68 Z174 68) u76 76) u100 100),(R (R (R u68 Z174 68) u76 76) u100 100)⟩,⟨Z1163,Z5233,Z1163,Z1163⟩,⟨Z2202,Z6226,Z2202,Z2202⟩,⟨(R u120 Z3292 120),Z7347,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4632,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1441 u76 76) u91 91) u96 96),(R Z5409 u124 124),(R (R (R Z1441 u76 76) u91 91) u96 96),(R (R (R Z1441 u76 76) u91 91) u96 96)⟩,⟨Z2585,Z6493,Z2585,Z2585⟩,⟨Z3538,(R Z7596 u64 64),Z3538,Z3538⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4954 u15 15) u91 91),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1617 32),Z5565,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6734,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨Z3786,(R Z7807 u64 64),Z3786,Z3786⟩⟩,⟨⟨Z941,(R Z5086 u86 86),Z941,Z941⟩,⟨Z1939,Z5862,Z1939,Z1939⟩,⟨(R u57 Z2947 57),(R Z7026 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4130 u86 86) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4198,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),(R Z5127 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2001,Z6022,Z2001,Z2001⟩,⟨(R u57 Z3013 57),Z7105,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4410 u124 124),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u57 Z1239 57),(R Z5300 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6322,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3372,Z7425,Z3372,Z3372⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4705,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1497,(R Z5458 u91 91),Z1497,Z1497⟩,⟨Z2674,Z6546,Z2674,Z2674⟩,⟨Z3596,(R Z7686 u64 64),Z3596,Z3596⟩⟩,⟨⟨Z742,(R (R Z4999 u15 15) u124 124),Z742,Z742⟩,⟨(R Z1738 u42 42),(R Z5679 u107 107),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2848 117),Z6831,(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3864⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4256 u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5169 u86 86) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2051 u48 48) u56 56),(R Z6098 u64 64),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7169 u64 64) u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z328,Z4496,Z328,Z328⟩,⟨Z1313,Z5332,Z1313,Z1313⟩,⟨Z2442,Z6390,Z2442,Z2442⟩,⟨Z3420,Z7458,Z3420,Z3420⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4907 u15 15) u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u78 Z1536 78),(R Z5497 u91 91),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u53 Z2729 53),Z6622,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3675,(R Z7708 u110 110),Z3675,Z3675⟩⟩,⟨⟨Z758,(R Z5034 u15 15),Z758,Z758⟩,⟨(R Z1817 u107 107),Z5730,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 Z2907 120),Z6902,(R u120 Z2907 120),(R u120 Z2907 120)⟩,(R Z3914 u91 91)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4314 u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1129,(R Z5208 u91 91),Z1129,Z1129⟩,⟨(R u57 Z2097 57),Z6162,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3233 u64 64),(R Z7256 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),Z4552,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1355,Z5372,Z1355,Z1355⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6453,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3488,(R Z7518 u110 110),Z3488,Z3488⟩⟩,⟨⟨(R u78 Z634 78),(R Z4929 u15 15),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1595,(R Z5533 u107 107),Z1595,Z1595⟩,⟨(R u117 Z2750 117),Z6702,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3739,(R (R Z7765 u64 64) u110 110),Z3739,Z3739⟩⟩,⟨⟨Z899,(R Z5065 u86 86),Z899,Z899⟩,⟨(R u117 Z1911 117),(R (R Z5815 u107 107) u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2932 121),(R Z6981 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4091 u15 15)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4365 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1175,Z5257,Z1175,Z1175⟩,⟨Z2295,Z6250,Z2295,Z2295⟩,⟨Z3317,Z7359,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z404 1),Z4644,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R Z5416 u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨Z2610,Z6498,Z2610,Z2610⟩,⟨Z3548,Z7620,Z3548,Z3548⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4960 u15 15) u91 91),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5578 u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2806,Z6749,Z2806,Z2806⟩,⟨Z3795,(R (R Z7829 u64 64) u110 110),Z3795,Z3795⟩⟩,⟨⟨Z950,(R (R Z5091 u86 86) u91 91),Z950,Z950⟩,⟨Z1954,(R Z5872 u124 124),Z1954,Z1954⟩,⟨(R u57 Z2953 57),Z7038,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4146 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4166 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z968 u91 91),(R (R Z5100 u86 86) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1973,Z5970,Z1973,Z1973⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7068,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u65 Z208 65),Z4376,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1180,(R Z5277 u107 107),Z1180,Z1180⟩,⟨Z2318,Z6270,Z2318,Z2318⟩,⟨Z3333,(R Z7396 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z428 65),Z4676,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1470,(R (R Z5428 u91 91) u124 124),Z1470,Z1470⟩,⟨Z2634,Z6522,Z2634,Z2634⟩,⟨Z3570,Z7640,Z3570,Z3570⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4967 u15 15),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1659,Z5586,Z1659,Z1659⟩,⟨(R u53 Z2821 53),Z6786,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3823,(R Z7842 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4212,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R Z5137 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2010,Z6046,Z2010,Z2010⟩,⟨(R (R Z3073 u44 44) u64 64),Z7122,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z291,Z4416,Z291,Z291⟩,⟨(R u121 Z1270 121),(R Z5311 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2413,(R Z6346 u64 64),Z2413,Z2413⟩,⟨Z3382,Z7435,Z3382,Z3382⟩⟩,⟨⟨(R Z514 u15 15),(R Z4725 u124 124),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 Z1502 32),(R (R Z5475 u91 91) u107 107),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2696,Z6562,Z2696,Z2696⟩,⟨Z3619,Z7691,Z3619,Z3619⟩⟩,⟨⟨Z747,(R Z5006 u15 15),Z747,Z747⟩,⟨(R Z1761 u100 100),Z5697,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u120 Z2895 120),(R Z6847 u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4282,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1070 u86 86),(R Z5181 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2056 u48 48) u56 56),Z6114,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R Z3180 u64 64),Z7190,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z334,Z4510,Z334,Z334⟩,⟨Z1331,(R Z5354 u107 107),Z1331,Z1331⟩,⟨(R u112 (R u108 Z2486 108) 112),Z6409,(R u112 (R u108 Z2486 108) 112),(R u112 (R u108 Z2486 108) 112)⟩,⟨Z3428,(R Z7478 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4915 u15 15) u86 86),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1555 32),(R (R Z5506 u91 91) u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u117 Z2737 117),Z6646,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3691,(R Z7719 u110 110),Z3691,Z3691⟩⟩,⟨⟨(R u1 Z823 1),(R Z5046 u15 15),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1834 4),Z5746,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2914 57),Z6932,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4060 u15 15)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4328 u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1146,(R Z5220 u91 91),Z1146,Z1146⟩,⟨(R u121 Z2126 121),Z6190,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3255,Z7280,Z3255,Z3255⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4610 u107 107) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1395 32),Z5392,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6470,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3500,(R Z7565 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z640,(R (R Z4937 u15 15) u91 91),Z640,Z640⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5554 u107 107),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2759 53),(R Z6712 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3754,(R Z7781 u64 64),Z3754,Z3754⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z5073 u86 86) u91 91),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1924,(R Z5829 u124 124),Z1924,Z1924⟩,⟨(R u121 Z2938 121),Z6989,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4112 u15 15) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4178 u86 86) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z976 4),(R (R Z5106 u86 86) u107 107),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1977,Z5986,Z1977,Z1977⟩,⟨(R u57 Z3000 57),Z7079,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4388 u107 107),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1193 32),(R Z5284 u107 107),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2334,Z6298,Z2334,Z2334⟩,⟨Z3341,Z7408,Z3341,Z3341⟩⟩,⟨⟨Z440,Z4690,Z440,Z440⟩,⟨Z1474,(R Z5446 u91 91),Z1474,Z1474⟩,⟨Z2659,Z6533,Z2659,Z2659⟩,⟨Z3577,Z7657,Z3577,Z3577⟩⟩,⟨⟨Z733,(R (R Z4976 u15 15) u124 124),Z733,Z733⟩,⟨(R u65 Z1698 65),Z5658,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6795,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4236,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R Z5146 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2021,Z6061,Z2021,Z2021⟩,⟨(R (R Z3078 u44 44) u64 64),Z7129,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R Z306 u15 15),Z4472,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1288,(R (R Z5318 u91 91) u107 107),Z1288,Z1288⟩,⟨(R u112 Z2429 112),Z6361,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3388,(R Z7440 u110 110),Z3388,Z3388⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4729,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1509,(R Z5482 u91 91),Z1509,Z1509⟩,⟨(R u53 Z2721 53),Z6594,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3635,(R Z7696 u64 64),Z3635,Z3635⟩⟩,⟨⟨Z751,(R (R Z5021 u15 15) u107 107),Z751,Z751⟩,⟨Z1787,Z5707,Z1787,Z1787⟩,⟨(R u120 Z2900 120),(R (R Z6880 u64 64) u110 110),(R u120 Z2900 120),(R u120 Z2900 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4293,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1090,(R (R Z5190 u86 86) u124 124),Z1090,Z1090⟩,⟨(R u120 Z2066 120),Z6129,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R Z3205 u110 110),Z7217,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u4 Z341 4),Z4524,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1338,Z5362,Z1338,Z1338⟩,⟨(R u112 Z2490 112),Z6426,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3445,(R Z7500 u64 64),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4920 u15 15) u86 86),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u32 Z1562 32),(R Z5523 u107 107),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u117 Z2741 117),(R Z6658 u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3716,(R Z7731 u64 64),Z3716,Z3716⟩⟩,⟨⟨Z859,(R (R Z5054 u15 15) u124 124),Z859,Z859⟩,⟨(R u53 Z1879 53),(R (R Z5793 u107 107) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2920 57),Z6939,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4068 u15 15)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4340 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1158,Z5229,Z1158,Z1158⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6206,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3260,(R Z7342 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u68 Z379 68),(R Z4620 u107 107),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1407 32),(R Z5405 u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2577,(R Z6490 u64 64),Z2577,Z2577⟩,⟨Z3527,Z7579,Z3527,Z3527⟩⟩,⟨⟨(R u78 Z680 78),(R Z4950 u15 15),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1611 32),Z5561,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u53 Z2763 53),Z6725,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3778,(R Z7795 u64 64),Z3778,Z3778⟩⟩,⟨⟨Z935,(R Z5080 u86 86),Z935,Z935⟩,⟨Z1935,Z5837,Z1935,Z1935⟩,⟨(R u121 Z2944 121),(R Z7015 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4120 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4188 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R (R Z5112 u86 86) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1986,Z6002,Z1986,Z1986⟩,⟨(R u57 Z3010 57),Z7092,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z249 u14 14),Z4400,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u120 Z1218 120),Z5290,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2346 u110 110),Z6310,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3355,(R Z7422 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4700 u124 124),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1487,(R Z5453 u91 91),Z1487,Z1487⟩,⟨Z2665,Z6541,Z2665,Z2665⟩,⟨Z3593,(R Z7672 u64 64),Z3593,Z3593⟩⟩,⟨⟨Z738,(R (R Z4993 u15 15) u107 107),Z738,Z738⟩,⟨(R Z1734 u42 42),(R Z5675 u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2845 117),(R Z6828 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4250,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z5163 u86 86) u107 107),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2027,Z6078,Z2027,Z2027⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7144 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z321,Z4490,Z321,Z321⟩,⟨Z1305,(R Z5326 u91 91),Z1305,Z1305⟩,⟨(R u112 Z2436 112),Z6374,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3415,(R Z7452 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4904 u15 15) u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1518,(R Z5487 u91 91),Z1518,Z1518⟩,⟨(R u53 Z2725 53),Z6606,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3645,Z7703,Z3645,Z3645⟩⟩,⟨⟨Z755,(R Z5030 u15 15),Z755,Z755⟩,⟨(R Z1814 u100 100),Z5726,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u120 Z2904 120),Z6892,(R u120 Z2904 120),(R u120 Z2904 120)⟩,Z3884⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4306,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1100,(R Z5205 u124 124),Z1100,Z1100⟩,⟨(R u120 (R u112 Z2076 112) 120),Z6146,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R Z3209 u110 110),Z7239,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4544 u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1347,Z5368,Z1347,Z1347⟩,⟨(R u112 Z2500 112),(R Z6446 u64 64),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3471,(R Z7511 u64 64),Z3471,Z3471⟩⟩,⟨⟨(R u78 Z631 78),(R Z4925 u15 15),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1571,(R Z5529 u124 124),Z1571,Z1571⟩,⟨(R u117 Z2745 117),(R Z6690 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3733,(R Z7753 u64 64),Z3733,Z3733⟩⟩,⟨⟨Z885,(R (R Z5058 u86 86) u91 91),Z885,Z885⟩,⟨(R u117 Z1905 117),(R (R Z5808 u107 107) u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2928 57),(R Z6945 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R Z4088 u15 15) u107 107)⟩⟩,⟨⟨⟨Z175,(R (R Z4358 u91 91) u124 124),Z175,Z175⟩,⟨Z1164,Z5234,Z1164,Z1164⟩,⟨Z2207,Z6234,Z2207,Z2207⟩,⟨(R u112 Z3293 112),Z7350,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4638 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R Z1443 u76 76) u91 91) u96 96) u124 124),Z5410,(R (R (R (R Z1443 u76 76) u91 91) u96 96) u124 124),(R (R (R (R Z1443 u76 76) u91 91) u96 96) u124 124)⟩,⟨Z2602,Z6494,Z2602,Z2602⟩,⟨Z3540,Z7602,Z3540,Z3540⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4955 u15 15) u91 91),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1618 32),Z5572,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u117 Z2784 117),Z6739,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3787,(R (R Z7814 u64 64) u110 110),Z3787,Z3787⟩⟩,⟨⟨Z942,(R Z5087 u86 86),Z942,Z942⟩,⟨Z1942,(R Z5866 u124 124),Z1942,Z1942⟩,⟨(R u57 Z2948 57),(R (R Z7033 u64 64) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4134 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4200,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R (R Z5129 u86 86) u107 107),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2003,Z6030,Z2003,Z2003⟩,⟨(R u57 Z3014 57),Z7111,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4412 u124 124),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1242 57),Z5301,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6326,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3373,Z7427,Z3373,Z3373⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4706,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1498,(R Z5459 u91 91),Z1498,Z1498⟩,⟨(R Z2689 u56 56),(R Z6553 u110 110),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3613,(R Z7687 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z743,(R Z5000 u15 15),Z743,Z743⟩,⟨(R u106 Z1743 106),Z5681,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u120 Z2890 120),Z6832,(R u120 Z2890 120),(R u120 Z2890 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4258,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5170 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2052 u48 48),(R Z6100 u64 64),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7171 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z329,(R Z4502 u124 124),Z329,Z329⟩,⟨Z1315,Z5335,Z1315,Z1315⟩,⟨Z2443,Z6394,Z2443,Z2443⟩,⟨Z3422,(R Z7460 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4909 u15 15) u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u78 Z1545 78),(R Z5498 u91 91),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u53 Z2731 53),(R Z6626 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3684,(R Z7711 u64 64),Z3684,Z3684⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z5035 u15 15),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u4 Z1822 4),(R Z5740 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2908 120),Z6914,(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z3954⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4316 u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1134,(R (R Z5213 u91 91) u107 107),Z1134,Z1134⟩,⟨(R u57 Z2099 57),Z6170,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3234 u64 64),(R Z7261 u110 110),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4590 u107 107),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1358,(R (R Z5387 u107 107) u124 124),Z1358,Z1358⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6454,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3489,(R Z7521 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u78 Z635 78),(R Z4931 u15 15),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1599,Z5534,Z1599,Z1599⟩,⟨(R u117 Z2751 117),(R Z6705 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3741,(R Z7767 u64 64),Z3741,Z3741⟩⟩,⟨⟨Z905,(R Z5067 u86 86),Z905,Z905⟩,⟨(R u117 Z1913 117),(R Z5816 u107 107),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2933 121),Z6982,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4092 u15 15)⟩⟩,⟨⟨⟨(R u1 Z192 1),(R Z4366 u91 91),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1176,(R Z5259 u107 107),Z1176,Z1176⟩,⟨Z2299,Z6253,Z2299,Z2299⟩,⟨Z3319,(R Z7361 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z415 65),Z4646,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,Z5417,Z1447,Z1447⟩,⟨Z2611,Z6500,Z2611,Z2611⟩,⟨Z3563,(R Z7622 u64 64),Z3563,Z3563⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4961 u15 15) u91 91),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5579,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u53 Z2817 53),Z6753,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3799,(R Z7831 u64 64),Z3799,Z3799⟩⟩,⟨⟨Z956,(R (R (R Z5093 u86 86) u91 91) u107 107),Z956,Z956⟩,⟨Z1963,Z5954,Z1963,Z1963⟩,⟨(R u57 Z2955 57),Z7039,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4148 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4168 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z969 u91 91),(R (R Z5101 u86 86) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1974 u110 110),Z5974,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2981 121),Z7070,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4378,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1181,(R Z5279 u107 107),Z1181,Z1181⟩,⟨Z2319,Z6282,Z2319,Z2319⟩,⟨Z3335,Z7399,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z430 65),(R Z4682 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1471,(R Z5429 u91 91),Z1471,Z1471⟩,⟨Z2635,Z6526,Z2635,Z2635⟩,⟨Z3572,(R Z7642 u64 64),Z3572,Z3572⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z4970 u15 15) u107 107),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u1 Z1663 1),(R Z5654 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2822 53),Z6787,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3830,(R (R Z7850 u64 64) u110 110),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4230,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R (R Z5139 u86 86) u107 107),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2012,Z6050,Z2012,Z2012⟩,⟨(R Z3074 u64 64),Z7125,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z302 u15 15),Z4418,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 Z1271 121),Z5312,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2415,Z6350,Z2415,Z2415⟩,⟨Z3384,Z7436,Z3384,Z3384⟩⟩,⟨⟨(R Z515 u15 15),(R Z4726 u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1504 32),(R (R (R Z5478 u91 91) u107 107) u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u120 Z2699 120),(R Z6566 u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3620,(R Z7693 u110 110),Z3620,Z3620⟩⟩,⟨⟨Z748,(R (R Z5009 u15 15) u124 124),Z748,Z748⟩,⟨Z1765,Z5701,Z1765,Z1765⟩,⟨(R u120 Z2896 120),(R Z6855 u64 64),(R u120 Z2896 120),(R u120 Z2896 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4284,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1081,(R Z5182 u86 86),Z1081,Z1081⟩,⟨(R u112 Z2058 112),Z6118,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3181 u64 64),Z7191,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z4512,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1335,Z5357,Z1335,Z1335⟩,⟨(R u112 (R u108 Z2487 108) 112),Z6410,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,⟨Z3430,(R (R Z7485 u64 64) u110 110),Z3430,Z3430⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4916 u15 15) u86 86),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1557 32),(R (R Z5507 u91 91) u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u117 Z2738 117),(R Z6649 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3692,Z7720,Z3692,Z3692⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5048 u15 15) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1837 4),(R Z5750 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2916 57),Z6934,(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R Z4062 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4334 u91 91) u107 107),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1151,(R Z5221 u91 91),Z1151,Z1151⟩,⟨(R u121 Z2128 121),Z6193,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3256,(R Z7282 u64 64),Z3256,Z3256⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4612 u107 107) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1398,(R Z5394 u124 124),Z1398,Z1398⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6478 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3501,(R Z7566 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z641,(R Z4938 u15 15),Z641,Z641⟩,⟨(R u32 Z1607 32),(R (R Z5556 u107 107) u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u53 Z2760 53),Z6713,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3756,(R Z7786 u64 64),Z3756,Z3756⟩⟩,⟨⟨(R Z916 u86 86),(R Z5074 u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1926,Z5831,Z1926,Z1926⟩,⟨(R u121 Z2941 121),(R Z6991 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4114 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4180 u86 86) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z978 4),(R Z5107 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1981,Z5989,Z1981,Z1981⟩,⟨(R u57 Z3001 57),(R Z7081 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4390,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1196 32),Z5286,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2342 u110 110),Z6302,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3351,Z7409,Z3351,Z3351⟩⟩,⟨⟨(R Z461 u14 14),Z4692,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1475,(R Z5448 u91 91),Z1475,Z1475⟩,⟨Z2660,Z6534,Z2660,Z2660⟩,⟨Z3579,(R Z7659 u64 64),Z3579,Z3579⟩⟩,⟨⟨Z734,(R Z4977 u15 15),Z734,Z734⟩,⟨(R u65 Z1700 65),(R Z5660 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6805 u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4242 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R Z5147 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2024,Z6066,Z2024,Z2024⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7136 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z309,(R Z4478 u107 107),Z309,Z309⟩,⟨Z1299,(R Z5319 u91 91),Z1299,Z1299⟩,⟨(R u112 Z2430 112),Z6362,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3390,Z7441,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4730,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u32 Z1511 32),(R Z5483 u91 91),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u53 Z2722 53),(R Z6597 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3639,Z7699,Z3639,Z3639⟩⟩,⟨⟨Z752,(R (R (R Z5026 u15 15) u107 107) u124 124),Z752,Z752⟩,⟨Z1788,(R Z5719 u107 107),Z1788,Z1788⟩,⟨(R u120 Z2901 120),Z6886,(R u120 Z2901 120),(R u120 Z2901 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4294,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,(R (R Z5191 u86 86) u124 124),Z1093,Z1093⟩,⟨(R u120 (R u112 Z2070 112) 120),Z6130,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨Z3206,(R Z7226 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u4 Z345 4),Z4533,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1339,(R Z5364 u107 107),Z1339,Z1339⟩,⟨(R u112 (R u108 Z2497 108) 112),(R Z6434 u110 110),(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨Z3446,Z7501,Z3446,Z3446⟩⟩,⟨⟨(R u78 Z627 78),(R Z4921 u15 15),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1564,Z5524,Z1564,Z1564⟩,⟨(R u117 Z2742 117),Z6662,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3718,(R Z7732 u64 64),Z3718,Z3718⟩⟩,⟨⟨Z864,(R (R Z5055 u15 15) u124 124),Z864,Z864⟩,⟨(R u53 Z1885 53),(R Z5794 u107 107),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2921 57),Z6940,(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4076 u15 15)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4346 u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1160,Z5230,Z1160,Z1160⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6210,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3261,Z7343,Z3261,Z3261⟩⟩,⟨⟨Z384,Z4626,Z384,Z384⟩,⟨(R u32 Z1412 32),Z5406,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2581,(R Z6491 u64 64),Z2581,Z2581⟩,⟨Z3531,(R Z7587 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u78 Z681 78),(R Z4951 u15 15),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1612 32),(R Z5563 u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6730 u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3780,(R Z7796 u64 64),Z3780,Z3780⟩⟩,⟨⟨Z938,(R Z5082 u86 86),Z938,Z938⟩,⟨Z1937,Z5856,Z1937,Z1937⟩,⟨(R u121 Z2945 121),(R Z7021 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4122 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4190,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R Z5113 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1995,Z6006,Z1995,Z1995⟩,⟨(R u57 Z3011 57),Z7096,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z250 u14 14),Z4402,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5291,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2347,Z6314,Z2347,Z2347⟩,⟨Z3357,Z7423,Z3357,Z3357⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4701,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1495,(R (R Z5455 u91 91) u107 107),Z1495,Z1495⟩,⟨Z2666,Z6542,Z2666,Z2666⟩,⟨Z3594,(R Z7677 u64 64),Z3594,Z3594⟩⟩,⟨⟨Z739,(R Z4994 u15 15),Z739,Z739⟩,⟨Z1735,(R (R Z5677 u107 107) u124 124),Z1735,Z1735⟩,⟨(R u117 Z2846 117),Z6829,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4252,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5164 u86 86) u107 107),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2028,(R Z6086 u110 110),Z2028,Z2028⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7155,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z322,Z4492,Z322,Z322⟩,⟨Z1310,Z5328,Z1310,Z1310⟩,⟨(R u112 Z2437 112),Z6378,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3417,Z7454,Z3417,Z3417⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4905 u15 15) u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u78 Z1532 78),(R Z5494 u91 91),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u53 Z2726 53),(R Z6614 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3647,(R Z7704 u64 64),Z3647,Z3647⟩⟩,⟨⟨Z756,(R Z5031 u15 15),Z756,Z756⟩,⟨(R (R Z1815 u100 100) u107 107),Z5727,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u120 Z2905 120),Z6898,(R u120 Z2905 120),(R u120 Z2905 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4310,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1101,Z5206,Z1101,Z1101⟩,⟨Z2083,(R Z6154 u110 110),Z2083,Z2083⟩,⟨Z3211,(R Z7247 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z352 4),Z4546,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1349,(R Z5370 u124 124),Z1349,Z1349⟩,⟨(R u112 (R Z2504 u110 110) 112),(R Z6448 u64 64),(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3472,Z7512,Z3472,Z3472⟩⟩,⟨⟨(R u78 Z632 78),(R Z4926 u15 15),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1593,Z5530,Z1593,Z1593⟩,⟨(R u117 Z2747 117),(R Z6694 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3735,(R Z7758 u64 64),Z3735,Z3735⟩⟩,⟨⟨Z887,(R Z5059 u86 86),Z887,Z887⟩,⟨(R u117 Z1907 117),(R Z5810 u107 107),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2929 57),(R Z6958 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4089 u15 15)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4362 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1165,(R Z5249 u107 107),Z1165,Z1165⟩,⟨(R Z2210 u44 44),Z6238,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u120 (R u112 Z3298 112) 120),Z7351,(R u120 (R u112 Z3298 112) 120),(R u120 (R u112 Z3298 112) 120)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4640 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1444 u76 76) u91 91) u124 124),Z5411,(R (R (R Z1444 u76 76) u91 91) u124 124),(R (R (R Z1444 u76 76) u91 91) u124 124)⟩,⟨Z2607,Z6496,Z2607,Z2607⟩,⟨Z3543,(R Z7604 u64 64),Z3543,Z3543⟩⟩,⟨⟨(R u78 Z689 78),(R (R (R Z4957 u15 15) u91 91) u107 107),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1620 32),(R Z5574 u124 124),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u117 Z2785 117),Z6741,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3789,(R Z7816 u64 64),Z3789,Z3789⟩⟩,⟨⟨Z944,(R (R Z5088 u86 86) u91 91),Z944,Z944⟩,⟨Z1947,(R Z5867 u124 124),Z1947,Z1947⟩,⟨(R u57 Z2950 57),(R Z7035 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4142 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4206,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R Z5132 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2005,Z6034,Z2005,Z2005⟩,⟨(R u57 Z3015 57),Z7116,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z269 78),Z4413,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u57 Z1248 57),Z5302,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z6334 u110 110),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3375,Z7431,Z3375,Z3375⟩⟩,⟨⟨Z493,Z4708,Z493,Z493⟩,⟨Z1499,(R (R Z5461 u91 91) u124 124),Z1499,Z1499⟩,⟨Z2690,(R Z6554 u110 110),Z2690,Z2690⟩,⟨Z3614,Z7688,Z3614,Z3614⟩⟩,⟨⟨Z744,(R Z5001 u15 15),Z744,Z744⟩,⟨Z1744,(R Z5684 u124 124),Z1744,Z1744⟩,⟨(R u120 Z2891 120),Z6833,(R u120 Z2891 120),(R u120 Z2891 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4266,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5171 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2053 u56 56),Z6102,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3158,Z7177,Z3158,Z3158⟩⟩,⟨⟨Z330,(R Z4504 u124 124),Z330,Z330⟩,⟨Z1319,(R Z5337 u124 124),Z1319,Z1319⟩,⟨Z2447,(R Z6398 u64 64),Z2447,Z2447⟩,⟨Z3424,Z7471,Z3424,Z3424⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4910 u15 15) u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5500 u91 91) u124 124),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u53 Z2732 53),Z6630,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3686,Z7712,Z3686,Z3686⟩⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R Z5042 u15 15),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨(R u4 Z1825 4),Z5742,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2909 120),(R Z6916 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩,Z3970⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4322 u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1135,(R Z5214 u91 91),Z1135,Z1135⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6174,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z3235 u64 64),(R Z7264 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4592 u107 107),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1363,(R Z5388 u107 107),Z1363,Z1363⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6458,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3491,(R Z7530 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z637,(R (R Z4934 u15 15) u124 124),Z637,Z637⟩,⟨(R (R Z1600 u91 91) u96 96),Z5537,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u117 Z2752 117),(R Z6706 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3743,(R Z7768 u64 64),Z3743,Z3743⟩⟩,⟨⟨(R Z911 u86 86),(R (R Z5070 u86 86) u124 124),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u117 Z1914 117),Z5823,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2934 121),Z6983,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4098 u15 15)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4367 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1177,Z5260,Z1177,Z1177⟩,⟨Z2302,Z6254,Z2302,Z2302⟩,⟨Z3323,(R Z7369 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z418 65),Z4648,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1455,(R Z5419 u91 91),Z1455,Z1455⟩,⟨Z2613,Z6506,Z2613,Z2613⟩,⟨Z3564,(R (R Z7629 u64 64) u110 110),Z3564,Z3564⟩⟩,⟨⟨(R u78 Z699 78),(R (R (R Z4963 u15 15) u91 91) u124 124),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5580,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u53 Z2818 53),Z6781,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3801,(R Z7832 u64 64),Z3801,Z3801⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z5094 u86 86) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1966,Z5958,Z1966,Z1966⟩,⟨(R u121 Z2977 121),Z7042,(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R (R Z4154 u86 86) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27648 ok27648)
