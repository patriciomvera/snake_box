import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s9564 : Store4 := (node (node (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 12819325103) (lf 112158642372662) (lf 12819325103) (lf 12819325103)) (node (lf 7584194661) (lf 136354743648356) (lf 7584194661) (lf 7584194661)) (lf 14020088513050675347516)) (node (node (lf 12416393365) (lf 16107044892) (lf 12416393365) (lf 12416393365)) (node (lf 12249124496039062568972) (lf 138550948364346) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735143) (lf 131948912230478) (lf 8523735143) (lf 8523735143)) (lf 3293449)) (node (node (lf 8707709976289488486564) (lf 11677646894) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12765696388194831515674) (lf 13690896460) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 111830139851395718072385586) (lf 3424597)) (node (node (lf 9224227824150620029098) (lf 95665968037934) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66528037642343) (lf 16107044948) (lf 66528037642343) (lf 66528037642343)) (lf 8121147479) (lf 3457387))) (node (node (node (lf 188423) (lf 3441023) (lf 188423) (lf 188423)) (node (lf 918844288368394372) (lf 6040485942) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8389501029) (lf 136355548954736) (lf 8389501029) (lf 8389501029)) (lf 1139548161054703804)) (node (node (lf 33537051025421) (lf 783720901618548780) (lf 33537051025421) (lf 33537051025421)) (node (lf 6107603027) (lf 102260621819962) (lf 6107603027) (lf 6107603027)) (node (lf 16175194343) (lf 8456454222) (lf 16175194343) (lf 16175194343)) (lf 3391803)) (node (node (lf 1532083) (lf 136351119769646) (lf 1532083) (lf 1532083)) (node (lf 1892579) (lf 131955086458956) (lf 1892579) (lf 1892579)) (lf 8389599349) (lf 3391835)) (node (node (lf 33539064438813) (lf 9150611976940543574062) (lf 33539064438813) (lf 33539064438813)) (node (lf 909421) (lf 737366) (lf 909421) (lf 909421)) (lf 8523800631) (lf 3482023))) (node (node (node (lf 42334217805837) (lf 11677319173) (lf 42334217805837) (lf 42334217805837)) (node (lf 7047028807) (lf 125352782102582) (lf 7047028807) (lf 7047028807)) (node (lf 16980484325) (lf 16644030584) (lf 16980484325) (lf 16980484325)) (lf 1720444884832075838)) (node (node (lf 3288670245) (lf 11543461932) (lf 3288670245) (lf 3288670245)) (node (lf 12618104419557713788998) (lf 102260621869114) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 958563) (lf 125351037190228) (lf 958563) (lf 958563)) (lf 3522875)) (node (node (lf 31339772796951) (lf 918829989951537198) (lf 31339772796951) (lf 31339772796951)) (node (lf 9003074085041039229124) (lf 704590) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 8389566549) (lf 3539291)) (node (node (lf 12685107373) (lf 639030) (lf 12685107373) (lf 12685107373)) (node (lf 909411) (lf 16912449622) (lf 909411) (lf 909411)) (lf 13872496543863466033208) (lf 3375481))) (node (node (node (lf 83572884127876) (lf 688156) (lf 83572884127876) (lf 83572884127876)) (node (lf 6107537483) (lf 12482986042) (lf 6107537483) (lf 6107537483)) (node (lf 7584211047) (lf 1117004866230616140) (lf 7584211047) (lf 7584211047)) (lf 2040049)) (node (node (lf 11745468587) (lf 94564040474668) (lf 11745468587) (lf 11745468587)) (node (lf 1558312547387064394) (lf 102263037804602) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 974931) (lf 136347495645270) (lf 974931) (lf 974931)) (lf 3375437)) (node (node (lf 94905178124558541550665754) (lf 95665967972398) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 108203214782563297027211302) (lf 1032270) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 16980549861) (lf 3391845)) (node (node (lf 34638576148527) (lf 16107044918) (lf 34638576148527) (lf 34638576148527)) (node (lf 811051) (lf 16107044954) (lf 811051) (lf 811051)) (lf 1007675) (lf 3391869)))) (node (node (node (node (lf 1155205) (lf 3359103) (lf 1155205) (lf 1155205)) (node (lf 4765294659) (lf 5772001334) (lf 4765294659) (lf 4765294659)) (node (lf 8389533805) (lf 138553766936676) (lf 8389533805) (lf 8389533805)) (lf 1711436586065756220)) (node (node (lf 1269787) (lf 16643981340) (lf 1269787) (lf 1269787)) (node (lf 62127843434573) (lf 12483280954) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927759) (lf 136347495612494) (lf 7449927759) (lf 7449927759)) (lf 3326231)) (node (node (lf 8707709974640019669132) (lf 11677679662) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 827491) (lf 13690912844) (lf 827491) (lf 827491)) (lf 2023669) (lf 3424599)) (node (node (lf 9224218816401005428890) (lf 1026916379263713326) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66528037642341) (lf 16643981396) (lf 66528037642341) (lf 66528037642341)) (lf 8121147447) (lf 3506539))) (node (node (node (lf 581639) (lf 3473791) (lf 581639) (lf 581639)) (node (lf 1630279) (lf 6040502326) (lf 1630279) (lf 1630279)) (node (lf 7315693645) (lf 138554572243056) (lf 7315693645) (lf 7315693645)) (lf 1720444884832141422)) (node (node (lf 1564827) (lf 11543363628) (lf 1564827) (lf 1564827)) (node (lf 6107619411) (lf 1116994970222968890) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510992464) (lf 126452293746766) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3440955)) (node (node (lf 1098981675520901284) (lf 11677974574) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 107598678076773038304280644) (lf 136353133035596) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 8121131109) (lf 3440987)) (node (node (lf 68723570860077) (lf 1026916381008625710) (lf 68723570860077) (lf 68723570860077)) (node (lf 893027) (lf 15301640278) (lf 893027) (lf 893027)) (lf 7986798679) (lf 3391859))) (node (node (node (lf 918813498284261508) (lf 11677319175) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 5973286981) (lf 12482887738) (lf 5973286981) (lf 5973286981)) (node (lf 15906676909) (lf 16912466044) (lf 15906676909) (lf 15906676909)) (lf 14093884496544902529086)) (node (node (lf 1400875) (lf 125355869110316) (lf 1400875) (lf 1400875)) (node (lf 12618104419557713788950) (lf 102260621885498) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 958547) (lf 126450683035732) (lf 958547) (lf 958547)) (lf 3350935)) (node (node (lf 30239992635415) (lf 95663149400110) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003074085041039229092) (lf 737358) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 7852564565) (lf 3318163)) (node (node (lf 16980091067) (lf 688182) (lf 16980091067) (lf 16980091067)) (node (lf 909387) (lf 1032278) (lf 909387) (lf 909387)) (lf 1024123) (lf 3424633))) (node (node (node (lf 10256632912558071889926) (lf 704540) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 6107553867) (lf 126456320278586) (lf 6107553867) (lf 6107553867)) (node (lf 8523751535) (lf 131948912214094) (lf 8523751535) (lf 8523751535)) (lf 3416479)) (node (node (lf 12550774955) (lf 1116988373153005614) (lf 12550774955) (lf 12550774955)) (node (lf 1558312547387064346) (lf 102263037837370) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 974899) (lf 3457357)) (node (node (lf 94905178124558541550600218) (lf 95663283666990) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076870068535266394310) (lf 704596) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 2072821) (lf 3457381)) (node (node (lf 69823216705591) (lf 16643981366) (lf 69823216705591) (lf 69823216705591)) (node (lf 614443) (lf 16643981402) (lf 614443) (lf 614443)) (lf 2072827) (lf 3416479)))) (node (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (node (lf 1613893) (lf 6040436790) (lf 1613893) (lf 1613893)) (node (lf 7584194637) (lf 15301853284) (lf 7584194637) (lf 7584194637)) (lf 1711436586065690684)) (node (node (lf 50029725442067) (lf 16912449564) (lf 50029725442067) (lf 50029725442067)) (node (lf 62127843434513) (lf 102260219166778) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735119) (lf 125351037190222) (lf 8523735119) (lf 8523735119)) (lf 3309873)) (node (node (lf 11215841098488869093392) (lf 125356003328046) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 843875) (lf 13690945612) (lf 843875) (lf 843875)) (lf 2007219) (lf 3473751)) (node (node (lf 9224227823600260169882) (lf 1116988373153300526) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136904835916005) (lf 16912449620) (lf 136904835916005) (lf 136904835916005)) (lf 8523800679) (lf 3408241))) (node (node (node (lf 79791760605869320014184452) (lf 3506559) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 56630687948871) (lf 131948912263222) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389500973) (lf 16107159664) (lf 8389500973) (lf 8389500973)) (lf 14093884496544902529086)) (node (node (lf 1351717) (lf 11543412780) (lf 1351717) (lf 1351717)) (node (lf 48933972369477) (lf 102263037739066) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577312605488510992432) (lf 6040502356) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3473723)) (node (node (lf 1098981675118133396) (lf 918829987267182638) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 107598678076773038304280612) (lf 13691240524) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 8121131093) (lf 3473755)) (node (node (lf 68723570860061) (lf 1116988373556199470) (lf 68723570860061) (lf 68723570860061)) (node (lf 893003) (lf 16107044950) (lf 893003) (lf 893003)) (lf 13872496543863466164312) (lf 3424627))) (node (node (node (lf 11879456909) (lf 442396) (lf 11879456909) (lf 11879456909)) (node (lf 15638012101) (lf 12482936890) (lf 15638012101) (lf 15638012101)) (node (lf 16980484301) (lf 112155958034508) (lf 16980484301) (lf 16980484301)) (lf 2072825)) (node (node (lf 3959791659) (lf 131952938975276) (lf 3959791659) (lf 3959791659)) (node (lf 12618104419007622332438) (lf 1080966172667199546) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 958515) (lf 8456454228) (lf 958515) (lf 958515)) (lf 3547567)) (node (node (lf 1515577) (lf 95663283617838) (lf 1515577) (lf 1515577)) (node (lf 9003074083391570215076) (lf 16107044942) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 16712114405) (lf 3514795)) (node (node (lf 16980091053) (lf 704566) (lf 16980091053) (lf 16980091053)) (node (lf 909355) (lf 15301640282) (lf 909355) (lf 909355)) (lf 1040507) (lf 3449251))) (node (node (node (lf 3825410071) (lf 737308) (lf 3825410071) (lf 3825410071)) (node (lf 12249124497688531386436) (lf 131953878499386) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584211023) (lf 6040502350) (lf 7584211023) (lf 7584211023)) (lf 3514795)) (node (node (lf 12550791339) (lf 112161863598126) (lf 12550791339) (lf 12550791339)) (node (lf 1558312547386998810) (lf 1116994970625966138) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 811059) (lf 3490125)) (node (node (lf 94905178115550791936065562) (lf 95663552102446) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1908841) (lf 737364) (lf 1908841) (lf 1908841)) (lf 2007269) (lf 3424615)) (node (node (lf 69823216705583) (lf 16912449590) (lf 69823216705583) (lf 69823216705583)) (node (lf 109412288176133264657432618) (lf 16912449626) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 2056379) (lf 3441021)))) (node (node (node (node (lf 1613957) (lf 3408255) (lf 1613957) (lf 1613957)) (node (lf 55531042086981) (lf 8456355894) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584194605) (lf 138553901154406) (lf 7584194605) (lf 7584194605)) (lf 14020088513050675347516)) (node (node (lf 50031738724379) (lf 1032220) (lf 50031738724379) (lf 50031738724379)) (node (lf 5839167571) (lf 102260353384506) (lf 5839167571) (lf 5839167571)) (node (lf 8523735087) (lf 136347495645262) (lf 8523735087) (lf 8523735087)) (lf 3359035)) (node (node (lf 3959873587) (lf 131953073193006) (lf 3959873587) (lf 3959873587)) (node (lf 1876195) (lf 125358016593996) (lf 1876195) (lf 1876195)) (lf 2007157) (lf 3359067)) (node (node (lf 1548349) (lf 95665968070702) (lf 1548349) (lf 1548349)) (node (lf 136905372803301) (lf 1032276) (lf 136905372803301) (lf 136905372803301)) (lf 8523800663) (lf 3457393))) (node (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (node (lf 98531217785703672605851654) (lf 136347495645238) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315497005) (lf 138555109113976) (lf 7315497005) (lf 7315497005)) (lf 1720444884832141374)) (node (node (lf 15369347237) (lf 11543429164) (lf 15369347237) (lf 15369347237)) (node (lf 12544308436063486623812) (lf 102260353433658) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974965) (lf 136347495612500) (lf 974965) (lf 974965)) (lf 3506491)) (node (node (lf 34638441930803) (lf 918829987535618094) (lf 34638441930803) (lf 34638441930803)) (node (lf 107598678076771388835266596) (lf 688206) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 8389566565) (lf 3490139)) (node (node (lf 68723570745373) (lf 102260621656118) (lf 68723570745373) (lf 68723570745373)) (node (lf 892971) (lf 16643981398) (lf 892971) (lf 892971)) (lf 13872496543863466164280) (lf 3539315))) (node (node (node (lf 10403094675) (lf 12482723868) (lf 10403094675) (lf 10403094675)) (node (lf 5302231115) (lf 12482953274) (lf 5302231115) (lf 5302231115)) (node (lf 16980484269) (lf 112158642438220) (lf 16980484269) (lf 16980484269)) (lf 2072817)) (node (node (lf 3959808043) (lf 11543756844) (lf 3959808043) (lf 3959808043)) (node (lf 66526426882133) (lf 1116994970223034426) (lf 66526426882133) (lf 66526426882133)) (node (lf 974947) (lf 131948912263254) (lf 974947) (lf 974947)) (lf 3342663)) (node (node (lf 94905178124558541550665770) (lf 95663552053294) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 108203214782563847118798918) (lf 16912449614) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 2040053) (lf 3375461)) (node (node (lf 1564735) (lf 737334) (lf 1564735) (lf 1564735)) (node (lf 811083) (lf 15435874394) (lf 811083) (lf 811083)) (lf 1007707) (lf 3375485))) (node (node (node (lf 5973155865) (lf 15301640220) (lf 5973155865) (lf 5973155865)) (node (lf 12249124497688531386380) (lf 136351925076026) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584210991) (lf 125351037157454) (lf 7584210991) (lf 7584210991)) (lf 3383707)) (node (node (lf 26941055131685) (lf 11677581358) (lf 26941055131685) (lf 26941055131685)) (node (lf 12765696388194831515674) (lf 13690847308) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 679987) (lf 3375445)) (node (node (lf 94905178124557991190806554) (lf 95665968021550) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66527500755045) (lf 15301640276) (lf 66527500755045) (lf 66527500755045)) (lf 8523817079) (lf 3457383)) (node (node (lf 69823216672815) (lf 1032246) (lf 69823216672815) (lf 69823216672815)) (node (lf 1941675) (lf 1032282) (lf 1941675) (lf 1941675)) (lf 1711436586065756268) (lf 3506557)))))
set_option maxRecDepth 524288 in
private def p9564 : Prog := (q (q (ReplayFast.packedGroup 6 0x1940e28203041207920dec0f906c5030601380c081bf06a41ba40d5810a0352068c1bd01bd02be05b819101a202ba1b8c37100b903160a88173014e03121bac0f9027a015a1b2c08701bd034606e808501a105b60138350815b05b40568364818b03141ba4205840a016a0c8c14d032105c60a6817083e7029c0f941b5810e0d920d5c02702dd06460b081b4800f04740718101010e028c1b281910255000e0d580bf01ee0712000c02f000e0004001437582d6071209bc0a9023e00dc0bc810502de025409b813d06e500ce01980fc86e705e40e581d1038a080c07c805e86a302a41b6409581320d42003c0d503460254003404d82ba01321b8c13d01f90d461a8816e807700ec024807100c507a603881e886db026c05f416f8152026405f415382a6040407180a9010e026400d816f017d010602080628033020400c417182c202dc0b8432f815202fa01ec15f02ce0cba009c03d0102004a0e9c3590156074c1034019807a00620edc1db06a907b608181ec836302640d840db82d2036a010c15f00410d8e0788362836702a40d94361808e0d82021c07300850d9608083648343048c0d040d582ba035206dc07b01b6069a1b0c03500f6015a0f6c1ed06d90566102805c817b02f4077c34b06a903a607480ef06c1055608a817a818f055406340df812e027206bc11102b1010e00c815b008303fc0bd402182920da200bc08d01be035a00ac075002d000e0208043002a000a002c0210009016607d80be808b06a402c400d801a01120acc15902f50dbe08d815f06a9068e0ae81a286cb052c1b2436d82d20d521b5c19d041a01821b4c1db0315068606281a086cf038c0b641e586aa03d402b416f83aa0732025c1c1033a07fc066402d841608240ea8185019205bc016804a832306440f2434f869e08221b2c0e3003507be19d83548347044c0f741418282068a00bc11702b605ea002c017000904ee19d834d027506b607e81ad041604ea1b1c137027a0d861aa83538686015a1a7c18502dd0d1e0748354866b02ac053833486830614104433f80de0cf608680cc8637049c1aa41fb8292060a05dc0a901750136017804c83f302ec05e80a901360c6a0ecc15d03b102e607b80b883eb043406740b3804e02ca0f9c0b7015d07be01780c6831f04cc0c74187830e016202ac0a700a90356017811301a906960af8149034907b6103819b019d0426084814f019d07a601d8018811702a404541a5868202e407680f3019e0d4c0c5408b82a206941a080b9040e022a0f3c33b0172022e079818a81130374045808883b70d4c0c040a1829602ac05b80a083a70d6c05c4055816e02c2025c055009506e608881d28143021c0d9400d814200320d9c1b903650766017804a834b0d6c0cd81a483a7056406841c1813602e20dcc0af02fe072a0dbc03700bd06d605b816c8367026419e40c182f203020d8c1770371035e06280d6816705e405941a582e60d3a0d0c16b03f1032e0ba81da80b705e402d401b8186032a004c0090035023e0bc833e8017002c047418f82ea063a0c8c1fb03b103f60f480fc831307a40f3418583ea07ca0bfc1f5038105060d981b68143074c0d2406583de0502006c1a10019003e043810b02a602840078043005a01920bec07d024e05d40138037068d036e0d881b5041e0d52069c1750321015e0bc805680bf05e402f405982f2016202ec17900b9033e0b9817e819b05cc0c240bd82ee02f205cc177017102ee0bb80ba817f05dc05f40c981860332032c0c3019d01860928358803305f4030401382fa0192001c003002500160028018818f031c06940898192036a003c0070111018e0be806281ab031c06a417b82f606220ebc33b03ad06360b9818c83d7053c084818182e606020f1c09b0679060e0b9818283b702ac05d418d8302078c0c641d583d2076a0e7c1fb03d605020e2c1f503da05020c9c1930541035e0b580b1038a035a0c9c07b04f902ce0b380ab0176073c0ea81af041a016c07a8192803b007400f80b2869f0cf40a880ed02fd030602d80c1040b06c40da81d0833f05e403d819e838707d40e14203836a06c20efc1e903bd069e0bc807b069d063610181a7027705d40c6813b00ad036606280d882cb0594090818a83f3023406b4139826604e20f0c0ab0165072608d818a81fb078407e419b833607e20e3c205038d04e60bb80bd017603cc09c4191824a06420cfc169031d04ce0b98203040e067c0cd81f7039202f405d80ed026605fa03fc12702ea05a403f818c833b06740e7435f82ea0d740bf834583ee067c0e3820306890d7604d812502ea04bc099818b069602e21adc1fb03910d2e1a581c883bb077410441398272062a1acc167031506ee0f481ba86af046c1aac17503190d4e0f1820283bb07d40ee40d9811a03620e2c1df03d207121a8c0fd039a07a40f04347868e064a1a7c04700ad062e0ba818a837302e404f81c7040a06e20f1c20503ed01860248060830f05cc0d381af033e06740fb81cf017602f409980ed030d06f60de80fd033a078a1a6c205034d0d2e0cd8206869305d403e8127006e06441a3c34300b5034606380d0868b05d4092809b031604e405c4343840e06a60fd81a8868305d40e381c9033e066c0fb820702fe03a40c5433f808e017219ec177015202e219dc2050405) (ReplayFast.packedGroup 6 0x46c01f802105f50106081811b06ae076c1038135008900be0368167009a01e417c81030236076c0208151029e08e40178330809b01b403d827100c2081c0cd804d02a209ca017c02f016101e60b38027031d013603c804d05c102ee15281110551021e0138086803f01f41a1801e805b038c01640a582360dd405f409d824e036202cc19300b209f2049c29d004e0be2044c063053209dc03282fa80ff01ec13c407186ba0d140c14009827e0022007c175001d01ae080810704650036006824480d3046c05d40578146016a01ac06b006a0434038805680b7082c028c105031206ec04e80690255010601a8050807f009c1bb4031802601240398040803f00dc03e805a803702240fb400d81c604040a580c30426084411f811d049605d40af8243013607bc105807f01e207540c480fd003e006c06481e501b6024c018803f014a0032073c20301d903161028350816b039c0d140a78342077403040538386029c0628053016903d60b380f481df049c07740f982160d92077c16701dd03de0a681f281d7046c075402d802600b2076c17906c502560bb80948003044c00040d780e6035a066c1af0406067410080bf01da0332060c07d006e0302072c151068d0146035805081b7046c09640d98132074a025c0ab0095031e08180cc80b305a40238058817b0664031c063062101561518055062502ee08c811d065502c608980e5018d02b605581a480bf049405e40598156036c02c805f040e069a043c0ab06d901c609a8180801705ac0054051831a014409a835280a30d54097818c809b040c0c0400b82460362002c07100760124026800503b1002605881e1001601440a0800880ab01b4113401782c20152009c0170026018e031827e8007000c140404f80ca09ca00bc013002e03dc0af804f024a03e2027c2cf0026057c00b808703160494027808b0509021e07b8087002d013e009801701ee051c05d81c90236038c05681ed009e03c205dc0170026057c04580f70176050c07f818b04120bdc17c832f05d103fe009801702be022c09282d28113071c0f3401782b6004c17282f101ee050c16b80b700fe0c2c0538125002e0c1c094808881f3021c0c540bb82ca021e103819b021101fe0af81c9068205ca009c10f01ee03e40a4801302ae04240fb81c700fe0cec0cf828e80ff009c09c401382ba03fc08780f7021207dc0e38157028a01fc009802301760bea03fc10f01f203dc08481f70676055c03f823b024e047c0c5407f80fe0922007c099024a078c00781cc8067021c019415d82ae0a7a0acc175024a025c0d6414982ae088a08fc16904f504460b3808a821f055c0ad830e81ff055c17140f982ae0c4207bc15702ba0c0407b815d05bd03de07c815f01ed02260308089041103de07b808b02ba0bd207cc15d00c60a4207bc15d02b60c0a077c0ef0195033e04d80ce81e3057c1a781c881d7047408f825881d30bec07182f4819f04940e94011821e00440d840bd82be062a031c0cf05ce02f4189808505460bfc06b83050092056c0bd819701fe04541868063059a008c0a940cf817a0c4c0428073054502f611380bd046e04340a4806f030207dc0e382d9019e0bfa068c0ab0381033e0f182e6817b0214151802b83d200ac01d408580ca000c173407982a2075a02ec16701d500b60a5802c8007019400182fe8067025c0684003829a01940b18047044e00cc1898197000500ce01380a902f2075c0fe81f701ee0712001c065061a089c0b18047000601e4125808502f2089c01380a9029a0b3404c816f02a607340e581d1060a0714101811101f203c41b1805d046e019c019408582b6009c0aa801505b2019c11b816d006a0562034c08501ba06e2032c19f017a073c06782070352019403d804701ae065c0748069046a0dec11941cf802a033a074c21f06f6088205ec04702c601ec10381a9039e02f416e40cf841e03a4036814900f6058c0238219019e0872107c07b02c6011c11282e500060bf202cc1a906b601620f2c11b025506f60bc8127006e03f2001c027000505ce0a58366800705e40a680a9000503d60de80ea817b017c07a80fb017903ce112802705f9036e101820f035e0674055835501e602fa032c0db00ca019c17280e982c6052407440db81b601940b941cf8432009c16e417380ea08b206dc06706c2080c107819e80cb036c033814d02e6058c023807b00ca02a417e40db80ea0534033807b02c6011c03280a905a6036c11841a781ea0d5206dc035024a036a0b9c16301d103ae092835481d3011c03d80e9030203ac0b940af829a02ba0b9c0e903b5033e05480ce81d707dc07a834d034d000e1b98003039d033e0b980eb01e20794067432f8252022207bc0f7038e0cba034c06906c10dee056836e86f300d406d4347823607b20e7c02700b3016402f417382e6073c0e2820703fa0d1a0e4c15f03910dde065837586960d621b8c11b06b102e60bb818b041202e4103436380d200d4083837086870d0c1b740af814e02ba056c0e30186057c0ba814d041608240ea8185015a07121a3c347019d07be092818a83af01b40c1408982c202dc05381c3030a02c40448190806700e4000400f83760754061810b0066003a0dac36f03ae06d205cc1c506b602e2032c17500c907960f781f6837b0d2c0e04065837a)) (q (ReplayFast.packedGroup 5 0xc125823f024a00ba001c0030022001a00fc19705a900460018197032a0c2403e815f0636081c1ad809303f20be2003c1970619000e0758003000e092c075802e800f011c0ca80110042009c003801e8043065408a800700fa00dc09d81bf03e201141748191002602bc0744011832a00f416e817d000f019c009815480070654001800704b20984128826d04ce097c0518335029a02dc00880a1036608a406a826a800f03ac0208021000e02640d581cd033a06ec1068029014603e40e4805104d100a61b88254800f099412b8007012e028c02f805b04c50086129825d04b6025c0e9400381d605e401b80210006041416c82ff05ce00cc04b80a302da01440e64021806e03ac03e802100a60414014805900fa0bec169805506de025c02b4029820a01f401e82cf06ae025c051802880b3009c09b813101290156082807d00aa025c051802906de017419c402980fa082c10381bb037a06a404f813d005206da02ac327036a0c92029c07d05820b1415f82c3015203d200fc01f00fa00dc07780c506450106127803f0499008603e80370042014c0b3805d0082081c08280df02b1008601082d080670b3416c82e7060a028c0618032808f0b6417982ff004e026c0438015039a07440738236805f090c11f802f048101161a4802705f500d60af8167056d002e005803506260a8417e82f105ae0dac0434035806a011c15d82b9055a015402281990579011e14c8297019e0a4a01ac0bd00da00d40138059008e09d202cc06d016602b403d819904f500d616982e90112016402e8207033606a4036803503d608c405a82f480b301ec13b4047808e01ec0c3405385d2090416d809b01520302020c2c502fa08f2010c16705a605f411f40038632000c18b400b8082002c0108312808b03440ce81ff03f50086005830d054601b4081804500da0ca40558027018e03340fb81c7017e03ec04782868017002c010830a805f0dd404340218042002c017404d86960722017c2a100d2059c017400b8042013414d812102ce0d641058209040e077c1ad80bb011a0344005826f00a60ac2026c02100da013417c807f01650136036816700d2040c01f804b06d205440a7833305120cc4053837901ba068c11c404b807e0b4a010c02100830bcc1788041066e0ad4190806d00e10106081804105660d7c153404180da0104038832d051601ec072404180da0a0c18e807b02d2009c020402180420c4c02a830d05b2040c022c04b05fd008601082a101e6016417e402f8316081c1ad82d7010e0bf2010c021053a046c1ac820706b60a4c0688298804300bc0108309015a0be2010c06d0206) (q (ReplayFast.packedGroup 4 0xbbc00382fa8017008c17582c7000e0bd2000c1950002002a003c099000d002e1118217010a0852004c06302be047a003c0ab014900160028313000a0bc40048005019e0b5a002c0090002001c002800080130bf417f800105a60ba416e806102a2081c0cd802b03ea08c2002c2d905e603440ce81ff02120c14002833f046d001e004800b04560b4403780068017026c038812500de074c117400983d200ec03b80810046002409980d280130b44077823e800f0cf405581670035000e123800d0491000600580010006065c14e400380020a8c0058001032a000c00382a7055e0adc02681e2800f00d408d8359040e0d6c00381e30529001e08d8359040e0d6c1048185038605fc05582a50556053405b8171002e064406580f701720074048808301c200940044003853200060058001032a018a000c0010006065c17640038002065400f819700c20c24103806506b6021c146400180060654000800700220082003c11b00960b42000c013022e00e403a8155000200a4013800705860ba400782ea804f046c1698027007e0c8c18a8153063d00a602782e2800f046c030820b040e06ec1ad808705ba0b1404b80a3000e03e417a402185d2009c04d811b05de08bc0e4820b040e06a4076401180c2081c1ad80870111001e05180508007) (ReplayFast.packedGroup 2 0x2000c10d822702ce08740458218800300040024003844a00060cb819500c6000400382ed01ae004c039815505920064001809d05f1001e00081950012018c009801500e600c4021804901ae0554035802300ee0d5c005802d0596))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9564 : (runProg 5 (evenMask 217) (s9564,get4 s9564 0) p9564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h90 h91 h96 h106 h111 h112 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u112 (R u111 (R u79 Z2431 79) 111) 112)
  have u107 := (R u112 (R u111 (R u79 Z2434 79) 111) 112)
  have u103 := (R u112 (R u111 (R u79 Z2436 79) 111) 112)
  have u127 := (R u112 (R u111 (R u79 Z2437 79) 111) 112)
  have u110 := (R u128 (R u112 (R u111 Z2483 111) 112) 128)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s9564 := ⟨⟨⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z1593 79),(R (R Z5453 u91 91) u127 127),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u53 Z2754 53),(R (R Z5640 u32 32) u96 96),(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1949 u46 46),(R (R Z5519 u32 32) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2817 53),(R (R Z5721 u103 103) u107 107),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3357⟩,⟨⟨Z1124,(R (R (R Z5238 u32 32) u96 96) u107 107),Z1124,Z1124⟩,⟨(R Z2321 u47 47),(R (R (R Z5588 u32 32) u96 96) u106 106),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R u57 Z2929 57),Z3710⟩,⟨⟨Z1495,(R (R Z5284 u107 107) u127 127),Z1495,Z1495⟩,⟨Z2671,(R (R (R Z5613 u32 32) u96 96) u106 106),Z2671,Z2671⟩,(R u57 Z3002 57),Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3883,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1760 u106 106),(R (R (R Z5465 u91 91) u106 106) u109 109),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2758 53),(R (R Z5647 u32 32) u96 96),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z3209 u110 110)⟩,⟨⟨Z660,(R Z5072 u127 127),Z660,Z660⟩,⟨(R u57 Z2089 57),(R (R Z5534 u103 103) u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2833 117),(R (R (R Z5731 u103 103) u109 109) u127 127),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3591⟩,⟨⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5244 u32 32) u96 96),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5594 u32 32) u96 96),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R u57 Z2947 57),Z3735⟩,⟨⟨Z1508,Z5300,Z1508,Z1508⟩,⟨(R u53 Z2721 53),(R (R (R (R Z5617 u32 32) u96 96) u107 107) u109 109),(R u53 Z2721 53),(R u53 Z2721 53)⟩,(R u57 Z3012 57),Z3830⟩⟩,⟨⟨⟨Z248,(R (R Z4201 u32 32) u96 96),Z248,Z248⟩,⟨(R u4 Z1828 4),(R (R Z5498 u91 91) u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2784 117),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2210 u47 47),(R (R Z5543 u106 106) u109 109),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2916 57),(R (R Z5762 u106 106) u109 109),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3596⟩,⟨⟨Z1344,(R Z5257 u127 127),Z1344,Z1344⟩,⟨Z2607,(R (R (R (R Z5599 u32 32) u96 96) u103 103) u107 107),Z2607,Z2607⟩,(R u57 Z2952 57),Z3741⟩,⟨⟨(R u90 Z1531 90),(R (R (R (R Z5432 u32 32) u91 91) u96 96) u103 103),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u53 Z2726 53),(R (R (R Z5623 u32 32) u96 96) u107 107),(R u53 Z2726 53),(R u53 Z2726 53)⟩,(R Z3075 u64 64),Z3858⟩⟩,⟨⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u53 Z1879 53),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2807 53),(R Z5706 u127 127),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R u128 (R u112 Z3307 112) 128)⟩,⟨⟨(R u117 Z1053 117),(R (R Z5149 u106 106) u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z5558 u107 107) u127 127),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u57 Z2921 57),(R (R Z5793 u107 107) u109 109),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3671⟩,⟨⟨Z1470,(R (R Z5267 u103 103) u127 127),Z1470,Z1470⟩,⟨Z2639,(R (R (R (R Z5607 u32 32) u96 96) u103 103) u127 127),Z2639,Z2639⟩,(R u121 Z2977 121),Z3776⟩,⟨⟨Z1564,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1564,Z1564⟩,⟨(R u53 Z2732 53),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R u57 (R u53 Z3123 53) 57),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3880,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u1 Z1663 1),(R (R (R Z5455 u91 91) u103 103) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2755 53),(R (R Z5641 u32 32) u96 96),(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z599,(R (R (R Z4835 u32 32) u78 78) u96 96),Z599,Z599⟩,⟨Z2033,(R (R (R Z5520 u32 32) u96 96) u127 127),Z2033,Z2033⟩,⟨(R u53 Z2818 53),(R (R Z5722 u103 103) u107 107),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3430⟩,⟨⟨Z1127,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1127,Z1127⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z5589 u32 32) u96 96) u107 107),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,(R u121 Z2930 121),Z3719⟩,⟨⟨Z1498,(R Z5286 u109 109),Z1498,Z1498⟩,⟨Z2677,(R (R (R Z5614 u32 32) u96 96) u106 106),Z2677,Z2677⟩,(R u57 Z3003 57),Z3808⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3884,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1765,(R (R (R Z5473 u91 91) u107 107) u109 109),Z1765,Z1765⟩,⟨(R u53 Z2759 53),(R (R Z5648 u32 32) u96 96),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R u57 Z2095 57),(R Z5539 u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2880 u64 64),(R (R Z5746 u103 103) u127 127),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3593⟩,⟨⟨(R u90 Z1336 90),(R (R (R Z5246 u32 32) u96 96) u127 127),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2581,(R (R Z5595 u32 32) u96 96),Z2581,Z2581⟩,(R u57 Z2948 57),Z3737⟩,⟨⟨Z1509,(R Z5302 u127 127),Z1509,Z1509⟩,⟨(R u53 Z2722 53),(R (R (R Z5619 u32 32) u96 96) u107 107),(R u53 Z2722 53),(R u53 Z2722 53)⟩,(R u57 Z3013 57),Z3835⟩⟩,⟨⟨⟨(R Z276 u78 78),(R (R Z4203 u32 32) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u4 Z1833 4),(R (R (R Z5510 u32 32) u96 96) u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2786 117),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R Z3237 u47 47)⟩,⟨⟨Z1023,(R (R Z5121 u32 32) u96 96),Z1023,Z1023⟩,⟨(R Z2212 u47 47),(R (R Z5551 u107 107) u109 109),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2917 57),(R (R Z5763 u106 106) u109 109),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3613⟩,⟨⟨Z1355,(R (R Z5258 u103 103) u106 106),Z1355,Z1355⟩,⟨Z2608,(R (R (R (R Z5600 u32 32) u96 96) u103 103) u109 109),Z2608,Z2608⟩,(R u57 Z2954 57),Z3756⟩,⟨⟨(R u90 Z1533 90),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u53 Z2728 53),(R (R (R (R Z5624 u32 32) u96 96) u107 107) u127 127),(R u53 Z2728 53),(R u53 Z2728 53)⟩,(R u57 (R u53 Z3110 53) 57),Z3860⟩⟩,⟨⟨⟨(R Z514 u15 15),(R (R (R (R Z4829 u32 32) u78 78) u96 96) u107 107),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u53 Z1885 53),(R (R Z5516 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2808 53),(R (R Z5713 u103 103) u106 106),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3331⟩,⟨⟨(R u117 Z1058 117),(R Z5219 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z5565 u109 109) u127 127),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,(R u57 Z2922 57),Z3675⟩,⟨⟨Z1471,(R (R Z5268 u106 106) u107 107),Z1471,Z1471⟩,⟨Z2660,(R (R (R (R Z5608 u32 32) u96 96) u106 106) u107 107),Z2660,Z2660⟩,(R u121 (R u90 Z2979 90) 121),Z3780⟩,⟨⟨Z1566,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1566,Z1566⟩,⟨(R u53 Z2735 53),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R u121 (R u117 Z3136 117) 121),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3881,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1712,(R (R (R Z5456 u91 91) u103 103) u109 109),Z1712,Z1712⟩,⟨(R u53 Z2756 53),(R (R (R Z5642 u32 32) u96 96) u127 127),(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z606,(R (R (R Z4836 u32 32) u78 78) u96 96),Z606,Z606⟩,⟨Z2040,(R (R Z5532 u103 103) u106 106),Z2040,Z2040⟩,⟨(R u53 Z2820 53),(R (R Z5726 u103 103) u109 109),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3550⟩,⟨⟨(R Z1203 u32 32),(R (R Z5241 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z5590 u32 32) u96 96) u109 109),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,(R u121 Z2934 121),Z3721⟩,⟨⟨Z1499,(R Z5289 u109 109),Z1499,Z1499⟩,⟨Z2694,(R (R (R Z5615 u32 32) u96 96) u106 106),Z2694,Z2694⟩,(R u57 Z3010 57),Z3827⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3885,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1782,(R (R Z5484 u91 91) u109 109),Z1782,Z1782⟩,⟨(R u53 Z2762 53),(R (R (R Z5649 u32 32) u96 96) u127 127),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z3233 u64 64)⟩,⟨⟨Z864,(R (R (R Z5117 u32 32) u96 96) u106 106),Z864,Z864⟩,⟨Z2138,(R (R Z5541 u103 103) u127 127),Z2138,Z2138⟩,⟨(R Z2881 u64 64),(R (R (R Z5753 u106 106) u107 107) u109 109),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3594⟩,⟨⟨(R u90 Z1339 90),(R Z5249 u107 107),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2582,(R (R (R Z5597 u32 32) u96 96) u127 127),Z2582,Z2582⟩,(R u57 Z2949 57),Z3738⟩,⟨⟨Z1510,(R Z5311 u127 127),Z1510,Z1510⟩,⟨(R u53 Z2724 53),(R (R (R Z5621 u32 32) u96 96) u107 107),(R u53 Z2724 53),(R u53 Z2724 53)⟩,(R Z3073 u64 64),Z3837⟩⟩,⟨⟨⟨(R u68 Z372 68),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u68 Z1860 68),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2787 117),(R (R Z5654 u103 103) u107 107),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R u128 (R u112 Z3302 112) 128)⟩,⟨⟨(R u53 Z1032 53),(R (R Z5123 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2215 u47 47),(R Z5555 u107 107),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2918 57),(R (R (R Z5767 u106 106) u109 109) u127 127),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3620⟩,⟨⟨Z1394,(R (R Z5259 u103 103) u107 107),Z1394,Z1394⟩,⟨Z2611,(R (R (R Z5604 u32 32) u96 96) u103 103),Z2611,Z2611⟩,(R u121 Z2974 121),Z3763⟩,⟨⟨(R u90 Z1544 90),(R (R (R (R Z5434 u32 32) u91 91) u96 96) u107 107),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u53 Z2729 53),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u53 Z2729 53),(R u53 Z2729 53)⟩,(R u57 (R u53 Z3116 53) 57),Z3861⟩⟩,⟨⟨⟨(R u4 Z554 4),(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1945 u46 46),(R (R Z5517 u32 32) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2809 53),(R (R (R Z5717 u103 103) u107 107) u109 109),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3337⟩,⟨⟨(R u117 Z1064 117),(R (R Z5235 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z5585 u127 127),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,(R u57 Z2927 57),Z3677⟩,⟨⟨Z1472,(R (R Z5269 u106 106) u109 109),Z1472,Z1472⟩,⟨Z2666,(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),Z2666,Z2666⟩,(R u121 (R u90 Z2981 90) 121),Z3787⟩,⟨⟨Z1568,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1568,Z1568⟩,⟨(R u53 Z2736 53),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R u121 (R u117 Z3149 117) 121),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3882,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1729,(R (R (R Z5463 u91 91) u103 103) u127 127),Z1729,Z1729⟩,⟨(R u53 Z2757 53),(R (R Z5645 u32 32) u96 96),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R Z3183 u46 46)⟩,⟨⟨Z609,(R (R (R (R Z4837 u32 32) u78 78) u96 96) u127 127),Z609,Z609⟩,⟨(R u57 Z2086 57),(R (R Z5533 u103 103) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2821 53),(R (R Z5729 u103 103) u109 109),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3589⟩,⟨⟨(R u57 Z1248 57),(R (R Z5243 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5592 u32 32) u96 96),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z2946,Z3733⟩,⟨⟨Z1500,(R (R Z5291 u109 109) u127 127),Z1500,Z1500⟩,⟨Z2703,(R (R (R (R Z5616 u32 32) u96 96) u106 106) u127 127),Z2703,Z2703⟩,(R u57 Z3011 57),Z3829⟩⟩,⟨⟨⟨Z228,Z3886,Z228,Z228⟩,⟨Z1788,(R (R Z5485 u91 91) u109 109),Z1788,Z1788⟩,⟨(R u53 Z2763 53),(R (R Z5650 u32 32) u96 96),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u90 Z908 90),(R (R (R Z5118 u32 32) u96 96) u107 107),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z2157 u46 46),(R (R Z5542 u106 106) u107 107),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2914 57),(R (R Z5758 u106 106) u107 107),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3595⟩,⟨⟨Z1342,(R Z5250 u109 109),Z1342,Z1342⟩,⟨Z2585,(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),Z2585,Z2585⟩,(R u57 Z2951 57),Z3739⟩,⟨⟨Z1520,(R (R Z5423 u91 91) u109 109),Z1520,Z1520⟩,⟨(R u53 Z2725 53),(R (R (R Z5622 u32 32) u96 96) u107 107),(R u53 Z2725 53),(R u53 Z2725 53)⟩,(R Z3074 u64 64),Z3841⟩⟩,⟨⟨⟨(R u65 Z418 65),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u53 Z1874 53),(R (R (R Z5512 u32 32) u96 96) u107 107),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2788 117),(R (R Z5671 u106 106) u127 127),(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R u128 (R u112 Z3304 112) 128)⟩,⟨⟨(R u53 Z1038 53),(R (R (R Z5126 u32 32) u96 96) u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2245,(R Z5556 u107 107),Z2245,Z2245⟩,⟨(R u57 Z2920 57),(R (R Z5792 u107 107) u109 109),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3651⟩,⟨⟨Z1469,(R (R Z5260 u103 103) u109 109),Z1469,Z1469⟩,⟨Z2634,(R (R (R Z5606 u32 32) u96 96) u103 103),Z2634,Z2634⟩,(R u121 (R u90 Z2976 90) 121),Z3775⟩,⟨⟨Z1553,(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),Z1553,Z1553⟩,⟨(R u53 Z2731 53),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u53 Z2731 53),(R u53 Z2731 53)⟩,(R u57 (R u53 Z3122 53) 57),Z3873⟩⟩,⟨⟨⟨(R u4 Z566 4),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1948 u46 46),(R (R Z5518 u32 32) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2810 53),(R (R Z5719 u103 103) u107 107),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3341⟩,⟨⟨Z1077,(R (R (R Z5236 u32 32) u96 96) u103 103),Z1077,Z1077⟩,⟨(R Z2320 u46 46),(R (R (R Z5587 u32 32) u96 96) u103 103),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u57 Z2928 57),Z3707⟩,⟨⟨Z1473,(R (R Z5276 u106 106) u127 127),Z1473,Z1473⟩,⟨Z2668,(R (R (R Z5611 u32 32) u96 96) u106 106),Z2668,Z2668⟩,(R u57 Z3000 57),Z3789⟩,⟨⟨Z1571,(R (R (R (R Z5442 u32 32) u91 91) u96 96) u127 127),Z1571,Z1571⟩,⟨(R u117 Z2741 117),(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R (R Z3179 u46 46) u64 64),Z3878⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9564 ok9564)
